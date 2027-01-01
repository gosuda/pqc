import Lean

open Lean

namespace TrustInventory

-- Keep declaration identities injective even for generated numeric name components.
private def nameKey : Name → String
  | .anonymous => ""
  | .str p s => nameKey p ++ "s" ++ toString s.utf8ByteSize ++ ":" ++ s
  | .num p n => nameKey p ++ "n" ++ toString n ++ ":"

private def node (tag : String) (args : Array Json := #[]) : Json :=
  .arr (#[toJson tag] ++ args)

private def sourceName (s : String) : Name :=
  (s.splitOn ".").foldl Name.str .anonymous

private def nameRef (n : Name) : StateT NameSet (Except String) Json := do
  modify (·.insert n)
  return toJson (nameKey n)

private def normalizeLevel (params : List Name) (u : Level) : Level :=
  (u.substParams fun n => (params.findIdx? (· == n)).map fun i => .param (.num .anonymous i)).normalize

private def level : Level → Except String Json
  | .zero => pure (node "zero")
  | .succ u => return node "succ" #[← level u]
  | .max u v => return node "max" #[← level u, ← level v]
  | .imax u v => return node "imax" #[← level u, ← level v]
  | .param (.num .anonymous i) => pure (node "param" #[toJson i])
  | .param n => throw s!"unknown universe parameter {n}"
  | .mvar _ => throw "universe metavariable in kernel declaration"

private def binder : BinderInfo → Json
  | .default => toJson "explicit"
  | .implicit => toJson "implicit"
  | .strictImplicit => toJson "strictImplicit"
  | .instImplicit => toJson "instance"

-- Serialize the kernel syntax, not pretty-printed syntax or unfolded normal forms.
-- Bound variables are already de Bruijn indices. Ignore binder names and metadata.
private partial def expr (params : List Name) : Expr → StateT NameSet (Except String) Json
  | .bvar i => pure (node "bvar" #[toJson i])
  | .fvar _ => throw "free variable in kernel declaration"
  | .mvar _ => throw "expression metavariable in kernel declaration"
  | .sort u => return node "sort" #[← level (normalizeLevel params u)]
  | .const n us => do
    let ls : List Json ← us.mapM fun u => level (normalizeLevel params u)
    return node "const" #[← nameRef n, toJson ls]
  | .app f a => return node "app" #[← expr params f, ← expr params a]
  | .lam _ t e bi => return node "lam" #[binder bi, ← expr params t, ← expr params e]
  | .forallE _ t e bi => return node "forall" #[binder bi, ← expr params t, ← expr params e]
  | .letE _ t v e _ => return node "let" #[← expr params t, ← expr params v, ← expr params e]
  | .lit (.natVal n) => pure (node "nat" #[toJson n])
  | .lit (.strVal s) => pure (node "string" #[toJson s])
  | .mdata _ e => expr params e
  | .proj n i e => return node "proj" #[← nameRef n, toJson i, ← expr params e]

private def hints : ReducibilityHints → Json
  | .opaque => node "opaque"
  | .abbrev => node "abbrev"
  | .regular n => node "regular" #[toJson n.toNat]

private def declaration (c : ConstantInfo) : StateT NameSet (Except String) Json := do
  let enc := expr c.levelParams
  let typ ← enc c.type
  let data ← match c with
    | .thmInfo _ => pure (node "theorem") -- Proofs are checked for axioms separately.
    | .axiomInfo v => pure (node "axiom" #[toJson v.isUnsafe])
    | .defnInfo v => pure (node "definition" #[hints v.hints, toJson (reprStr v.safety), ← enc v.value])
    | .opaqueInfo v => pure (node "opaque" #[toJson v.isUnsafe, ← enc v.value])
    | .quotInfo v => pure (node "quotient" #[toJson (match v.kind with
        | .type => "type" | .ctor => "constructor" | .lift => "lift" | .ind => "induction")])
    | .inductInfo v => pure (node "inductive" #[toJson v.numParams, toJson v.numIndices,
        toJson (← v.all.mapM nameRef), toJson (← v.ctors.mapM nameRef), toJson v.numNested,
        toJson v.isRec, toJson v.isUnsafe, toJson v.isReflexive])
    | .ctorInfo v => pure (node "constructor" #[← nameRef v.induct, toJson v.cidx,
        toJson v.numParams, toJson v.numFields, toJson v.isUnsafe])
    | .recInfo v => do
      let rules ← v.rules.mapM fun r =>
        return node "rule" #[← nameRef r.ctor, toJson r.nfields, ← enc r.rhs]
      pure (node "recursor" #[toJson (← v.all.mapM nameRef), toJson v.numParams, toJson v.numIndices,
        toJson v.numMotives, toJson v.numMinors, toJson v.k, toJson v.isUnsafe, toJson rules])
  return .arr #[toJson c.levelParams.length, typ, data]

private def checked (r : Except String α) : IO α :=
  IO.ofExcept (r.mapError IO.userError)

private def emit (out : IO.FS.Stream) (tag : String) (args : Array Json) : IO Unit :=
  out.putStrLn (node tag args).compress

private def axiomName (n : Name) : IO String := do
  unless n == `propext || n == `Classical.choice || n == `Quot.sound || n == `Lean.ofReduceBool do
    throw (IO.userError s!"disallowed axiom {n}")
  return n.toString

-- Like CollectAxioms, this walk includes proof bodies. Share direct dependency
-- extraction across roots, but keep each theorem's reachable axiom set separate.
private abbrev AssumptionCache := Std.HashMap Name (Array Name × Option String)

private def collectAssumptions (env : Environment) (root : Name) (cache : AssumptionCache) :
    IO (Array String × AssumptionCache) := do
  let mut cache := cache
  let mut todo := #[root]
  let mut visited : Std.HashSet Name := {}
  let mut axioms := #[]
  while !todo.isEmpty do
    let n := todo.back!
    todo := todo.pop
    if visited.contains n then
      continue
    visited := visited.insert n
    let (deps, assumption) ← match cache[n]? with
      | some entry => pure entry
      | none => do
        let some ci := env.find? n
          | throw (IO.userError s!"missing kernel dependency {n}")
        match ci with
        | .axiomInfo _ => pure (#[], some (← axiomName n))
        | _ => pure (ci.getUsedConstantsAsSet.toList.toArray, none)
    if !cache.contains n then
      cache := cache.insert n (deps, assumption)
    todo := todo ++ deps
    if let some ax := assumption then
      axioms := axioms.push ax
  return (axioms, cache)

private def isCompilerTheorem (env : Environment) (mod : Name) (thm : TheoremVal) : Bool :=
  if Lean.declRangeExt.contains env thm.name then false
  else match thm.name with
    | .num parent i => i > 0 && parent == mod ++ `_auxLemma
    | .str parent suffix =>
      -- Imported equation registrations are not retained in eqnsExt. Use the
      -- same reservation conditions as Lean, not a suffix or macro-scope test.
      let equation := (Meta.isEqnReservedNameSuffix suffix || suffix == Meta.unfoldThmSuffix ||
        suffix == Meta.eqUnfoldThmSuffix) && env.isSafeDefinition parent && !Meta.isMatcherCore env parent &&
        match thm.type.getForallBody.eq? with
        | some (_, lhs, _) => lhs.isAppOf parent
        | none => false
      equation || match env.find? parent with
        | some (.ctorInfo ctor) => !ctor.isUnsafe && (suffix == "sizeOf_spec" ||
            (ctor.numFields > 0 && (suffix == "inj" || suffix == "injEq"))) &&
            (thm.type.getUsedConstantsAsSet).contains parent
        | _ => false
    | .anonymous => false

private def checkRoots (env : Environment) (requests : Array (String × Array String)) : IO Unit := do
  let expected := requests.foldl (init := ({} : Std.HashMap Name (Std.HashSet Name))) fun acc (mod, names) =>
    acc.insert (sourceName mod) (Std.HashSet.ofList (names.toList.map sourceName))
  for (mod, data) in env.header.moduleNames.zip env.header.moduleData do
    unless (`Spec.Refinement).isPrefixOf mod && mod != `Spec.Refinement do
      continue
    let some names := expected[mod]?
      | throw (IO.userError s!"loaded refinement module missing from source inventory: {mod}")
    for ci in data.constants do
      if let .thmInfo thm := ci then
        let n := thm.name
        unless names.contains n || (.num (`_private ++ mod) 0 : Name).isPrefixOf n ||
            isCompilerTheorem env mod thm do
          throw (IO.userError s!"{mod}: kernel public theorem missing from source inventory: {n}")

-- stdin lists the refinement modules and their source-declared public theorems.
-- Emit each reachable declaration once; Python hashes the closed graphs, including cycles.
private def run (out : IO.FS.Stream) : IO Unit := do
  let input ← (← IO.getStdin).getLine
  let requests : Array (String × Array String) ← checked (Json.parse input >>= fromJson?)
  let env ← importModules (requests.map fun (mod, _) => { module := sourceName mod }) {}
  checkRoots env requests
  emit out "toolchain" #[toJson Lean.versionString, toJson Lean.githash]
  let mut todo := #[]
  let mut cache : AssumptionCache := {}
  for (mod, names) in requests do
    for text in names do
      let n := sourceName text
      let some (.thmInfo _) := env.find? n
        | throw (IO.userError s!"{mod}: kernel theorem not found: {text}")
      let origin := (env.getModuleIdxFor? n).bind fun idx => env.header.moduleNames[idx.toNat]?
      unless origin == some (sourceName mod) do
        throw (IO.userError s!"{text}: not declared in {mod}")
      let (axioms, updated) ← try collectAssumptions env n cache
        catch e => throw (IO.userError s!"{text}: {e}")
      cache := updated
      emit out "theorem" #[toJson text, toJson (nameKey n), toJson axioms]
      todo := todo.push n
  let mut visited : NameSet := {}
  while !todo.isEmpty do
    let n := todo.back!
    todo := todo.pop
    if visited.contains n then
      continue
    visited := visited.insert n
    let some ci := env.find? n
      | throw (IO.userError s!"missing kernel dependency {n}")
    let (data, refs) ← checked (((declaration ci).run {}).mapError fun msg => s!"{n}: {msg}")
    let deps := refs.toList
    todo := todo ++ deps.toArray
    let ax ← match ci with
      | .axiomInfo _ => (axiomName n).map toJson
      | _ => pure Json.null
    emit out "node" #[toJson (nameKey n), toJson (deps.map nameKey), data, ax]

end TrustInventory

def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "expected the output file argument")
  let handle ← IO.FS.Handle.mk path .write
  TrustInventory.run (IO.FS.Stream.ofHandle handle)
