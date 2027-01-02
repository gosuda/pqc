"""Check and project the normal roles of the generated CryptoVerif handshakes."""

from cv_syntax import TOKEN, Reader, active
_ROLES = ("Initiator", "Responder")
_MIX = {"split3_f2": "e", "split3_f3": "sr", "split2_f1": "sr"}
_EVENT = {"InitAccept": "accept", "RespFinish": "finish", "RespConfirm": "confirmed"}




class _Role:
    def __init__(self, reader: Reader, role: str, pq: bool, roms: str) -> None:
        self.reader = reader
        self.initiator = role == "Initiator"
        self.pq = pq
        self.number = 0
        self.common: list[str] = []
        identities = ("pki", "pkr") if self.initiator else ("pkr", "pki")
        side = "i" if self.initiator else "r"
        pk_type = "pkey" if pq else "G"
        ids = ", ".join(f"{name}: {pk_type}" for name in identities)
        if pq:
            inputs = f"s{side}_seed: keyseed, {ids}, si_dh: dh_pk, sr_dh: dh_pk"
        else:
            hashes = ", ".join(f"hk_{name}_p: hashkey" for name in roms.split())
            inputs = f"{hashes}, s{side}_p: Z, {ids}"
        reader.take(f"let {role}({inputs}) =")

    def oracle(self, inputs: str) -> None:
        self.number += 1
        side = "I" if self.initiator else "R"
        self.reader.take(f"O_{side}{self.number}({inputs}) :=")

    def ret(self, outputs: str, *, last: bool = False) -> None:
        self.reader.take(f"return({outputs})" + ("." if last else ";"))

    def sample(self, name: str, kind: str) -> None:
        self.reader.take(f"{name} <-R {kind};")

    def bind(self, lhs: str, rhs: str) -> None:
        binding = self.reader.take(f"let {lhs} =")
        expr = self.reader.take(rhs)
        self.reader.take("in")
        fun = expr[0]
        if fun in _MIX:
            self.common.append(f"mix:{_MIX[fun]}")
        elif fun == "split2_f2" and self.pq:
            self.common.append("mix:e")
        elif fun == "rom_ee" and binding[1] == "ck_ee":
            self.common.append("mix:e")
        elif fun == "split2_se":
            self.common.append("mix:se")
        elif binding[1] in {"t_se", "t_si"}:
            self.common.append("mix:si")
        elif fun == "split3_tr":
            self.common.append("split")
        elif fun in {"aead_enc", "aead_dec"}:
            nonce = expr[-2]
            # Check these model operations and their order without projecting them.
            if nonce == "N_TR_CONF":
                return
            verb = "seal" if fun == "aead_enc" else "open"
            self.common.append(f"{verb}:{nonce.removeprefix('N_').lower()}")

    def dh(self, side: str) -> None:
        self.sample(f"e_{side}", "Z")
        self.bind(f"E_{side.upper()}", f"exp(g, e_{side})")

    def epk(self) -> None:
        self.sample("ek_seed", "keyseed")
        self.bind("ek_i", "ek_pkgen(ek_seed)")

    def encap(self, mix: str) -> None:
        kem, ct, pk = {"e": ("ek", "ei", "ek_i"), "sr": ("sk", "sr", "pkr"), "si": ("sk", "si", "pki")}[mix]
        seed = f"es_{ct}"
        self.sample(seed, "encapseed")
        self.bind(f"{kem}_pair(ss_{mix}, ct_{ct})", f"{kem}_encap_r({pk}, {seed})")

    def decap(self, mix: str) -> None:
        kem, ct, seed = {"e": ("ek", "ei", "ek_seed"), "sr": ("sk", "sr", "sr_seed"), "si": ("sk", "si", "si_seed")}[mix]
        self.bind(f"{kem}_injbot(ss_{mix})", f"{kem}_decap(ct_{ct}, {kem}_skgen({seed}))")

    def frame(self, frame: str, ct: str, pt: str, aad: str, key: str, *, seal: bool) -> None:
        args = f"{aad}, {key}, N_{frame.upper()}"
        if seal:
            self.bind(ct, f"aead_enc({pt}, {args})")
        else:
            self.bind(f"aead_injbot({pt})", f"aead_dec({ct}, {args})")

    def event(self, event: str, direction: str) -> None:
        tokens = self.reader.take(f"event {event}(pki, pkr, h_fin, k_i2r_{direction}, k_r2i_{direction});")
        self.common.append(_EVENT[tokens[1]])

    def split(self, ck: str) -> None:
        term = "t_si" if self.pq else "t_se"
        direction = "init" if self.initiator else "resp"
        annotation = ": aead_key" if self.initiator else ""
        lhs = f"mk_tr_keys(k_conf, k_i2r_{direction}{annotation}, k_r2i_{direction}{annotation})"
        self.bind(lhs, f"split3_tr(hkdf_fin_s({term}, {ck}, h_fin, LBL_FIN))")
        if self.initiator:
            self.frame("tr_conf", "conf_ct", "LBL_CONFIRM", "h_fin", "k_conf", seal=True)
            self.event("InitAccept", "init")
            self.ret("conf_ct", last=True)
        else:
            self.event("RespFinish", "resp")

    def confirm(self) -> None:
        self.oracle("conf_ct: bitstring")
        self.frame("tr_conf", "conf_ct", "=LBL_CONFIRM", "h_fin", "k_conf", seal=False)
        self.event("RespConfirm", "resp")
        self.ret("", last=True)

    def final_mix(self, ck: str) -> None:
        if self.pq:
            self.bind("t_si", f"hkdf_si(ss_si, {ck}, h_fin, dh_broken(si_dh, er_dh))")
        else:
            exp = "E_R, si_p" if self.initiator else "pki, e_r"
            self.bind("ss_se", f"exp({exp})")
            self.bind("t_se", f"rom_se(hk_se_p, ss_se, {ck}, h_fin, kem_broken_ss(ct_si))")


def _xx(role: _Role) -> None:
    i, pq = role.initiator, role.pq
    if i:
        role.oracle("ei_dh: dh_pk, k_sym: psk_sym" if pq else "ek_i: kem_pk, k_sym: psk_sym")
        if pq:
            role.epk()
        else:
            role.dh("i")
        role.ret("ek_i" if pq else "E_I")
        if pq:
            role.oracle("er_dh: dh_pk, ct_ei: kem_ct, f2_ct: bitstring")
            role.decap("e")
        else:
            role.oracle("E_R: G, ct_ei: kem_ct, f2_ct: bitstring, ct_sr: kem_ct")
            role.bind("ss_ee", "exp(E_R, e_i)")
    elif pq:
        role.oracle("ei_dh: dh_pk, er_dh: dh_pk, ek_i: pkey, k_sym: psk_sym")
        role.encap("e")
    else:
        role.oracle("E_I: G, ek_i: kem_pk, ct_ei: kem_ct, k_sym: psk_sym")
        role.dh("r")
        role.bind("ss_ee", "exp(E_I, e_r)")

    f2 = "ek_i, ct_ei, ei_dh, er_dh" if pq else "E_I, E_R, ek_i, ct_ei"
    role.bind("h2", f"transcript_f2({f2})")
    e = "hkdf_e(ss_e, h2, dh_broken(ei_dh, er_dh), k_sym)" if pq else "rom_ee(hk_ee_p, ss_ee, h2, kem_broken_ss(ct_ei), k_sym)"
    role.bind("mk_split3_f2(k_hyb1, k_hyb2, ck1)", f"split3_f2({e})")
    role.frame("f2", "f2_ct", "msg_f2(=pkr)" if i else "msg_f2(pkr)", "h2", "k_hyb1", seal=not i)
    if not i:
        role.ret("ct_ei, f2_ct" if pq else "E_R, f2_ct")
        args = "block3a: bitstring, block3b: bitstring"
        role.oracle(args if pq else f"{args}, ct_si: kem_ct")
    if i and pq:
        role.encap("sr")
    role.frame("f3a", "block3a", "msg_f3a(ct_sr)", "h2", "k_hyb2", seal=i)
    if not i and pq:
        role.decap("sr")
    role.bind("h3a", "transcript_f3(h2, block3a)")
    if pq:
        sr = "hkdf_sr(ss_sr, ck1, h3a, dh_broken(ei_dh, sr_dh))"
    else:
        exp = "pkr, e_i" if i else "E_I, sr_p"
        role.bind("ss_es", f"exp({exp})")
        sr = "rom_es(hk_es_p, ss_es, ck1, h3a, kem_broken_ss(ct_sr))"
    role.bind("mk_split3_f3(k_hyb2a, k_hyb3, ck2)", f"split3_f3({sr})")
    role.frame("f3b", "block3b", "msg_f3b(pki)" if i else "msg_f3b(=pki)", "h3a", "k_hyb2a", seal=i)
    role.bind("h3", "transcript_f3(h3a, block3b)")
    if i:
        role.ret("block3a, block3b")
        role.oracle("f4_ct: bitstring")
    elif pq:
        role.encap("si")
    role.frame("f4", "f4_ct", "msg_f4(ct_si)", "h3", "k_hyb3", seal=not i)
    if i and pq:
        role.decap("si")
    role.bind("h_fin", "transcript_f4(h3, f4_ct)")
    role.final_mix("ck2")
    role.split("ck2")
    if not i:
        role.ret("f4_ct")
        role.confirm()


def _ik(role: _Role) -> None:
    i, pq = role.initiator, role.pq
    if i:
        role.oracle("ei_dh: dh_pk, k_sym: psk_sym" if pq else "ek_i: kem_pk, ct_sr: kem_ct, k_sym: psk_sym")
        if pq:
            role.epk()
            role.encap("sr")
        else:
            role.dh("i")
    elif pq:
        role.oracle("ei_dh: dh_pk, er_dh: dh_pk, ek_i: pkey, ct_sr: kem_ct, inner_enc: bitstring, k_sym: psk_sym")
        role.decap("sr")
    else:
        role.oracle("E_I: G, ek_i: kem_pk, ct_sr: kem_ct, inner_enc: bitstring, ct_ei: kem_ct, ct_si: kem_ct, k_sym: psk_sym")
        role.dh("r")
    if pq:
        role.bind("h1b", "tr_ik_f1b(pkr, ek_i, ct_sr, ei_dh)")
        sr = "hkdf_sr(ss_sr, LBL_F1I, h1b, dh_broken(ei_dh, sr_dh))"
    else:
        exp = "pkr, e_i" if i else "E_I, sr_p"
        role.bind("ss_es", f"exp({exp})")
        role.bind("h1b", "tr_ik_f1b(pkr, E_I, ek_i, ct_sr)")
        sr = "rom_es(hk_es_p, ss_es, h1b, kem_broken_ss(ct_sr))"
    role.bind("mk_split2_f1(k_f1i, ck1b)", f"split2_f1({sr})")
    role.frame("f1i", "inner_enc", "msg_f1i(pki)" if i else "msg_f1i(=pki)", "h1b", "k_f1i", seal=i)
    if i:
        role.ret("ek_i, ct_sr, inner_enc" if pq else "E_I, inner_enc")
        er = "er_dh: dh_pk" if pq else "E_R: G"
        role.oracle(f"{er}, ct_ei: kem_ct, f2_outer: bitstring")
    elif pq:
        role.encap("si")
        role.encap("e")

    er = "er_dh" if pq else "E_R"
    role.bind("h2b", f"tr_ik_f2(h1b, inner_enc, {er}, ct_ei)")
    if pq:
        if i:
            role.decap("e")
        inputs = "ck1b, ss_e, h2b, dh_broken(ei_dh, er_dh), k_sym"
        role.bind("mk_split2_f2(k_f2pre, ck2a)", f"split2_f2(hkdf_ck2({inputs}))")
        if i:
            role.frame("f2pre", "f2_outer", "msg_f2pre(ct_si)", "h2b", "k_f2pre", seal=False)
            role.decap("si")
            role.bind("t_si", "hkdf_si(ss_si, ck2a, h2b, dh_broken(si_dh, er_dh))")
        else:
            role.bind("t_si", "hkdf_si(ss_si, ck2a, h2b, dh_broken(si_dh, er_dh))")
            role.frame("f2pre", "f2_outer", "msg_f2pre(ct_si)", "h2b", "k_f2pre", seal=True)
        role.bind("h_fin", "tr_ik_fin(h2b, f2_outer)")
    else:
        exp_ee = "E_R, e_i" if i else "E_I, e_r"
        role.bind("ss_ee", f"exp({exp_ee})")
        role.bind("ck_ee", "rom_ee(hk_ee_p, ss_ee, h2b, kem_broken_ss(ct_ei), k_sym)")
        exp_se = "E_R, si_p" if i else "pki, e_r"
        role.bind("ss_se", f"exp({exp_se})")
        role.bind("mk_split2_se(t_se_pre, t_se)", "split2_se(rom_se(hk_se_p, ss_se, h2b, LBL_SE))")
        role.bind("mk_split2_f2(k_f2pre, ck2a)", "split2_f2(hkdf_ck2(ck1b, ck_ee, f2_pre_in(t_se_pre, h2b), LBL_F2PRE))")
        role.frame("f2pre", "f2_outer", "msg_f2pre(ct_si)", "h2b", "k_f2pre", seal=not i)
        role.bind("h_fin", "tr_ik_fin(h2b, f2_outer)")
    role.split("ck2a")
    if not i:
        role.ret("ct_ei, f2_outer" if pq else "E_R, f2_outer")
        role.confirm()


def _primitives(tokens: list[str], ik: bool, pq: bool) -> None:
    # The body checks rely on these constructors and their argument order.
    # Only inspect declarations that bind operations used by the normal roles.
    declarations: dict[str, list[list[str]]] = {}
    for start, token in enumerate(tokens):
        if token not in {"expand", "fun"}:
            continue
        try:
            end = tokens.index(".", start)
        except ValueError:
            raise ValueError("unterminated handshake primitive declaration") from None
        declaration = tokens[start:end]
        for atom in set(declaration):
            declarations.setdefault(atom, []).append(declaration)

    def require(name: str, statement: str) -> None:
        if declarations.get(name) != [TOKEN.findall(statement)]:
            raise ValueError(f"unexpected declaration for {name}")

    def prf(name: str, arity: int, types: str) -> None:
        require(f"hkdf_{name}", f"expand PRF_{arity}({types}, hkdf_{name}, Pprf_{name})")

    def rom(name: str, arity: int, types: str) -> None:
        require(f"rom_{name}", f"expand ROM_hash_{arity}(hashkey, G, {types}, rom_{name}, rom_{name}_oracle, qH_{name})")

    require(
        "aead_enc",
        "expand AEAD_nonce(aead_key, bitstring, bitstring, bitstring, nonce, "
        "aead_enc, aead_dec, aead_injbot, Z_aead, Paead_enc, Paead_ctxt)",
    )
    require(
        "split3_tr",
        "expand random_split_3(split3_t, aead_key, aead_key, aead_key, tup3_tr, mk_tr_keys, split3_tr)",
    )
    for suffix in ("f1", "f2") if ik else ("f2", "f3"):
        width = 2 if ik else 3
        key_types = "aead_key" if ik else "aead_key, aead_key"
        split = f"split{width}_{suffix}"
        require(
            split,
            f"expand random_split_{width}(split{width}_t, {key_types}, prf_key, "
            f"tup{width}_{suffix}, mk_{split}, {split})",
        )

    prf("fin_s", 3, "prf_key, prf_key, bitstring, bitstring, split3_t")

    if pq:
        require("dh_broken", "fun dh_broken(dh_pk, dh_pk): bitstring")
        for kem, scope in (("ek", "e"), ("sk", "s")):
            require(
                f"{kem}_encap_r",
                "expand IND_CCA2_KEM(keyseed, pkey, skey, encapseed, kem_sec, kem_ct, encap_out, "
                f"{kem}_pkgen, {kem}_skgen, {kem}_encap, {kem}_encap_r, {kem}_pair, {kem}_get_sec, "
                f"{kem}_get_ct, {kem}_decap, {kem}_injbot, Penc_{scope}, Pkeycoll_{scope}, Pctxtcoll_{scope})",
            )
        if ik:
            prf("sr", 3, "kem_sec, bitstring, bitstring, bitstring, split2_t")
            prf("ck2", 4, "prf_key, kem_sec, bitstring, bitstring, psk_sym, split2_t")
        else:
            prf("e", 3, "kem_sec, bitstring, bitstring, psk_sym, split3_t")
            prf("sr", 3, "kem_sec, prf_key, bitstring, bitstring, split3_t")
        prf("si", 3, "kem_sec, prf_key, bitstring, bitstring, prf_key")
    else:
        require("kem_broken_ss", "fun kem_broken_ss(kem_ct): bitstring")
        require("DH_good_group", "expand DH_good_group(G, Z, g, exp, exp', mult)")
        require("GDH", "expand GDH(G, Z, g, exp, exp', mult, pGDH, pDistRerandom)")
        if ik:
            rom("es", 3, "bitstring, bitstring, split2_t")
            rom("ee", 4, "bitstring, bitstring, psk_sym, prf_key")
            rom("se", 3, "bitstring, bitstring, split2_t")
            require(
                "split2_se",
                "expand random_split_2(split2_t, prf_key, prf_key, tup2_se, mk_split2_se, split2_se)",
            )
            require("f2_pre_in", "fun f2_pre_in(prf_key, bitstring): bitstring [data]")
            prf("ck2", 3, "prf_key, prf_key, bitstring, bitstring, split2_t")
        else:
            rom("es", 4, "prf_key, bitstring, bitstring, split3_t")
            rom("ee", 4, "bitstring, bitstring, psk_sym, split3_t")
            rom("se", 4, "prf_key, bitstring, bitstring, prf_key")


def _start(tokens: list[str], ik: bool, pq: bool, roms: str) -> None:
    positions = [pos for pos, token in enumerate(tokens) if token == "process"]
    if len(positions) != 1:
        raise ValueError("expected one handshake process")
    reader = Reader(tokens, positions[0], "Ostart")
    reader.take("process Ostart(si_dh: dh_pk, sr_dh: dh_pk) :=" if pq else "process Ostart() :=")
    hashes = ", ".join(f"hk_{name}" for name in roms.split())
    if not pq:
        for name in roms.split():
            reader.take(f"hk_{name} <-R hashkey;")
    for side in ("i", "r", "r_kci") if ik else ("i", "r"):
        if pq:
            reader.take(f"seed_{side} <-R keyseed; let pk_{side} = sk_pkgen(seed_{side}) in")
        else:
            reader.take(f"s_{side} <-R Z; let pk_{side} = exp(g, s_{side}) in")
    extra = (", pk_r_kci, seed_r_kci" if pq else ", pk_r_kci, s_r_kci") if ik else ""
    reader.take(f"return(pk_i, pk_r{extra}); (")
    expected = {}
    for role, var, bound, side, peer in (("Initiator", "i", "N_init", "i", "r"), ("Responder", "j", "N_resp", "r", "i")):
        args = f"seed_{side}, pk_{side}, pk_{peer}, si_dh, sr_dh" if pq else f"{hashes}, s_{side}, pk_{side}, pk_{peer}"
        expected[role] = TOKEN.findall(f"(foreach {var} <= {bound} do run {role}({args}))")

    # Only the parallel branches instantiating normal roles are projected.
    branches: list[list[str]] = [[]]
    depth = 0
    for pos in range(reader.pos, len(tokens)):
        token = tokens[pos]
        if token == ")" and depth == 0 and pos == len(tokens) - 1:
            break
        if token == "|" and depth == 0:
            branches.append([])
            continue
        depth += (token == "(") - (token == ")")
        branches[-1].append(token)
    else:
        raise ValueError("Ostart: expected parallel role branches")
    for role, branch in expected.items():
        active_runs = [part for part in branches if any(a == "run" and b == role for a, b in zip(part, part[1:]))]
        if active_runs != [branch]:
            raise ValueError(f"Ostart: unexpected {role} run or bindings")


def handshake_oracles(text: str, pattern: str, library: str) -> dict[str, str]:
    """Return the validated body KDF/ROM oracle symbols for each logical phase."""
    handshake_roles(text, pattern, library)
    tokens = TOKEN.findall(active(text))
    ik, pq = pattern == "ik", library == "pq"
    if pq:
        expected = (
            {"sr": "hkdf_sr", "e": "hkdf_ck2", "si": "hkdf_si", "split": "hkdf_fin_s"}
            if ik
            else {"e": "hkdf_e", "sr": "hkdf_sr", "si": "hkdf_si", "split": "hkdf_fin_s"}
        )
    else:
        expected = (
            {"sr": "rom_es", "e": "rom_ee", "se": "rom_se", "f2pre": "hkdf_ck2", "split": "hkdf_fin_s"}
            if ik
            else {"e": "rom_ee", "sr": "rom_es", "si": "rom_se", "split": "hkdf_fin_s"}
        )
    for phase, sym in expected.items():
        if sym not in tokens:
            raise ValueError(f"missing body oracle symbol {sym} for phase {phase}")
    if len(set(expected.values())) != len(expected):
        raise ValueError("duplicate body oracle symbol across phases")
    return expected


def handshake_roles(text: str, pattern: str, library: str) -> dict[str, list[str]]:
    if pattern not in {"xx", "ik"} or library not in {"default", "pq"}:
        raise ValueError("unknown handshake pattern or library")
    tokens = TOKEN.findall(active(text))
    result: dict[str, list[str]] = {}
    ik, pq = pattern == "ik", library == "pq"
    roms = "es ee se" if ik else "ee es se"
    for name in _ROLES:
        positions = [pos for pos in range(len(tokens) - 2) if tokens[pos : pos + 3] == ["let", name, "("]]
        if len(positions) != 1:
            raise ValueError(f"expected one {name} role")
        reader = Reader(tokens, positions[0], name)
        role = _Role(reader, name, pq, roms)
        (_ik if ik else _xx)(role)
        if tokens[reader.pos : reader.pos + 1] not in (["let"], ["process"]):
            raise ValueError(f"{name}: unexpected operation after last oracle")
        result[name] = role.common
    _primitives(tokens, ik, pq)
    _start(tokens, ik, pq, roms)
    return result
