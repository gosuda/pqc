# Reviewing a release

A green `audit-gate` means the thirteen formal jobs produced acceptable receipts. It doesn't mean the release passed. Check `release-gate` on the pull request and again on `main`. The audit runs without the review pin. Require `release-gate` on the PR and on `main` even if the audit is green. The commit IDs normally differ after a merge. The `tree_sha256` values in `release-evidence.json` must match.

## What to download

`consumer-evidence` contains `production-coverage.json` and `cascade-histories.json`. The first joins 13 profiles with four native builds. The second counts 96 native sessions: six Cascade profiles, two handshake patterns, two transports and four builds. Each peer pair counts once. Cross-build exchanges and failure cases have separate records.

Use `api-1.26` and `api-1.27` to check the source selection. Each contains `targets.json` and `targets-purego.json` for ten build targets. The [input digests](../verify/target-inputs.json) include the compiler version, package graph, selected files, build constraints and file contents. Changing a toolchain can change the set even if the application hasn't changed.

The [route policy](../verify/production.yml) names the allowed backend calls and their assumptions. The report checks selected branches in Go SSA and looks up symbols in each consumer executable. Finding a symbol shows that the code is linked. It doesn't show which branch ran on a particular CPU. Only the four native builds supply execution evidence for the production profiles.

`protocol-correspondence/cascade-schedules.json` is an instrumented archive replay. It shows where the two parties generate, encapsulate and decapsulate keys, mix secrets and split traffic keys. A schedule match for `0x23` doesn't extend the ML-KEM CryptoVerif model to sntrup. The uninstrumented programs in the native jobs run separately.

To repeat the consumer checks on a supported Linux runner, select one Go toolchain on `PATH`, put the absolute path to the other compiler in `OTHER_GO`, and set `GITHUB_SHA` to the checked-out revision. Run `./scripts/production_matrix.sh "$OTHER_GO" reports`. The native and alternate executables use the same sources. Only the alternate build selects `purego`. Rerun your own link and deployment checks after adding application code or changing build flags.

For each pairing, compare the recorded peer versions, tags and FIPS state with `native.json`. The [history digests](../verify/consumer-histories.json) bind scenario names to expected public outcomes. A failed `purego` startup under strict FIPS counts only as the expected runtime refusal. The native executable still has to run the strict Box cases.

The `bytes-*` artifacts distinguish native runs, 32-bit compatibility mode and big-endian emulation. The digest covers fixed inputs and deterministic outputs. The Cascade probe checks archived first flights, then uses fresh sessions to test later traffic. It doesn't reproduce old ephemeral randomness.

`memory-evidence.json` lists residual SSA diagnostics by function and line. The contract names point to the assumptions behind those sites and the checks exercised for them. A matching inventory records an outstanding obligation, not a proof that the access is safe. Changing a source or substituting one diagnostic for another requires review even if the count hasn't changed.

## How the review pin works

The release reviewer controls a separate repository. Its pinned revision contains `check_revision.py`, `baseline.json`, `lean_additions.json` from v0.3.3, and `approval.json`. Protect changes to that repository and to the two Actions variables below independently of the library authors. The candidate workflow only needs read access. A repository variable by itself doesn't enforce separation of duties. The repository owner must restrict who can change the workflow and the pin.

Start the reference inventory from commit `97ee93484d1d1e69ff9b340ef43137b4370e84e3`. Use the same reviewed closure collector for both checkouts, including the original public statements. The `review-inputs` artifact supplies the candidate closure and inventory. Before approving changes, reproduce the inventories independently and compare the theorem statements, transitive definitions, permitted axioms and toolchain, including changes to the checkers themselves.

The v0.3.3 baseline covers 26 specification and runtime files plus 200 public statements (199 original and one addition). The checker pins their reference inventory, including the 200 definition closures. It checks `approval.json` against the digest of the file in the selected review commit, not a digest supplied by the candidate.

From the review checkout, with both Lean closure reports available:

```sh
python3 -I check_revision.py --reference --candidate "$BASE_TREE" \
    --closure base-closure.json --out baseline.json
python3 -I check_revision.py --request baseline.json --candidate "$CANDIDATE_TREE" \
    --closure lean-closure.json --out request.json
```

`request.json` has decision `PENDING`. The reviewer records a decision separately. An approval must contain the exact `base`, `before_sha256`, `after_sha256` and `changes` from the reviewed request, `decision` set to `APPROVED`, the approving role in `authority`, the `reason`, and a reference to the review in `evidence`. Removing an existing public theorem is never accepted as an ordinary update.

After the independent review is merged, set `PQC_REVIEW_REPOSITORY` to the review repository slug and `PQC_REVIEW_SHA` to its full commit ID. Rerun the workflow. The approval job checks out the pinned checker outside the candidate tree and invokes it in Python isolated mode. No pin, a pending decision, or even one changed fingerprint blocks release.

## Before publishing

Compare the PR and `main` tree IDs, the four deterministic build hashes in `audit-bundle/reproducible.sha256`, and every downloaded artifact against `release-evidence.json`. The formal receipts distinguish fresh runs, verified cache reuse and incremental Lean builds. A cached result must identify the successful producer job and its original receipt. If that receipt has expired, rebuild from fresh proof outputs. Don't promote an artifact-only local audit to a live proof result.

A proof cache is reusable only for the same Git tree and toolchain. The restore step checks the original run, attempt, successful producer job and uploaded receipt before using any files. An expired or ambiguous receipt triggers a fresh run. Rerunning the producer also runs it fresh. Rerun the entire workflow, not just a failed job: the final gate rejects receipts from a different attempt.
