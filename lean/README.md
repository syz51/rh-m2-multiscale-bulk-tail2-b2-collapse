# Lean 4 Formalization & Five-Kernel Verification Guide (`lean/README.md`)

This directory contains the self-contained, end-to-end Mathlib-closed Lean 4 formalization (`leanprover/lean4:v4.36.0`, `mathlib4@v4.36.0`) of all four main theorems and all supporting propositions in [`paper/rh-m2-multiscale-bulk-tail2-b2-collapse.pdf`](../paper/rh-m2-multiscale-bulk-tail2-b2-collapse.pdf). Every proof module is zero `sorry`, uses only the three standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), and satisfies **`Bucket B = 0`** (see [`DEPARTURES.md`](DEPARTURES.md)).

## Five-Minute Referee Audit Path

1. Inspect the core raw-Mathlib definitions in [`MultiscaleBulk/Bulk/Defs.lean`](MultiscaleBulk/Bulk/Defs.lean) and [`MultiscaleBulk/PaperDefs.lean`](MultiscaleBulk/PaperDefs.lean).
2. Read the four Table-A flagship theorems (stated directly in canonical Mathlib `finsum` + `analyticOrderAt` primitives with zero custom zero-sum wrappers) and concrete non-vacuity witness in [`Headline.lean`](Headline.lean).
3. Review the proof-free Table-A specifications (`by sorry` only) across the four comparator shards listed below, cross-referenced 1-to-1 in [`INDEX.md`](INDEX.md), alongside the strictly segregated Table-B known external prerequisites in [`MultiscaleBulk/KnownExternalInputs.lean`](MultiscaleBulk/KnownExternalInputs.lean).

## Four-Shard Comparator Architecture (Table A Only)

To keep sandboxed kernel replay and NDJSON proof-closure verification fast and parallelizable, the **15 Table-A theorem specifications** are partitioned into four disjoint shards (classical and companion-paper prerequisites are strictly segregated in Table B [`MultiscaleBulk/KnownExternalInputs.lean`](MultiscaleBulk/KnownExternalInputs.lean) and excluded from the comparator novel-theorem count):

| Shard | Spec (`by sorry`) | Solution | Config | # |
|---|---|---|---|---|
| **Shard 1** (Optimal $\lambda_{\ast}$ $B_2$, $B_2^{(r)}$, $B_{2q}$) | [`StatementOptB2.lean`](StatementOptB2.lean) | [`SolutionOptB2.lean`](SolutionOptB2.lean) | [`comparator-opt-b2.json`](comparator-opt-b2.json) | 5 |
| **Shard 2** (Bulk, Shaved Harper, Whitney) | [`StatementShavedHarper.lean`](StatementShavedHarper.lean) | [`SolutionShavedHarper.lean`](SolutionShavedHarper.lean) | [`comparator-shaved-harper.json`](comparator-shaved-harper.json) | 5 |
| **Shard 3** (Check `#10`, `Adv A`, `Z_pair`, GUE) | [`StatementWalls.lean`](StatementWalls.lean) | [`SolutionWalls.lean`](SolutionWalls.lean) | [`comparator-walls.json`](comparator-walls.json) | 3 |
| **Shard 4** (Tail-1 Coupling Obstructions) | [`StatementObstructions.lean`](StatementObstructions.lean) | [`SolutionObstructions.lean`](SolutionObstructions.lean) | [`comparator-obstructions.json`](comparator-obstructions.json) | 2 |

All four shards and Table B are re-exported by [`Solution.lean`](Solution.lean), and the four Table-A flagship theorems are showcased in [`Headline.lean`](Headline.lean). Axiom footprints for every Table-A and Table-B theorem are audited in [`VerifyAxioms.lean`](VerifyAxioms.lean).

## Reproducing the Five-Kernel, Three-Language Verification

From inside `lean/` (on a Linux host with `bubblewrap` and at least 16 GiB RAM, or via [`.github/workflows/verify.yml`](../.github/workflows/verify.yml)):

```bash
lake exe cache get
lake build --wfail
lake env lean VerifyAxioms.lean
export PATH="$(lean --print-prefix)/bin:$PATH"
for shard in opt-b2 shaved-harper walls obstructions; do
  lake comparator --config "comparator-${shard}.json"
done
ulimit -s unlimited || true
for mod in SolutionOptB2 SolutionShavedHarper SolutionWalls SolutionObstructions Solution Headline; do
  lake env leanchecker "$mod"
  lake env leanchecker-paranoid "$mod"
done
```

GitHub Actions CI additionally exports each shard's sandboxed NDJSON closure with SHA-256 certificates and replays it through Rust `con-ron --verified`, Lean `con-leche --verified`, and single-threaded `lean4lean --fresh Headline`.
