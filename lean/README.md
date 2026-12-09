# Lean 4 Formalization & Five-Kernel Verification Guide (`lean/README.md`)

This directory contains the self-contained, end-to-end Mathlib-closed Lean 4 formalization (`leanprover/lean4:v4.36.0`, `mathlib4@v4.36.0`) of all four main theorems and all supporting propositions and lemmas in [`paper/rh-m2-multiscale-bulk-tail2-b2-collapse.pdf`](../paper/rh-m2-multiscale-bulk-tail2-b2-collapse.pdf). Every proof module is zero `sorry`, uses only the three standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), and satisfies **`Bucket B = 0`** (see [`DEPARTURES.md`](DEPARTURES.md)).

## Five-Minute Referee Audit Path

1. Inspect the core raw-Mathlib definitions in [`MultiscaleBulk/Bulk/Defs.lean`](MultiscaleBulk/Bulk/Defs.lean) and [`MultiscaleBulk/PaperDefs.lean`](MultiscaleBulk/PaperDefs.lean).
2. Read the four headline theorems and concrete non-vacuity witness in [`Headline.lean`](Headline.lean).
3. Review the proof-free specifications (`by sorry` only) across the four comparator shards listed below, cross-referenced 1-to-1 in [`INDEX.md`](INDEX.md).

## Four-Shard Comparator Architecture

To keep sandboxed kernel replay and NDJSON proof-closure verification fast and parallelizable, the 19 theorem specifications are partitioned into four disjoint shards:

| Shard | Specification (`by sorry`) | Solution (zero `sorry`) | Comparator Config | Theorems |
|---|---|---|---|---|
| **Shard 1 (Bulk & Optimal $\lambda$)** | [`StatementBulk.lean`](StatementBulk.lean) | [`SolutionBulk.lean`](SolutionBulk.lean) | [`comparator-bulk.json`](comparator-bulk.json) | 6 |
| **Shard 2 (Sharpness & Whitney)** | [`StatementSharpWhitney.lean`](StatementSharpWhitney.lean) | [`SolutionSharpWhitney.lean`](SolutionSharpWhitney.lean) | [`comparator-sharp-whitney.json`](comparator-sharp-whitney.json) | 4 |
| **Shard 3 ($B_2$ Collapse & Contrasts)** | [`StatementB2Collapse.lean`](StatementB2Collapse.lean) | [`SolutionB2Collapse.lean`](SolutionB2Collapse.lean) | [`comparator-b2-collapse.json`](comparator-b2-collapse.json) | 5 |
| **Shard 4 (Tail-1 Obstructions)** | [`StatementObstructions.lean`](StatementObstructions.lean) | [`SolutionObstructions.lean`](SolutionObstructions.lean) | [`comparator-obstructions.json`](comparator-obstructions.json) | 4 |

All four shards are re-exported by [`Solution.lean`](Solution.lean) and unified in [`Headline.lean`](Headline.lean). Axiom footprints are checked in [`VerifyAxioms.lean`](VerifyAxioms.lean).

## Reproducing the Five-Kernel, Three-Language Verification

From inside `lean/` (on a Linux host with `bubblewrap` and at least 16 GiB RAM, or via [`.github/workflows/verify.yml`](../.github/workflows/verify.yml)):

```bash
lake exe cache get
lake build --wfail
lake env lean VerifyAxioms.lean
export PATH="$(lean --print-prefix)/bin:$PATH"
for shard in bulk sharp-whitney b2-collapse obstructions; do
  lake comparator --config "comparator-${shard}.json"
done
ulimit -s unlimited || true
for mod in SolutionBulk SolutionSharpWhitney SolutionB2Collapse SolutionObstructions Solution Headline; do
  lake env leanchecker "$mod"
  lake env leanchecker-paranoid "$mod"
done
```

GitHub Actions CI additionally exports each shard's sandboxed NDJSON closure with SHA-256 certificates and replays it through Rust `con-ron --verified`, Lean `con-leche --verified`, and single-threaded `lean4lean --fresh Headline`.
