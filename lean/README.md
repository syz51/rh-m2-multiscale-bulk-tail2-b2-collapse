# Lean 4 Formalization & Five-Kernel Verification Guide (`lean/README.md`)

This directory contains the self-contained, end-to-end Mathlib-closed Lean 4 formalization (`leanprover/lean4:v4.36.0`, `mathlib4@v4.36.0`) of Theorems 1.1–1.2, Propositions 2.1–2.6, Propositions 3.1–3.5, and the synthetic sharpness examples of Section 4 (Propositions 4.1–4.3) in [`paper/rh-m2-multiscale-bulk-tail2-b2-collapse.pdf`](../paper/rh-m2-multiscale-bulk-tail2-b2-collapse.pdf). Every proof module is zero `sorry`, uses only the three standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), and has zero avoidable statement weakenings (see [`DEPARTURES.md`](DEPARTURES.md)).

## Five-Minute Referee Audit Path

1. Inspect the core raw-Mathlib definitions in [`MultiscaleBulk/Bulk/Defs.lean`](MultiscaleBulk/Bulk/Defs.lean) and [`MultiscaleBulk/PaperDefs.lean`](MultiscaleBulk/PaperDefs.lean).
2. Read the four core actual $\zeta$-zero exports (Theorems 1.1–1.2 and Propositions 2.1–2.2, stated directly in canonical Mathlib `finsum` + `analyticOrderAt` primitives with zero custom zero-sum wrappers) and concrete non-vacuity witness in [`Headline.lean`](Headline.lean).
3. Review the proof-free Table-A specifications (`by sorry` only) across the three comparator shards listed below, cross-referenced 1-to-1 in [`INDEX.md`](INDEX.md), alongside the strictly segregated Table-B known external prerequisites in [`MultiscaleBulk/KnownExternalInputs.lean`](MultiscaleBulk/KnownExternalInputs.lean).

## Three-Shard Comparator Architecture (Table A Only)

To keep sandboxed kernel replay and NDJSON proof-closure verification fast and parallelizable, the **15 Table-A specifications** are partitioned into three disjoint shards (classical and companion-paper prerequisites are strictly segregated in Table B [`MultiscaleBulk/KnownExternalInputs.lean`](MultiscaleBulk/KnownExternalInputs.lean) and excluded from the comparator novel-theorem count):

| Shard | Spec (`by sorry`) | Solution | Config | # |
|---|---|---|---|---|
| **Shard 1** (Optimal $`\lambda_{\ast}`$ $B_2$, $1/4$ Ceiling, Discrete $k > 1/2$, $`B_2^{(r)}`$, $`B_{2q}`$) | [`StatementOptB2.lean`](StatementOptB2.lean) | [`SolutionOptB2.lean`](SolutionOptB2.lean) | [`comparator-opt-b2.json`](comparator-opt-b2.json) | 7 |
| **Shard 2** (Bulk $`B_{\mathrm{L}}`$ / $`B_{\mathrm{W}}`$, $`{}_2F_1`$, Shaved Harper, Whitney) | [`StatementShavedHarper.lean`](StatementShavedHarper.lean) | [`SolutionShavedHarper.lean`](SolutionShavedHarper.lean) | [`comparator-shaved-harper.json`](comparator-shaved-harper.json) | 5 |
| **Shard 3** (Section 4 Sharpness & Obstruction Examples) | [`StatementWalls.lean`](StatementWalls.lean) | [`SolutionWalls.lean`](SolutionWalls.lean) | [`comparator-walls.json`](comparator-walls.json) | 3 |

All three shards, [`Headline.lean`](Headline.lean), and Table B are re-exported by [`Solution.lean`](Solution.lean). Axiom footprints for every Table-A and Table-B theorem are audited in [`VerifyAxioms.lean`](VerifyAxioms.lean).

## Reproducing the Five-Kernel, Three-Language Verification

From inside `lean/` (on a Linux host with `bubblewrap` and at least 16 GiB RAM, or via [`.github/workflows/verify.yml`](../.github/workflows/verify.yml)):

```bash
lake exe cache get
lake build --wfail
lake env lean VerifyAxioms.lean
export PATH="$(lean --print-prefix)/bin:$PATH"
for shard in opt-b2 shaved-harper walls; do
  lake comparator --config "comparator-${shard}.json"
done
ulimit -s unlimited || true
for mod in SolutionOptB2 SolutionShavedHarper SolutionWalls Headline Solution; do
  lake env leanchecker "$mod"
  lake env leanchecker-paranoid "$mod"
done
```

GitHub Actions CI additionally exports each shard's sandboxed NDJSON closure with SHA-256 certificates and replays it through Rust `con-ron --verified`, Lean `con-leche --verified`, and single-threaded `lean4lean --fresh Solution`.
