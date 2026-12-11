# Optimal $\lambda$ $`B_2(C_0)`$ $O(T)$ Closure, Peeled Shells, Shaved $(\log C_1)^4$ Harper Bounds, and Sharpness Examples for Gonek–Hejhal Negative Moments Under the Riemann Hypothesis

[![Verify (5 Kernels · 3 Languages)](https://github.com/syz51/rh-m2-multiscale-bulk-tail2-b2-collapse/actions/workflows/verify.yml/badge.svg)](https://github.com/syz51/rh-m2-multiscale-bulk-tail2-b2-collapse/actions/workflows/verify.yml) [![DOI](https://img.shields.io/badge/DOI-10.5281%2Fzenodo.24996920-blue.svg)](https://doi.org/10.5281/zenodo.24996920) [![License: MIT / CC-BY-4.0 / Apache-2.0](https://img.shields.io/badge/License-MIT%20%2F%20CC--BY--4.0%20%2F%20Apache--2.0-blue.svg)](LICENSE)

**[Read the Paper (PDF)](paper/rh-m2-multiscale-bulk-tail2-b2-collapse.pdf)** · [Zenodo Preprint (Concept DOI)](https://doi.org/10.5281/zenodo.24996920) · [Yizhe Sun](https://orcid.org/0009-0005-6505-5461) (2026)

This repository contains the LaTeX source, end-to-end Mathlib-closed Lean 4 formalization (`leanprover/lean4:v4.36.0`, verified across five independent Lean kernels in three languages — start with [`lean/Headline.lean`](lean/Headline.lean) or [`lean/INDEX.md`](lean/INDEX.md)), and 65-/95-digit FLINT/Arb numerical verification suite.

---

## Main Results

Assuming the **Riemann Hypothesis (RH) alone**—with no global zero-spacing, simplicity, or bounded local zero density hypotheses—this paper establishes Gonek–Hejhal-order upper bounds for the discrete negative moments $`J_{-k}(T) = \sum_{T < \gamma \le 2T} m(\rho)\lvert\zeta'(\rho)\rvert^{-2k}`$ on explicit repulsion and multi-scale bulk families, together with matching synthetic sharpness examples:

1. **Optimal $`\lambda_{\ast}`$ $`\frac{1}{4} L_T`$ Ceiling, Discrete $k > 1/2$ Moments, $`B_2(C_0)`$ $O(T)$ Closure, Peeled Bulk $`B_2^{(r)}`$, & $`B_{2q}`$ Curve (Theorem 1.1 & Propositions 2.1–2.2):** Extending universal $`B_2(C_0)`$ shift domination to all $b \ge 0$ and optimizing the shifted prime-sum parameter at $`\lambda_{\ast}(\beta, C_0) = \frac{2\pi}{\sqrt{\log C_0}}\sqrt{\beta}`$ halves Littlewood's global $`\frac{1}{2} L_T`$ ceiling to $`W_{\alpha_0(T)}(\gamma_0) \le \frac{1}{4} L_T + O_{C_0}(L_T L_3 / L_2)`$ on $`B_2(C_0)`$ (Proposition 2.1), halves the extreme-regime Bui–Florea–Heycock shift cost, and proves $`J_{-k}(T; B_2(C_0)) \ll_{k, C_0} T L_T^{(k - 1)^2}`$ for all $k \in (0, 1]$—in particular $`J_{-1}(T; B_2(C_0)) \ll_{C_0} T`$, **completely eliminating the shift-excess Tail 2 at $k \le 1$**. The same engine closes the peeled bulk $`B_2^{(r)}(C_0)`$ horizontally ($`\mathcal{M}_{-k}^{\mathrm{hor}} \ll_{k, r, C_0} T L_T^{1 + k^2}`$) and on dyadic pair shells ($`J_{-1} \ll_{C_0} T \Delta^{-2}`$), proves $`J_{-k}(T; B_{2q}(C_0)) \ll_{q, k, C_0} T L_T^{(k - 1)^2}`$ up to $`k_c(q) = \frac{q}{2q - 1}`$, establishes $`\Theta_{B_2}(k) \le \max(0, \frac{k - 1}{2})`$ for $k > 1$, and yields growing $`C_0^{\ast}(T)`$ ceilings via our multiplicity-weighted discrete horizontal negative moment bound $`\mathcal{M}_{-k}^{\mathrm{hor}}(T; \delta) \ll_k T L_T \delta^{-k^2}`$ for all $k > 1/2$ across $`c_k L_T^{-1/(2k)} L_2^{-1} \le \delta \le 1/2`$ (Proposition 2.2, discrete zero-sum counterpart to Bui–Florea–Heycock 2026 Theorem 1.3).
2. **Multi-Scale Bulk $`B_{\mathrm{L}}`$ / $`B_{\mathrm{W}}`$, Shaved $(\log C_1)^4$ Harper ($k > 1$), & Linear Whitney-Jump Wall (Theorem 1.2 & Proposition 3.3):** On the multi-scale bulk $`B_{\mathrm{L}}(C_0, C_1)`$, we establish Gonek–Hejhal bounds for all $k > 0$ and Stieltjes-IBP embedding of shrinking bounded-local-density windows $`B_{\mathrm{W}}(M_0, C_0, C_H / L_2) \subseteq B_{\mathrm{L}}(C_0, C_1')`$. For $k > 1$, replacing weighted prime-sum partitions by unweighted blocks at optimal step ratio $`\eta_{\ast}(k) = \frac{1}{2k}`$ shaves the polylogarithmic loss from $(\log C_1)^8$ down to $`\log K_{\mathrm{Har}}^{\mathrm{sh}}(C_1; k) \ll_k C_1^{2k}(\log C_1)^4`$ (halving the growing $C_1(T)$ ceiling loss from $`L_4^{-4/k}`$ to $`L_4^{-2/k}`$), powered by an exact $`{}_2F_1`$ weight representation and finite $L^1$-variance bound (Proposition 3.3). Stopping Harper's iteration at a Whitney escape scale $`B_{\ast}`$ yields a $T_0$-uniform linear wall on $`B_{\mathrm{Whit}}(C_0, C_1^{\mathrm{base}}, B_{\ast})`$.
3. **Synthetic Sharpness & Obstruction Examples (Section 4, Propositions 4.1–4.3):** Three unconditional synthetic zero-configuration and finite-set models calibrate our RH-only bounds (without making lower-bound claims about actual $\zeta$ zeros): a symmetric $2M$-point spread-clump configuration (continuum maximizer $`c_{\ast} = 2\sqrt{2}`$, slope $`\psi_{\max} \approx 0.5512855984`$) shows why intermediate-scale tail consistency at $`b_{\ast} = \sqrt{M}`$ separates $k \le 1$ from $k > 1$ and matches $`\Theta_{B_2}(k) = (k - 1)/2`$ at the Carneiro–Chandee–Milinovich cap; an isolated close-pair model $`\mathcal{Z}_{\mathrm{pair}}`$ in Tail 1 forces $`J_{-1}^{\mathrm{pair}} \gg T L_T^{2d - a}`$ ($`\gg T \Delta^{-1}`$ along $a = d$); and a `Finset` pair-shell Hölder dichotomy under $\beta$-repulsion ($\beta > 2$) proves the critical separation threshold $`d_{\mathrm{crit}}(\beta) = (\sqrt{\beta} - \sqrt{2})^{-2}`$, yielding a wide GUE $\beta = 3$ gap $`d_{\mathrm{crit}}(3) = 5 + 2\sqrt{6} \approx 9.898979 > 3`$.

*Version 3.0.0 Structural Revision Note:* Version `3.0.0` focuses the paper strictly on the unified RH-only bulk theory by excising the unrelated Tail-1 Gaussian-copula and saddle-decoupled models of earlier versions (which shared zero non-Mathlib Lean modules with Theorems 1.1–1.2), demoting and sanitizing the synthetic sharpness models into a compact, jargon-free Section 4, promoting both the optimal $`\lambda_{\ast}`$ $`\frac{1}{4} L_T`$ ceiling on $`B_2(C_0)`$ (Proposition 2.1) and the multiplicity-weighted discrete $k > 1/2$ horizontal negative moment (Proposition 2.2) back into Table A, fixing three manuscript typography/proof errors (Eq. (1.4) $-\pi$, Proposition 3.4's top-shell $O(1)$ bound, and explicit $b \ge 1$ / prime-square $`Q_{\mathrm{sq}}`$ terms), and trimming Table 4 to genuine quadrature, extremal-integral, and 1024-term FLINT/Arb enclosures.

---

## Repository Layout

| Path | Description |
|---|---|
| [`paper/rh-m2-multiscale-bulk-tail2-b2-collapse.pdf`](paper/rh-m2-multiscale-bulk-tail2-b2-collapse.pdf) | Compiled manuscript (`paper/rh-m2-multiscale-bulk-tail2-b2-collapse.tex`, `paper/references.bib`) |
| [`lean/Headline.lean`](lean/Headline.lean) | Five-minute referee showcase: Theorems 1.1–1.2 and Propositions 2.1–2.2 in canonical Mathlib `finsum` + `analyticOrderAt` + `C₀ = 200` witness |
| [`lean/INDEX.md`](lean/INDEX.md) | Two-table 1-to-1 map: **Table A** (15 comparator-checked declarations across 3 shards + 4 Headline) vs. **Table B** (3 formalized known external inputs) |
| [`lean/DEPARTURES.md`](lean/DEPARTURES.md) | Statement representation audit (zero avoidable statement weakenings) |
| [`lean/README.md`](lean/README.md) | Three-shard comparator architecture, build instructions, and 5-kernel verification details |
| [`scripts/verify_flint.py`](scripts/verify_flint.py) | Self-contained 65- and 95-digit FLINT/Arb numerical verification suite (Table 4) |
| [`REFERENCES.md`](REFERENCES.md) | Primary-source verification log for every entry in `paper/references.bib` |
| [`.github/workflows/verify.yml`](.github/workflows/verify.yml) | Unmodified upstream 5-kernel, 3-language Lean 4 CI (`lean/**`-scoped) |
| [`.github/workflows/verify-paper-flint.yml`](.github/workflows/verify-paper-flint.yml) | FLINT/Arb certificate & Tectonic PDF CI (`paper/**`, `scripts/**`-scoped) |

---

## Acknowledgments and Transparency Disclosure

The author is an independent researcher who built and ran the AI-assisted research and formal-verification workflow (Gemini 4 Neon via Antigravity) and takes sole responsibility for this release and its verification pipeline. Large-language-model agents carried out the mathematical derivations, literature and primary-source checks, Lean 4 formalization, Python/FLINT verification scripts, LaTeX manuscript drafting, and isolated adversarial referee audits. The author did not independently hand-verify every mathematical proof step on paper; instead, mathematical soundness rests on end-to-end machine checking of every numbered result directly from standard Mathlib definitions across five independent Lean 4 kernels in three programming languages, whose exact theorem statements can be audited directly in the companion Lean 4 specification files (`lean/Headline.lean` and `lean/Statement*.lean`).

---

## License

This repository is triple-licensed as detailed in [`LICENSE`](LICENSE): scripts and verification tooling under MIT, the manuscript (`paper/`) under CC-BY-4.0, and the Lean 4 formalization (`lean/`, including third-party modules noted in [`lean/NOTICE`](lean/NOTICE)) under Apache-2.0; [`CITATION.cff`](CITATION.cff) and [`.zenodo.json`](.zenodo.json) carry the single-SPDX identifier `MIT` required by their schemas.
