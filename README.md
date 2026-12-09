# Multi-Scale Bulk Gonek–Hejhal Bounds, Optimal $\lambda$ Tail Compression, Whitney-Jump Scaling, and Sub-Polynomial $B_2$ Collapse Under the Riemann Hypothesis

[![Verify (5 Kernels · 3 Languages)](https://github.com/syz51/rh-m2-multiscale-bulk-tail2-b2-collapse/actions/workflows/verify.yml/badge.svg)](https://github.com/syz51/rh-m2-multiscale-bulk-tail2-b2-collapse/actions/workflows/verify.yml) [![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24996920.svg)](https://doi.org/10.5281/zenodo.24996920) [![License: MIT / CC-BY-4.0 / Apache-2.0](https://img.shields.io/badge/License-MIT%20%2F%20CC--BY--4.0%20%2F%20Apache--2.0-blue.svg)](LICENSE)

**[Read the Paper (PDF)](paper/rh-m2-multiscale-bulk-tail2-b2-collapse.pdf)** · [Yizhe Sun](https://orcid.org/0009-0005-6505-5461) (2026)

This repository contains the LaTeX source, end-to-end Mathlib-closed Lean 4 formalization (`leanprover/lean4:v4.36.0`, verified across five independent Lean kernels in three languages — start with [`lean/Headline.lean`](lean/Headline.lean) or [`lean/INDEX.md`](lean/INDEX.md)), and 65-/95-digit FLINT/Arb numerical verification suite.

---

## Main Results

Assuming the **Riemann Hypothesis (RH) alone**—with no global zero-spacing, simplicity, or bounded local zero density hypotheses—this paper establishes four structural theorems for the Gonek–Hejhal discrete negative moments $`J_{-k}(T) = \sum_{T < \gamma \le 2T} m(\rho)\lvert\zeta'(\rho)\rvert^{-2k}`$:

1. **Multi-Scale Bulk Closure, Shrinking-Window Embedding, Two-Tail Split, and Optimal $\lambda$ Polynomial Tail-2 Law (Theorem 1.1):** On the multi-scale linear-shift bulk $`B_{\mathrm{L}}(C_0, C_1)`$ defined by bounded local repulsion $`\mathcal{C}_{\mathrm{loc}}(T; \rho) \le C_0`$ and linear shifted Hadamard control $`H(T, b; \rho)/b \le C_1`$ across $`b \in [1, L_T/(2\pi L_2)]`$, we prove Gonek–Hejhal-order upper bounds for all $k \ge 1/2$ of the form $`J_{-k}(T; B_{\mathrm{L}}) \ll_{k, C_0, C_1} T L_T^{(k-1)^2}`$ (yielding $O(T)$ at $k = 1$), embed shrinking bounded-local-density windows $`B_{\mathrm{W}}(M_0, C_0, C_H / L_2) \subseteq B_{\mathrm{L}}(C_0, C_1')`$ via RH short-interval zero counts and Stieltjes integration by parts, and decompose $`J_{-k}(T)`$ identically into $`B_{\mathrm{L}}`$ plus a local-repulsion Tail 1 and a shift-excess Tail 2. Optimizing the shifted prime-sum parameter at $`\lambda_{\ast}(C_1) = \log(1 + 2\pi / C_1)`$ compresses the prime-sum constant logarithmically to $`C_2^{\ast}(C_1) = \log(e C_1 / (2\pi)) + O(C_1^{-1})`$, yields an exact $`{}_2F_1`$ representation of $w_\lambda(u)$ with finite $L^1$-variance excess $`I(\lambda) = \frac{1}{3}(\log(1/\lambda))^2 + O(\log(1/\lambda))`$, and compresses the fixed $\lambda$ double-exponential Tail-2 wall down to the polynomial law $`\log K_{\mathrm{Har}}^{\ast}(C_1; k) \ll_k C_1^{2k} (\log C_1)^8`$.
2. **Spread-Clump Sharpness, Linear Whitney-Jump Bulk $`B_{\mathrm{Whit}}`$, and Admissible Hölder Envelope (Theorem 1.2):** A matching synthetic spread-clump configuration (unique maximizer $`c_{\ast} = 2\sqrt{2}`$, maximum slope $`\psi_{\max} \approx 0.5512855984`$) satisfies the $`B_2(e) \cap B_{\mathrm{L}}(e, C_1)`$ inequalities while forcing a net logarithmic gain $`\gg C_1^2 \log C_1`$, matching the exponent $2$ in Theorem 1.1 at $k = 1$. Stopping Harper's iteration at the Whitney escape scale $`B_{\ast}`$ yields a $`T_0`$-uniform linear wall $`J_{-k}(T; B_{\mathrm{Whit}}) \ll T L_T^{(k-1)^2} B_{\ast}^{-k^2} \exp(2k(C_1^{\mathrm{base}} + \pi) B_{\ast})`$, and admissible $p = 2$ Hölder decoupling kills GUE-strength quadratic shells ($`\Lambda = c_{\mathrm{GUE}} B^2`$) to $O(T)$ while strictly preserving symmetric $m$-clumps for all $p \ge 1$.
3. **Sub-Polynomial $`B_2(C_0)`$ Collapse and Fixed-Gap / $O(T)$ Contrasts (Theorem 1.3):** Using universal Bernoulli shift domination on $`B_2(C_0)`$ alone together with RH discrete horizontal negative moments for $k > 1/2$ at shift $`\delta_k \asymp L_T^{-1/(2k)} L_2^{-1}`$ (with the $k = 1/2$ horizontal anchor from companion Paper II re-exported for completeness), we prove $`J_{-1}(T; B_2(C_0)) \ll_{C_0} T \exp(O_{C_0}(L_T / L_2^2)) = T^{1 + o(1)}`$ (collapsing the $T$ power exponent $`\Theta_{B_2} = 0`$ precisely for $k \le 1$). This contrasts with both the synthetic fixed-gap symmetric-clump exponent without $B_2$ of $`\Theta(1, 0, 1) = 1/2`$ (with interior hole peak $`c_{\mathrm{pos}} \approx 0.4113673632`$) and the synthetic spread-clump $O(T)$ barrier inside $`B_2(e)`$.
4. **Tail-1 Model Obstructions and Girsanov-Saddle Decoupling (Theorem 1.4):** Near-double splitting forces $`\psi_c(T) = O(1)`$ under $o(1)$ bandlimited pair-correlation error; surgical pair-pinching past $\beta > 2$ preserves the continuous-moment proxy while forcing model blowup $`\gg T L_T^{2/(\beta - 2)} L_2^{-1/2 + 1/\beta}`$; exact Gaussian-copula Girsanov tilting yields $`r_c^{\mathrm{GC}}(\beta) = 0`$ (for $`\rho(T) \ge 0`$, $`O(T) \iff \rho(T) = O(L_2^{-1/2})`$, with $`\kappa_{\mathrm{GC}} \approx 0.9031972856`$); and a four-coupling separation ($\chi_2^2$, Farlie–Gumbel–Morgenstern copula, linear factor $`c_c = (\beta - 2)/2`$, and saddle-decoupled critical threshold $`b_{\ast}(\beta) = (1 + \sqrt{2/\beta})^{-1}`$) identifies both $\beta > 2$ repulsion and saddle decoupling above $`b_{\ast}(\beta) L_2`$ as necessary conditions in Tail-1 models.

---

## Repository Layout

| Path | Description |
|---|---|
| [`paper/rh-m2-multiscale-bulk-tail2-b2-collapse.pdf`](paper/rh-m2-multiscale-bulk-tail2-b2-collapse.pdf) | Compiled manuscript (`paper/rh-m2-multiscale-bulk-tail2-b2-collapse.tex`, `paper/references.bib`) |
| [`lean/Headline.lean`](lean/Headline.lean) | Five-minute referee showcase: all 4 main theorems in raw Mathlib primitives + concrete witness |
| [`lean/INDEX.md`](lean/INDEX.md) | 1-to-1 map from every printed PDF result to all 19 comparator-checked Lean 4 theorems |
| [`lean/DEPARTURES.md`](lean/DEPARTURES.md) | Statement representation audit (zero avoidable statement weakenings) |
| [`lean/README.md`](lean/README.md) | Four-shard comparator architecture, build instructions, and 5-kernel verification details |
| [`scripts/verify_flint.py`](scripts/verify_flint.py) | Self-contained 65- and 95-digit FLINT/Arb numerical verification suite (Table 2) |
| [`REFERENCES.md`](REFERENCES.md) | Primary-source verification log for every entry in `paper/references.bib` |
| [`.github/workflows/verify.yml`](.github/workflows/verify.yml) | Unmodified upstream 5-kernel, 3-language Lean 4 CI (`lean/**`-scoped) |
| [`.github/workflows/verify-paper-flint.yml`](.github/workflows/verify-paper-flint.yml) | FLINT/Arb certificate & Tectonic PDF CI (`paper/**`, `scripts/**`-scoped) |

---

## Acknowledgments and Transparency Disclosure

The author conceived the overarching research program, designed and engineered the automated research, formal-audit, and multi-kernel verification workflow, chose the research direction and publication scope, directed the AI agents, and takes responsibility for the release and its formal-verification pipeline. Large-language-model agents (Gemini 4 Neon via Antigravity) carried out the mathematical derivations, literature and primary-source checks, Lean 4 formalization, Python/FLINT verification scripts, LaTeX manuscript drafting, and isolated adversarial referee audits. The author did not independently hand-verify every mathematical proof step on paper; instead, mathematical soundness rests on end-to-end machine checking of every numbered result directly from standard Mathlib definitions across the five independent Lean 4 kernels listed in Section 7, whose exact theorem statements can be audited directly in the companion Lean 4 specification files (`lean/MultiscaleBulk/Bulk/Defs.lean`, `lean/MultiscaleBulk/PaperDefs.lean`, `lean/Statement*.lean`, and `lean/Headline.lean`).
