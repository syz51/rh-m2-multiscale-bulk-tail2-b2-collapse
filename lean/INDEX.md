# Manuscript-to-Lean Theorem Index (`lean/INDEX.md`)

1-to-1 correspondence between every numbered result in [`paper/rh-m2-multiscale-bulk-tail2-b2-collapse.pdf`](../paper/rh-m2-multiscale-bulk-tail2-b2-collapse.pdf) and the **19 comparator-checked Lean 4 declarations** across four shards plus the **4 raw-Mathlib headline declarations** in [`Headline.lean`](Headline.lean).

## Comparator Shard 1 — Multi-Scale Bulk Closure & Optimal $\lambda$ Tail-2 Law (`comparator-bulk.json`)

| Manuscript Result | Lean Declaration (`StatementBulk.lean` / `SolutionBulk.lean`) | Mathematical Content |
|---|---|---|
| Theorem 1.1(1) / Prop. 2.1 | `MultiscaleBulk.Paper.thm1_multiscale_bulk_closure` | Bulk closure for all $k \ge 1/2$ on $B_{\mathrm{L}}(C_0, C_1)$ ($M_{-k}^{\mathrm{hor}}$ and $J_{-k}^{\mathrm{L}}$) and $O(T)$ at $k = 1$ |
| Theorem 1.1(2) / Prop. 2.2 | `MultiscaleBulk.Paper.thm1_shrinking_window_embedding` | RH short-interval zero count, Stieltjes embedding $B_{\mathrm{W}}(M_0, C_0, C_H / L_2) \subseteq B_{\mathrm{L}}$, and $J_{-k}^{\mathrm{W}}$ closure |
| Theorem 1.1(3) / Lem. 2.3 | `MultiscaleBulk.Paper.thm1_exact_two_tail_split` | Exact identity $`J_{-k}(T) = J_{-k}(B_{\mathrm{L}}) + J_{-k}(\mathrm{Tail}_1) + J_{-k}(\mathrm{Tail}_2)`$ |
| Theorem 1.1(4) / Lem. 3.1 | `MultiscaleBulk.Paper.thm1_opt_lambda_compression` | Unique global minimizer $`\lambda_{\ast}(C_1) = \log(1 + 2\pi / C_1)`$ and logarithmic $`C_2^{\ast}(C_1)`$ bounds |
| Theorem 1.1(5) / Prop. 3.2 | `MultiscaleBulk.Paper.thm1_weight_2F1_and_L1_variance` | Exact $`{}_2F_1`$ identity for $w_\lambda(u)$, finite $I(\lambda)$ asymptotic, and prime-sum variance bound |
| Theorem 1.1(6) / Prop. 3.3 | `MultiscaleBulk.Paper.thm1_opt_lambda_poly_tail2` | Optimal $\lambda$ polynomial Tail-2 law $`\log K_{\mathrm{Har}}^{\ast}(C_1; k) \ll_k C_1^{2k}(\log C_1)^8`$ ($A_{\mathrm{Har}}$ independent of $C_1$) |

## Comparator Shard 2 — Spread-Clump Sharpness, Whitney-Jump Wall & Admissible Hölder (`comparator-sharp-whitney.json`)

| Manuscript Result | Lean Declaration (`StatementSharpWhitney.lean` / `SolutionSharpWhitney.lean`) | Mathematical Content |
|---|---|---|
| Theorem 1.2(1a) / Lem. 4.1 | `MultiscaleBulk.Paper.thm2_spread_clump_psi_max` | Exact integral $\psi(c)$ and unique global maximum $\psi_{\max}$ at $c_* = 2\sqrt{2}$ |
| Theorem 1.2(1b) / Prop. 4.2 | `MultiscaleBulk.Paper.thm2_spread_clump_extremal` | $M$-point spread-clump $C_*(1) \le e$, $H_{\mathrm{cl}}(b)/b \le \psi_{\max}\sqrt{M}$, $\Delta W(0)$ bound, and sharp exponent $2$ |
| Theorem 1.2(2) / Prop. 4.3 | `MultiscaleBulk.Paper.thm2_whitney_jump_linear_wall` | Golden-ratio cancellation and $T_0$-uniform stopped Harper linear wall on $B_{\mathrm{Whit}}$ |
| Theorem 1.2(3) / Prop. 4.4 | `MultiscaleBulk.Paper.thm2_admissible_holder_gue_and_clump` | Optimal Hölder identity, admissible $p = 2$ quadratic GUE tail kill, and $p \ge 1$ symmetric clump preservation |

## Comparator Shard 3 — Sub-Polynomial $B_2(C_0)$ Collapse & Exact Contrasts (`comparator-b2-collapse.json`)

| Manuscript Result | Lean Declaration (`StatementB2Collapse.lean` / `SolutionB2Collapse.lean`) | Mathematical Content |
|---|---|---|
| Lemma 5.1 | `MultiscaleBulk.Paper.thm3_b2_universal_bernoulli_transfer` | Elementary Bernoulli shift-kernel bound and universal $B_2(C_0)$ transfer to $M_{-1}^{\mathrm{hor}}(T; \delta_1)$ |
| Proposition 5.2 (+ Sec. 5 Remark) | `MultiscaleBulk.Paper.thm3_rh_hor_moments` | RH discrete horizontal negative moments $M_{-k}^{\mathrm{hor}}(T; \delta)$ for $k > 1/2$ (and $k = 1/2$ companion anchor) |
| Theorem 1.3(1) | `MultiscaleBulk.Paper.thm3_b2_subpoly_collapse` | Sub-polynomial $B_2(C_0)$ collapse $J_{-1}^{B_2} \ll T \exp(A_0 L_T / L_2^2) = T^{1 + o(1)}$ and $\Theta_{B_2} = 0 \iff k \le 1$ |
| Theorem 1.3(2) | `MultiscaleBulk.Paper.thm3_no_b2_symmetric_clump_theta` | Contrast A: fixed-gap symmetric-clump Stirling floor without $B_2$, interior hole peak $c_{\mathrm{pos}}$, and $\Theta(1, 0, 1) = 1/2$ |
| Theorem 1.3(3) | `MultiscaleBulk.Paper.thm3_b2_spread_clump_OT_barrier` | Contrast B: spread-clump $O(T)$ barrier remaining inside $B_2(e)$ |

## Comparator Shard 4 — Tail-1 Obstructions & Girsanov-Saddle Decoupling (`comparator-obstructions.json`)

| Manuscript Result | Lean Declaration (`StatementObstructions.lean` / `SolutionObstructions.lean`) | Mathematical Content |
|---|---|---|
| Theorem 1.4(1) / Prop. 6.1 | `MultiscaleBulk.Paper.thm4_near_double_psi_c` | Near-double $\pm \pi\eta / N$ splitting forcing $\psi_c(T) = O(1)$ under $o(1)$ bandlimited error |
| Theorem 1.4(2) / Prop. 6.1 | `MultiscaleBulk.Paper.thm4_surgical_pair_pinching` | Surgical pair-pinching past $\beta > 2$ preserving $I_{-1}$ while forcing $J_{-1}^{\mathrm{surg}}$ blowup |
| Theorem 1.4(3) / Prop. 6.2 | `MultiscaleBulk.Paper.thm4_gaussian_copula_girsanov` | Exact Gaussian-copula Girsanov tilting $F_{k, \beta}(\lambda)$, quadratic log-asymptotic, and $r_c^{\mathrm{GC}}(\beta) = 0$ |
| Theorem 1.4(4) / Prop. 6.3 | `MultiscaleBulk.Paper.thm4_four_coupling_separation` | Four-coupling separation: $\chi_2^2$, FGM copula, linear factor $c_c = (\beta - 2)/2$, and saddle-decoupled $b_*(\beta)$ |

## Raw-Mathlib Five-Minute Referee Showcase (`Headline.lean`)

| Manuscript Result | Headline Declaration (`Headline.lean`) | Role |
|---|---|---|
| Theorem 1.1 | `MultiscaleBulk.Headline.headline_thm1_multiscale_bulk_and_opt_lambda` | Unified raw-Mathlib statement of multi-scale bulk closure, two-tail split, and optimal $\lambda$ Tail-2 law |
| Theorem 1.2 | `MultiscaleBulk.Headline.headline_thm2_sharpness_whitney_holder` | Unified raw-Mathlib statement of spread-clump sharpness, Whitney-jump wall, and admissible Hölder kill |
| Theorem 1.3 | `MultiscaleBulk.Headline.headline_thm3_b2_collapse_and_contrasts` | Unified raw-Mathlib statement of $B_2(C_0)$ collapse vs. fixed-gap $\Theta = 1/2$ and $O(T)$ barrier |
| Theorem 1.4 | `MultiscaleBulk.Headline.headline_thm4_tail1_obstructions` | Unified raw-Mathlib statement of near-double, Gaussian-copula Girsanov, $\chi_2^2$, and saddle-decoupled $b_*(\beta)$ |
