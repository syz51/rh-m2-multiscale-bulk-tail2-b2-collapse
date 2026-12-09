# Manuscript-to-Lean Theorem Index (`lean/INDEX.md`)

1-to-1 correspondence between every numbered result in [`paper/rh-m2-multiscale-bulk-tail2-b2-collapse.pdf`](../paper/rh-m2-multiscale-bulk-tail2-b2-collapse.pdf) and the formally verified Lean 4 declarations (`leanprover/lean4:v4.36.0`, pure Mathlib, zero `sorry`, standard axioms only, `Bucket B = 0`).

Following strict **Two-Table Separation**, **Table A** lists **only** genuinely new main theorems and substantive technical propositions (checked across all four comparator shards and showcased in [`Headline.lean`](Headline.lean)), while **Table B** lists classical and companion-paper prerequisites formalized from Mathlib for self-containment (axiom-audited in [`VerifyAxioms.lean`](VerifyAxioms.lean) and strictly excluded from Table A and novel comparator counts).

---

## Table A — New Main Results & Substantive Technical Propositions

### Comparator Shard 1 — Optimal $\lambda_{\ast}$ $B_2(C_0)$ Closure, Peeled Shells & $B_{2q}$ (`comparator-opt-b2.json`)

| Manuscript Result | Lean Declaration (`StatementOptB2.lean` / `SolutionOptB2.lean`) | Mathematical Content |
|---|---|---|
| Theorem 1.1(1) / Prop. 2.2 | `MultiscaleBulk.Paper.thm1_opt_lambda_b2_closure` | Optimal $\lambda_{\ast}$ $B_2(C_0)$ closure for all $k \in (0, 1]$ ($`J_{-k}^{B_2(C_0)}(T) \ll_{k, C_0} T L_T^{(k-1)^2}`$) and $`J_{-1}^{B_2(C_0)}(T) \ll_{C_0} T`$ (eliminating Tail 2 at $k \le 1$) |
| Theorem 1.1(2) / Prop. 2.3 | `MultiscaleBulk.Paper.thm1_peeled_b2r_and_pair_shell` | Peeled bulk $`B_2^{(r)}(C_0)`$ horizontal closure and dyadic pair-shell $`J_{-1} \ll_{C_0} T \Delta^{-2}`$ |
| Theorem 1.1(3) / Prop. 2.4(a) | `MultiscaleBulk.Paper.thm1_b2q_critical_curve` | General $`B_{2q}(C_0)`$ critical curve closure for $`q \in (1/2, 1]`$ and $`0 < k \le q / (2q - 1)`$ |
| Theorem 1.1(4) / Prop. 2.4(b) | `MultiscaleBulk.Paper.thm1_b2_sharp_theta_gt_one` | Sharp $k > 1$ phase-plane exponent $`\Theta_{B_2}(k) = (k - 1)/2`$ upper bound $`J_{-k}^{B_2(C_0)}(T) \le T^{1 + (k-1)/2 + \varepsilon}`$ |
| Theorem 1.1(5) / Prop. 2.5 | `MultiscaleBulk.Paper.thm1_growing_C0_ceilings` | Growing $`C_0^{\ast}(T)`$ ceilings on $`B_{\mathrm{L}}`$ ($C_0$-uniform) and $`B_2`$ ($`C_0(T) = \exp(o(L_2^2)) \implies J_{-1}^{B_2(C_0(T))} \le T^{1 + \varepsilon}`$) |

### Comparator Shard 2 — Multi-Scale Bulk, Shaved $(\log C_1)^4$ Harper & Whitney Wall (`comparator-shaved-harper.json`)

| Manuscript Result | Lean Declaration (`StatementShavedHarper.lean` / `SolutionShavedHarper.lean`) | Mathematical Content |
|---|---|---|
| Theorem 1.2(1a) / Prop. 3.1 | `MultiscaleBulk.Paper.thm2_multiscale_bulk_closure` | Multi-scale bulk closure for all $k > 0$ on $`B_{\mathrm{L}}(C_0, C_1)`$ ($`M_{-k}^{\mathrm{hor}}`$ and $`J_{-k}^{\mathrm{L}}`$) |
| Theorem 1.2(1b) / Prop. 3.2 | `MultiscaleBulk.Paper.thm2_shrinking_window_embedding` | Stieltjes-IBP embedding $`B_{\mathrm{W}}(M_0, C_0, C_H / L_2) \subseteq B_{\mathrm{L}}(C_0, C_1')`$ and $`J_{-k}^{\mathrm{W}}`$ closure |
| Proposition 3.3 | `MultiscaleBulk.Paper.prop_weight_2F1_and_L1_variance` | Exact $`{}_2F_1`$ representation of $w_\lambda(u)$, finite $L^1$-variance excess $`I(\lambda) = \frac{1}{3}(\log(1/\lambda))^2 + O(\log(1/\lambda))`$, and prime-sum variance bound |
| Theorem 1.2(2) / Prop. 3.4 | `MultiscaleBulk.Paper.thm2_shaved_harper_polylog4` | Shaved $(\log C_1)^4$ unweighted-partition optimal $\lambda$ Harper for $k > 1$ ($A_{\mathrm{sh}}$ independent of $C_1$) and growing $C_1(T)$ ceiling ($`L_4^{-2/k}`$) |
| Theorem 1.2(3) / Prop. 3.5 | `MultiscaleBulk.Paper.thm2_whitney_jump_linear_wall` | $T_0$-uniform stopped Harper linear Whitney-Jump wall on $`B_{\mathrm{Whit}}(C_0, C_1^{\mathrm{base}}, B_{\ast})`$ |

### Comparator Shard 3 — Check `#10` / Repaired `Adv A`, Close-Pair Wall & GUE Hölder Gap (`comparator-walls.json`)

| Manuscript Result | Lean Declaration (`StatementWalls.lean` / `SolutionWalls.lean`) | Mathematical Content |
|---|---|---|
| Theorem 1.3(1) / Prop. 4.1 | `MultiscaleBulk.Paper.thm3_check10_refutation_and_repaired_advA` | Spread-clump extremal ($`c_{\ast} = 2\sqrt{2}`$), Check `#10` refutation of $`p = e^{-(1+\varepsilon) M \log M}`$ at $`b_{\ast} = \sqrt{M}`$, and repaired `10/10`-RH Spread `Adv A` ($`p = e^{-(2+\varepsilon) M \log M}`$: decays for $k \le 1$, matches $`C_1^2 \log C_1`$ for $k > 1$, and achieves sharp $`\Theta_{B_2}(k) = (k - 1)/2`$ at the CCM cap) |
| Theorem 1.3(2a) / Prop. 4.2 | `MultiscaleBulk.Paper.thm3_close_pair_wall_10rh` | `10/10`-RH Close-Pair Wall $`\mathcal{Z}_{\mathrm{pair}}`$ forcing $`J_{-1} \gg T L_T^{2d - a}`$ ($`\gg T \Delta_{\min}^{-1}`$ along $a = d$) |
| Theorem 1.3(2b) / Prop. 4.3 | `MultiscaleBulk.Paper.thm3_beta_repulsion_gue_holder_gap` | `Finset` pair-shell Hölder bound under $\beta$-repulsion ($\beta > 2$), critical separation dichotomy $`d_{\mathrm{crit}}(\beta) = (\sqrt{\beta} - \sqrt{2})^{-2}`$, and GUE $\beta = 3$ gap $`5 + 2\sqrt{6} \in (9.898, 9.900) > 3`$ |

### Comparator Shard 4 — Substantive Tail-1 Coupling Obstructions (`comparator-obstructions.json`)

| Manuscript Result | Lean Declaration (`StatementObstructions.lean` / `SolutionObstructions.lean`) | Mathematical Content |
|---|---|---|
| Theorem 1.4(1) / Prop. 5.1 | `MultiscaleBulk.Paper.thm4_gaussian_copula_conditional_shift` | Exact `MeasureTheory` Gaussian-copula conditional-shift / Radon–Nikodym exponential tilt law, quadratic log-asymptotic $`2k^3 / (\beta - 2k)`$, and $`r_c^{\mathrm{GC}}(\beta) = 0`$ |
| Theorem 1.4(2) / Prop. 5.2 | `MultiscaleBulk.Paper.thm4_saddle_decoupled_transition` | Exact saddle-decoupled $`b_{\ast}(\beta) = (1 + \sqrt{2/\beta})^{-1}`$ phase transition |

### Raw-Mathlib Five-Minute Referee Showcase (`Headline.lean` — Table A Only)

| Manuscript Result | Headline Declaration (`Headline.lean`) | Role |
|---|---|---|
| Theorem 1.1 | `MultiscaleBulk.Headline.headline_thm1_opt_lambda_b2_closure` | Canonical `finsum` + `analyticOrderAt` statement of optimal $\lambda_{\ast}$ $B_2(C_0)$ closure, peeled $B_2^{(r)}$, $B_{2q}$, sharp $\Theta_{B_2}(k)$, and growing $C_0^{\ast}(T)$ |
| Theorem 1.2 | `MultiscaleBulk.Headline.headline_thm2_shaved_harper_and_whitney` | Canonical `finsum` + `analyticOrderAt` statement of $`B_{\mathrm{L}}`$/$`B_{\mathrm{W}}`$ closures, shaved $(\log C_1)^4$ Harper, and linear Whitney-Jump wall |
| Theorem 1.3 | `MultiscaleBulk.Headline.headline_thm3_check10_advA_and_pair_wall` | Unified statement of Check `#10` refutation, repaired `10/10`-RH Spread `Adv A`, Close-Pair Wall $`\mathcal{Z}_{\mathrm{pair}}`$, and GUE $5 + 2\sqrt{6}$ Hölder gap |
| Theorem 1.4 | `MultiscaleBulk.Headline.headline_thm4_tail1_coupling_obstructions` | Unified statement of exact Gaussian-copula conditional-shift law and saddle-decoupled $b_{\ast}(\beta)$ phase transition |

---

## Table B — Known / Classical Prerequisites Formalized from Mathlib for Completeness

The five declarations below live in [`MultiscaleBulk/KnownExternalInputs.lean`](MultiscaleBulk/KnownExternalInputs.lean), are verified by `lake build --wfail`, `leanchecker`, `leanchecker-paranoid`, and `#print axioms` in [`VerifyAxioms.lean`](VerifyAxioms.lean), and are **strictly excluded** from Table A, `Headline.lean`, and the comparator novel-theorem counts:

| Attribution | Lean Declaration (`MultiscaleBulk/KnownExternalInputs.lean`) | Mathematical Prerequisite |
|---|---|---|
| Known; Littlewood (1924) / RH Ceiling (Prop. 2.1) | `MultiscaleBulk.KnownExternalInputs.known_littlewood_b2_ceiling` | Sharp $1/4$ deterministic ceiling $`W_{\delta}(\alpha_0(T), \gamma_0) \le \frac{1}{4} L_T + O_{C_0}(L_T L_3 / L_2)`$ on $B_2(C_0)$ under RH |
| Known; Littlewood (1924) / Carneiro–Chandee–Milinovich (2013) | `MultiscaleBulk.KnownExternalInputs.known_ccm_short_interval_zero_count` | RH short-interval zero count $`\lvert N(t, t + h) - \frac{h}{2\pi} L_T \rvert \le C_{\mathrm{CCM}} L_T / L_2`$ in canonical `finsum` + `analyticOrderAt` form |
| Known; Bui–Florea–Heycock (2026, Thm. 1.3) | `MultiscaleBulk.KnownExternalInputs.known_bfh_thm13_horizontal_moment` | RH discrete horizontal negative moments $`M_{-k}^{\mathrm{hor}}(T; \delta) \ll_k T L_T \delta^{-k^2}`$ for $k > 1/2$ and $\delta \ge c_k L_T^{-1/(2k)} L_2^{-1}$ |
| Known External; Companion Paper II (`Sun2026MicroWindow`, Zenodo `10.5281/zenodo.24990953` `v1.2.0` / `PALOMAR-2026-12-09-000044`) | `MultiscaleBulk.KnownExternalInputs.known_companion_khalf_micro_window_bridge` | RH critical $k = 1/2$ micro-window horizontal negative moment $`M_{-1/2}^{\mathrm{hor}}(T; \delta) \ll_c T L_T \delta^{-1/4}`$ down to $\delta \ge c / L_T$ |
| Known; BFH (2026, Lem. 2.1) & v1 Harper/BFM Base | `MultiscaleBulk.KnownExternalInputs.known_harper_bfm_base_inputs` | General $\lambda$ prime-sum majorant on $`B_{\mathrm{Whit}}`$ and v1 $(\log C_1)^8$ optimal $\lambda$ Harper baseline (shaved to $(\log C_1)^4$ in Table A Theorem 1.2(2)) |
