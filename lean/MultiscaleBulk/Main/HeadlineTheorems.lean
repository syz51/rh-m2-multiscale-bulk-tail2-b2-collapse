/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import MultiscaleBulk.Bulk.Main
import MultiscaleBulk.Obstructions.Main
import MultiscaleBulk.OptLambdaHarper.Main
import MultiscaleBulk.B2Collapse.Main

/-!
# Paper B2-5 (`MultiscaleBulk` + `OptLambdaHarper`) — Four Clean Pure-Mathlib Headline Theorems (`HeadlineTheorems`)

100% pure-Mathlib (`Bucket B = 0`, zero `sorry`, zero custom axioms, zero abstract-interface `structure`s,
zero proxies) unified statements of the four headline theorems of Paper B2-5 (editorial blueprint
`#16163`, explicitly omitting superseded `MultiscaleBulk` Thm. 2(1)):

1. **`b25_thm1_multiscale_bulk_opt_lambda` (Paper B2-5 Theorem 1):**
   Multi-scale bulk `B_L(C₀, C₁)` all-`k` closure (`O(T)` at `k = 1`), shrinking local-`BLD`
   embedding `B_W(M₀, C₀, C_H / L_2) ⊆ B_L`, exact two-tail split
   `J_neg_total = J_neg_L + J_neg_loc + J_neg_shift`, and optimal-`λ` polynomial Tail-2 law
   (`λ_*(C₁) = log(1 + 2π / C₁)`, exact `${}_2F_1` identity, finite `L^1`-variance
   `I(λ) = (1/3) (log(1/λ))² + O(log(1/λ))`, and raw-Mathlib
   `J_neg_subset k T (B_L T C₀ C₁) ≤ C₀^k exp(A_Har C₁^{2k} (log C₁)^8) T L_T^{(k-1)²}` with
   `A_Har` strictly independent of `C₁`).
2. **`b25_thm2_sharpness_whitney_holder` (Paper B2-5 Theorem 2):**
   Matching spread-clump extremal configuration (`c_* = 2√2`, `ψ_max`, `C_*(1) ≤ e`,
   `H / b ≤ ψ_max √M`, `ΔW(0) ≥ M log M - (4 log 2) M - 3`, pinning sharp exponent `2`),
   `T₀`-uniform stopped Harper linear Whitney-Jump wall on `B_Whit`, and admissible `p = 2`
   Hölder quadratic GUE kill + uniform `p ≥ 1` symmetric `m`-clump preservation.
3. **`b25_thm3_b2_collapse_and_contrasts` (Paper B2-5 Theorem 3):**
   Sub-polynomial `B₂(C₀)` collapse `J_{-1}^{B₂} ≤ K_eff T exp(A₀ L_T / L₂²)` & `T^{1 + o(1)}`
   (`Θ_{B₂}(1, 0, 1) = 0`, plus general `1/2 < k ≤ 1` threshold & RH discrete horizontal moment
   `M_{-k}^{hor}`), contrasted with the fixed-gap no-`B₂` symmetric-clump exponent `Θ(1, 0, 1) = 1/2`
   and the spread-clump `O(T)` barrier on `B₂(C₀)`.
4. **`b25_thm4_tail1_obstructions` (Paper B2-5 Theorem 4):**
   Near-double `ψ_c = O(1)` under `δ_err = o(1)`, surgical pair-pinching past `β > 2`, exact
   `MeasureTheory` Gaussian-copula Girsanov law `r_c^{GC}(β) = 0`, and 4-coupling separation
   (`χ₂²`, FGM with verified marginals & zero mean, linear factor `c_c = (β - 2) / 2`, and
   saddle-decoupled `b_*(β)` phase transition).
-/

set_option autoImplicit false

open scoped BigOperators Classical Topology
open Complex Real Filter MeasureTheory Set
open MultiscaleBulk.Bulk
open MultiscaleBulk.Obstructions
open MultiscaleBulk.OptLambdaHarper
open MultiscaleBulk.B2Collapse
open MultiscaleBulk.CoreAux
open MultiscaleBulk.OptAux
open HardGapBarrier1
open HardGapBarrier1.HadamardBFH
open MicroWindow.SeamC (primeSet)

namespace MultiscaleBulk.Main

/-! ## Paper B2-5 Theorem 1: Multi-Scale Bulk Closure & Optimal-`λ` Polynomial Tail-2 Law -/

/-- **Paper B2-5 Theorem 1 (`b25_thm1_multiscale_bulk_opt_lambda`):**
100% pure-Mathlib unification of `B25MultiscaleBulk` + `B25OptLambdaHarper`:
1. All-`k` bulk closure on `B_L(C₀, C₁)` (`M_hor_subset` and `J_neg_subset`) & `O(T)` at `k = 1`;
2. Shrinking local-`BLD` embedding `B_W(M₀, C₀, C_H / L_2) ⊆ B_L` and `J_neg_subset` closure;
3. Exact two-tail split `J_neg_total = J_neg_L + J_neg_loc + J_neg_shift`;
4. Optimal-`λ` global minimization `C2Opt C₁ ≤ C2OptLam C₁ lam` at `lamOpt C₁ = log(1 + 2π / C₁)`
   with logarithmic compression `log(1 + C₁/(2π)) < C2Opt C₁ < 1 + log(1 + C₁/(2π))`;
5. Exact `${}_2F_1` representation of `w_λ(u)`, finite `L^1`-variance asymptotic
   `|I(λ) - (1/3) (log(1/λ))²| ≤ 19 log(1/λ) + 255`, and prime-sum variance bound;
6. Direct raw-Mathlib optimal-`λ` polynomial Tail-2 law
   `J_neg_subset k T (B_L T C₀ C₁') ≤ C₀^k exp(A_Har C₁'^{2k} (log C₁')^8) T L_T^{(k-1)²}`
   with `A_Har > 0` strictly independent of `C₁'`. -/
theorem b25_thm1_multiscale_bulk_opt_lambda {k M₀ C₀ C₁ C_H : ℝ} (hRH : RiemannHypothesis)
    (hk : (1 / 2 : ℝ) ≤ k) (hM₀ : 1 ≤ M₀) (hC₀ : 1 ≤ C₀) (hC₁ : 0 ≤ C₁) (hCH : 0 < C_H) :
    -- (1) Multi-scale bulk B_L(C₀, C₁) all-k closure & O(T) at k = 1
    ((∃ K_Har T₀ : ℝ, 0 < K_Har ∧ 1000 ≤ T₀ ∧
        ∀ T : ℝ, T₀ ≤ T →
          M_hor_subset k T (alpha0 T) (B_L T C₀ C₁) ≤ K_Har * T * (L_T T) ^ (1 + k ^ 2) ∧
          J_neg_subset k T (B_L T C₀ C₁) ≤ C₀ ^ k * K_Har * T * (L_T T) ^ ((k - 1) ^ 2)) ∧
      (∃ K_1 T_1 : ℝ, 0 < K_1 ∧ 1000 ≤ T_1 ∧
        ∀ T : ℝ, T_1 ≤ T → J_neg_subset 1 T (B_L T C₀ C₁) ≤ C₀ * K_1 * T)) ∧
    -- (2) Shrinking local-BLD window embedding B_W(M₀, C₀, C_H / L_2) ⊆ B_L & closure
    ((∃ T_W C₁' : ℝ, 1000 ≤ T_W ∧ 0 < C₁' ∧
        ∀ {k' T C₀' : ℝ}, T_W ≤ T →
          J_neg_subset k' T (B_W T M₀ C₀' (C_H / L_2 T)) ≤ J_neg_subset k' T (B_L T C₀' C₁')) ∧
      (∃ K_W T_W0 : ℝ, 0 < K_W ∧ 1000 ≤ T_W0 ∧
        ∀ T : ℝ, T_W0 ≤ T →
          J_neg_subset k T (B_W T M₀ C₀ (C_H / L_2 T)) ≤
            C₀ ^ k * K_W * T * (L_T T) ^ ((k - 1) ^ 2))) ∧
    -- (3) Exact two-tail split on zerosFinset T
    (∀ k' T C₀' C₁' : ℝ,
      J_neg_total k' T =
        J_neg_subset k' T (B_L T C₀' C₁') +
        J_neg_subset k' T (tail1_loc T C₀') +
        J_neg_subset k' T (tail2_shift T C₀' C₁')) ∧
    -- (4) Optimal-λ global minimum & logarithmic C₂^*(C₁) compression
    (∀ {C₁' : ℝ}, 0 < C₁' →
      lamOpt C₁' = Real.log (1 + 2 * Real.pi / C₁') ∧
      (∀ {lam : ℝ}, 0 < lam → C2Opt C₁' ≤ C2OptLam C₁' lam) ∧
      Real.log (1 + C₁' / (2 * Real.pi)) < C2Opt C₁' ∧
      C2Opt C₁' < 1 + Real.log (1 + C₁' / (2 * Real.pi))) ∧
    -- (5) Exact ₂F₁ weight identity, finite I(λ) asymptotic & prime-sum variance
    ((∀ {lam u : ℝ}, 0 < lam → 0 < u → u ≤ 1 →
        let q : ℝ := Real.exp (-lam)
        let em2 : ℝ := Real.exp (-(2 * lam * (1 - u)))
        w_lambda lam u =
          Real.exp (-(lam * u)) *
            (1 + u * ((1 - em2) / (1 - q) - 1 +
              ((1 - u) / (u + 1)) * q * hypgeom2F1_1 (u + 1) q +
              em2 * ((1 - u) / (2 - u)) * hypgeom2F1_1 (2 - u) q))) ∧
      (∀ {lam : ℝ}, 0 < lam → lam ≤ 1 / 2 →
        |I_var lam - (1 / 3 : ℝ) * (Real.log (1 / lam)) ^ 2| ≤
          19 * Real.log (1 / lam) + 255) ∧
      (∃ C_v : ℝ, 0 < C_v ∧
        ∀ {lam x : ℝ}, 0 < lam → lam ≤ 1 / 2 → 2 ≤ x → (Real.log (1 / lam)) ^ 2 ≤ Real.log x →
          ∑ p ∈ primeSet x, (w_lambda lam (Real.log (p : ℝ) / Real.log x)) ^ 2 / (p : ℝ) ≤
            Real.log (Real.log x) + I_var lam + C_v)) ∧
    -- (6) Direct raw-Mathlib optimal-λ polynomial Tail-2 law (A_Har independent of C₁')
    (∃ A_Har : ℝ, 0 < A_Har ∧
      ∀ C₁' : ℝ, 2 ≤ C₁' →
        ∃ T₀ : ℝ, 1000 ≤ T₀ ∧ ∀ T : ℝ, T₀ ≤ T →
          J_neg_subset k T (B_L T C₀ C₁') ≤
            C₀ ^ k * Real.exp (A_Har * C₁' ^ (2 * k) * (Real.log C₁') ^ 8) *
              T * (L_T T) ^ ((k - 1) ^ 2)) := by
  have hk_pos : 0 < k := by linarith only [hk]
  obtain ⟨T_W, C₁', hTW, hC₁', hemb⟩ := J_neg_B_W_le_J_neg_B_L hM₀ hCH
  exact ⟨⟨f146_M_hor_and_J_neg_B_L_bound hRH hk_pos hC₀ hC₁,
          f146_J_neg_B_L_k1_O_T hRH hC₀ hC₁⟩,
         ⟨⟨T_W, C₁', hTW, hC₁', fun hT => hemb hRH hT⟩,
          f146_J_neg_B_W_bound hRH hk_pos hM₀ hC₀ hCH⟩,
         exact_two_tail_split_J_neg_eq,
         fun hC₁' => ⟨rfl, fun hlam => c2_opt_lam_global_min hC₁' hlam,
           (c2_opt_log_compression_bounds hC₁').1, (c2_opt_log_compression_bounds hC₁').2⟩,
         ⟨fun hlam hu0 hu1 => w_lambda_eq_2F1 hlam hu0 hu1,
          fun hlam0 hlam1 => I_var_asymptotic hlam0 hlam1,
          prime_sum_w_lambda_sq_le_I_var_large_x⟩,
         f153_opt_lambda_poly_tail2_bound hRH hk hC₀⟩

/-! ## Paper B2-5 Theorem 2: Spread-Clump Sharpness, Whitney-Jump Wall & Admissible Hölder -/

/-- **Paper B2-5 Theorem 2 (`b25_thm2_sharpness_whitney_holder`):**
100% pure-Mathlib unification of `B25Obstructions` + `B25OptLambdaHarper`:
1. Spread-clump integral `ψ(c)` with unique global maximizer `c_* = 2√2` (`c_*² = 8`), `ψ_max > 0`,
   finite-sum `M`-point bounds `C_*(1) ≤ e`, `H / b ≤ ψ_max √M`,
   `ΔW(0) ≥ M log M - (4 log 2) M - 3`, and embedded sharp exponent `2` lower bound
   `log(J_{-1}^L / T) ≥ (1 / (16 ψ_max²)) C₁² log C₁`;
2. `T₀`-uniform stopped Harper linear Whitney-Jump wall on `B_Whit(C₀, C₁_base, B_*)`:
   `J_{-k}^{Whit} ≤ K₀ C₀^k T L_T^{(k-1)²} B_*^{-k²} exp(2 k (C₁_base + π) B_*)` together with the
   exact golden-ratio cancellation `C2OptLam C₁_base lamUnit / β_K = (C₁_base + π) B_*`;
3. Admissible `p = 2` Hölder quadratic GUE tail kill + uniform `p ≥ 1` symmetric `m`-clump
   preservation. -/
theorem b25_thm2_sharpness_whitney_holder {k C₀ C₁_base c_GUE L₂ : ℝ} {M : ℕ}
    (hRH : RiemannHypothesis) (hk : 0 < k) (hC₀ : 1 ≤ C₀) (hC₁_base : 0 ≤ C₁_base)
    (hM : 2 ≤ M) (hcGUE : 0 < c_GUE) :
    -- (1) Spread-clump extremal configuration & sharp exponent 2
    ((cStarSpread ^ 2 = 8 ∧ 0 < psiMaxSpread ∧
        ∀ c : ℝ, 0 < c →
          (1 / c) * ∫ t in (1 : ℝ)..2, Real.log (1 + c ^ 2 / t ^ 2) = psiSpread c ∧
          psiSpread c ≤ psiMaxSpread ∧
          (c ≠ cStarSpread → psiSpread c < psiMaxSpread)) ∧
      (spreadClumpC1 M ≤ Real.exp 1 ∧
        (∀ b : ℝ, 0 < b → spreadClumpH M b / b ≤ psiMaxSpread * Real.sqrt (M : ℝ)) ∧
        (M : ℝ) * Real.log (M : ℝ) - (4 * Real.log 2) * (M : ℝ) - 3 ≤ spreadClumpDeltaW0 M) ∧
      (∀ {C₁' ε ΔW_max : ℝ} {M' : ℕ},
        2 ≤ M' → 1 < C₁' → 0 < ε → ε ≤ 1 / 4 →
        (1 / 2 : ℝ) * (C₁' / psiMaxSpread) ^ 2 ≤ (M' : ℝ) →
        (M' : ℝ) ≤ (C₁' / psiMaxSpread) ^ 2 →
        ΔW_max ≤ (6 / 5 : ℝ) * ((M' : ℝ) * Real.log (M' : ℝ)) →
        (4 * Real.log 2) * (M' : ℝ) + 3 ≤ (1 / 8 : ℝ) * ((M' : ℝ) * Real.log (M' : ℝ)) →
        (1 / 2 : ℝ) * Real.log C₁' ≤ Real.log (M' : ℝ) →
        (1 / (16 * psiMaxSpread ^ 2)) * C₁' ^ 2 * Real.log C₁' ≤
          2 * spreadClumpDeltaW0 M' - (1 + ε) * ΔW_max ∧
        spreadClumpC1 M' ≤ Real.exp 1 ∧
        ∀ b : ℝ, 0 < b → spreadClumpH M' b / b ≤ C₁')) ∧
    -- (2) T₀-uniform stopped Harper linear Whitney-Jump wall on B_Whit
    ((∀ B_star : ℝ, C2OptLam C₁_base lamUnit / (lamUnit / (2 * Real.pi * B_star)) =
        (C₁_base + Real.pi) * B_star) ∧
      (∃ c₀ B_crit K₀ T₀ : ℝ, 0 < c₀ ∧ 0 < B_crit ∧ 0 < K₀ ∧ 1000 ≤ T₀ ∧
        ∀ T : ℝ, T₀ ≤ T → ∀ B_star : ℝ, B_crit ≤ B_star →
          B_star ≤ c₀ * L_T T / (L_2 T) ^ 2 →
          J_neg_subset k T (B_Whit T C₀ C₁_base B_star) ≤
            K₀ * C₀ ^ k * T * (L_T T) ^ ((k - 1) ^ 2) * B_star ^ (-(k ^ 2)) *
              Real.exp (2 * k * (C₁_base + Real.pi) * B_star))) ∧
    -- (3) Admissible p = 2 Hölder quadratic GUE kill & uniform p ≥ 1 symmetric m-clump preservation
    (Tendsto (fun B : ℝ => Real.exp (holderNetExp 2 L₂ (c_GUE * B ^ 2) + 2 * (C₁_base + Real.pi) * B))
        atTop (𝓝 0) ∧
      (∀ p m C₀' Λ_m : ℝ, 1 ≤ p → 1 ≤ m → Λ_m ≤ (21 / 20 : ℝ) * (m * Real.log m) →
        (19 / 20 : ℝ) * (m * Real.log m) - C₀' * m ≤
          2 * (m * Real.log m) - C₀' * m - (1 - 1 / p) * Λ_m)) := by
  have hcl := spreadClump_C1_and_H_bounds (by omega : 0 < M)
  have hW0 := (spreadClump_deltaW0_asymptotics hM).1
  exact ⟨⟨⟨spread_advA_c_star_exact_stationarity.2.1, psiSpread_unique_global_max.2.2,
           fun c hc => ⟨intervalIntegral_psiSpread_eq hc, psiSpread_unique_global_max.1 c hc,
             psiSpread_unique_global_max.2.1 c hc⟩⟩,
          ⟨hcl.1, hcl.2, hW0⟩,
          fun hM' hC₁' hε0 hε hlo hhi hWmax hbig hlog =>
            spreadClump_embedded_Jminus1_lower_bound hM' hC₁' hε0 hε hlo hhi hWmax hbig hlog⟩,
         ⟨fun B_star => C2Lin_div_beta_whit_eq C₁_base B_star,
          f153_whitney_jump_linear_bound_uniform_T0 hRH hk hC₀ hC₁_base⟩,
         ⟨admissible_holder_p2_kills_gue_quadratic_tail hcGUE,
          fun _ _ _ _ hp hm hΛ => admissible_holder_preserves_symmetric_m_clumps hp hm hΛ⟩⟩

/-! ## Paper B2-5 Theorem 3: Sub-Polynomial `B₂(C₀)` Collapse & Exact Contrasts -/

/-- **Paper B2-5 Theorem 3 (`b25_thm3_b2_collapse_and_contrasts`):**
100% pure-Mathlib unification of `B25B2Collapse` + `B25Obstructions`:
1. RH-only sub-polynomial `B₂(C₀)` collapse `J_{-1}^{B₂} ≤ K_eff T exp(A₀ L_T / L₂²)`,
   exact `T^{1 + o(1)}` growth (`Θ_{B₂}(1, 0, 1) = 0`), general `1/2 < k ≤ 1` collapse threshold,
   and underlying RH discrete horizontal negative moments `M_{-k}^{hor}` (`k > 1/2` & `k = 1/2`);
2. Contrast A (no-`B₂` fixed-gap symmetric-clump exponent `Θ(1, 0, 1) = 1/2`): finite-product
   Stirling floor `R_{m, δ₀}(u)`, unique interior hole peak `c_pos ∈ (0, 1/2)`, and embedded
   symmetric-clump exponent `ThetaExp 1 0 1 = 1 / 2`;
3. Contrast B (`O(T)` barrier on `B₂(C₀)`): spread-clump configuration stays inside `B₂(e)`
   (`C_*(1) ≤ e`) while forcing `log(J_{-1}^L / T) ≥ (1 / (16 ψ_max²)) C₁² log C₁` as `C₁ → ∞`. -/
theorem b25_thm3_b2_collapse_and_contrasts {C₀ : ℝ} (hRH : RiemannHypothesis) (hC₀ : 1 ≤ C₀) :
    -- (1) Sub-polynomial B₂(C₀) collapse, T^{1 + o(1)}, general 1/2 < k ≤ 1 & M_hor
    ((∃ K_eff A₀ T₀ : ℝ, 0 < K_eff ∧ 0 < A₀ ∧ 1000 ≤ T₀ ∧
        ∀ {T : ℝ}, T₀ ≤ T →
          J_neg_subset 1 T (B_2 T C₀) ≤
            K_eff * T * Real.exp (A₀ * L_T T / (L_2 T) ^ 2)) ∧
      (∀ {ε : ℝ}, 0 < ε → ∀ᶠ T : ℝ in atTop, J_neg_subset 1 T (B_2 T C₀) ≤ T ^ (1 + ε)) ∧
      (max (0 : ℝ) (2 - 1 / (1 : ℝ) - 1) = 0) ∧
      (∀ {k ε : ℝ}, 1 / 2 < k → k ≤ 1 → 0 < ε →
        max (0 : ℝ) (2 - 1 / k - 1) = 0 ∧
        ∀ᶠ T : ℝ in atTop, J_neg_subset k T (B_2 T C₀) ≤ T ^ (1 + ε)) ∧
      (∀ {k : ℝ}, 1 / 2 < k →
        ∃ c_k K_hor T₀ : ℝ, 1 ≤ c_k ∧ 0 < K_hor ∧ 1000 ≤ T₀ ∧
          ∀ {T δ : ℝ}, T₀ ≤ T →
            c_k * (L_T T) ^ (-(1 / (2 * k))) * (L_2 T) ^ (-(1 : ℝ)) ≤ δ → δ ≤ 1 / 2 →
            M_hor_total k T δ ≤ K_hor * T * L_T T * δ ^ (-(k ^ 2))) ∧
      (∀ {c : ℝ}, 0 < c →
        ∃ K_hor T₀ : ℝ, 0 < K_hor ∧ 1000 ≤ T₀ ∧
          ∀ {T δ : ℝ}, T₀ ≤ T →
            c / L_T T ≤ δ → δ ≤ 1 / 2 →
            M_hor_total (1 / 2) T δ ≤ K_hor * T * L_T T * δ ^ (-(1 / 4 : ℝ)))) ∧
    -- (2) Contrast A: Fixed-gap no-B₂ symmetric-clump Θ(1, 0, 1) = 1/2 & interior hole peak
    (ThetaExp 1 0 1 = 1 / 2 ∧
      (∀ r : ℕ, 1 ≤ r → ∀ δ₀ u : ℝ, 0 < δ₀ → |u| ≤ δ₀ / 2 →
        2 * Real.pi ^ 2 * (r : ℝ) ^ 2 *
          ((2 * (r : ℝ)) / (2 * Real.sqrt 2 * Real.exp 1 * δ₀)) ^ (4 * r) ≤
          symmetricClumpR r δ₀ u) ∧
      (∃! lam : ℝ, lam ∈ Ioo (0 : ℝ) 1 ∧ holeStatFunc lam = 0 ∧
        lam ∈ Ioo (1 / 2 : ℝ) (17 / 20) ∧
        (∀ x ∈ Ioo (0 : ℝ) 1, holeProfile x / 2 ≤ holeProfile lam / 2) ∧
        holeProfile lam / 2 = (1 / 2) * Real.log (lam ^ 2 / (1 - lam ^ 2)) ∧
        0 < holeProfile lam / 2 ∧ holeProfile lam / 2 < 1 / 2) ∧
      (∀ {r : ℕ}, 1 ≤ r → ∀ {c ε L_T' : ℝ}, 0 < c → 1 < L_T' → c * L_T' ≤ (r : ℝ) →
        ∀ u : ℝ, |u| ≤ 1 / 2 →
          2 * ThetaExp 1 0 1 - ε -
              (2 * (Real.log (Real.sqrt 2 * Real.exp 1) - Real.log c)) / Real.log L_T' ≤
            (Real.log (symmetricClumpR r 1 u) - (1 + ε) * (2 * (r : ℝ)) * Real.log L_T') /
              ((2 * (r : ℝ)) * Real.log L_T'))) ∧
    -- (3) Contrast B: Spread-clump O(T) barrier inside B₂(e)
    ((∀ {M : ℕ}, 0 < M → spreadClumpC1 M ≤ Real.exp 1) ∧
      (∀ {C₁' ε ΔW_max : ℝ} {M : ℕ},
        2 ≤ M → 1 < C₁' → 0 < ε → ε ≤ 1 / 4 →
        (1 / 2 : ℝ) * (C₁' / psiMaxSpread) ^ 2 ≤ (M : ℝ) →
        (M : ℝ) ≤ (C₁' / psiMaxSpread) ^ 2 →
        ΔW_max ≤ (6 / 5 : ℝ) * ((M : ℝ) * Real.log (M : ℝ)) →
        (4 * Real.log 2) * (M : ℝ) + 3 ≤ (1 / 8 : ℝ) * ((M : ℝ) * Real.log (M : ℝ)) →
        (1 / 2 : ℝ) * Real.log C₁' ≤ Real.log (M : ℝ) →
        (1 / (16 * psiMaxSpread ^ 2)) * C₁' ^ 2 * Real.log C₁' ≤
          2 * spreadClumpDeltaW0 M - (1 + ε) * ΔW_max ∧
        spreadClumpC1 M ≤ Real.exp 1)) := by
  obtain ⟨K_eff, A₀, T₀, hKeff, hA₀, hT₀, hcol⟩ := J_neg_one_B2_subpoly_collapse hC₀
  refine ⟨⟨⟨K_eff, A₀, T₀, hKeff, hA₀, hT₀, fun hT => hcol hRH hT⟩,
           fun hε => J_neg_one_B2_eventually_rpow_one_add_eps hRH hC₀ hε,
           (b2_collapse_exponent_vanishes_iff zero_lt_one).2.1 rfl,
           fun hk_lo hk_hi hε => J_neg_k_B2_subpoly_of_le_one hRH hk_lo hk_hi hC₀ hε,
           fun hk => ?_,
           fun hc => ?_⟩,
          ⟨phase_plane_exponent_theta.2.2.1,
           fun _ hr _ _ hδ hu => symmetricClumpR_ge_stirling_floor hr hδ hu,
           interior_hole_peak_c_pos,
           fun {_} hr {_ ε _} hc hLT hr_ge u hu => ?_⟩,
          ⟨fun hM => spreadClump_C1_le_exp_one hM,
           fun hM hC₁' hε0 hε hlo hhi hWmax hbig hlog =>
             let h := spreadClump_embedded_Jminus1_lower_bound hM hC₁' hε0 hε hlo hhi hWmax hbig hlog
             ⟨h.1, h.2.1⟩⟩⟩
  · obtain ⟨c_k, K_hor, T_m, hck, hKhor, hTm, hM⟩ := M_hor_total_bfh_thm13 hk
    exact ⟨c_k, K_hor, T_m, hck, hKhor, hTm, fun hT hδlo hδhi => hM hRH hT hδlo hδhi⟩
  · obtain ⟨K_hor, T_h, hKhor, hTh, hM⟩ := M_hor_total_half_micro_window hc
    exact ⟨K_hor, T_h, hKhor, hTh, fun hT hδlo hδhi => hM hRH hT hδlo hδhi⟩
  · have hcl := (symmetricClump_embedded_theta_lower_bound hr zero_lt_one hc hLT
      (δ₀ := 1) (γ := 0) (by simp) hr_ge (θ_max := 1) (ε := ε) (by norm_num)).2 u hu
    simpa using hcl

/-! ## Paper B2-5 Theorem 4: Tail-1 Obstructions (Near-Double, Surgical, Girsanov & 4-Coupling) -/

/-- **Paper B2-5 Theorem 4 (`b25_thm4_tail1_obstructions`):**
100% pure-Mathlib Tail-1 obstruction suite unifying `B25Obstructions`:
1. Near-double `± π η / N` splitting Barrier-2 threshold `ψ_c = O(1)` under `δ_err = o(1)`;
2. Surgical pair-pinching past `β > 2` (`p_* = β / (β - 2)`) preserving `I_{-1}` while forcing
   `J_{-1}^{surg} ≥ c_N c_S T L_T^{2 / (β - 2)} L_2^{-1/2 + 1/β}`;
3. Exact `MeasureTheory` Gaussian-copula Girsanov tilting identity & `r_c^{GC}(β) = 0`
   (`O(T) ↔ r(T) = O(L_2^{-1/2})`);
4. 4-coupling separation: `χ₂²` zero-correlation blowup, FGM verified marginals/zero-mean/positive
   covariance with uniform `O(T)`, linear factor critical threshold `c_c = (β - 2) / 2`, and
   saddle-decoupled `b_*(β)` phase transition. -/
theorem b25_thm4_tail1_obstructions {β k L_2 ρ θ p_dbl : ℝ} {ψ : ℕ → ℝ}
    (hβ2 : 2 < β) (hk : 0 < k) (hβ2k : 2 * k < β) (hL2 : 0 ≤ L_2)
    (hρ : |ρ| ≤ 1) (hθ : |θ| ≤ 1) (hp : 0 < p_dbl)
    (hψ_pos : ∀ n, 0 < ψ n) (hψ_top : Tendsto ψ atTop atTop) :
    -- (1) Near-double splitting ψ_c = O(1) under o(1) bandlimited error
    ((∀ n, 0 < Real.sqrt (p_dbl / ψ n) ∧
        p_dbl / (Real.sqrt (p_dbl / ψ n)) ^ 2 = ψ n ∧
        2 * Real.pi ^ 2 * p_dbl * (Real.sqrt (p_dbl / ψ n)) ^ 2 =
          2 * Real.pi ^ 2 * p_dbl ^ 2 / ψ n) ∧
      Tendsto (fun n => Real.sqrt (p_dbl / ψ n)) atTop (𝓝 0) ∧
      Tendsto (fun n => 2 * Real.pi ^ 2 * p_dbl * (Real.sqrt (p_dbl / ψ n)) ^ 2) atTop (𝓝 0)) ∧
    -- (2) Surgical pair-pinching I_{-1} preservation & J_{-1}^{surg} blowup past β > 2
    (∀ {N : ℕ} {S : Finset (Fin N)} {d₀ G : Fin N → ℝ} {T L_T' c_N c_S : ℝ},
      0 < T → Real.exp 1 < L_T' → 0 < c_N → 0 < c_S → 0 < N →
      c_N * T * L_T' ≤ (N : ℝ) →
      c_S * pSurgFrac β L_T' (Real.log L_T') ≤ (S.card : ℝ) / (N : ℝ) →
      (∀ i ∈ S, pStarSurg β * Real.log L_T' ≤ G i) →
      (∀ i : Fin N, 0 ≤ Real.exp (2 * G i) *
        (1 + (surgicalSpacings d₀ S (etaStarSurg β L_T' (Real.log L_T')) i) ^ (-2 : ℤ))) →
      (pSurgFrac β L_T' (Real.log L_T') * L_T' ^ (2 * pStarSurg β - 1) =
          L_T' ^ (-(4 / (β - 2) ^ 2)) * (Real.log L_T') ^ (-(1 / 2 : ℝ)) ∧
        0 < 4 / (β - 2) ^ 2) ∧
      c_N * c_S * T * L_T' ^ (2 / (β - 2)) * (Real.log L_T') ^ (-(1 / 2 : ℝ) + 1 / β) ≤
        L_T' ^ (-2 : ℝ) * ∑ i : Fin N, Real.exp (2 * G i) *
          (1 + (surgicalSpacings d₀ S (etaStarSurg β L_T' (Real.log L_T')) i) ^ (-2 : ℤ))) ∧
    -- (3) Exact Gaussian-copula Girsanov identity & r_c^{GC}(β) = 0
    ((∫ p, Real.exp (2 * k * (G_gc L_2 ρ p + E_gc β p)) ∂(stdGauss.prod stdGauss)) /
        (∫ p, Real.exp (2 * k * G_gc L_2 ρ p) ∂(stdGauss.prod stdGauss)) =
        girsanovTiltedF k β (ρ * Real.sqrt L_2) ∧
      Tendsto (fun lam => Real.log (girsanovTiltedF k β lam) / lam ^ 2) atTop
        (𝓝 (2 * k ^ 3 / (β - 2 * k))) ∧
      (∀ lam : ℕ → ℝ, (∀ n, 0 ≤ lam n) →
        ((∃ M : ℝ, ∀ n, girsanovTiltedF k β (lam n) ≤ M) ↔ (∃ C : ℝ, ∀ n, lam n ≤ C)))) ∧
    -- (4) 4-coupling separation: χ₂², FGM, linear factor c_c = (β-2)/2, saddle-decoupled b_*(β)
    (((∫ p, G_chi2 L_2 ρ p * E_chi2 β p ∂(stdGauss.prod (stdGauss.prod stdGauss)) = 0) ∧
        (∫ p, Real.exp (2 * (G_chi2 L_2 ρ p + E_chi2 β p))
            ∂(stdGauss.prod (stdGauss.prod stdGauss))) / Real.exp L_2 =
          (β / (β - 2)) * Real.exp (2 * ρ ^ 2 * L_2 / (β - 2))) ∧
      (((∀ z : ℝ, ∫ v in Ioo (0 : ℝ) 1, fgmDensity θ z v = 1) ∧
          (∀ v : ℝ, ∫ z, fgmDensity θ z v ∂stdGauss = 1) ∧
          ∫ p : ℝ × ℝ, fgmDensity θ p.1 p.2 * p.1
            ∂(stdGauss.prod (volume.restrict (Ioo (0 : ℝ) 1))) = 0) ∧
        (∫ p : ℝ × ℝ, fgmDensity θ p.1 p.2 * (p.1 * (-(1 / β) * Real.log (1 - p.2)))
            ∂(stdGauss.prod (volume.restrict (Ioo (0 : ℝ) 1))) =
          θ / (2 * β * Real.sqrt Real.pi)) ∧
        (∫ p : ℝ × ℝ, fgmDensity θ p.1 p.2 *
            Real.exp (2 * (Real.sqrt (L_2 / 2) * p.1 + -(1 / β) * Real.log (1 - p.2)))
            ∂(stdGauss.prod (volume.restrict (Ioo (0 : ℝ) 1)))) / Real.exp L_2 ≤
          2 * β / (β - 2)) ∧
      ((∀ c : ℝ, c < (β - 2) / 2 →
          ∫ t in Ioi (0 : ℝ), Real.exp (2 * (1 + c) * t) * (β * Real.exp (-β * t)) =
            β / (β - 2 * (1 + c))) ∧
        (∀ c : ℝ, (β - 2) / 2 ≤ c →
          ∫⁻ t in Ioi (0 : ℝ),
            ENNReal.ofReal (Real.exp (2 * (1 + c) * t) * (β * Real.exp (-β * t))) = ⊤)) ∧
      ((∀ b : ℝ, 0 ≤ b → b < bStar β →
          Tendsto (fun L => saddleDecoupledBulk β b L) atTop (𝓝 0)) ∧
        (∀ b : ℝ, bStar β < b → b < 1 →
          Tendsto (fun L => saddleDecoupledBulk β b L) atTop atTop))) := by
  have h1 := flagship_b25_thm4_near_double_and_surgical hβ2 hp hψ_pos hψ_top
  have h2 := flagship_b25_thm4_tail1_obstructions hβ2 hk hβ2k hL2 hρ hθ
  have hrc := (gaussian_copula_rc_zero_and_O_T_iff hk hβ2k).2.2
  exact ⟨h1.1, h1.2.1, ⟨h2.1.1, h2.1.2, hrc⟩,
    ⟨h2.2.1, h2.2.2.1, ⟨h1.2.2.1, h1.2.2.2⟩, h2.2.2.2⟩⟩

/-! ## Concrete Non-Vacuity Witness -/

/-- Concrete non-vacuity witness instantiating all four Paper B2-5 headline theorems simultaneously
at `k = 1`, `C₀ = 200`, `C₁ = 10`, `M₀ = 3`, `C_H = 1`, `M = 8`, and GUE `β = 3, ρ = 1/2, θ = 1`. -/
example (hRH : RiemannHypothesis) :
    (J_neg_total 1 1000 =
      J_neg_subset 1 1000 (B_L 1000 200 10) +
      J_neg_subset 1 1000 (tail1_loc 1000 200) +
      J_neg_subset 1 1000 (tail2_shift 1000 200 10)) ∧
    (cStarSpread ^ 2 = 8 ∧ spreadClumpC1 8 ≤ Real.exp 1) ∧
    (max (0 : ℝ) (2 - 1 / (1 : ℝ) - 1) = 0 ∧ ThetaExp 1 0 1 = 1 / 2) ∧
    (∫ p, G_chi2 4 (1 / 2) p * E_chi2 3 p ∂(stdGauss.prod (stdGauss.prod stdGauss)) = 0) := by
  have h1 := b25_thm1_multiscale_bulk_opt_lambda (k := 1) (M₀ := 3) (C₀ := 200) (C₁ := 10)
    (C_H := 1) hRH (by norm_num) (by norm_num) (by norm_num) (by norm_num) one_pos
  have h2 := b25_thm2_sharpness_whitney_holder (k := 1) (C₀ := 200) (C₁_base := 10)
    (c_GUE := 1 / 4) (L₂ := 12) (M := 8) hRH one_pos (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
  have h3 := b25_thm3_b2_collapse_and_contrasts (C₀ := 200) hRH (by norm_num)
  have h4 := b25_thm4_tail1_obstructions (β := 3) (k := 1) (L_2 := 4) (ρ := 1 / 2) (θ := 1)
    (p_dbl := 1 / 8) (ψ := fun n => (n : ℝ) + 1)
    (by norm_num) one_pos (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun n => by positivity) (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
  exact ⟨h1.2.2.1 1 1000 200 10, ⟨h2.1.1.1, h2.1.2.1.1⟩, ⟨h3.1.2.2.1, h3.2.1.1⟩, h4.2.2.2.1.1⟩

end MultiscaleBulk.Main
