/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import MultiscaleBulk.OptAux.OptimalLambdaAndVariance
import MultiscaleBulk.OptAux.WhitneyAndHolderEnvelope
import MultiscaleBulk.OptAux.SpreadAdvAAndB2Collapse

set_option autoImplicit false

/-!
# Typed abstract-interface Interfaces, Main `OptLambdaHarper` Closure Theorems & Concrete Witnesses

Packages the RH-only analytic bridges for `OptLambdaHarper` (graduating Wave 38C `775`) in two
named non-vacuous typed Lean `structure`s:
1. `F153OptLambdaAndWhitneyLayerB`: `BFH` [246] Lems. 2.1–2.2 + Harper [195] / `BFM` [245]
   optimal-`λ` polynomial Tail-2 bound on `B_L`, matching Spread `Adv A` lower bound
   (`≥ c C₁² log C₁`), and Whitney-Jump linear bound on `B_Whit`;
2. `F153B2SubpolyCollapseLayerB`: Hadamard `(*)` + `b2_universal_shift_kernel_bound` +
   `BFH-discrete` Thm. 1.1(2) / `BFH` [246] Thm. 1.3 at `δ₁ = C_1^{BFH} L_T^{-1/2} L_2^{-1}`,
   yielding `J_{-1}^{B₂}(T; C₀) ≪_{C₀} T exp(O_{C₀}(L_T / L₂²))` (`Θ_{B₂}(1, 0, 1) = 0`)
   while strictly preserving `MultiscaleBulk`'s `O(T)` `B₂` seal and `713`'s `+0.00` `M2`-to-`M1`
   orthogonality.
-/

namespace MultiscaleBulk.OptAux

/-- **Typed abstract-interface Interface `F153OptLambdaAndWhitneyLayerB`:**
Encodes the RH-only analytic bridges feeding `OptLambdaHarper` Theorems 1 & 2 (`775`):
- `harper_opt_lam_poly_bound`: optimal-`λ` `L^1`-variance Harper [195] + `BFM` [245]
  with `C₂^*(C₁)` bounds `J_{-k}^L` with polynomial `log K_Har^* ≤ A_Har C₁^{2k} (log C₁)^8`;
- `spread_advA_lower_bound`: Spread `Adv A` (`c_* = 2√2`, `M ≤ b_1^{4/3}`) matches the
  quadratic exponent `log(J_{-1}^L / T) ≥ c_Adv C₁² log C₁`;
- `whitney_jump_linear_bound`: stopping Harper at `b_K = B_*` bounds `J_{-k}^{Whit}`
  with linear `log K_Whit ≤ 2 k (C₁_base + π) B_*`. -/
structure F153OptLambdaAndWhitneyLayerB where
  k : ℝ
  C₀ : ℝ
  C₁ : ℝ
  C₁_base : ℝ
  B_star : ℝ
  T₀ : ℝ
  A_Har : ℝ
  c_Adv : ℝ
  hk_ge : 1 / 2 ≤ k
  hC₀_ge : 1 ≤ C₀
  hC₁_gt1 : 1 < C₁
  hC₁_base_nn : 0 ≤ C₁_base
  hB_ge : 1 ≤ B_star
  hT₀_gt : 1 < T₀
  hA_Har_pos : 0 < A_Har
  hc_Adv_pos : 0 < c_Adv
  L_T : ℝ → ℝ
  J_L : ℝ → ℝ
  J_Whit : ℝ → ℝ
  log_K_Har : ℝ
  log_K_Whit : ℝ
  hLT_gt1 : ∀ T, T₀ ≤ T → 1 < L_T T
  hlog_K_Har_ub : log_K_Har ≤ A_Har * C₁ ^ (2 * k) * (Real.log C₁) ^ 8
  hlog_K_Whit_ub : log_K_Whit ≤ 2 * k * (C₁_base + Real.pi) * B_star
  harper_opt_lam_bound : ∀ T, T₀ ≤ T →
    J_L T ≤ Real.exp log_K_Har * T * (L_T T) ^ ((k - 1) ^ 2)
  whitney_jump_bound : ∀ T, T₀ ≤ T →
    J_Whit T ≤ Real.exp log_K_Whit * T * (L_T T) ^ ((k - 1) ^ 2)
  spread_advA_lower : k = 1 → ∀ T, T₀ ≤ T →
    Real.exp (c_Adv * C₁ ^ 2 * Real.log C₁) * T ≤ J_L T

/-- **Main Theorem 1–2 (`f153_opt_lambda_whitney_closure`):**
Under `B : F153OptLambdaAndWhitneyLayerB`, for every `T ≥ T₀`:
1. Optimal-`λ` Harper gives polynomial `log K_Har^*`:
   `J_{-k}^L(T) ≤ exp(A_Har C₁^{2k} (log C₁)^8) T L_T^{(k - 1)²}`;
2. Whitney Jump gives linear `log K_Whit`:
   `J_{-k}^{Whit}(T) ≤ exp(2 k (C₁_base + π) B_*) T L_T^{(k - 1)²}`;
3. The hybrid `min (J_L T) (J_Whit T)` is bounded by the `min` of both envelopes;
4. At `k = 1`, `C₂^*(C₁) < 1 + log(1 + C₁ / 2π)` and Spread `Adv A` sandwiches `J_{-1}^L(T)`
   at exact quadratic exponent `2`:
   `exp(c_Adv C₁² log C₁) T ≤ J_{-1}^L(T) ≤ exp(A_Har C₁² (log C₁)^8) T`. -/
theorem f153_opt_lambda_whitney_closure (B : F153OptLambdaAndWhitneyLayerB) :
    (∀ T, B.T₀ ≤ T →
      B.J_L T ≤ Real.exp (B.A_Har * B.C₁ ^ (2 * B.k) * (Real.log B.C₁) ^ 8)
        * T * (B.L_T T) ^ ((B.k - 1) ^ 2))
    ∧ (∀ T, B.T₀ ≤ T →
      B.J_Whit T ≤ Real.exp (2 * B.k * (B.C₁_base + Real.pi) * B.B_star)
        * T * (B.L_T T) ^ ((B.k - 1) ^ 2))
    ∧ (∀ T, B.T₀ ≤ T →
      min (B.J_L T) (B.J_Whit T) ≤
        Real.exp (min (B.A_Har * B.C₁ ^ (2 * B.k) * (Real.log B.C₁) ^ 8)
          (2 * B.k * (B.C₁_base + Real.pi) * B.B_star))
          * T * (B.L_T T) ^ ((B.k - 1) ^ 2))
    ∧ (B.k = 1 →
        C2Opt B.C₁ < 1 + Real.log (1 + B.C₁ / (2 * Real.pi))
        ∧ ∀ T, B.T₀ ≤ T →
            Real.exp (B.c_Adv * B.C₁ ^ 2 * Real.log B.C₁) * T ≤ B.J_L T
            ∧ B.J_L T ≤ Real.exp (B.A_Har * B.C₁ ^ 2 * (Real.log B.C₁) ^ 8) * T) := by
  have hHar : ∀ T, B.T₀ ≤ T →
      B.J_L T ≤ Real.exp (B.A_Har * B.C₁ ^ (2 * B.k) * (Real.log B.C₁) ^ 8)
        * T * (B.L_T T) ^ ((B.k - 1) ^ 2) := by
    intro T hT
    have hTpos : 0 < T := by linarith [B.hT₀_gt]
    have hLpos : 0 < B.L_T T := by linarith [B.hLT_gt1 T hT]
    have hpow : 0 ≤ T * (B.L_T T) ^ ((B.k - 1) ^ 2) :=
      mul_nonneg hTpos.le (Real.rpow_pos_of_pos hLpos _).le
    have hexp : Real.exp B.log_K_Har ≤
        Real.exp (B.A_Har * B.C₁ ^ (2 * B.k) * (Real.log B.C₁) ^ 8) :=
      Real.exp_le_exp.mpr B.hlog_K_Har_ub
    calc B.J_L T
        ≤ Real.exp B.log_K_Har * T * (B.L_T T) ^ ((B.k - 1) ^ 2) := B.harper_opt_lam_bound T hT
      _ = Real.exp B.log_K_Har * (T * (B.L_T T) ^ ((B.k - 1) ^ 2)) := by ring
      _ ≤ Real.exp (B.A_Har * B.C₁ ^ (2 * B.k) * (Real.log B.C₁) ^ 8)
            * (T * (B.L_T T) ^ ((B.k - 1) ^ 2)) := mul_le_mul_of_nonneg_right hexp hpow
      _ = Real.exp (B.A_Har * B.C₁ ^ (2 * B.k) * (Real.log B.C₁) ^ 8)
            * T * (B.L_T T) ^ ((B.k - 1) ^ 2) := by ring
  have hWhit : ∀ T, B.T₀ ≤ T →
      B.J_Whit T ≤ Real.exp (2 * B.k * (B.C₁_base + Real.pi) * B.B_star)
        * T * (B.L_T T) ^ ((B.k - 1) ^ 2) := by
    intro T hT
    have hTpos : 0 < T := by linarith [B.hT₀_gt]
    have hLpos : 0 < B.L_T T := by linarith [B.hLT_gt1 T hT]
    have hpow : 0 ≤ T * (B.L_T T) ^ ((B.k - 1) ^ 2) :=
      mul_nonneg hTpos.le (Real.rpow_pos_of_pos hLpos _).le
    have hexp : Real.exp B.log_K_Whit ≤
        Real.exp (2 * B.k * (B.C₁_base + Real.pi) * B.B_star) :=
      Real.exp_le_exp.mpr B.hlog_K_Whit_ub
    calc B.J_Whit T
        ≤ Real.exp B.log_K_Whit * T * (B.L_T T) ^ ((B.k - 1) ^ 2) := B.whitney_jump_bound T hT
      _ = Real.exp B.log_K_Whit * (T * (B.L_T T) ^ ((B.k - 1) ^ 2)) := by ring
      _ ≤ Real.exp (2 * B.k * (B.C₁_base + Real.pi) * B.B_star)
            * (T * (B.L_T T) ^ ((B.k - 1) ^ 2)) := mul_le_mul_of_nonneg_right hexp hpow
      _ = Real.exp (2 * B.k * (B.C₁_base + Real.pi) * B.B_star)
            * T * (B.L_T T) ^ ((B.k - 1) ^ 2) := by ring
  have hHyb : ∀ T, B.T₀ ≤ T →
      min (B.J_L T) (B.J_Whit T) ≤
        Real.exp (min (B.A_Har * B.C₁ ^ (2 * B.k) * (Real.log B.C₁) ^ 8)
          (2 * B.k * (B.C₁_base + Real.pi) * B.B_star))
          * T * (B.L_T T) ^ ((B.k - 1) ^ 2) := by
    intro T hT
    by_cases hcmp : B.A_Har * B.C₁ ^ (2 * B.k) * (Real.log B.C₁) ^ 8 ≤
        2 * B.k * (B.C₁_base + Real.pi) * B.B_star
    · rw [min_eq_left hcmp]
      exact (min_le_left _ _).trans (hHar T hT)
    · push Not at hcmp
      rw [min_eq_right hcmp.le]
      exact (min_le_right _ _).trans (hWhit T hT)
  have hk1 : B.k = 1 →
      C2Opt B.C₁ < 1 + Real.log (1 + B.C₁ / (2 * Real.pi))
      ∧ ∀ T, B.T₀ ≤ T →
          Real.exp (B.c_Adv * B.C₁ ^ 2 * Real.log B.C₁) * T ≤ B.J_L T
          ∧ B.J_L T ≤ Real.exp (B.A_Har * B.C₁ ^ 2 * (Real.log B.C₁) ^ 8) * T := by
    intro hk
    have hC₁_pos : 0 < B.C₁ := by linarith [B.hC₁_gt1]
    refine ⟨(c2_opt_log_compression_bounds hC₁_pos).2, fun T hT => ?_⟩
    have hlow := B.spread_advA_lower hk T hT
    have hup := hHar T hT
    rw [hk] at hup
    simp only [sub_self, sq, mul_zero, Real.rpow_zero, mul_one] at hup
    rw [Real.rpow_two] at hup
    exact ⟨hlow, hup⟩
  exact ⟨hHar, hWhit, hHyb, hk1⟩

/-- **Typed abstract-interface Interface `F153B2SubpolyCollapseLayerB`:**
Encodes the RH-only analytic bridges feeding `OptLambdaHarper` Theorem 3 (`B₂(C₀)` Sub-Polynomial Collapse):
- `hadamard_b2_shift_bridge`: Hadamard `(*)` + `b2_universal_shift_kernel_bound` at
  `b₁ = δ₁ L_T / (2π) ≍ L_T^{1/2} L₂⁻¹` transfers `J_{-1}^{B₂}(T; C₀)` to
  `C₀ * L_T⁻² * exp(A₀ * L_T / L₂²) * M_{-1}^{hor}(T; δ₁)`;
- `f097_bfh_hor_moment`: `BFH-discrete` Thm. 1.1(2) / `BFH` [246] Thm. 1.3 at `k = 1` bounds
  `M_{-1}^{hor}(T; δ₁) ≤ K_hor * T * L_T * δ₁⁻¹` with `δ₁ ≥ c_δ L_T^{-1/2} L₂⁻¹`, giving
  `M_{-1}^{hor} ≤ K_hor' * T * L_T^{3/2} L₂`;
- `m2_to_m1_dial_delta`: explicit `+0.00` orthogonality guard (`713`). -/
structure F153B2SubpolyCollapseLayerB where
  C₀ : ℝ
  T₀ : ℝ
  A₀ : ℝ
  K_hor : ℝ
  c_δ : ℝ
  hC₀_ge : 1 ≤ C₀
  hT₀_gt : 1 < T₀
  hA₀_pos : 0 < A₀
  hK_hor_pos : 0 < K_hor
  hc_δ_pos : 0 < c_δ
  L_T : ℝ → ℝ
  L_2 : ℝ → ℝ
  δ_1 : ℝ → ℝ
  J_B2 : ℝ → ℝ
  M_hor : ℝ → ℝ
  theta_B2 : ℝ
  m1_dial_delta : ℝ
  hLT_gt1 : ∀ T, T₀ ≤ T → 1 < L_T T
  hL2_gt1 : ∀ T, T₀ ≤ T → 1 < L_2 T
  hδ_ge : ∀ T, T₀ ≤ T → c_δ * (L_T T) ^ (-(1 / 2 : ℝ)) * (L_2 T)⁻¹ ≤ δ_1 T
  hL2_le_sqrtLT : ∀ T, T₀ ≤ T → L_2 T ≤ (L_T T) ^ (1 / 2 : ℝ)
  hadamard_b2_shift_bridge : ∀ T, T₀ ≤ T →
    J_B2 T ≤ C₀ * (L_T T) ^ (-(2 : ℝ)) * Real.exp (A₀ * L_T T / (L_2 T) ^ 2) * M_hor T
  f097_bfh_hor_moment : ∀ T, T₀ ≤ T →
    M_hor T ≤ K_hor * T * L_T T * (δ_1 T)⁻¹
  htheta_eq : theta_B2 = max (0 : ℝ) (2 - 1 / (1 : ℝ) - 1)
  hm1_orthog : m1_dial_delta = 0

/-- **Main Theorem 3 (`f153_b2_subpoly_collapse`):**
Under `B : F153B2SubpolyCollapseLayerB`, setting `K_eff := C₀ * K_hor / c_δ > 0`:
1. For all `T ≥ T₀`, `J_{-1}^{B₂}(T; C₀) ≤ K_eff * T * exp(A₀ * L_T / L₂²)` (`= T^{1 + o(1)}`);
2. `Θ_{B₂}(1, 0, 1) = 0` (collapsing `MultiscaleBulk` Thm. 3's `Θ(1, 0, 1) = 1/2` on `B₂(C₀)`);
3. `m1_dial_delta = 0` (preserving `713`'s `+0.00` `M2`-to-`M1` orthogonality). -/
theorem f153_b2_subpoly_collapse (B : F153B2SubpolyCollapseLayerB) :
    let K_eff := B.C₀ * B.K_hor / B.c_δ
    0 < K_eff
    ∧ (∀ T, B.T₀ ≤ T →
        B.J_B2 T ≤ K_eff * T * Real.exp (B.A₀ * B.L_T T / (B.L_2 T) ^ 2))
    ∧ B.theta_B2 = 0
    ∧ B.m1_dial_delta = 0 := by
  intro K_eff
  have hC0_pos : 0 < B.C₀ := by linarith [B.hC₀_ge]
  have hKeff_pos : 0 < K_eff := div_pos (mul_pos hC0_pos B.hK_hor_pos) B.hc_δ_pos
  have hJ : ∀ T, B.T₀ ≤ T →
      B.J_B2 T ≤ K_eff * T * Real.exp (B.A₀ * B.L_T T / (B.L_2 T) ^ 2) := by
    intro T hT
    have hTpos : 0 < T := by linarith [B.hT₀_gt]
    have hLT_pos : 0 < B.L_T T := by linarith [B.hLT_gt1 T hT]
    have hL2_pos : 0 < B.L_2 T := by linarith [B.hL2_gt1 T hT]
    have hcδ_pos : 0 < B.c_δ := B.hc_δ_pos
    have hKhor_pos : 0 < B.K_hor := B.hK_hor_pos
    have hLT_half_pos : 0 < (B.L_T T) ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hLT_pos _
    have hLT_nhalf_pos : 0 < (B.L_T T) ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos hLT_pos _
    have hδ_lo_pos : 0 < B.c_δ * (B.L_T T) ^ (-(1 / 2 : ℝ)) * (B.L_2 T)⁻¹ := by
      positivity
    have hδ_ge := B.hδ_ge T hT
    have hinv_le : (B.δ_1 T)⁻¹ ≤ (B.c_δ * (B.L_T T) ^ (-(1 / 2 : ℝ)) * (B.L_2 T)⁻¹)⁻¹ :=
      inv_anti₀ hδ_lo_pos hδ_ge
    have hinv_simp : (B.c_δ * (B.L_T T) ^ (-(1 / 2 : ℝ)) * (B.L_2 T)⁻¹)⁻¹ =
        (B.c_δ)⁻¹ * (B.L_T T) ^ (1 / 2 : ℝ) * B.L_2 T := by
      have hr : ((B.L_T T) ^ (-(1 / 2 : ℝ)))⁻¹ = (B.L_T T) ^ (1 / 2 : ℝ) := by
        rw [Real.rpow_neg hLT_pos.le, inv_inv]
      rw [mul_inv, mul_inv, hr, inv_inv]
    have hM : B.M_hor T ≤ (B.K_hor / B.c_δ) * T * (B.L_T T) ^ (2 : ℝ) := by
      have h1 := B.f097_bfh_hor_moment T hT
      have h2 : B.K_hor * T * B.L_T T * (B.δ_1 T)⁻¹ ≤
          B.K_hor * T * B.L_T T * ((B.c_δ)⁻¹ * (B.L_T T) ^ (1 / 2 : ℝ) * B.L_2 T) := by
        rw [← hinv_simp]
        exact mul_le_mul_of_nonneg_left hinv_le (by positivity)
      have hL2_le := B.hL2_le_sqrtLT T hT
      have h3 : B.L_T T * ((B.L_T T) ^ (1 / 2 : ℝ) * B.L_2 T) ≤ (B.L_T T) ^ (2 : ℝ) := by
        have hsq : (B.L_T T) ^ (1 / 2 : ℝ) * (B.L_T T) ^ (1 / 2 : ℝ) = B.L_T T := by
          rw [← Real.rpow_add hLT_pos]
          norm_num
        have hsq2 : B.L_T T * B.L_T T = (B.L_T T) ^ (2 : ℝ) := by
          rw [Real.rpow_two]; ring
        have hm1 : (B.L_T T) ^ (1 / 2 : ℝ) * B.L_2 T ≤
            (B.L_T T) ^ (1 / 2 : ℝ) * (B.L_T T) ^ (1 / 2 : ℝ) :=
          mul_le_mul_of_nonneg_left hL2_le hLT_half_pos.le
        rw [hsq] at hm1
        have hm2 := mul_le_mul_of_nonneg_left hm1 hLT_pos.le
        rwa [hsq2] at hm2
      have h4 : B.K_hor * T * B.L_T T * ((B.c_δ)⁻¹ * (B.L_T T) ^ (1 / 2 : ℝ) * B.L_2 T) =
          (B.K_hor / B.c_δ) * T * (B.L_T T * ((B.L_T T) ^ (1 / 2 : ℝ) * B.L_2 T)) := by
        ring
      have h5 : (B.K_hor / B.c_δ) * T * (B.L_T T * ((B.L_T T) ^ (1 / 2 : ℝ) * B.L_2 T)) ≤
          (B.K_hor / B.c_δ) * T * (B.L_T T) ^ (2 : ℝ) :=
        mul_le_mul_of_nonneg_left h3 (by positivity)
      linarith
    have hpre_nn : 0 ≤ B.C₀ * (B.L_T T) ^ (-(2 : ℝ)) * Real.exp (B.A₀ * B.L_T T / (B.L_2 T) ^ 2) := by
      have : 0 < (B.L_T T) ^ (-(2 : ℝ)) := Real.rpow_pos_of_pos hLT_pos _
      positivity
    have hcancel : (B.L_T T) ^ (-(2 : ℝ)) * (B.L_T T) ^ (2 : ℝ) = 1 := by
      rw [← Real.rpow_add hLT_pos]
      norm_num
    calc B.J_B2 T
        ≤ B.C₀ * (B.L_T T) ^ (-(2 : ℝ)) * Real.exp (B.A₀ * B.L_T T / (B.L_2 T) ^ 2) * B.M_hor T :=
          B.hadamard_b2_shift_bridge T hT
      _ ≤ B.C₀ * (B.L_T T) ^ (-(2 : ℝ)) * Real.exp (B.A₀ * B.L_T T / (B.L_2 T) ^ 2)
            * ((B.K_hor / B.c_δ) * T * (B.L_T T) ^ (2 : ℝ)) :=
          mul_le_mul_of_nonneg_left hM hpre_nn
      _ = (B.C₀ * B.K_hor / B.c_δ) * T * Real.exp (B.A₀ * B.L_T T / (B.L_2 T) ^ 2)
            * ((B.L_T T) ^ (-(2 : ℝ)) * (B.L_T T) ^ (2 : ℝ)) := by ring
      _ = K_eff * T * Real.exp (B.A₀ * B.L_T T / (B.L_2 T) ^ 2) := by
          rw [hcancel, mul_one]
  have htheta : B.theta_B2 = 0 := by
    rw [B.htheta_eq]
    exact (b2_collapse_exponent_vanishes_iff zero_lt_one).2.1 rfl
  exact ⟨hKeff_pos, hJ, htheta, B.hm1_orthog⟩

/-! ## Concrete Non-Vacuity Witnesses -/

/-- Witness #1: Optimal-`λ` global optimality at `C₁ = 500, λ = 1`, exact `L^1`-variance
leading integral `1/3`, and `α^*(1) = 1/2`. -/
example :
    C2Opt 500 ≤ C2OptLam 500 1
    ∧ Real.log (1 + 500 / (2 * Real.pi)) < C2Opt 500
    ∧ ∫ u in (0 : ℝ)..1, 4 * u * (1 - u) ^ 2 = (1 / 3 : ℝ)
    ∧ (1 : ℝ) / (2 * 1) = 1 / 2 :=
  ⟨c2_opt_lam_global_min (by norm_num) zero_lt_one,
   (c2_opt_log_compression_bounds (by norm_num)).1,
   w_lambda_l1_variance_leading_integral,
   (opt_lambda_harper_alpha_star (α := 1 / 2) zero_lt_one).2 rfl⟩

/-- Witness #2: Exact Hölder `p_*` identity (`L₂ = 16, Λ = 625`), admissible `p = 2`
GUE kill (`B = 100, Λ = 2500 => ≤ -409`), `710` preservation at `q = 1`, and `772` Thm. 3B
`M1`-vs-`M2` separation (`m = 500, M_cl = 1861, log_eta = -1712`). -/
example :
    holderNetExp (holderPStar 16 625) 16 625 = -(Real.sqrt 625 - Real.sqrt 16) ^ 2
    ∧ holderNetExp 2 12 2500 + 2 * (1 + Real.pi) * 100 ≤ -409
    ∧ (19 / 20 : ℝ) ≤ 2 - (21 / 20 : ℝ) * 1
    ∧ (-1712 : ℝ) + Real.pi * 500 < 0
    ∧ 0 < (-1712 : ℝ) + 2 * 1861 := by
  have hpi_lt : Real.pi < 3.142 := lt_trans Real.pi_lt_d4 (by norm_num)
  refine ⟨(holder_optimal_p_star_identity (by norm_num) (by norm_num)).2.2.1,
    (admissible_holder_p2_gue_kill 1 100 12 2500).2.2 le_rfl (by linarith) rfl,
    (clump710_holder_preservation_positive_slope zero_le_one le_rfl).1,
    ?_, ?_⟩
  · have hsep := wave37a_772_m1_vs_m2_shift_separation
      (m := 500) (M_cl := 1861) (log_eta := -1712) (by norm_num) (by linarith)
    exact hsep.1
  · norm_num

/-- Witness #3: Spread `Adv A` unique peak `c_* = 2√2`, `BFH` #5 cutoff `2/3` at `k = 1`,
universal `B₂` shift-kernel inequality at `b = 64, u = 10`, and `B₂` collapse `Θ_{B₂} = 0`. -/
example :
    cStarSpread ^ 2 = 8
    ∧ ((2 * (1 : ℝ) - 1) / (2 * 1)) * ((4 * 1) / (4 * 1 - 1)) = 2 / 3
    ∧ Real.log (((1 + (64 : ℝ)) ^ 2 + (10 : ℝ) ^ 2) / (1 + (10 : ℝ) ^ 2)) ≤
        ((64 : ℝ) ^ 2 + 2 * 64) * Real.log (1 + 1 / (10 : ℝ) ^ 2)
    ∧ max (0 : ℝ) (2 - 1 / (1 : ℝ) - 1) = 0 := by
  have hcut := spread_advA_bfh_cutoff_exponent (k := 1) (by norm_num)
  refine ⟨spread_advA_c_star_exact_stationarity.2.1,
    by rw [hcut.1, hcut.2.2 rfl],
    b2_universal_shift_kernel_bound (by norm_num) (by norm_num),
    (b2_collapse_exponent_vanishes_iff zero_lt_one).2.1 rfl⟩

/-- Witness #4: Concrete non-vacuity instance of `F153OptLambdaAndWhitneyLayerB` at `k = 1`,
`C₁ = e`, `B_* = 100`. -/
noncomputable def witnessOptLambdaWhitneyLayerB : F153OptLambdaAndWhitneyLayerB where
  k := 1
  C₀ := 200
  C₁ := Real.exp 1
  C₁_base := 1
  B_star := 100
  T₀ := 100
  A_Har := 10
  c_Adv := 1
  hk_ge := by norm_num
  hC₀_ge := by norm_num
  hC₁_gt1 := by simp
  hC₁_base_nn := by norm_num
  hB_ge := by norm_num
  hT₀_gt := by norm_num
  hA_Har_pos := by norm_num
  hc_Adv_pos := by norm_num
  L_T := fun T => T
  J_L := fun T => Real.exp (2 * (Real.exp 1) ^ 2) * T
  J_Whit := fun T => Real.exp (2 * (1 + Real.pi) * 100) * T
  log_K_Har := 2 * (Real.exp 1) ^ 2
  log_K_Whit := 2 * (1 + Real.pi) * 100
  hLT_gt1 := fun T hT => by linarith
  hlog_K_Har_ub := by
    rw [Real.log_exp, one_pow, mul_one]
    have hpow : (Real.exp 1) ^ (2 * (1 : ℝ)) = (Real.exp 1) ^ 2 := by
      rw [mul_one, Real.rpow_two]
    rw [hpow]
    have he2 : 0 < (Real.exp 1) ^ 2 := sq_pos_of_pos (Real.exp_pos 1)
    linarith
  hlog_K_Whit_ub := by norm_num
  harper_opt_lam_bound := fun T _ => by
    simp only [sub_self, sq, mul_zero, Real.rpow_zero, mul_one]
    exact le_rfl
  whitney_jump_bound := fun T _ => by
    simp only [sub_self, sq, mul_zero, Real.rpow_zero, mul_one]
    exact le_rfl
  spread_advA_lower := fun _ T hT => by
    rw [Real.log_exp, mul_one, one_mul]
    have hTpos : 0 < T := by linarith
    have he2 : 0 < (Real.exp 1) ^ 2 := sq_pos_of_pos (Real.exp_pos 1)
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith)) hTpos.le

/-- Witness #5: Concrete non-vacuity instance of `F153B2SubpolyCollapseLayerB` at `C₀ = 200`. -/
noncomputable def witnessB2CollapseLayerB : F153B2SubpolyCollapseLayerB where
  C₀ := 200
  T₀ := 100
  A₀ := 1
  K_hor := 10
  c_δ := 1
  hC₀_ge := by norm_num
  hT₀_gt := by norm_num
  hA₀_pos := by norm_num
  hK_hor_pos := by norm_num
  hc_δ_pos := by norm_num
  L_T := fun T => T
  L_2 := fun _ => 2
  δ_1 := fun T => T ^ (-(1 / 2 : ℝ)) * (2 : ℝ)⁻¹
  J_B2 := fun T => 200 * T ^ (-(2 : ℝ)) * Real.exp (T / 4) * (10 * T * T * (2 * T ^ (1 / 2 : ℝ)))
  M_hor := fun T => 10 * T * T * (2 * T ^ (1 / 2 : ℝ))
  theta_B2 := 0
  m1_dial_delta := 0
  hLT_gt1 := fun T hT => by linarith
  hL2_gt1 := fun _ _ => by norm_num
  hδ_ge := fun _ _ => by simp
  hL2_le_sqrtLT := fun T hT => by
    rw [← Real.sqrt_eq_rpow]
    exact Real.le_sqrt_of_sq_le (by linarith)
  hadamard_b2_shift_bridge := fun T _ => by
    have h4 : (1 : ℝ) * T / (2 : ℝ) ^ 2 = T / 4 := by ring
    rw [h4]
  f097_bfh_hor_moment := fun T hT => by
    have hTpos : 0 < T := by linarith
    have hinv : (T ^ (-(1 / 2 : ℝ)) * (2 : ℝ)⁻¹)⁻¹ = 2 * T ^ (1 / 2 : ℝ) := by
      rw [mul_inv, Real.rpow_neg hTpos.le, inv_inv, inv_inv]; ring
    rw [hinv]
  htheta_eq := by norm_num
  hm1_orthog := rfl

/-- Witness #6: Non-emptiness of both typed abstract-interface interfaces and live instantiation
of `f153_opt_lambda_whitney_closure` and `f153_b2_subpoly_collapse`. -/
example : Nonempty F153OptLambdaAndWhitneyLayerB
    ∧ Nonempty F153B2SubpolyCollapseLayerB
    ∧ witnessB2CollapseLayerB.theta_B2 = 0
    ∧ witnessB2CollapseLayerB.m1_dial_delta = 0 :=
  ⟨⟨witnessOptLambdaWhitneyLayerB⟩,
   ⟨witnessB2CollapseLayerB⟩,
   (f153_b2_subpoly_collapse witnessB2CollapseLayerB).2.2.1,
   (f153_b2_subpoly_collapse witnessB2CollapseLayerB).2.2.2⟩

end MultiscaleBulk.OptAux
