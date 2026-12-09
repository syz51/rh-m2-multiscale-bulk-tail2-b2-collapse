/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import MultiscaleBulk.OptLambdaHarper.OptLambdaHarperBulk

/-!
# Shaved Unweighted-Partition Harper — Parameter Geometry (`ShavedHarperParams`)

100% pure-Mathlib (`Bucket B = 0`, zero `sorry`, zero custom axioms) parameter bounds for the
shaved unweighted-partition optimal-`λ` Harper engine (`lam = lamOpt C₁`, `C₂ = C2Opt C₁`,
`r = 1 + 1 / (2 k C₂)`, `ε = 1 / (4 k C₂)`, `A_step = 2 √(r - 1) exp(k C₂ + 20)`,
`β_K = (ε (r - 1) / (768 (2 k + 1) A_step))²`).

Establishes `β_K⁻¹ = const(k) * C₂³ * exp(2 k C₂)`, the shaved `(log C₁)^4` exponent ceiling
`2 k (C₂ / β_K + C_const) + 1 / (50 β_K) + 64 k² ≤ const(k) * C₁^{2k} * (log C₁)^4`,
and all smallness inequalities required by `ShavedHarperDischarge`.
-/

set_option autoImplicit false

open Real
open MultiscaleBulk.OptLambdaHarper
open MultiscaleBulk.OptAux

namespace MultiscaleBulk.ShavedHarper

noncomputable section

/-- Explicit shaved `C₁`-threshold ensuring `lamOpt C₁ ≤ 1/4` and `100 ≤ C2Opt C₁ ≤ Real.log C₁`. -/
def shC1Threshold : ℝ := Real.exp 102

theorem sh_opt_lambda_C2_bounds {C₁ : ℝ} (hC₁ : shC1Threshold ≤ C₁) :
    Real.pi / C₁ ≤ lamOpt C₁ ∧ lamOpt C₁ ≤ 1 / 4 ∧ 100 ≤ C2Opt C₁ ∧ C2Opt C₁ ≤ Real.log C₁ := by
  have hC₁_ge103 : 103 ≤ C₁ := by
    have h2 : (103 : ℝ) ≤ Real.exp 102 := by linarith [Real.add_one_le_exp (102 : ℝ)]
    unfold shC1Threshold at hC₁; linarith
  have hC₁0 : 0 < C₁ := by linarith
  have hpi : 0 < 2 * Real.pi := by positivity
  have h2pi_div_le : 2 * Real.pi / C₁ ≤ 1 / 4 := by
    rw [div_le_iff₀ hC₁0]; linarith [Real.pi_lt_four]
  have hlam_ge : Real.pi / C₁ ≤ lamOpt C₁ := by
    unfold lamOpt
    have hpos : 0 < 1 + 2 * Real.pi / C₁ := by positivity
    have hlog := Real.one_sub_inv_le_log_of_pos hpos
    have hsub : 1 - (1 + 2 * Real.pi / C₁)⁻¹ = (2 * Real.pi / C₁) / (1 + 2 * Real.pi / C₁) := by
      field_simp [hpos.ne']; ring
    have hlow : Real.pi / C₁ ≤ (2 * Real.pi / C₁) / (1 + 2 * Real.pi / C₁) := by
      rw [le_div_iff₀ hpos]
      have h1 : 1 + 2 * Real.pi / C₁ ≤ 2 := by linarith
      have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ Real.pi / C₁ by positivity)
      linarith [show Real.pi / C₁ * 2 = 2 * Real.pi / C₁ by ring]
    linarith
  have hlam_le4 : lamOpt C₁ ≤ 1 / 4 := by
    unfold lamOpt
    have h1 := Real.log_le_sub_one_of_pos (show 0 < 1 + 2 * Real.pi / C₁ by positivity)
    linarith
  obtain ⟨hC2_lo, hC2_hi⟩ := c2_opt_log_compression_bounds hC₁0
  have hC2_ge100 : 100 ≤ C2Opt C₁ := by
    have he100 : Real.exp 100 ≤ 1 + C₁ / (2 * Real.pi) := by
      have h1 : 2 * Real.pi ≤ Real.exp 2 := by
        have : (2.7 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
        have hsq := pow_le_pow_left₀ (by norm_num) this 2
        rw [← Real.exp_nat_mul] at hsq; norm_num at hsq; linarith [Real.pi_lt_d2]
      have h2 : Real.exp 100 * (2 * Real.pi) ≤ C₁ := by
        calc Real.exp 100 * (2 * Real.pi) ≤ Real.exp 100 * Real.exp 2 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
          _ = Real.exp 102 := by rw [← Real.exp_add]; norm_num
          _ ≤ C₁ := hC₁
      have h3 : Real.exp 100 ≤ C₁ / (2 * Real.pi) := (le_div_iff₀ hpi).mpr h2
      linarith
    have hlog := Real.log_le_log (Real.exp_pos 100) he100
    rw [Real.log_exp] at hlog; linarith
  have hC2_le_log : C2Opt C₁ ≤ Real.log C₁ := by
    have hprod : Real.exp 1 * (1 + C₁ / (2 * Real.pi)) ≤ C₁ := by
      have he : Real.exp 1 < 2.72 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      have hdiv : C₁ / (2 * Real.pi) ≤ C₁ / 6 := div_le_div_of_nonneg_left hC₁0.le (by norm_num) (by linarith [Real.pi_gt_three])
      have h1 : Real.exp 1 * (1 + C₁ / (2 * Real.pi)) ≤ 2.72 * (1 + C₁ / 6) :=
        mul_le_mul he.le (by linarith) (by positivity) (by norm_num)
      linarith
    have hlog := Real.log_le_log (mul_pos (Real.exp_pos 1) (by positivity)) hprod
    rw [Real.log_mul (Real.exp_pos 1).ne' (by positivity), Real.log_exp] at hlog; linarith
  exact ⟨hlam_ge, hlam_le4, hC2_ge100, hC2_le_log⟩

theorem sh_params_bounds {k C₂ r ε A_step β_K : ℝ} (hk : 1 < k) (hC2 : 100 ≤ C₂)
    (hr_def : r = 1 + 1 / (2 * k * C₂)) (hε_def : ε = 1 / (4 * k * C₂))
    (hA_def : A_step = 2 * Real.sqrt (r - 1) * Real.exp (k * C₂ + 20))
    (hβ_def : β_K = (ε * (r - 1) / (768 * (2 * k + 1) * A_step)) ^ 2) :
    0 < ε ∧ ε ≤ 1 / 4 ∧ 1 < r ∧ r ≤ 2 ∧ 1 ≤ A_step ∧ 0 < β_K ∧
      β_K⁻¹ = 128 * (768 * (2 * k + 1)) ^ 2 * k ^ 3 * C₂ ^ 3 * Real.exp (2 * k * C₂ + 40) ∧
      β_K ≤ 1 / (64 * k ^ 2 * C₂ ^ 2) ∧ β_K ≤ 1 / 64 ∧ β_K ≤ ε / 16 ∧ β_K ≤ (r - 1) ^ 2 / 4 ∧
      96 * (2 * k + 1) * A_step / (r - 1) * Real.sqrt β_K ≤ ε / 8 ∧
      10 * k ^ 2 * A_step * Real.sqrt β_K ≤ 1 / 100 ∧
      16 * k * A_step / (r - 1) * Real.sqrt β_K ≤ 1 := by
  have hk0 : 0 < k := by linarith
  have hC2_0 : 0 < C₂ := by linarith
  have hkc_nn : 0 ≤ k * C₂ := by positivity
  have hr_eq : r - 1 = 1 / (2 * k * C₂) := by rw [hr_def]; ring
  have hε_eq : ε = 1 / (4 * k * C₂) := hε_def
  have hε0 : 0 < ε := by rw [hε_def]; positivity
  have hε4 : ε ≤ 1 / 4 := by rw [hε_eq, div_le_iff₀ (by positivity)]; nlinarith
  have hr1 : 1 < r := by linarith [show 0 < r - 1 by rw [hr_eq]; positivity]
  have hr2 : r ≤ 2 := by linarith [show r - 1 ≤ 1 by rw [hr_eq, div_le_one (by positivity)]; nlinarith]
  have hA_sq : A_step ^ 2 = 4 * (r - 1) * Real.exp (2 * k * C₂ + 40) := by
    rw [hA_def, mul_pow, mul_pow, Real.sq_sqrt (by linarith), ← Real.exp_nat_mul]
    have he2 : ((2 : ℕ) : ℝ) * (k * C₂ + 20) = 2 * k * C₂ + 40 := by push_cast; ring
    rw [he2]; ring
  have hA1 : 1 ≤ A_step := by
    have he2 : k * C₂ ≤ Real.exp (2 * k * C₂ + 40) := by
      have := Real.add_one_le_exp (2 * k * C₂ + 40); linarith
    have hA2 : 1 ≤ A_step ^ 2 := by
      rw [hA_sq, hr_eq]
      have h2k : 4 * (1 / (2 * k * C₂)) * Real.exp (2 * k * C₂ + 40) =
          2 * (Real.exp (2 * k * C₂ + 40) / (k * C₂)) := by ring
      rw [h2k]
      have : 1 ≤ Real.exp (2 * k * C₂ + 40) / (k * C₂) := (one_le_div (by positivity)).mpr he2
      linarith
    have hApos : 0 < A_step := by
      rw [hA_def]
      have : 0 < r - 1 := by linarith
      positivity
    nlinarith
  have hβK0 : 0 < β_K := by
    rw [hβ_def]
    have : 0 < r - 1 := by linarith
    have : 0 < A_step := by linarith
    positivity
  have hβK_inv : β_K⁻¹ = 128 * (768 * (2 * k + 1)) ^ 2 * k ^ 3 * C₂ ^ 3 * Real.exp (2 * k * C₂ + 40) := by
    rw [hβ_def, ← inv_pow, inv_div, div_pow, mul_pow, mul_pow, hA_sq, hr_eq, hε_eq]
    field_simp [hk0.ne', hC2_0.ne']; ring
  have hβK_sq : β_K ≤ 1 / (64 * k ^ 2 * C₂ ^ 2) := by
    have h1 : 64 * k ^ 2 * C₂ ^ 2 ≤ β_K⁻¹ := by
      rw [hβK_inv]
      have hC : C₂ ^ 2 ≤ C₂ ^ 3 := pow_le_pow_right₀ (by linarith) (by norm_num)
      have hk3 : k ^ 2 ≤ k ^ 3 := pow_le_pow_right₀ hk.le (by norm_num)
      have hbig : (64 : ℝ) ≤ 128 * (768 * (2 * k + 1)) ^ 2 := by nlinarith
      have he1 : 1 ≤ Real.exp (2 * k * C₂ + 40) := Real.one_le_exp (by positivity)
      calc 64 * k ^ 2 * C₂ ^ 2 ≤ (128 * (768 * (2 * k + 1)) ^ 2) * (k ^ 3 * C₂ ^ 3) := by
            have := mul_le_mul hbig (mul_le_mul hk3 hC (by positivity) (by positivity)) (by positivity) (by positivity); linarith
        _ ≤ _ := by have := le_mul_of_one_le_right (show 0 ≤ 128 * (768 * (2 * k + 1)) ^ 2 * (k ^ 3 * C₂ ^ 3) by positivity) he1; linarith
    rw [le_div_iff₀ (by positivity)]
    have := mul_le_mul_of_nonneg_left h1 hβK0.le; rw [mul_inv_cancel₀ hβK0.ne'] at this; linarith
  have hβ64 : β_K ≤ 1 / 64 := hβK_sq.trans (div_le_div_of_nonneg_left zero_le_one (by norm_num) (by
    have hkc : 1 ≤ k * C₂ := by nlinarith
    have hsq : 1 ≤ (k * C₂) ^ 2 := by nlinarith
    linarith [show 64 * k ^ 2 * C₂ ^ 2 = 64 * (k * C₂) ^ 2 by ring]))
  have hβ_hi : β_K ≤ ε / 16 := hβK_sq.trans (by
    rw [hε_eq, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have hkc : 1 ≤ k * C₂ := by nlinarith
    have hsq : k * C₂ ≤ (k * C₂) ^ 2 := by nlinarith
    linarith [show 64 * k ^ 2 * C₂ ^ 2 = 64 * (k * C₂) ^ 2 by ring])
  have hβ_small : β_K ≤ (r - 1) ^ 2 / 4 := hβK_sq.trans (by
    rw [hr_eq, div_pow, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have hsq : 0 ≤ (k * C₂) ^ 2 := sq_nonneg _
    linarith [show (2 * k * C₂) ^ 2 * 4 = 16 * (k * C₂) ^ 2 by ring,
      show 64 * k ^ 2 * C₂ ^ 2 = 64 * (k * C₂) ^ 2 by ring])
  have hsqrt_βK : Real.sqrt β_K = ε * (r - 1) / (768 * (2 * k + 1) * A_step) := by
    rw [hβ_def]; apply Real.sqrt_sq
    have hr0 : 0 < r - 1 := by linarith
    have hA0 : 0 < A_step := by linarith
    positivity
  have hElen1 : 96 * (2 * k + 1) * A_step / (r - 1) * Real.sqrt β_K ≤ ε / 8 := by
    rw [hsqrt_βK]; field_simp [(show r - 1 ≠ 0 by linarith), (show 2 * k + 1 ≠ 0 by linarith), (show A_step ≠ 0 by linarith)]; linarith
  have hPeel_top : 10 * k ^ 2 * A_step * Real.sqrt β_K ≤ 1 / 100 := by
    rw [hsqrt_βK]
    have hrew : 10 * k ^ 2 * A_step * (ε * (r - 1) / (768 * (2 * k + 1) * A_step)) =
        10 / (6144 * (2 * k + 1) * C₂ ^ 2) := by
      rw [hε_eq, hr_eq]; field_simp [hk0.ne', hC2_0.ne', (show A_step ≠ 0 by linarith), (show 2 * k + 1 ≠ 0 by linarith)]; ring
    rw [hrew, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  have hPeel_low : 16 * k * A_step / (r - 1) * Real.sqrt β_K ≤ 1 := by
    rw [hsqrt_βK]
    have hrew : 16 * k * A_step / (r - 1) * (ε * (r - 1) / (768 * (2 * k + 1) * A_step)) =
        16 * k * ε / (768 * (2 * k + 1)) := by
      field_simp [(show r - 1 ≠ 0 by linarith), (show A_step ≠ 0 by linarith), (show 2 * k + 1 ≠ 0 by linarith)]
    rw [hrew, div_le_one (by positivity)]; nlinarith
  exact ⟨hε0, hε4, hr1, hr2, hA1, hβK0, hβK_inv, hβK_sq, hβ64, hβ_hi, hβ_small,
    hElen1, hPeel_top, hPeel_low⟩

theorem sh_params_top_low_bounds {k C₂ r ε A_step β_K : ℝ} (hk : 1 < k) (hC2 : 100 ≤ C₂)
    (hr_eq : r - 1 = 1 / (2 * k * C₂)) (hε_eq : ε = 1 / (4 * k * C₂))
    (hA_def : A_step = 2 * Real.sqrt (r - 1) * Real.exp (k * C₂ + 20))
    (hβ_def : β_K = (ε * (r - 1) / (768 * (2 * k + 1) * A_step)) ^ 2)
    (hε0 : 0 < ε) (hr1 : 1 < r) (hA1 : 1 ≤ A_step) :
    4000 * k * C₂ ^ (-(1 / 2 : ℝ)) * Real.exp (k * C₂ + 20) * Real.sqrt β_K ≤ 1 / 500 ∧
    400 * k * C₂ * Real.exp (k * C₂ + 20) * Real.sqrt β_K ≤ 1 / 500 := by
  have hk0 : 0 < k := by linarith
  have hC2_0 : 0 < C₂ := by linarith
  have hsqrt_βK : Real.sqrt β_K = ε * (r - 1) / (768 * (2 * k + 1) * A_step) := by
    rw [hβ_def]; apply Real.sqrt_sq
    have : 0 < r - 1 := by linarith
    have : 0 < A_step := by linarith
    positivity
  have hsr2 : Real.sqrt 2 ≤ 3 / 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hsrk : Real.sqrt k ≤ k := by rw [Real.sqrt_le_left hk0.le, sq]; exact le_mul_of_one_le_right hk0.le hk.le
  have hA_rew : Real.exp (k * C₂ + 20) = A_step * Real.sqrt (2 * k * C₂) / 2 := by
    rw [hA_def, hr_eq, one_div, Real.sqrt_inv]
    field_simp [(Real.sqrt_pos.mpr (show 0 < 2 * k * C₂ by positivity)).ne']
  have hTopB_small : 4000 * k * C₂ ^ (-(1 / 2 : ℝ)) * Real.exp (k * C₂ + 20) * Real.sqrt β_K ≤ 1 / 500 := by
    rw [hA_rew, hsqrt_βK, Real.rpow_neg hC2_0.le, ← Real.sqrt_eq_rpow]
    have hsr_prod : (Real.sqrt C₂)⁻¹ * Real.sqrt (2 * k * C₂) = Real.sqrt 2 * Real.sqrt k := by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by norm_num)]
      field_simp [(Real.sqrt_pos.mpr hC2_0).ne']
    have hrew : 4000 * k * (Real.sqrt C₂)⁻¹ * (A_step * Real.sqrt (2 * k * C₂) / 2) *
          (ε * (r - 1) / (768 * (2 * k + 1) * A_step)) =
        2000 * Real.sqrt 2 * Real.sqrt k / (6144 * k * (2 * k + 1) * C₂ ^ 2) := by
      have h1 : k * (Real.sqrt C₂)⁻¹ * (A_step * Real.sqrt (2 * k * C₂) / 2) =
          (k * (Real.sqrt 2 * Real.sqrt k)) * A_step / 2 := by rw [← hsr_prod]; ring
      rw [show 4000 * k * (Real.sqrt C₂)⁻¹ * (A_step * Real.sqrt (2 * k * C₂) / 2) =
          4000 * (k * (Real.sqrt C₂)⁻¹ * (A_step * Real.sqrt (2 * k * C₂) / 2)) by ring, h1, hε_eq, hr_eq]
      field_simp [hk0.ne', hC2_0.ne', (show A_step ≠ 0 by linarith), (show 2 * k + 1 ≠ 0 by linarith)]; ring
    rw [hrew, div_le_div_iff₀ (by positivity) (by norm_num)]
    have hprod : Real.sqrt 2 * Real.sqrt k ≤ (3 / 2) * k :=
      mul_le_mul hsr2 hsrk (Real.sqrt_nonneg _) (by norm_num)
    have hLHS : 2000 * Real.sqrt 2 * Real.sqrt k * 500 ≤ 1500000 * k := by
      have hm := mul_le_mul_of_nonneg_left hprod (show (0 : ℝ) ≤ 1000000 by norm_num)
      linarith [show 2000 * Real.sqrt 2 * Real.sqrt k * 500 = 1000000 * (Real.sqrt 2 * Real.sqrt k) by ring,
        show 1000000 * ((3 / 2) * k) = 1500000 * k by ring]
    have hRHS : 184320000 * k ≤ 1 * (6144 * k * (2 * k + 1) * C₂ ^ 2) := by
      have h1 : (30000 : ℝ) ≤ (2 * k + 1) * C₂ ^ 2 := by
        have hC2sq : (10000 : ℝ) ≤ C₂ ^ 2 := by nlinarith
        have := mul_le_mul (show (3 : ℝ) ≤ 2 * k + 1 by linarith) hC2sq (by norm_num) (by linarith)
        linarith
      have hm := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 6144 * k by positivity)
      linarith [show 6144 * k * ((2 * k + 1) * C₂ ^ 2) = 1 * (6144 * k * (2 * k + 1) * C₂ ^ 2) by ring,
        show 6144 * k * 30000 = 184320000 * k by ring]
    linarith
  have hLowB_small : 400 * k * C₂ * Real.exp (k * C₂ + 20) * Real.sqrt β_K ≤ 1 / 500 := by
    rw [hA_rew, hsqrt_βK]
    have hsr_mul : Real.sqrt (2 * k * C₂) = Real.sqrt 2 * Real.sqrt k * Real.sqrt C₂ := by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by norm_num)]
    have hrew : 400 * k * C₂ * (A_step * Real.sqrt (2 * k * C₂) / 2) *
          (ε * (r - 1) / (768 * (2 * k + 1) * A_step)) =
        200 * Real.sqrt 2 * Real.sqrt k * Real.sqrt C₂ / (6144 * k * (2 * k + 1) * C₂) := by
      rw [hsr_mul, hε_eq, hr_eq]
      field_simp [hk0.ne', hC2_0.ne', (show A_step ≠ 0 by linarith), (show 2 * k + 1 ≠ 0 by linarith)]; ring
    rw [hrew, div_le_div_iff₀ (by positivity) (by norm_num)]
    have hsrC2 : 10 * Real.sqrt C₂ ≤ C₂ := by
      have h10 : (10 : ℝ) ≤ Real.sqrt C₂ := (Real.le_sqrt (by norm_num) hC2_0.le).mpr (by linarith)
      have hm := mul_le_mul_of_nonneg_right h10 (Real.sqrt_nonneg C₂)
      rwa [Real.mul_self_sqrt hC2_0.le] at hm
    have hprod : Real.sqrt 2 * Real.sqrt k * Real.sqrt C₂ ≤ (3 / 2) * k * (C₂ / 10) := by
      have h1 : Real.sqrt 2 * Real.sqrt k ≤ (3 / 2) * k := mul_le_mul hsr2 hsrk (Real.sqrt_nonneg _) (by norm_num)
      exact mul_le_mul h1 (by linarith) (Real.sqrt_nonneg _) (by positivity)
    have hLHS : 200 * Real.sqrt 2 * Real.sqrt k * Real.sqrt C₂ * 500 ≤ 15000 * (k * C₂) := by
      have hm := mul_le_mul_of_nonneg_left hprod (show (0 : ℝ) ≤ 100000 by norm_num)
      linarith [show 200 * Real.sqrt 2 * Real.sqrt k * Real.sqrt C₂ * 500 = 100000 * (Real.sqrt 2 * Real.sqrt k * Real.sqrt C₂) by ring,
        show 100000 * ((3 / 2) * k * (C₂ / 10)) = 15000 * (k * C₂) by ring]
    have hRHS : 18432 * (k * C₂) ≤ 1 * (6144 * k * (2 * k + 1) * C₂) := by
      have hm := mul_le_mul_of_nonneg_left (show (3 : ℝ) ≤ 2 * k + 1 by linarith) (show 0 ≤ 6144 * (k * C₂) by positivity)
      linarith [show 6144 * (k * C₂) * (2 * k + 1) = 1 * (6144 * k * (2 * k + 1) * C₂) by ring,
        show 6144 * (k * C₂) * 3 = 18432 * (k * C₂) by ring]
    have hkc : 0 ≤ k * C₂ := by positivity
    linarith
  exact ⟨hTopB_small, hLowB_small⟩

theorem sh_exp_tot_le {k C₁ C₂ C_const C_P β_K : ℝ} (hk : 1 < k) (hC₁ : shC1Threshold ≤ C₁)
    (hC2 : 100 ≤ C₂) (hC2_le_log : C₂ ≤ Real.log C₁) (hCP : 0 < C_P) (hCconst_le : C_const ≤ 6 * C₂ + C_P)
    (hβK0 : 0 < β_K) (hβ64 : β_K ≤ 1 / 64)
    (hβK_inv : β_K⁻¹ = 128 * (768 * (2 * k + 1)) ^ 2 * k ^ 3 * C₂ ^ 3 * Real.exp (2 * k * C₂ + 40)) :
    Real.exp (2 * k * (C₂ / β_K + C_const) + 1 / (50 * β_K) + 64 * k ^ 2) * (2 * β_K) ^ (k ^ 2) ≤
      Real.exp ((256 * (768 * (2 * k + 1)) ^ 2 * k ^ 4 * Real.exp 40 +
        4 * (768 * (2 * k + 1)) ^ 2 * k ^ 3 * Real.exp 40 +
        2 * k * (6 + C_P) + 64 * k ^ 2) * C₁ ^ (2 * k) * (Real.log C₁) ^ 4) := by
  have hC₁0 : 0 < C₁ := lt_of_lt_of_le (Real.exp_pos 102) hC₁
  have hlogC1_ge1 : (1 : ℝ) ≤ Real.log C₁ := (by linarith : (1 : ℝ) ≤ 100).trans (hC2.trans hC2_le_log)
  have hC1_2k_ge1 : (1 : ℝ) ≤ C₁ ^ (2 * k) :=
    Real.one_le_rpow (by unfold shC1Threshold at hC₁; linarith [Real.add_one_le_exp (102 : ℝ)]) (by positivity)
  have hexp_2kC2 : Real.exp (2 * k * C₂) ≤ C₁ ^ (2 * k) := by
    rw [Real.rpow_def_of_pos hC₁0, mul_comm (Real.log C₁)]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hC2_le_log (by positivity))
  have hC2_4 : C₂ ^ 4 ≤ (Real.log C₁) ^ 4 := pow_le_pow_left₀ (by linarith) hC2_le_log 4
  have hC2_3 : C₂ ^ 3 ≤ (Real.log C₁) ^ 4 :=
    (pow_le_pow_left₀ (by linarith) hC2_le_log 3).trans (pow_le_pow_right₀ hlogC1_ge1 (by norm_num))
  have hlog4_ge1 : (1 : ℝ) ≤ (Real.log C₁) ^ 4 := one_le_pow₀ hlogC1_ge1
  have h2β_le1 : (2 * β_K) ^ (k ^ 2) ≤ 1 := Real.rpow_le_one (by positivity) (by linarith) (sq_nonneg k)
  have hexp_sp : Real.exp (2 * k * C₂ + 40) = Real.exp (2 * k * C₂) * Real.exp 40 := Real.exp_add _ _
  have ht1 : 2 * k * (C₂ / β_K) ≤ 256 * (768 * (2 * k + 1)) ^ 2 * k ^ 4 * Real.exp 40 * C₁ ^ (2 * k) * (Real.log C₁) ^ 4 := by
    have heq : 2 * k * (C₂ / β_K) = (256 * (768 * (2 * k + 1)) ^ 2 * k ^ 4 * Real.exp 40) * (Real.exp (2 * k * C₂) * C₂ ^ 4) := by
      rw [div_eq_mul_inv, hβK_inv, hexp_sp]; ring
    rw [heq]
    calc _ ≤ (256 * (768 * (2 * k + 1)) ^ 2 * k ^ 4 * Real.exp 40) * (C₁ ^ (2 * k) * (Real.log C₁) ^ 4) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hexp_2kC2 hC2_4 (by positivity) (by positivity)) (by positivity)
      _ = _ := by ring
  have ht2 : 1 / (50 * β_K) ≤ 4 * (768 * (2 * k + 1)) ^ 2 * k ^ 3 * Real.exp 40 * C₁ ^ (2 * k) * (Real.log C₁) ^ 4 := by
    have heq : 1 / (50 * β_K) = ((128 / 50 : ℝ) * (768 * (2 * k + 1)) ^ 2 * k ^ 3 * Real.exp 40) * (Real.exp (2 * k * C₂) * C₂ ^ 3) := by
      rw [one_div, mul_inv, hβK_inv, hexp_sp]; ring
    rw [heq]
    have hcoeff : (128 / 50 : ℝ) * (768 * (2 * k + 1)) ^ 2 * k ^ 3 * Real.exp 40 ≤
        4 * (768 * (2 * k + 1)) ^ 2 * k ^ 3 * Real.exp 40 := by
      have : 0 ≤ (768 * (2 * k + 1)) ^ 2 * k ^ 3 * Real.exp 40 := by positivity
      linarith
    calc _ ≤ (4 * (768 * (2 * k + 1)) ^ 2 * k ^ 3 * Real.exp 40) * (C₁ ^ (2 * k) * (Real.log C₁) ^ 4) :=
          mul_le_mul hcoeff (mul_le_mul hexp_2kC2 hC2_3 (by positivity) (by positivity)) (by positivity) (by positivity)
      _ = _ := by ring
  have ht3 : 2 * k * C_const ≤ 2 * k * (6 + C_P) * C₁ ^ (2 * k) * (Real.log C₁) ^ 4 := by
    have hC2_4' : C₂ ≤ (Real.log C₁) ^ 4 := hC2_le_log.trans (by simpa using pow_le_pow_right₀ hlogC1_ge1 (show 1 ≤ 4 by norm_num))
    have h1 : C_const ≤ (6 + C_P) * (Real.log C₁) ^ 4 := by nlinarith
    have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 2 * k by positivity)
    have h3 := le_mul_of_one_le_right (show 0 ≤ 2 * k * ((6 + C_P) * (Real.log C₁) ^ 4) by positivity) hC1_2k_ge1
    linarith
  have ht4 : 64 * k ^ 2 ≤ 64 * k ^ 2 * C₁ ^ (2 * k) * (Real.log C₁) ^ 4 := by
    have h1 : 1 ≤ C₁ ^ (2 * k) * (Real.log C₁) ^ 4 := one_le_mul_of_one_le_of_one_le hC1_2k_ge1 hlog4_ge1
    nlinarith [sq_nonneg k]
  exact (mul_le_of_le_one_right (Real.exp_pos _).le h2β_le1).trans (Real.exp_le_exp.mpr (by linarith))

theorem sh_B1_le {k C₁ β_K : ℝ} (hk : 1 < k) (hC₁0 : 0 < C₁) (hC2 : 100 ≤ C2Opt C₁)
    (hlam0 : 0 < lamOpt C₁) (hlam_ge : Real.pi / C₁ ≤ lamOpt C₁) (hβK0 : 0 < β_K)
    (hβK_inv : β_K⁻¹ = 128 * (768 * (2 * k + 1)) ^ 2 * k ^ 3 * (C2Opt C₁) ^ 3 * Real.exp (2 * k * C2Opt C₁ + 40)) :
    1 ≤ lamOpt C₁ / (2 * Real.pi * β_K) := by
  rw [one_le_div (by positivity)]
  have h2pi_lam : 2 * Real.pi / lamOpt C₁ ≤ 2 * C₁ := by
    rw [div_le_iff₀ hlam0]
    exact (show 2 * Real.pi = 2 * C₁ * (Real.pi / C₁) by rw [mul_div_assoc', eq_div_iff hC₁0.ne']; ring).le.trans
      (mul_le_mul_of_nonneg_left hlam_ge (by positivity))
  have hC1_exp : C₁ / (2 * Real.pi) ≤ Real.exp (2 * k * C2Opt C₁) := by
    have h1 : 1 + C₁ / (2 * Real.pi) ≤ Real.exp (C2Opt C₁) := by
      rw [← Real.exp_log (show 0 < 1 + C₁ / (2 * Real.pi) by positivity)]
      exact Real.exp_le_exp.mpr (c2_opt_log_compression_bounds hC₁0).1.le
    have h2 : C2Opt C₁ ≤ 2 * k * C2Opt C₁ := le_mul_of_one_le_left (by linarith) (by linarith)
    linarith [Real.exp_le_exp.mpr h2]
  have hK_big : 4 * Real.pi ≤ 128 * (768 * (2 * k + 1)) ^ 2 * k ^ 3 * (C2Opt C₁) ^ 3 := by
    have h4 : (1 : ℝ) ≤ (768 * (2 * k + 1)) ^ 2 * k ^ 3 * (C2Opt C₁) ^ 3 :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith)) (one_le_pow₀ hk.le)) (one_le_pow₀ (by linarith))
    linarith [Real.pi_lt_four]
  have h2pi_inv : 2 * Real.pi / lamOpt C₁ ≤ β_K⁻¹ := by
    rw [hβK_inv]
    calc 2 * Real.pi / lamOpt C₁ ≤ 2 * C₁ := h2pi_lam
      _ = (4 * Real.pi) * (C₁ / (2 * Real.pi)) := by rw [mul_div_assoc', eq_div_iff (by positivity)]; ring
      _ ≤ _ := mul_le_mul hK_big (hC1_exp.trans (Real.exp_le_exp.mpr (by norm_num))) (by positivity) (by positivity)
  have hmul := mul_le_mul_of_nonneg_right h2pi_inv (mul_pos hlam0 hβK0).le
  have hl : 2 * Real.pi / lamOpt C₁ * (lamOpt C₁ * β_K) = 2 * Real.pi * β_K := by rw [← mul_assoc, div_mul_cancel₀ _ hlam0.ne']
  have hr : β_K⁻¹ * (lamOpt C₁ * β_K) = lamOpt C₁ := by rw [mul_left_comm, inv_mul_cancel₀ hβK0.ne', mul_one]
  linarith

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Non-vacuity witness: `shC1Threshold` satisfies `100 ≤ C2Opt shC1Threshold ≤ Real.log shC1Threshold`. -/
example : 100 ≤ C2Opt shC1Threshold ∧ C2Opt shC1Threshold ≤ Real.log shC1Threshold :=
  let h := sh_opt_lambda_C2_bounds le_rfl
  ⟨h.2.2.1, h.2.2.2⟩

end MultiscaleBulk.ShavedHarper
