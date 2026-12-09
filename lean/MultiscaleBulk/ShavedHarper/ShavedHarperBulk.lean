/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import MultiscaleBulk.ShavedHarper.ShavedHarperDischarge

/-!
# Shaved Unweighted-Partition Harper — Headline `(log C₁)^4` & Growing-`C₁(T)` Bulk Theorems (`ShavedHarperBulk`)

100% pure-Mathlib (`Bucket B = 0`, zero `sorry`, zero custom axioms) headline raw-Mathlib theorems
for Deliverable #1 (`optimal-lambda closure` Theorem 3):
1. `shaved_harper_polylog4_bound`: for all `k > 1`, `C₀ ≥ 2`, under `RiemannHypothesis`,
   there exists `A_sh > 0` (**strictly independent of `C₁`**) such that for every `C₁ ≥ 2`,
   eventually for all `T ≥ T₀ ≥ 1000`,
   `J_neg_subset k T (B_L T C₀ C₁) ≤ C₀ ^ k * Real.exp (A_sh * C₁ ^ (2 * k) * (Real.log C₁) ^ 4) * T * (L_T T) ^ ((k - 1) ^ 2)`.
2. `shaved_growing_C1_polylog_ceiling`: genuine growing-`C₁(T)` polylog ceiling lifting
   `L_4^{-4/k} → L_4^{-2/k}` directly on `riemannZeta` (`B_L T C₀ (shavedC1Grow k c_cap T)`).
-/

set_option autoImplicit false

open scoped BigOperators ArithmeticFunction Classical
open Complex Real Finset Filter
open MultiscaleBulk.Bulk
open MultiscaleBulk.OptLambdaHarper
open MultiscaleBulk.OptAux
open HardGapBarrier1.HarperComb
open MicroWindow.SeamC (Z_lam Z_lam_nonneg)

namespace MultiscaleBulk.ShavedHarper

noncomputable section

private lemma eventually_rpow_log_le {a : ℝ} (ha : 0 < a) (C : ℝ) :
    ∀ᶠ x : ℝ in atTop, C * (Real.log x) ^ a ≤ x := by
  have h := (isLittleO_log_rpow_atTop (show 0 < (1 : ℝ) / a by positivity)).bound
    (show 0 < (max 1 C)⁻¹ ^ ((1 : ℝ) / a) by positivity)
  filter_upwards [h, eventually_ge_atTop (Real.exp 1)] with x hx hx_ge
  have hxpos : 0 < x := lt_of_lt_of_le (Real.exp_pos 1) hx_ge
  have hlog1 : 1 ≤ Real.log x := by have := Real.log_le_log (Real.exp_pos 1) hx_ge; rwa [Real.log_exp] at this
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (Real.rpow_nonneg hxpos.le _)] at hx
  have hpow := Real.rpow_le_rpow (by positivity) hx ha.le
  rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (by positivity), ← Real.rpow_mul hxpos.le,
    one_div_mul_cancel ha.ne', Real.rpow_one, Real.rpow_one] at hpow
  have hmul := mul_le_mul_of_nonneg_left hpow (show 0 ≤ max 1 C by positivity)
  rw [← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul] at hmul
  have hC : C * (Real.log x) ^ a ≤ max 1 C * (Real.log x) ^ a :=
    mul_le_mul_of_nonneg_right (le_max_right 1 C) (by positivity)
  linarith

/-! ## 1. Fixed-`C₁` Shaved `(log C₁)^4` Harper Theorem (`shaved_harper_polylog4_bound`) -/

private theorem f154_shaved_harper_large_C1 {k C₀ : ℝ} (hRH : RiemannHypothesis)
    (hk : 1 < k) (hC₀ : 1 ≤ C₀) :
    ∃ K₀_raw A_big : ℝ, 0 < K₀_raw ∧ 0 < A_big ∧
      ∀ C₁ : ℝ, shC1Threshold ≤ C₁ →
        ∃ T₀ : ℝ, 1000 ≤ T₀ ∧ ∀ T : ℝ, T₀ ≤ T →
          J_neg_subset k T (B_L T C₀ C₁) ≤
            K₀_raw * C₀ ^ k * Real.exp (A_big * C₁ ^ (2 * k) * (Real.log C₁) ^ 4) *
              T * (L_T T) ^ ((k - 1) ^ 2) := by
  obtain ⟨C_bfm, C_P, T_bfm, hCbfm, hCP, hTbfm, hatT⟩ := shaved_harper_B_L_at_T
  set K₀_raw : ℝ := (2 * Real.pi * Real.exp (1 - Real.pi)) ^ (2 * k) *
    (56 * C_bfm * Real.exp (2 * k * ((sqStart (3 * k) : ℝ) + 80) + 2))
  set A_big : ℝ := 256 * (768 * (2 * k + 1)) ^ 2 * k ^ 4 * Real.exp 40 +
    4 * (768 * (2 * k + 1)) ^ 2 * k ^ 3 * Real.exp 40 + 2 * k * (6 + C_P) + 64 * k ^ 2
  refine ⟨K₀_raw, A_big, by positivity, by positivity, fun C₁ hC₁ => ?_⟩
  have hC₁0 : 0 < C₁ := lt_of_lt_of_le (Real.exp_pos 102) hC₁
  set lam := lamOpt C₁
  set C₂ := C2Opt C₁
  have hlam0 : 0 < lam := lamOpt_pos hC₁0
  have hC2_pos : 0 < C₂ := by linarith [(sh_opt_lambda_C2_bounds hC₁).2.2.1]
  set M_w := 11 + Z_lam lam
  set C_const := 6 * Z_lam lam + C_P
  set r := 1 + 1 / (2 * k * C₂)
  set ε := 1 / (4 * k * C₂)
  set A_step := 2 * Real.sqrt (r - 1) * Real.exp (k * C₂ + 20)
  set β_K := (ε * (r - 1) / (768 * (2 * k + 1) * A_step)) ^ 2
  set c_β := Real.exp (-(128 * k * C₂ + 128))
  have hr_sub : r - 1 = 1 / (2 * k * C₂) := by dsimp only [r]; ring
  have hε0 : 0 < ε := by dsimp only [ε]; positivity
  have hMw1 : 1 ≤ M_w := by dsimp only [M_w]; linarith [Z_lam_nonneg hlam0]
  have hCconst : 0 ≤ C_const := by dsimp only [C_const]; linarith [Z_lam_nonneg hlam0]
  have hβK0 : 0 < β_K := by dsimp only [β_K, A_step]; rw [hr_sub]; positivity
  set M_L2_a : ℝ := max 1024 ((41 * (k ^ 2 + k + 10) * M_w ^ 3) ^ 5)
  set M_L2_b : ℝ := max (4 / lam) (max (32 / (r - 1)) (6 * (10 + 2 * Z_lam lam)))
  set M_L2_c : ℝ := max ((2 ^ sqStart (3 * k) : ℕ) : ℝ) (max (4 * (C_const + 1))
    (max ((384 * (2 * k + 1) / ε) ^ 2)
      (max (24000000 * k ^ 2 * C₂ ^ 2) (2 * M_w ^ 2 * Real.exp (96 * k * C₂ + 64 * C₂)))))
  set M_log : ℝ := max 12 (2 * ((2 * k) * (Real.log 4 + 4) + 100 * (2 * k) ^ 2 * Real.exp k))
  set c_pos : ℝ := min 1 (min (min (c_β / (3 * r)) (1 / (6 * M_w + 2 * C_const + 1)))
    (min (ε / 96) (min (ε / (640 * (20 * (k ^ 2 + k + 10) * M_w + 3))) (1 / (204000 * k * C₂)))))
  have hcpos : 0 < c_pos := by
    dsimp only [c_pos]
    refine lt_min zero_lt_one (lt_min (lt_min ?_ ?_) (lt_min ?_ (lt_min ?_ ?_)))
    · exact div_pos (Real.exp_pos _) (by dsimp only [r]; positivity)
    · exact div_pos zero_lt_one (by linarith)
    · exact div_pos hε0 (by norm_num)
    · exact div_pos hε0 (by positivity)
    · exact div_pos zero_lt_one (by positivity)
  obtain ⟨T₀, hT₀_ge, hT₀⟩ := exists_large_T_for_harper T_bfm (max M_L2_a (max M_L2_b M_L2_c)) M_log c_pos hcpos
  have ev_β : ∀ᶠ T : ℝ in Filter.atTop, (L_2 T) ^ 2 / L_T T ≤ β_K := by
    have h1 : ∀ᶠ T : ℝ in Filter.atTop, (2 / β_K) * (L_2 T) ^ (2 : ℝ) ≤ Real.log T := by
      have hev := Real.tendsto_log_atTop.eventually
        (eventually_rpow_log_le (a := 2) (by norm_num) (2 / β_K))
      filter_upwards [hev] with T hT
      simpa [L_2] using hT
    have h2 : ∀ᶠ T : ℝ in Filter.atTop, (2 / 3 : ℝ) * Real.log T ≤ L_T T := by
      filter_upwards [Filter.eventually_ge_atTop (Real.exp 12)] with T hT
      have hlog : 12 ≤ Real.log T := by have := Real.log_le_log (Real.exp_pos 12) hT; rwa [Real.log_exp] at this
      have h2pi : Real.log (2 * Real.pi) ≤ 4 := by
        have h2e : (16 : ℝ) ≤ Real.exp 4 := by
          have := pow_le_pow_left₀ (by norm_num) (show (2 : ℝ) ≤ Real.exp 1 by linarith [Real.exp_one_gt_d9]) 4
          rw [← Real.exp_nat_mul] at this; norm_num at this; exact this
        have : 2 * Real.pi ≤ Real.exp 4 := by linarith [Real.pi_lt_four]
        have := Real.log_le_log (by positivity) this; rwa [Real.log_exp] at this
      unfold L_T; rw [Real.log_div (by linarith [Real.exp_pos 12]) (by positivity)]; linarith
    filter_upwards [h1, h2, Filter.eventually_ge_atTop (1000 : ℝ)] with T h1T h2T hT1000
    have hLT : 0 < L_T T := L_T_pos (by linarith [Real.pi_lt_four])
    have hlogT_nn : 0 ≤ Real.log T := Real.log_nonneg (by linarith)
    rw [div_le_iff₀ hLT]
    rw [Real.rpow_two] at h1T
    have hm := mul_le_mul_of_nonneg_left h1T (show 0 ≤ β_K / 2 by positivity)
    have hl : (β_K / 2) * ((2 / β_K) * (L_2 T) ^ 2) = (L_2 T) ^ 2 := by field_simp [hβK0.ne']
    have hr1 : (β_K / 2) * Real.log T ≤ β_K * ((2 / 3 : ℝ) * Real.log T) := by
      have := mul_nonneg hβK0.le hlogT_nn; linarith
    have hr2 : β_K * ((2 / 3 : ℝ) * Real.log T) ≤ β_K * L_T T := mul_le_mul_of_nonneg_left h2T hβK0.le
    linarith
  rw [Filter.eventually_atTop] at ev_β
  obtain ⟨T₁, hβ_lo⟩ := ev_β
  refine ⟨max T₀ T₁, le_trans hTbfm (le_trans (le_max_right _ _) (hT₀_ge.trans (le_max_left _ _))), fun T hT => ?_⟩
  obtain ⟨hL2_M, hlog_M, hL_ratio, hL2_pow4⟩ := hT₀ T (le_trans (le_max_left _ _) hT)
  have hT_bfm : T_bfm ≤ T := le_trans (le_trans (le_max_right _ _) hT₀_ge) (le_trans (le_max_left _ _) hT)
  have hbd := hatT hRH hk hC₀ hC₁ hT_bfm
    ((le_max_left _ _).trans hL2_M)
    ((le_max_left _ _).trans ((le_max_right _ _).trans hL2_M))
    ((le_max_right _ _).trans ((le_max_right _ _).trans hL2_M))
    hlog_M hL_ratio (hβ_lo T (le_trans (le_max_right _ _) hT)) hL2_pow4
  exact hbd.trans_eq (by dsimp only [K₀_raw, A_big]; ring)

/-- **Headline Raw-Mathlib Shaved `(log C₁)^4` Harper Theorem (`shaved_harper_polylog4_bound`):**
For all `k > 1`, `C₀ ≥ 2`, under `RiemannHypothesis`, there exists `A_sh > 0` (**strictly
independent of `C₁`**) such that for every `C₁ ≥ 2`, there exists `T₀ ≥ 1000` such that for all `T ≥ T₀`:
`J_neg_subset k T (B_L T C₀ C₁) ≤ C₀ ^ k * Real.exp (A_sh * C₁ ^ (2 * k) * (Real.log C₁) ^ 4) * T * (L_T T) ^ ((k - 1) ^ 2)`. -/
theorem shaved_harper_polylog4_bound {k C₀ : ℝ} (hRH : RiemannHypothesis)
    (hk : 1 < k) (hC₀ : 2 ≤ C₀) :
    ∃ A_sh : ℝ, 0 < A_sh ∧
      ∀ C₁ : ℝ, 2 ≤ C₁ →
        ∃ T₀ : ℝ, 1000 ≤ T₀ ∧ ∀ T : ℝ, T₀ ≤ T →
          J_neg_subset k T (B_L T C₀ C₁) ≤
            C₀ ^ k * Real.exp (A_sh * C₁ ^ (2 * k) * (Real.log C₁) ^ 4) *
              T * (L_T T) ^ ((k - 1) ^ 2) := by
  obtain ⟨K₀_raw, A_big, hK0, hAbig, hlarge⟩ := f154_shaved_harper_large_C1 hRH hk (by linarith)
  set C_thr := shC1Threshold
  have hCthr_pos : 0 < C_thr := Real.exp_pos 102
  have hlog_thr : 0 ≤ Real.log C_thr := by unfold C_thr shC1Threshold; rw [Real.log_exp]; norm_num
  set K₀ : ℝ := K₀_raw * Real.exp (A_big * C_thr ^ (2 * k) * (Real.log C_thr) ^ 4)
  have hK₀_pos : 0 < K₀ := mul_pos hK0 (Real.exp_pos _)
  have hKraw_le : K₀_raw ≤ K₀ := le_mul_of_one_le_right hK0.le (Real.one_le_exp (by positivity))
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  set δ₂ : ℝ := 4 * (Real.log 2) ^ 4
  have hδ₂ : 0 < δ₂ := mul_pos (by norm_num) (pow_pos hlog2_pos 4)
  set A_sh : ℝ := A_big + max 0 (Real.log K₀) / δ₂
  have hAsh_pos : 0 < A_sh := by dsimp only [A_sh]; linarith [div_nonneg (le_max_left 0 (Real.log K₀)) hδ₂.le]
  refine ⟨A_sh, hAsh_pos, fun C₁ hC₁ => ?_⟩
  have hK0_absorb : K₀ * Real.exp (A_big * C₁ ^ (2 * k) * (Real.log C₁) ^ 4) ≤
      Real.exp (A_sh * C₁ ^ (2 * k) * (Real.log C₁) ^ 4) := by
    have hC1_2k : (4 : ℝ) ≤ C₁ ^ (2 * k) := by
      calc (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
        _ ≤ (2 : ℝ) ^ (2 * k) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        _ ≤ C₁ ^ (2 * k) := Real.rpow_le_rpow (by norm_num) hC₁ (by positivity)
    have hlog4 : (Real.log 2) ^ 4 ≤ (Real.log C₁) ^ 4 := pow_le_pow_left₀ hlog2_pos.le (Real.log_le_log zero_lt_two hC₁) 4
    have hprod_ge : δ₂ ≤ C₁ ^ (2 * k) * (Real.log C₁) ^ 4 := mul_le_mul hC1_2k hlog4 (pow_nonneg hlog2_pos.le 4) (by positivity)
    have hK0_exp : K₀ ≤ Real.exp ((max 0 (Real.log K₀) / δ₂) * C₁ ^ (2 * k) * (Real.log C₁) ^ 4) := by
      calc K₀ = Real.exp (Real.log K₀) := (Real.exp_log hK₀_pos).symm
        _ ≤ Real.exp ((max 0 (Real.log K₀) / δ₂) * C₁ ^ (2 * k) * (Real.log C₁) ^ 4) := by
            apply Real.exp_le_exp.mpr
            calc Real.log K₀ ≤ max 0 (Real.log K₀) := le_max_right _ _
              _ = (max 0 (Real.log K₀) / δ₂) * δ₂ := (div_mul_cancel₀ _ hδ₂.ne').symm
              _ ≤ (max 0 (Real.log K₀) / δ₂) * (C₁ ^ (2 * k) * (Real.log C₁) ^ 4) :=
                  mul_le_mul_of_nonneg_left hprod_ge (div_nonneg (le_max_left _ _) hδ₂.le)
              _ = _ := by ring
    calc K₀ * Real.exp (A_big * C₁ ^ (2 * k) * (Real.log C₁) ^ 4)
        ≤ Real.exp ((max 0 (Real.log K₀) / δ₂) * C₁ ^ (2 * k) * (Real.log C₁) ^ 4) *
            Real.exp (A_big * C₁ ^ (2 * k) * (Real.log C₁) ^ 4) :=
          mul_le_mul_of_nonneg_right hK0_exp (Real.exp_pos _).le
      _ = Real.exp (A_sh * C₁ ^ (2 * k) * (Real.log C₁) ^ 4) := by rw [← Real.exp_add]; congr 1; dsimp only [A_sh]; ring
  by_cases hbig : C_thr ≤ C₁
  · obtain ⟨T₀, hT₀, hbd⟩ := hlarge C₁ hbig
    refine ⟨T₀, hT₀, fun T hT => (hbd T hT).trans ?_⟩
    have hTpos : 0 < T := by linarith
    have hLT : 0 < L_T T := L_T_pos (by linarith [Real.pi_lt_four])
    have hfac_nn : 0 ≤ C₀ ^ k * T * (L_T T) ^ ((k - 1) ^ 2) := by positivity
    calc K₀_raw * C₀ ^ k * Real.exp (A_big * C₁ ^ (2 * k) * (Real.log C₁) ^ 4) * T * (L_T T) ^ ((k - 1) ^ 2)
        = (K₀_raw * Real.exp (A_big * C₁ ^ (2 * k) * (Real.log C₁) ^ 4)) * (C₀ ^ k * T * (L_T T) ^ ((k - 1) ^ 2)) := by ring
      _ ≤ (K₀ * Real.exp (A_big * C₁ ^ (2 * k) * (Real.log C₁) ^ 4)) * (C₀ ^ k * T * (L_T T) ^ ((k - 1) ^ 2)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hKraw_le (Real.exp_pos _).le) hfac_nn
      _ ≤ Real.exp (A_sh * C₁ ^ (2 * k) * (Real.log C₁) ^ 4) * (C₀ ^ k * T * (L_T T) ^ ((k - 1) ^ 2)) :=
          mul_le_mul_of_nonneg_right hK0_absorb hfac_nn
      _ = _ := by ring
  · push Not at hbig
    obtain ⟨T₀, hT₀, hbd_thr⟩ := hlarge C_thr le_rfl
    refine ⟨T₀, hT₀, fun T hT => (J_neg_B_L_mono_C1 hbig.le).trans ((hbd_thr T hT).trans ?_)⟩
    have hTpos : 0 < T := by linarith
    have hLT : 0 < L_T T := L_T_pos (by linarith [Real.pi_lt_four])
    have hfac_nn : 0 ≤ C₀ ^ k * T * (L_T T) ^ ((k - 1) ^ 2) := by positivity
    have he1 : 1 ≤ Real.exp (A_big * C₁ ^ (2 * k) * (Real.log C₁) ^ 4) :=
      Real.one_le_exp (mul_nonneg (mul_nonneg hAbig.le (Real.rpow_nonneg (by linarith) _))
        (pow_nonneg (Real.log_nonneg (by linarith)) 4))
    calc K₀_raw * C₀ ^ k * Real.exp (A_big * C_thr ^ (2 * k) * (Real.log C_thr) ^ 4) * T * (L_T T) ^ ((k - 1) ^ 2)
        = K₀ * (C₀ ^ k * T * (L_T T) ^ ((k - 1) ^ 2)) := by dsimp only [K₀]; ring
      _ ≤ (K₀ * Real.exp (A_big * C₁ ^ (2 * k) * (Real.log C₁) ^ 4)) * (C₀ ^ k * T * (L_T T) ^ ((k - 1) ^ 2)) :=
          mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hK₀_pos.le he1) hfac_nn
      _ ≤ Real.exp (A_sh * C₁ ^ (2 * k) * (Real.log C₁) ^ 4) * (C₀ ^ k * T * (L_T T) ^ ((k - 1) ^ 2)) :=
          mul_le_mul_of_nonneg_right hK0_absorb hfac_nn
      _ = _ := by ring

/-! ## 2. Genuine Growing-`C₁(T)` Polylog Ceiling (`L_4^{-4/k} → L_4^{-2/k}`) -/

/-- Shaved growing `C₁(T) = c_cap * (L_3 T)^{1/(2k)} * (L_4 T)^{-2/k}` (`L_4^{-4/k} → L_4^{-2/k}`). -/
def shavedC1Grow (k c_cap T : ℝ) : ℝ :=
  c_cap * (L_3 T) ^ (1 / (2 * k)) * (L_4 T) ^ (-(2 / k))

private lemma tendsto_L2_atTop : Tendsto L_2 atTop atTop :=
  Real.tendsto_log_atTop.comp Real.tendsto_log_atTop

private lemma tendsto_L3_atTop : Tendsto L_3 atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_L2_atTop

private lemma tendsto_L4_atTop : Tendsto L_4 atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_L3_atTop

private lemma shaved_growing_L2_pow4 {k C_P C_L2 lam C₂ M_w C_const r ε c_β T : ℝ}
    (hk : 1 < k) (hCP : 0 < C_P) (hC2_100 : 100 ≤ C₂)
    (hL3_100 : 100 ≤ L_3 T) (_hL4_10 : 10 ≤ L_4 T)
    (h2kC2_le : 2 * k * C₂ ≤ L_4 T) (hC2_le_L3 : C₂ ≤ L_3 T) (hZ_nn : 0 ≤ Z_lam lam) (hZ_le : Z_lam lam ≤ C₂)
    (hMw_def : M_w = 11 + Z_lam lam) (hCc_def : C_const = 6 * Z_lam lam + C_P) (hMw_le : M_w ≤ 12 * L_3 T)
    (hr1 : 1 < r) (hr2 : r ≤ 2) (hε_def : ε = 1 / (4 * k * C₂)) (hc_def : c_β = Real.exp (-(128 * k * C₂ + 128)))
    (hCL2_1024 : 1024 ≤ C_L2)
    (hCL2_last : 2 * 144 * Real.exp 128 + 204000 * k + 640 * (20 * (k ^ 2 + k + 10) * 12 + 3) +
      (6 * 12 + 2 * (6 + C_P) + 1) + 128 * (768 * (2 * k + 1)) ^ 2 * k ^ 3 * Real.exp 40 + 100 ≤ C_L2)
    (hL2_dom : (C_L2 + 1) * (L_3 T) ^ (100 : ℝ) ≤ L_2 T)
    (hlogT_L2 : (10 * Real.exp 128) ^ 4 * (L_2 T) ^ (24 : ℝ) ≤ Real.log T) :
    (L_2 T) ^ 4 ≤ min 1 (min (min (c_β / (3 * r)) (1 / (6 * M_w + 2 * C_const + 1)))
      (min (ε / 96) (min (ε / (640 * (20 * (k ^ 2 + k + 10) * M_w + 3)))
        (1 / (204000 * k * C₂))))) * (Real.log T) ^ (1 / 4 : ℝ) := by
  have hk0 : 0 < k := by linarith
  have hL3_pos : 0 < L_3 T := by linarith
  have hL4_le_L3 : L_4 T ≤ L_3 T := by unfold L_4; linarith [Real.log_le_sub_one_of_pos hL3_pos]
  have hL3_pow_mono : ∀ a : ℝ, 0 ≤ a → a ≤ 100 → (L_3 T) ^ a ≤ (L_3 T) ^ (100 : ℝ) := fun a _ ha =>
    Real.rpow_le_rpow_of_exponent_le (by linarith) ha
  have hL1 : L_3 T ≤ (L_3 T) ^ (100 : ℝ) := (Real.rpow_one (L_3 T)).symm.le.trans (hL3_pow_mono 1 zero_le_one (by norm_num))
  have hL2_pos : 0 < L_2 T := lt_of_lt_of_le (by positivity) hL2_dom
  have hL2_ge1 : (1 : ℝ) ≤ L_2 T := by
    have : 1024 * 100 ≤ (C_L2 + 1) * (L_3 T) ^ (100 : ℝ) := mul_le_mul (by linarith) (hL3_100.trans hL1) (by norm_num) (by linarith)
    linarith
  have hC_L2_mul : ∀ {x : ℝ}, x ≤ C_L2 * (L_3 T) ^ (100 : ℝ) → x ≤ L_2 T := fun hx =>
    hx.trans ((mul_le_mul_of_nonneg_right (by linarith : C_L2 ≤ C_L2 + 1) (by positivity)).trans hL2_dom)
  have hL3_le_L2 : L_3 T ≤ L_2 T := hC_L2_mul (hL1.trans (le_mul_of_one_le_left (by positivity) (by linarith)))
  have hL2_sq_ge : L_2 T ≤ (L_2 T) ^ 2 := by rw [sq]; exact le_mul_of_one_le_right hL2_pos.le hL2_ge1
  have he128 : (1 : ℝ) ≤ Real.exp 128 := Real.one_le_exp (by norm_num)
  have hL2_6 : (10 * Real.exp 128) * (L_2 T) ^ 6 ≤ (Real.log T) ^ (1 / 4 : ℝ) := by
    have h1 := Real.rpow_le_rpow (by positivity) hlogT_L2 (show (0 : ℝ) ≤ 1 / 4 by norm_num)
    rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast (10 * Real.exp 128) 4,
      ← Real.rpow_mul (by positivity), ← Real.rpow_mul hL2_pos.le] at h1
    norm_num at h1; exact h1
  have h1_cpos : 1 / ((10 * Real.exp 128) * (L_2 T) ^ 2) ≤
      min 1 (min (min (c_β / (3 * r)) (1 / (6 * M_w + 2 * C_const + 1)))
        (min (ε / 96) (min (ε / (640 * (20 * (k ^ 2 + k + 10) * M_w + 3))) (1 / (204000 * k * C₂))))) := by
    refine le_min ?_ (le_min (le_min ?_ ?_) (le_min ?_ (le_min ?_ ?_)))
    · rw [div_le_one (by positivity)]
      have := mul_le_mul (by linarith : (10 : ℝ) ≤ 10 * Real.exp 128) (one_le_pow₀ (n := 2) hL2_ge1) zero_le_one (by positivity); linarith
    · have hc_inv : c_β⁻¹ ≤ Real.exp 128 * (L_3 T) ^ (64 : ℝ) := by
        rw [hc_def, ← Real.exp_neg, neg_neg, Real.exp_add, mul_comm (Real.exp (128 * k * C₂))]
        refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
        calc Real.exp (128 * k * C₂) ≤ Real.exp (64 * L_4 T) := Real.exp_le_exp.mpr (by linarith)
          _ = (L_3 T) ^ (64 : ℝ) := by unfold L_4; rw [Real.rpow_def_of_pos hL3_pos, mul_comm]
      have hpow : (L_3 T) ^ (64 : ℝ) ≤ (L_2 T) ^ 2 :=
        (hL3_pow_mono 64 (by norm_num) (by norm_num)).trans ((hC_L2_mul (le_mul_of_one_le_left (by positivity) (by linarith))).trans hL2_sq_ge)
      have h6 : 3 * r * c_β⁻¹ ≤ (10 * Real.exp 128) * (L_2 T) ^ 2 := by
        have hm1 := mul_le_mul (by linarith : 3 * r ≤ 6) hc_inv (by rw [hc_def]; positivity) (by norm_num)
        have hm2 := mul_le_mul_of_nonneg_left hpow (show 0 ≤ 6 * Real.exp 128 by positivity)
        have : 0 ≤ Real.exp 128 * (L_2 T) ^ 2 := by positivity
        linarith
      rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
      have hcpos0 : 0 < c_β := by rw [hc_def]; exact Real.exp_pos _
      have hm := mul_le_mul_of_nonneg_right h6 hcpos0.le
      rw [mul_assoc, inv_mul_cancel₀ hcpos0.ne', mul_one, mul_comm (10 * Real.exp 128 * (L_2 T) ^ 2)] at hm
      exact hm
    · refine one_div_le_one_div_of_le (by rw [hMw_def, hCc_def]; linarith) ?_
      have h1 : 6 * M_w + 2 * C_const + 1 ≤ (6 * 12 + 2 * (6 + C_P) + 1) * L_3 T := by
        rw [hMw_def, hCc_def]; have : C_P ≤ C_P * L_3 T := le_mul_of_one_le_right hCP.le (by linarith); linarith
      have hC : 6 * 12 + 2 * (6 + C_P) + 1 ≤ C_L2 := by
        have : 0 ≤ 2 * 144 * Real.exp 128 + 204000 * k + 640 * (20 * (k ^ 2 + k + 10) * 12 + 3) +
          128 * (768 * (2 * k + 1)) ^ 2 * k ^ 3 * Real.exp 40 + 100 := by positivity
        linarith
      have h2 : 6 * M_w + 2 * C_const + 1 ≤ L_2 T := h1.trans (hC_L2_mul (mul_le_mul hC hL1 hL3_pos.le (by linarith)))
      exact h2.trans (hL2_sq_ge.trans (le_mul_of_one_le_left (sq_nonneg _) (by linarith)))
    · rw [div_le_div_iff₀ (by positivity) (by norm_num), one_mul]
      rw [show ε * (10 * Real.exp 128 * (L_2 T) ^ 2) = (10 * Real.exp 128 * (L_2 T) ^ 2) / (4 * k * C₂) by rw [hε_def]; ring]
      rw [le_div_iff₀ (by positivity)]
      have h1 : 96 * (4 * k * C₂) ≤ 192 * L_2 T := by linarith [h2kC2_le, hL4_le_L3, hL3_le_L2]
      have h100 : (192 : ℝ) ≤ 10 * Real.exp 128 := by
        have := pow_le_pow_left₀ (by norm_num) (show (2 : ℝ) ≤ Real.exp 1 by linarith [Real.exp_one_gt_d9]) 128
        rw [← Real.exp_nat_mul] at this; norm_num at this
        have h20 : (20 : ℝ) ≤ (2 : ℝ) ^ (128 : ℕ) := (by norm_num : (20 : ℝ) ≤ (2 : ℝ) ^ (5 : ℕ)).trans (pow_le_pow_right₀ (by norm_num) (by norm_num))
        linarith
      exact h1.trans (mul_le_mul h100 hL2_sq_ge hL2_pos.le (by positivity))
    · have hMw0 : 0 ≤ M_w := by rw [hMw_def]; linarith
      rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
      have h1 : 640 * (20 * (k ^ 2 + k + 10) * M_w + 3) ≤ 640 * (20 * (k ^ 2 + k + 10) * 12 + 3) * L_3 T := by
        have hm1 : 20 * (k ^ 2 + k + 10) * M_w ≤ 20 * (k ^ 2 + k + 10) * (12 * L_3 T) := mul_le_mul_of_nonneg_left hMw_le (by positivity)
        linarith
      have hC : 640 * (20 * (k ^ 2 + k + 10) * 12 + 3) ≤ C_L2 := by
        have : 0 ≤ 2 * 144 * Real.exp 128 + 204000 * k + (6 * 12 + 2 * (6 + C_P) + 1) +
          128 * (768 * (2 * k + 1)) ^ 2 * k ^ 3 * Real.exp 40 + 100 := by positivity
        linarith
      have h2 : 640 * (20 * (k ^ 2 + k + 10) * M_w + 3) ≤ L_2 T := h1.trans (hC_L2_mul (mul_le_mul hC hL1 hL3_pos.le (by linarith)))
      have h3 : 4 * k * C₂ ≤ 2 * L_2 T := by linarith [h2kC2_le, hL4_le_L3, hL3_le_L2]
      rw [show ε * (10 * Real.exp 128 * (L_2 T) ^ 2) = (10 * Real.exp 128 * (L_2 T) ^ 2) / (4 * k * C₂) by rw [hε_def]; ring]
      rw [le_div_iff₀ (by positivity)]
      have h4 := mul_le_mul h2 h3 (by positivity) hL2_pos.le
      have h5 : L_2 T * (2 * L_2 T) ≤ 10 * Real.exp 128 * (L_2 T) ^ 2 := by
        have := mul_le_mul_of_nonneg_right (by linarith : (2 : ℝ) ≤ 10 * Real.exp 128) (sq_nonneg (L_2 T)); linarith
      exact h4.trans h5
    · refine one_div_le_one_div_of_le (by positivity) ?_
      have hC : 204000 * k ≤ C_L2 := by
        have : 0 ≤ 2 * 144 * Real.exp 128 + 640 * (20 * (k ^ 2 + k + 10) * 12 + 3) +
          (6 * 12 + 2 * (6 + C_P) + 1) + 128 * (768 * (2 * k + 1)) ^ 2 * k ^ 3 * Real.exp 40 + 100 := by positivity
        linarith
      have h1 : 204000 * k * C₂ ≤ L_2 T := hC_L2_mul (mul_le_mul hC (hC2_le_L3.trans hL1) (by linarith) (by linarith))
      exact h1.trans (hL2_sq_ge.trans (le_mul_of_one_le_left (sq_nonneg _) (by linarith)))
  calc (L_2 T) ^ 4 = (1 / ((10 * Real.exp 128) * (L_2 T) ^ 2)) * ((10 * Real.exp 128) * (L_2 T) ^ 6) := by
        field_simp [hL2_pos.ne', (Real.exp_pos 128).ne']
    _ ≤ _ := mul_le_mul h1_cpos hL2_6 (by positivity) (le_trans (by positivity) h1_cpos)

private lemma shaved_growing_side_conditions {k C_P C₁ C_L2 T : ℝ} (hk : 1 < k) (hCP : 0 < C_P)
    (hT1000 : 1000 ≤ T) (hC1_ge_thr : shC1Threshold ≤ C₁) (hC1_le_L3' : C₁ ≤ L_3 T)
    (hlogC1_le : Real.log C₁ ≤ (1 / (2 * k)) * L_4 T)
    (hL4_10 : 10 ≤ L_4 T) (hL3_100 : 100 ≤ L_3 T)
    (hm0_L4 : ((2 ^ sqStart (3 * k) : ℕ) : ℝ) ≤ L_4 T) (hCc_L4 : 4 * (3 * C_P + 2) ≤ L_4 T)
    (hCL2_def : C_L2 = max 1024 (max ((41 * (k ^ 2 + k + 10) * (12 ^ 3)) ^ 5)
      (max (4 / Real.pi) (max ((384 * (2 * k + 1) * 4 * k) ^ 2)
        (max (24000000 * k ^ 2) (2 * 144 * Real.exp 128 + 204000 * k + 640 * (20 * (k ^ 2 + k + 10) * 12 + 3) +
          (6 * 12 + 2 * (6 + C_P) + 1) + 128 * (768 * (2 * k + 1)) ^ 2 * k ^ 3 * Real.exp 40 + 100))))))
    (hL2_dom : (C_L2 + 1) * (L_3 T) ^ (100 : ℝ) ≤ L_2 T)
    (hlogT_L2 : (10 * Real.exp 128) ^ 4 * (L_2 T) ^ (24 : ℝ) ≤ Real.log T)
    (hL_ratio : (2 / 3 : ℝ) * Real.log T ≤ L_T T) :
    let lam := lamOpt C₁
    let C₂ := C2Opt C₁
    let M_w := 11 + Z_lam lam
    let C_const := 6 * Z_lam lam + C_P
    let r := 1 + 1 / (2 * k * C₂)
    let ε := 1 / (4 * k * C₂)
    let A_step := 2 * Real.sqrt (r - 1) * Real.exp (k * C₂ + 20)
    let β_K := (ε * (r - 1) / (768 * (2 * k + 1) * A_step)) ^ 2
    let c_β := Real.exp (-(128 * k * C₂ + 128))
    (max 1024 ((41 * (k ^ 2 + k + 10) * M_w ^ 3) ^ 5) ≤ L_2 T) ∧
    (max (4 / lam) (max (32 / (r - 1)) (6 * (10 + 2 * Z_lam lam))) ≤ L_2 T) ∧
    (max ((2 ^ sqStart (3 * k) : ℕ) : ℝ) (max (4 * (C_const + 1))
      (max ((384 * (2 * k + 1) / ε) ^ 2)
        (max (24000000 * k ^ 2 * C₂ ^ 2) (2 * M_w ^ 2 * Real.exp (96 * k * C₂ + 64 * C₂))))) ≤ L_2 T) ∧
    ((L_2 T) ^ 2 / L_T T ≤ β_K) ∧
    ((L_2 T) ^ 4 ≤ min 1 (min (min (c_β / (3 * r)) (1 / (6 * M_w + 2 * C_const + 1)))
      (min (ε / 96) (min (ε / (640 * (20 * (k ^ 2 + k + 10) * M_w + 3)))
        (1 / (204000 * k * C₂))))) * (Real.log T) ^ (1 / 4 : ℝ)) := by
  intro lam C₂ M_w C_const r ε A_step β_K c_β
  have hk0 : 0 < k := by linarith
  have hC1_pos : 0 < C₁ := lt_of_lt_of_le (Real.exp_pos 102) hC1_ge_thr
  have hL3_pos : 0 < L_3 T := by linarith
  have hL4_pos : 0 < L_4 T := by linarith
  have hL4_le_L3 : L_4 T ≤ L_3 T := by unfold L_4; linarith [Real.log_le_sub_one_of_pos hL3_pos]
  obtain ⟨hlam_ge, _hlam4, hC2_100, hC2_log⟩ := sh_opt_lambda_C2_bounds hC1_ge_thr
  have hC2_le_L4 : C₂ ≤ (1 / (2 * k)) * L_4 T := hC2_log.trans hlogC1_le
  have h2kC2_le : 2 * k * C₂ ≤ L_4 T := by
    have := mul_le_mul_of_nonneg_left hC2_le_L4 (show 0 ≤ 2 * k by positivity)
    rwa [← mul_assoc, mul_one_div_cancel (by positivity : 2 * k ≠ 0), one_mul] at this
  have hC2_le_L3 : C₂ ≤ L_3 T := hC2_le_L4.trans (by
    have h1 : (1 / (2 * k)) * L_4 T ≤ 1 * L_4 T := mul_le_mul_of_nonneg_right ((div_le_one (by positivity)).mpr (by linarith)) hL4_pos.le
    linarith)
  have hlam0 : 0 < lam := lamOpt_pos hC1_pos
  have hZ_nn : 0 ≤ Z_lam lam := Z_lam_nonneg hlam0
  have hZ_le : Z_lam lam ≤ C₂ := by
    have h := C2OptLam_eq_Z_lam C₁ hlam0; change C₂ = C₁ / (2 * Real.pi) * lam + Z_lam lam at h
    have : 0 ≤ C₁ / (2 * Real.pi) * lam := by positivity
    linarith
  have hMw_le : M_w ≤ 12 * L_3 T := by dsimp only [M_w]; linarith
  have hr_def : r = 1 + 1 / (2 * k * C₂) := rfl
  have hε_def : ε = 1 / (4 * k * C₂) := rfl
  have hA_def : A_step = 2 * Real.sqrt (r - 1) * Real.exp (k * C₂ + 20) := rfl
  have hβ_def : β_K = (ε * (r - 1) / (768 * (2 * k + 1) * A_step)) ^ 2 := rfl
  have hc_def : c_β = Real.exp (-(128 * k * C₂ + 128)) := rfl
  clear_value r ε A_step β_K c_β
  obtain ⟨hε0, _, hr1, hr2, _, hβK0, hβK_inv, _, _, _, _, _, _, _⟩ :=
    sh_params_bounds hk hC2_100 hr_def hε_def hA_def hβ_def
  have hCL2_1024 : (1024 : ℝ) ≤ C_L2 := by rw [hCL2_def]; exact le_max_left _ _
  have hCL2_a : (41 * (k ^ 2 + k + 10) * (12 ^ 3)) ^ 5 ≤ C_L2 := by rw [hCL2_def]; exact le_trans (le_max_left _ _) (le_max_right _ _)
  have hCL2_b1 : 4 / Real.pi ≤ C_L2 := by rw [hCL2_def]; exact le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
  have hCL2_c3 : (384 * (2 * k + 1) * 4 * k) ^ 2 ≤ C_L2 := by
    rw [hCL2_def]; exact le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
  have hCL2_c4 : 24000000 * k ^ 2 ≤ C_L2 := by
    rw [hCL2_def]; exact le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))
  have hCL2_last : 2 * 144 * Real.exp 128 + 204000 * k + 640 * (20 * (k ^ 2 + k + 10) * 12 + 3) +
      (6 * 12 + 2 * (6 + C_P) + 1) + 128 * (768 * (2 * k + 1)) ^ 2 * k ^ 3 * Real.exp 40 + 100 ≤ C_L2 := by
    rw [hCL2_def]; exact le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))
  have hL3_pow_mono : ∀ a : ℝ, 0 ≤ a → a ≤ 100 → (L_3 T) ^ a ≤ (L_3 T) ^ (100 : ℝ) := fun a _ ha =>
    Real.rpow_le_rpow_of_exponent_le (by linarith) ha
  have hL1 : L_3 T ≤ (L_3 T) ^ (100 : ℝ) := (Real.rpow_one (L_3 T)).symm.le.trans (hL3_pow_mono 1 zero_le_one (by norm_num))
  have hL3_100_ge : (100 : ℝ) ≤ (L_3 T) ^ (100 : ℝ) := hL3_100.trans hL1
  have hL2_pos : 0 < L_2 T := lt_of_lt_of_le (by positivity) hL2_dom
  have hL2_ge1 : (1 : ℝ) ≤ L_2 T := by
    have : 1024 * 100 ≤ (C_L2 + 1) * (L_3 T) ^ (100 : ℝ) := mul_le_mul (by linarith) hL3_100_ge (by norm_num) (by linarith)
    linarith
  have hC_L2_mul : ∀ {x : ℝ}, x ≤ C_L2 * (L_3 T) ^ (100 : ℝ) → x ≤ L_2 T := fun hx =>
    hx.trans ((mul_le_mul_of_nonneg_right (by linarith : C_L2 ≤ C_L2 + 1) (by positivity)).trans hL2_dom)
  have hL3_le_L2 : L_3 T ≤ L_2 T := hC_L2_mul (hL1.trans (le_mul_of_one_le_left (by positivity) (by linarith)))
  have hC_a : max 1024 ((41 * (k ^ 2 + k + 10) * M_w ^ 3) ^ 5) ≤ L_2 T := by
    refine max_le (hC_L2_mul (hCL2_1024.trans (le_mul_of_one_le_right (by linarith) (by linarith)))) ?_
    have hMw3 : M_w ^ 3 ≤ 12 ^ 3 * (L_3 T) ^ 3 := (pow_le_pow_left₀ (by dsimp only [M_w]; linarith) hMw_le 3).trans_eq (by ring)
    have hle : 41 * (k ^ 2 + k + 10) * M_w ^ 3 ≤ (41 * (k ^ 2 + k + 10) * 12 ^ 3) * (L_3 T) ^ 3 := by
      have := mul_le_mul_of_nonneg_left hMw3 (show 0 ≤ 41 * (k ^ 2 + k + 10) by positivity); linarith
    have h1 : (41 * (k ^ 2 + k + 10) * M_w ^ 3) ^ 5 ≤ (41 * (k ^ 2 + k + 10) * 12 ^ 3) ^ 5 * (L_3 T) ^ (15 : ℝ) := by
      calc _ ≤ ((41 * (k ^ 2 + k + 10) * 12 ^ 3) * (L_3 T) ^ 3) ^ 5 := pow_le_pow_left₀ (by dsimp only [M_w]; positivity) hle 5
        _ = (41 * (k ^ 2 + k + 10) * 12 ^ 3) ^ 5 * (L_3 T) ^ (15 : ℝ) := by rw [mul_pow, ← pow_mul, ← Real.rpow_natCast]; norm_num
    exact hC_L2_mul (h1.trans (mul_le_mul hCL2_a (hL3_pow_mono 15 (by norm_num) (by norm_num)) (by positivity) (by linarith)))
  have hC_b : max (4 / lam) (max (32 / (r - 1)) (6 * (10 + 2 * Z_lam lam))) ≤ L_2 T := by
    refine max_le ?_ (max_le ?_ ?_)
    · have h1 : 4 / lam ≤ (4 / Real.pi) * L_3 T := by
        have := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 4) (by positivity) hlam_ge
        rw [div_div_eq_mul_div, mul_div_right_comm] at this
        exact this.trans (mul_le_mul_of_nonneg_left hC1_le_L3' (by positivity))
      exact hC_L2_mul (h1.trans (mul_le_mul hCL2_b1 hL1 hL3_pos.le (by linarith)))
    · have h1 : 32 / (r - 1) = 32 * (2 * k * C₂) := by rw [hr_def, add_sub_cancel_left, one_div, div_inv_eq_mul]
      rw [h1]; have : 32 * (2 * k * C₂) ≤ 32 * L_4 T := by linarith
      exact hC_L2_mul (this.trans ((mul_le_mul_of_nonneg_left (hL4_le_L3.trans hL1) (by norm_num)).trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))))
    · have h1 : 6 * (10 + 2 * Z_lam lam) ≤ 72 * L_3 T := by linarith
      exact hC_L2_mul (h1.trans (mul_le_mul (by linarith) hL1 hL3_pos.le (by linarith)))
  have hC_c : max ((2 ^ sqStart (3 * k) : ℕ) : ℝ) (max (4 * (C_const + 1))
      (max ((384 * (2 * k + 1) / ε) ^ 2)
        (max (24000000 * k ^ 2 * C₂ ^ 2) (2 * M_w ^ 2 * Real.exp (96 * k * C₂ + 64 * C₂))))) ≤ L_2 T := by
    have hC2_2 : C₂ ^ 2 ≤ (L_3 T) ^ (100 : ℝ) :=
      (pow_le_pow_left₀ (by linarith) hC2_le_L3 2).trans (by rw [← Real.rpow_natCast]; exact hL3_pow_mono 2 (by norm_num) (by norm_num))
    refine max_le (hm0_L4.trans (hL4_le_L3.trans hL3_le_L2)) (max_le ?_ (max_le ?_ (max_le ?_ ?_)))
    · have h2 : 4 * (C_const + 1) ≤ 25 * L_3 T := by dsimp only [C_const]; linarith
      exact hC_L2_mul (h2.trans (mul_le_mul (by linarith) hL1 hL3_pos.le (by linarith)))
    · have h1 : (384 * (2 * k + 1) / ε) ^ 2 = (384 * (2 * k + 1) * 4 * k) ^ 2 * C₂ ^ 2 := by
        rw [hε_def, one_div, div_inv_eq_mul]; ring
      rw [h1]; exact hC_L2_mul (mul_le_mul hCL2_c3 hC2_2 (sq_nonneg _) (by linarith))
    · exact hC_L2_mul (mul_le_mul hCL2_c4 hC2_2 (sq_nonneg _) (by linarith))
    · have hexp_bd : Real.exp (96 * k * C₂ + 64 * C₂) ≤ (L_3 T) ^ (80 : ℝ) := by
        have h1 : 96 * k * C₂ + 64 * C₂ ≤ 80 * L_4 T := by
          have : 64 * C₂ ≤ 64 * (k * C₂) := mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (by linarith) hk.le) (by norm_num)
          linarith
        calc _ ≤ Real.exp (80 * L_4 T) := Real.exp_le_exp.mpr h1
          _ = (L_3 T) ^ (80 : ℝ) := by unfold L_4; rw [Real.rpow_def_of_pos hL3_pos, mul_comm]
      have hMw2 : 2 * M_w ^ 2 ≤ 288 * (L_3 T) ^ (2 : ℝ) := by
        have h1 := pow_le_pow_left₀ (by dsimp only [M_w]; linarith) hMw_le 2
        rw [mul_pow, ← Real.rpow_natCast] at h1; norm_num at h1 ⊢; linarith
      have hprod : 2 * M_w ^ 2 * Real.exp (96 * k * C₂ + 64 * C₂) ≤ 288 * (L_3 T) ^ (82 : ℝ) := by
        calc _ ≤ (288 * (L_3 T) ^ (2 : ℝ)) * (L_3 T) ^ (80 : ℝ) := mul_le_mul hMw2 hexp_bd (Real.exp_pos _).le (by positivity)
          _ = 288 * (L_3 T) ^ (82 : ℝ) := by rw [mul_assoc, ← Real.rpow_add hL3_pos]; norm_num
      exact hC_L2_mul (hprod.trans (mul_le_mul (by linarith) (hL3_pow_mono 82 (by norm_num) (by norm_num)) (by positivity) (by linarith)))
  have hβK_inv_le : β_K⁻¹ ≤ L_2 T := by
    rw [hβK_inv, Real.exp_add]
    have hexp2k : Real.exp (2 * k * C₂) ≤ L_3 T := (Real.exp_le_exp.mpr h2kC2_le).trans_eq (Real.exp_log hL3_pos)
    have hC2_3 : C₂ ^ 3 ≤ (L_3 T) ^ 3 := pow_le_pow_left₀ (by linarith) hC2_le_L3 3
    have hK_le : 128 * (768 * (2 * k + 1)) ^ 2 * k ^ 3 * Real.exp 40 ≤ C_L2 := by
      have : 0 ≤ 2 * 144 * Real.exp 128 + 204000 * k + 640 * (20 * (k ^ 2 + k + 10) * 12 + 3) +
        (6 * 12 + 2 * (6 + C_P) + 1) + 100 := by positivity
      linarith
    have hprod : C₂ ^ 3 * Real.exp (2 * k * C₂) ≤ (L_3 T) ^ (100 : ℝ) := by
      calc _ ≤ (L_3 T) ^ 3 * L_3 T := mul_le_mul hC2_3 hexp2k (Real.exp_pos _).le (by positivity)
        _ = (L_3 T) ^ (4 : ℝ) := by rw [← pow_succ, ← Real.rpow_natCast]; norm_num
        _ ≤ (L_3 T) ^ (100 : ℝ) := hL3_pow_mono 4 (by norm_num) (by norm_num)
    rw [show 128 * (768 * (2 * k + 1)) ^ 2 * k ^ 3 * C₂ ^ 3 * (Real.exp (2 * k * C₂) * Real.exp 40) =
      (128 * (768 * (2 * k + 1)) ^ 2 * k ^ 3 * Real.exp 40) * (C₂ ^ 3 * Real.exp (2 * k * C₂)) by ring]
    exact hC_L2_mul (mul_le_mul hK_le hprod (by positivity) (by linarith))
  have hβK_lo : (L_2 T) ^ 2 / L_T T ≤ β_K := by
    have hLT : 0 < L_T T := L_T_pos (by linarith [Real.pi_lt_four])
    have h1 : (L_2 T) ^ 3 ≤ L_T T := by
      have h3 : (L_2 T) ^ (3 : ℝ) ≤ (L_2 T) ^ (24 : ℝ) := Real.rpow_le_rpow_of_exponent_le hL2_ge1 (by norm_num)
      have h4 : (2 : ℝ) ≤ (2 / 3 : ℝ) * (10 * Real.exp 128) ^ 4 := by
        have he : (1 : ℝ) ≤ Real.exp 128 := Real.one_le_exp (by norm_num)
        have hpow := pow_le_pow_left₀ (by norm_num) (show (10 : ℝ) ≤ 10 * Real.exp 128 by linarith) 4
        norm_num at hpow; linarith
      have h2 : (L_2 T) ^ (3 : ℝ) ≤ (2 / 3 : ℝ) * ((10 * Real.exp 128) ^ 4 * (L_2 T) ^ (24 : ℝ)) := by
        have hm := mul_le_mul h4 h3 (by positivity) (by positivity)
        have hpos3 : 0 ≤ (L_2 T) ^ (3 : ℝ) := by positivity
        linarith
      rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at h2
      linarith
    have h2 : (L_2 T) ^ 2 * β_K⁻¹ ≤ L_T T := (mul_le_mul_of_nonneg_left hβK_inv_le (sq_nonneg _)).trans (by rw [← pow_succ]; exact h1)
    rw [div_le_iff₀ hLT]
    have h3 := mul_le_mul_of_nonneg_right h2 hβK0.le
    rw [mul_assoc, inv_mul_cancel₀ hβK0.ne', mul_one, mul_comm] at h3; exact h3
  have hL2_pow4 := shaved_growing_L2_pow4 hk hCP hC2_100 hL3_100 hL4_10 h2kC2_le hC2_le_L3 hZ_nn hZ_le
    rfl rfl hMw_le hr1 hr2 hε_def hc_def hCL2_1024 hCL2_last hL2_dom hlogT_L2
  exact ⟨hC_a, hC_b, hC_c, hβK_lo, hL2_pow4⟩

/-- **Growing-`C₁(T)` Polylog Ceiling Theorem (`shaved_growing_C1_polylog_ceiling`):**
For every `k > 1`, `C₀ ≥ 2`, `δ > 0`, under `RiemannHypothesis`, there exist `c_cap > 0` and
`T₀ ≥ 1000` such that for all `T ≥ T₀`, with `C₁(T) = c_cap * (L_3 T)^{1/(2k)} * (L_4 T)^{-2/k}`:
1. `shC1Threshold ≤ C₁(T)` (genuinely growing `C₁(T) → ∞` lifting `v1 optimal-lambda`'s `L_4^{-4/k}` to `L_4^{-2/k}`!);
2. `J_neg_subset k T (B_L T C₀ (C₁ T)) ≤ C₀ ^ k * (L_2 T) ^ δ * T * (L_T T) ^ ((k - 1) ^ 2)`. -/
theorem shaved_growing_C1_polylog_ceiling {k C₀ δ : ℝ} (hRH : RiemannHypothesis)
    (hk : 1 < k) (hC₀ : 2 ≤ C₀) (hδ : 0 < δ) :
    ∃ c_cap T₀ : ℝ, 0 < c_cap ∧ 1000 ≤ T₀ ∧
      ∀ T : ℝ, T₀ ≤ T →
        shC1Threshold ≤ shavedC1Grow k c_cap T ∧
        J_neg_subset k T (B_L T C₀ (shavedC1Grow k c_cap T)) ≤
          C₀ ^ k * (L_2 T) ^ δ * T * (L_T T) ^ ((k - 1) ^ 2) := by
  obtain ⟨C_bfm, C_P, T_bfm, hCbfm, hCP, hTbfm, hatT⟩ := shaved_harper_B_L_at_T
  set K₀_raw : ℝ := (2 * Real.pi * Real.exp (1 - Real.pi)) ^ (2 * k) *
    (56 * C_bfm * Real.exp (2 * k * ((sqStart (3 * k) : ℝ) + 80) + 2))
  set A_big : ℝ := 256 * (768 * (2 * k + 1)) ^ 2 * k ^ 4 * Real.exp 40 +
    4 * (768 * (2 * k + 1)) ^ 2 * k ^ 3 * Real.exp 40 + 2 * k * (6 + C_P) + 64 * k ^ 2
  have hK0_pos : 0 < K₀_raw := by positivity
  have hAbig_pos : 0 < A_big := by positivity
  set c_cap : ℝ := min 1 ((δ / (2 * A_big)) ^ (1 / (2 * k)))
  have hc_pos : 0 < c_cap := lt_min zero_lt_one (Real.rpow_pos_of_pos (by positivity) _)
  have hc_le1 : c_cap ≤ 1 := min_le_left _ _
  have hc_pow : A_big * c_cap ^ (2 * k) ≤ δ / 2 := by
    have h1 : c_cap ^ (2 * k) ≤ ((δ / (2 * A_big)) ^ (1 / (2 * k))) ^ (2 * k) :=
      Real.rpow_le_rpow hc_pos.le (min_le_right _ _) (by positivity)
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel (by positivity : 2 * k ≠ 0), Real.rpow_one] at h1
    have := mul_le_mul_of_nonneg_left h1 hAbig_pos.le
    have hrew : A_big * (δ / (2 * A_big)) = δ / 2 := by field_simp [hAbig_pos.ne']
    linarith
  -- Collect all asymptotic `Eventually` events at `T → ∞`
  have ev_T : ∀ᶠ T : ℝ in atTop, max 1000 T_bfm ≤ T := eventually_ge_atTop _
  have ev_L4 : ∀ᶠ T : ℝ in atTop, max 10 (max ((2 / δ) * max 0 (Real.log K₀_raw) + 1)
      (max ((2 ^ sqStart (3 * k) : ℕ) : ℝ) (4 * (3 * C_P + 2)))) ≤ L_4 T :=
    tendsto_L4_atTop.eventually (eventually_ge_atTop _)
  -- `L_3 T ≥ C * (L_4 T)^a` for `C₁(T) ≥ shC1Threshold`
  have ev_C1_ge : ∀ᶠ T : ℝ in atTop,
      ((shC1Threshold / c_cap) ^ (2 * k)) * (L_4 T) ^ (4 : ℝ) ≤ L_3 T :=
    tendsto_L3_atTop.eventually (eventually_rpow_log_le (a := 4) (by norm_num) _)
  -- `L_2 T ≥ C_poly * (L_3 T)^100` kills every `L_3`/`L_4` polynomial threshold!
  set C_L2 : ℝ := max 1024 (max ((41 * (k ^ 2 + k + 10) * (12 ^ 3)) ^ 5)
    (max (4 / Real.pi) (max ((384 * (2 * k + 1) * 4 * k) ^ 2)
      (max (24000000 * k ^ 2) (2 * 144 * Real.exp 128 + 204000 * k + 640 * (20 * (k ^ 2 + k + 10) * 12 + 3) +
        (6 * 12 + 2 * (6 + C_P) + 1) + 128 * (768 * (2 * k + 1)) ^ 2 * k ^ 3 * Real.exp 40 + 100)))))
  have ev_L3_ge1 : ∀ᶠ T : ℝ in atTop, (100 : ℝ) ≤ L_3 T :=
    tendsto_L3_atTop.eventually (eventually_ge_atTop 100)
  have ev_L2_dom : ∀ᶠ T : ℝ in atTop, (C_L2 + 1) * (L_3 T) ^ (100 : ℝ) ≤ L_2 T :=
    tendsto_L2_atTop.eventually (eventually_rpow_log_le (a := 100) (by norm_num) _)
  -- `(L_2 T)^6 ≤ (Real.log T)^(1/4)` (i.e., `(L_2 T)^24 ≤ Real.log T`)!
  have ev_logT_dom : ∀ᶠ T : ℝ in atTop,
      max (max 12 (2 * ((2 * k) * (Real.log 4 + 4) + 100 * (2 * k) ^ 2 * Real.exp k)))
        ((10 * Real.exp 128) ^ 4 * (L_2 T) ^ (24 : ℝ)) ≤ Real.log T := by
    have h1 := Real.tendsto_log_atTop.eventually
      (eventually_ge_atTop (max 12 (2 * ((2 * k) * (Real.log 4 + 4) + 100 * (2 * k) ^ 2 * Real.exp k))))
    have h2 := Real.tendsto_log_atTop.eventually
      (eventually_rpow_log_le (a := 24) (by norm_num) ((10 * Real.exp 128) ^ 4))
    filter_upwards [h1, h2] with T h1T h2T
    exact max_le h1T h2T
  have ev_L_ratio : ∀ᶠ T : ℝ in atTop, (2 / 3 : ℝ) * Real.log T ≤ L_T T := by
    filter_upwards [eventually_ge_atTop (Real.exp 12)] with T hT
    have hlog : 12 ≤ Real.log T := by have := Real.log_le_log (Real.exp_pos 12) hT; rwa [Real.log_exp] at this
    unfold L_T
    have h2pi : Real.log (2 * Real.pi) ≤ 4 := by
      have h2e : (16 : ℝ) ≤ Real.exp 4 := by
        have := pow_le_pow_left₀ (by norm_num) (show (2 : ℝ) ≤ Real.exp 1 by linarith [Real.exp_one_gt_d9]) 4
        rw [← Real.exp_nat_mul] at this; norm_num at this; exact this
      have : 2 * Real.pi ≤ Real.exp 4 := by linarith [Real.pi_lt_four]
      have := Real.log_le_log (by positivity) this; rwa [Real.log_exp] at this
    rw [Real.log_div (by linarith [Real.exp_pos 12]) (by positivity)]; linarith
  have ev_all := ev_T.and (ev_L4.and (ev_L3_ge1.and (ev_C1_ge.and (ev_L2_dom.and (ev_logT_dom.and ev_L_ratio)))))
  rw [Filter.eventually_atTop] at ev_all
  obtain ⟨T₀, hT₀⟩ := ev_all
  refine ⟨c_cap, max 1000 T₀, hc_pos, le_max_left _ _, fun T hT => ?_⟩
  obtain ⟨hT_bfm_all, hL4_all, hL3_100, hC1_ge_pow, hL2_dom, hlogT_dom, hL_ratio⟩ := hT₀ T (le_trans (le_max_right _ _) hT)
  have hT_bfm : T_bfm ≤ T := le_trans (le_max_right _ _) hT_bfm_all
  have hT1000 : 1000 ≤ T := le_trans (le_max_left _ _) hT_bfm_all
  have hL4_10 : 10 ≤ L_4 T := le_trans (le_max_left _ _) hL4_all
  have hL3_pos : 0 < L_3 T := by linarith
  have hL4_pos : 0 < L_4 T := by linarith
  have hL4_le_L3 : L_4 T ≤ L_3 T := by unfold L_4; linarith [Real.log_le_sub_one_of_pos hL3_pos]
  have hthr_pos : 0 < shC1Threshold := Real.exp_pos 102
  set C₁ := shavedC1Grow k c_cap T
  have hC1_ge_thr : shC1Threshold ≤ C₁ := by
    have hpow := Real.rpow_le_rpow (by positivity) hC1_ge_pow (show 0 ≤ 1 / (2 * k) by positivity)
    rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (by positivity),
      ← Real.rpow_mul hL4_pos.le, mul_one_div_cancel (by positivity : 2 * k ≠ 0), Real.rpow_one] at hpow
    have h4div : (4 : ℝ) * (1 / (2 * k)) = 2 / k := by ring
    rw [h4div] at hpow
    have hmul := mul_le_mul_of_nonneg_left hpow (show 0 ≤ c_cap * (L_4 T) ^ (-(2 / k)) by positivity)
    have hrew1 : c_cap * (L_4 T) ^ (-(2 / k)) * (shC1Threshold / c_cap * (L_4 T) ^ (2 / k)) = shC1Threshold := by
      rw [Real.rpow_neg hL4_pos.le]; field_simp [hc_pos.ne', (Real.rpow_pos_of_pos hL4_pos _).ne']
    have hrew2 : c_cap * (L_4 T) ^ (-(2 / k)) * (L_3 T) ^ (1 / (2 * k)) = C₁ := by dsimp only [C₁, shavedC1Grow]; ring
    linarith
  have hC1_le_L3 : C₁ ≤ (L_3 T) ^ (1 / (2 * k)) := by
    dsimp only [C₁, shavedC1Grow]
    have h1 : (L_4 T) ^ (-(2 / k)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by rw [neg_nonpos]; positivity)
    have h2 : c_cap * (L_3 T) ^ (1 / (2 * k)) ≤ 1 * (L_3 T) ^ (1 / (2 * k)) :=
      mul_le_mul_of_nonneg_right hc_le1 (by positivity)
    calc c_cap * (L_3 T) ^ (1 / (2 * k)) * (L_4 T) ^ (-(2 / k))
        ≤ c_cap * (L_3 T) ^ (1 / (2 * k)) * 1 := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ ≤ (L_3 T) ^ (1 / (2 * k)) := by linarith
  have hC1_pos : 0 < C₁ := lt_of_lt_of_le hthr_pos hC1_ge_thr
  have hC1_le_L3' : C₁ ≤ L_3 T := hC1_le_L3.trans (by
    calc (L_3 T) ^ (1 / (2 * k)) ≤ (L_3 T) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by rw [div_le_one (by positivity)]; linarith)
      _ = L_3 T := Real.rpow_one _)
  have hlogC1_le : Real.log C₁ ≤ (1 / (2 * k)) * L_4 T := by
    have h1 := Real.log_le_log hC1_pos hC1_le_L3
    rw [Real.log_rpow hL3_pos] at h1; exact h1
  have hL2_pos : 0 < L_2 T := lt_of_lt_of_le (by
    have : (1024 : ℝ) ≤ C_L2 := le_max_left _ _
    positivity) hL2_dom
  have hlog_M : max 12 (2 * ((2 * k) * (Real.log 4 + 4) + 100 * (2 * k) ^ 2 * Real.exp k)) ≤ Real.log T :=
    le_trans (le_max_left _ _) hlogT_dom
  obtain ⟨hC_a, hC_b, hC_c, hβK_lo, hL2_pow4⟩ :=
    shaved_growing_side_conditions hk hCP hT1000 hC1_ge_thr hC1_le_L3' hlogC1_le hL4_10 hL3_100
      (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hL4_all)))
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hL4_all)))
      rfl hL2_dom (le_trans (le_max_right _ _) hlogT_dom) hL_ratio
  have hJ := hatT (C₀ := C₀) hRH hk (by linarith) hC1_ge_thr hT_bfm hC_a hC_b hC_c hlog_M hL_ratio hβK_lo hL2_pow4
  -- Collapse `K₀_raw * exp(A_big * C₁^{2k} * (log C₁)^4) ≤ (L_2 T)^δ`!
  have hexp_C1 : A_big * C₁ ^ (2 * k) * (Real.log C₁) ^ 4 ≤ (δ / 2) * L_3 T := by
    have hC1_2k_eq : C₁ ^ (2 * k) = c_cap ^ (2 * k) * L_3 T * (L_4 T) ^ (-(4 : ℝ)) := by
      dsimp only [C₁, shavedC1Grow]
      rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow (by positivity) (by positivity),
        ← Real.rpow_mul hL3_pos.le, ← Real.rpow_mul hL4_pos.le, one_div_mul_cancel (by positivity : 2 * k ≠ 0), Real.rpow_one]
      congr 2; field_simp [(show k ≠ 0 by linarith)]; ring
    have hlog4 : (Real.log C₁) ^ 4 ≤ (L_4 T) ^ (4 : ℝ) := by
      have h1 : Real.log C₁ ≤ L_4 T := hlogC1_le.trans (by
        have := mul_le_mul_of_nonneg_right ((div_le_one (by positivity)).mpr (by linarith : (1 : ℝ) ≤ 2 * k)) hL4_pos.le
        linarith)
      rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      exact pow_le_pow_left₀ (Real.log_nonneg (by unfold shC1Threshold at hC1_ge_thr; linarith [Real.add_one_le_exp (102 : ℝ)])) h1 4
    have hcancel : (L_4 T) ^ (-(4 : ℝ)) * (L_4 T) ^ (4 : ℝ) = 1 := by
      rw [← Real.rpow_add hL4_pos]; norm_num
    calc A_big * C₁ ^ (2 * k) * (Real.log C₁) ^ 4
        ≤ A_big * (c_cap ^ (2 * k) * L_3 T * (L_4 T) ^ (-(4 : ℝ))) * (L_4 T) ^ (4 : ℝ) := by
          rw [hC1_2k_eq]; exact mul_le_mul_of_nonneg_left hlog4 (by positivity)
      _ = (A_big * c_cap ^ (2 * k)) * L_3 T * ((L_4 T) ^ (-(4 : ℝ)) * (L_4 T) ^ (4 : ℝ)) := by ring
      _ = (A_big * c_cap ^ (2 * k)) * L_3 T := by rw [hcancel, mul_one]
      _ ≤ (δ / 2) * L_3 T := mul_le_mul_of_nonneg_right hc_pow hL3_pos.le
  have hK0_le : K₀_raw ≤ Real.exp ((δ / 2) * L_3 T) := by
    have h1 : (2 / δ) * max 0 (Real.log K₀_raw) + 1 ≤ L_4 T := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hL4_all)
    have h2 : Real.log K₀_raw ≤ (δ / 2) * L_3 T := by
      have h3 : max 0 (Real.log K₀_raw) ≤ (δ / 2) * L_4 T := by
        have := mul_le_mul_of_nonneg_left h1 (show 0 ≤ δ / 2 by positivity)
        have hrew : (δ / 2) * ((2 / δ) * max 0 (Real.log K₀_raw) + 1) = max 0 (Real.log K₀_raw) + δ / 2 := by field_simp [hδ.ne']
        linarith
      exact (le_max_right 0 _).trans (h3.trans (mul_le_mul_of_nonneg_left hL4_le_L3 (by positivity)))
    rw [← Real.exp_log hK0_pos]; exact Real.exp_le_exp.mpr h2
  have hcomb : K₀_raw * Real.exp (A_big * C₁ ^ (2 * k) * (Real.log C₁) ^ 4) ≤ (L_2 T) ^ δ := by
    calc K₀_raw * Real.exp (A_big * C₁ ^ (2 * k) * (Real.log C₁) ^ 4)
        ≤ Real.exp ((δ / 2) * L_3 T) * Real.exp ((δ / 2) * L_3 T) :=
          mul_le_mul hK0_le (Real.exp_le_exp.mpr hexp_C1) (Real.exp_pos _).le (Real.exp_pos _).le
      _ = Real.exp (δ * L_3 T) := by rw [← Real.exp_add]; congr 1; ring
      _ = (L_2 T) ^ δ := by unfold L_3; rw [Real.rpow_def_of_pos hL2_pos, mul_comm]
  have hLT : 0 < L_T T := L_T_pos (by linarith [Real.pi_lt_four])
  have hTpos : 0 < T := by linarith
  refine ⟨hC1_ge_thr, hJ.trans ?_⟩
  have hrew : (2 * Real.pi * Real.exp (1 - Real.pi)) ^ (2 * k) * C₀ ^ k *
        (56 * C_bfm * Real.exp (2 * k * ((sqStart (3 * k) : ℝ) + 80) + 2)) *
        Real.exp (A_big * C₁ ^ (2 * k) * (Real.log C₁) ^ 4) * T * (L_T T) ^ ((k - 1) ^ 2) =
      (K₀_raw * Real.exp (A_big * C₁ ^ (2 * k) * (Real.log C₁) ^ 4)) * (C₀ ^ k * T * (L_T T) ^ ((k - 1) ^ 2)) := by
    dsimp only [K₀_raw]; ring
  rw [hrew]
  exact (mul_le_mul_of_nonneg_right hcomb (by positivity)).trans_eq (by ring)

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Non-vacuity witness: `shaved_harper_polylog4_bound` instantiated at `k = 2, C₀ = 2` under RH. -/
example (hRH : RiemannHypothesis) :
    ∃ A_sh : ℝ, 0 < A_sh ∧
      ∀ C₁ : ℝ, 2 ≤ C₁ →
        ∃ T₀ : ℝ, 1000 ≤ T₀ ∧ ∀ T : ℝ, T₀ ≤ T →
          J_neg_subset 2 T (B_L T 2 C₁) ≤
            (2 : ℝ) ^ (2 : ℝ) * Real.exp (A_sh * C₁ ^ (2 * (2 : ℝ)) * (Real.log C₁) ^ 4) *
              T * (L_T T) ^ (((2 : ℝ) - 1) ^ 2) :=
  shaved_harper_polylog4_bound hRH (by norm_num) le_rfl

end MultiscaleBulk.ShavedHarper
