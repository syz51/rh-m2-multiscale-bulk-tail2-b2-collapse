/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import MultiscaleBulk.ShavedHarper.ShavedEvalMaster
import MultiscaleBulk.ShavedHarper.ShavedHarperParams
import MultiscaleBulk.OptLambdaHarper.GenHarperDischarge

/-!
# Shaved Unweighted-Partition Harper — Pointwise-in-`T` Discharge (`ShavedHarperDischarge`)

100% pure-Mathlib (`Bucket B = 0`, zero `sorry`, zero custom axioms) pointwise-in-`(T, C₁)`
discharge of `shaved_harper_J_neg_subset_bound` at `lam = lamOpt C₁`, `C₂ = C2Opt C₁`,
`r = 1 + 1 / (2 k C₂)`, `ε = 1 / (4 k C₂)`, `A_step = 2 √(r - 1) exp(k C₂ + 20)`,
`β_K = (ε (r - 1) / (768 (2 k + 1) A_step))²`, yielding `β_K⁻¹ = const(k) * C₂³ * exp(2 k C₂)`
and `2 k (C₂ / β_K) ≤ const(k) * C₁^{2k} * (log C₁)^4`!

Exposing explicit `L_2 T` / `log T` side-conditions lets `ShavedHarperBulk` prove BOTH
fixed-`C₁` `shaved_harper_polylog4_bound` AND growing-`C₁(T)` `shaved_growing_C1_polylog_ceiling`
(`L_4^{-4/k} → L_4^{-2/k}`) directly on genuine `riemannZeta`!
-/

set_option autoImplicit false

open scoped BigOperators ArithmeticFunction Classical
open Complex Real Finset
open MultiscaleBulk.Bulk
open MultiscaleBulk.OptLambdaHarper
open MultiscaleBulk.OptAux
open HardGapBarrier1
open HardGapBarrier1.HadamardBFH
open HardGapBarrier1.HarperComb
open MicroWindow.SeamC (c_prime P_x Q_sq_x Z_lam Z_lam_nonneg W_delta)

namespace MultiscaleBulk.ShavedHarper

noncomputable section

private lemma log_two_mul_sq_le' {L : ℝ} (hL : 1 ≤ L) : Real.log (2 * L ^ 2) ≤ 3 * L := by
  have hLpos : 0 < L := by linarith
  rw [Real.log_mul (by norm_num) (pow_pos hLpos 2).ne', Real.log_pow]
  have h1 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have h2 : Real.log L ≤ L - 1 := Real.log_le_sub_one_of_pos hLpos
  push_cast; linarith

private lemma sh_L2_head_checks {k C₂ C_const lam r β_K c_β c_pos T : ℝ} {K : ℕ}
    (hk : 1 < k) (hC2 : 100 ≤ C₂) (hlam0 : 0 < lam) (hlam1 : lam ≤ 1) (hZ_nn : 0 ≤ Z_lam lam)
    (hr1 : 1 < r) (hc0 : 0 < c_β) (hc_def : c_β = Real.exp (-(128 * k * C₂ + 128)))
    (hTpos : 0 < T) (hLT : 0 < L_T T) (hLT_le : L_T T ≤ Real.log T)
    (hL2_1024 : 1024 ≤ L_2 T) (hlogT_12 : 12 ≤ Real.log T)
    (hβ0_pos : 0 < genBeta β_K r K 0) (hβ0_cβ : genBeta β_K r K 0 ≤ c_β / (L_2 T) ^ 2)
    (hβ0_invL2 : genBeta β_K r K 0 ≤ 1 / (L_2 T) ^ 2)
    (hβ0_ge : min β_K (c_β / (r * (L_2 T) ^ 2)) ≤ genBeta β_K r K 0)
    (hL_ratio : (2 / 3 : ℝ) * Real.log T ≤ L_T T) (hβK_lo : (L_2 T) ^ 2 / L_T T ≤ β_K)
    (h4lam : 4 / lam ≤ L_2 T) (h32r : 32 / (r - 1) ≤ L_2 T) (h6Z : 6 * (10 + 2 * Z_lam lam) ≤ L_2 T)
    (hm0_raw : ((2 ^ sqStart (3 * k) : ℕ) : ℝ) ≤ L_2 T) (hCc_raw : 4 * (C_const + 1) ≤ L_2 T)
    (hL2_b0 : 24000000 * k ^ 2 * C₂ ^ 2 ≤ L_2 T)
    (hL2_pow4 : (L_2 T) ^ 4 ≤ c_pos * (Real.log T) ^ (1 / 4 : ℝ))
    (hcpos_cβ : c_pos ≤ c_β / (3 * r)) (hcpos_t : c_pos ≤ 1 / (204000 * k * C₂)) :
    genBetaMin lam T ≤ genBeta β_K r K 0 ∧
    Real.exp 4 ≤ T ^ genBetaMin lam T ∧
    32 / Real.log (genCutoff β_K r K T 0) ≤ r - 1 ∧
    2 * (L_2 T) ^ 2 ≤ genCutoff β_K r K T 0 ∧
    (2 * Real.log (2 * (L_2 T) ^ 2) / Real.log (genCutoff β_K r K T 0)) * (10 + 2 * Z_lam lam) ≤ 1 ∧
    ((2 ^ sqStart (3 * k) : ℕ) : ℝ) ≤ 2 * (L_2 T) ^ 2 ∧
    408 * k * C₂ * (L_2 T) ^ 2 ≤ (1 / 500 : ℝ) * Real.log T ∧
    24000000 * k ^ 2 * C₂ ^ 2 * genBeta β_K r K 0 * L_2 T ≤ Real.exp (-(96 * k * C₂ + 64)) ∧
    4 * (L_2 T) ^ 2 ≤ genV0 C₂ β_K r K ∧
    16 * (C_const + 1) ≤ genV0 C₂ β_K r K ∧
    64 * C₂ ≤ genV0 C₂ β_K r K := by
  have hk0 : 0 < k := by linarith
  have hL2_pos : 0 < L_2 T := by linarith
  have hL2_ge1 : (1 : ℝ) ≤ L_2 T := by linarith
  have hL2_sq : L_2 T ≤ (L_2 T) ^ 2 := by rw [sq]; exact le_mul_of_one_le_right hL2_pos.le hL2_ge1
  have hlogT_pos : 0 < Real.log T := by linarith
  have hlogT_rpow_le : (Real.log T) ^ (1 / 4 : ℝ) ≤ Real.log T :=
    (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)).trans_eq (Real.rpow_one _)
  set β0 := genBeta β_K r K 0
  have hL2_sq_le_cβ_LT : (L_2 T) ^ 2 / L_T T ≤ c_β / (r * (L_2 T) ^ 2) := by
    have h1 : (L_2 T) ^ 4 ≤ (c_β / (3 * r)) * Real.log T :=
      hL2_pow4.trans (mul_le_mul hcpos_cβ hlogT_rpow_le (Real.rpow_nonneg hlogT_pos.le _) (by positivity))
    have h2 : (c_β / (3 * r)) * Real.log T ≤ (c_β / (2 * r)) * L_T T := by
      have hrew : (c_β / (3 * r)) * Real.log T = (c_β / (2 * r)) * ((2 / 3 : ℝ) * Real.log T) := by
        rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_eq_div_iff (by positivity) (by positivity)]; ring
      rw [hrew]; exact mul_le_mul_of_nonneg_left hL_ratio (by positivity)
    rw [div_le_div_iff₀ hLT (by positivity)]
    have h3 : r * (L_2 T) ^ 4 ≤ (c_β / 2) * L_T T := by
      have hr0 : r ≠ 0 := by linarith
      have hrew : r * ((c_β / (2 * r)) * L_T T) = (c_β / 2) * L_T T := by
        rw [← mul_assoc, div_eq_mul_inv, mul_inv,
          show r * (c_β * (2⁻¹ * r⁻¹)) = (r * r⁻¹) * (c_β * 2⁻¹) by ring,
          mul_inv_cancel₀ hr0, one_mul, ← div_eq_mul_inv]
      rw [← hrew]; exact mul_le_mul_of_nonneg_left (h1.trans h2) (by linarith)
    have h4 : (L_2 T) ^ 2 * (r * (L_2 T) ^ 2) = r * (L_2 T) ^ 4 := by ring
    have h5 : (c_β / 2) * L_T T ≤ c_β * L_T T := by have := mul_nonneg hc0.le hLT.le; linarith
    linarith
  have hβ0_lb_sq : (L_2 T) ^ 2 / L_T T ≤ β0 := (le_min hβK_lo hL2_sq_le_cβ_LT).trans hβ0_ge
  have hβmin_le : genBetaMin lam T ≤ β0 := by
    have hnum : lam * L_2 T ≤ (L_2 T) ^ 2 := by rw [sq]; exact mul_le_mul_of_nonneg_right (hlam1.trans hL2_ge1) hL2_pos.le
    exact le_trans (div_le_div_of_nonneg_right hnum hLT.le) hβ0_lb_sq
  have hlog_x0_lb : (L_2 T) ^ 2 ≤ Real.log (genCutoff β_K r K T 0) := by
    rw [genCutoff, Real.log_rpow hTpos]
    calc (L_2 T) ^ 2 = ((L_2 T) ^ 2 / L_T T) * L_T T := (div_mul_cancel₀ _ hLT.ne').symm
      _ ≤ β0 * L_T T := mul_le_mul_of_nonneg_right hβ0_lb_sq hLT.le
      _ ≤ β0 * Real.log T := mul_le_mul_of_nonneg_left hLT_le hβ0_pos.le
  have hlog_x0_pos : 0 < Real.log (genCutoff β_K r K T 0) := lt_of_lt_of_le (sq_pos_of_pos hL2_pos) hlog_x0_lb
  have hx_min_e4 : Real.exp 4 ≤ T ^ genBetaMin lam T := by
    rw [Real.rpow_def_of_pos hTpos]; apply Real.exp_le_exp.mpr
    have h1 : 4 ≤ lam * L_2 T := (div_le_iff₀' hlam0).mp h4lam
    have h2 : lam * L_2 T ≤ (lam * L_2 T / L_T T) * Real.log T := by
      calc lam * L_2 T = (lam * L_2 T / L_T T) * L_T T := (div_mul_cancel₀ _ hLT.ne').symm
        _ ≤ _ := mul_le_mul_of_nonneg_left hLT_le (by positivity)
    unfold genBetaMin; linarith
  have hlog_x0 : 32 / Real.log (genCutoff β_K r K T 0) ≤ r - 1 := by
    have h1 : 32 ≤ (r - 1) * L_2 T := (div_le_iff₀' (by linarith)).mp h32r
    rw [div_le_iff₀ hlog_x0_pos]
    exact h1.trans (mul_le_mul_of_nonneg_left (hL2_sq.trans hlog_x0_lb) (by linarith))
  have hlog_2L2 : Real.log (2 * (L_2 T) ^ 2) ≤ 3 * L_2 T := log_two_mul_sq_le' hL2_ge1
  have hx0_sp : 2 * (L_2 T) ^ 2 ≤ genCutoff β_K r K T 0 := by
    have hx0_pos : 0 < genCutoff β_K r K T 0 := Real.rpow_pos_of_pos hTpos _
    rw [← Real.exp_log (mul_pos zero_lt_two (sq_pos_of_pos hL2_pos)), ← Real.exp_log hx0_pos]
    have h3L : 3 * L_2 T ≤ (L_2 T) ^ 2 := by rw [sq]; exact mul_le_mul_of_nonneg_right (by linarith) hL2_pos.le
    exact Real.exp_le_exp.mpr (by linarith)
  have hsmall_sp : (2 * Real.log (2 * (L_2 T) ^ 2) / Real.log (genCutoff β_K r K T 0)) * (10 + 2 * Z_lam lam) ≤ 1 := by
    rw [div_mul_eq_mul_div, div_le_one hlog_x0_pos]
    calc 2 * Real.log (2 * (L_2 T) ^ 2) * (10 + 2 * Z_lam lam)
        ≤ 2 * (3 * L_2 T) * (10 + 2 * Z_lam lam) := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlog_2L2 zero_le_two) (by linarith)
      _ = (6 * (10 + 2 * Z_lam lam)) * L_2 T := by ring
      _ ≤ (L_2 T) ^ 2 := by rw [sq]; exact mul_le_mul_of_nonneg_right h6Z hL2_pos.le
      _ ≤ Real.log (genCutoff β_K r K T 0) := hlog_x0_lb
  have hm0_le : ((2 ^ sqStart (3 * k) : ℕ) : ℝ) ≤ 2 * (L_2 T) ^ 2 := by linarith
  have hTiny_small : 408 * k * C₂ * (L_2 T) ^ 2 ≤ (1 / 500 : ℝ) * Real.log T := by
    have h1 : (L_2 T) ^ 2 ≤ (L_2 T) ^ 4 := pow_le_pow_right₀ hL2_ge1 (by norm_num)
    have h2 : (L_2 T) ^ 4 ≤ (1 / (204000 * k * C₂)) * Real.log T :=
      hL2_pow4.trans (mul_le_mul hcpos_t hlogT_rpow_le (Real.rpow_nonneg hlogT_pos.le _) (by positivity))
    exact (mul_le_mul_of_nonneg_left (h1.trans h2) (show 0 ≤ 408 * k * C₂ by positivity)).trans_eq (by
      rw [← mul_assoc, mul_one_div, show 408 * k * C₂ / (204000 * k * C₂) = 1 / 500 by
        rw [div_eq_div_iff (by positivity) (by norm_num)]; ring])
  have hB0_small : 24000000 * k ^ 2 * C₂ ^ 2 * β0 * L_2 T ≤ Real.exp (-(96 * k * C₂ + 64)) := by
    calc 24000000 * k ^ 2 * C₂ ^ 2 * β0 * L_2 T
        ≤ 24000000 * k ^ 2 * C₂ ^ 2 * (c_β / (L_2 T) ^ 2) * L_2 T :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hβ0_cβ (by positivity)) hL2_pos.le
      _ = (24000000 * k ^ 2 * C₂ ^ 2 / L_2 T) * c_β := by
          rw [show 24000000 * k ^ 2 * C₂ ^ 2 * (c_β / (L_2 T) ^ 2) * L_2 T =
            (24000000 * k ^ 2 * C₂ ^ 2 * L_2 T / (L_2 T) ^ 2) * c_β by ring,
            show 24000000 * k ^ 2 * C₂ ^ 2 * L_2 T / (L_2 T) ^ 2 = 24000000 * k ^ 2 * C₂ ^ 2 / L_2 T by
              rw [div_eq_div_iff (by positivity) hL2_pos.ne']; ring]
      _ ≤ 1 * c_β := mul_le_mul_of_nonneg_right ((div_le_one hL2_pos).mpr hL2_b0) hc0.le
      _ ≤ Real.exp (-(96 * k * C₂ + 64)) := by
          rw [one_mul, hc_def]; apply Real.exp_le_exp.mpr
          have : 0 ≤ k * C₂ := by positivity
          linarith [show 128 * k * C₂ = 128 * (k * C₂) by ring, show 96 * k * C₂ = 96 * (k * C₂) by ring]
  have hV0_ge_4L2sq : 4 * (L_2 T) ^ 2 ≤ genV0 C₂ β_K r K := by
    unfold genV0
    have h1 : 4 * C₂ / (1 / (L_2 T) ^ 2) ≤ 4 * C₂ / β0 := div_le_div_of_nonneg_left (by positivity) hβ0_pos hβ0_invL2
    have h2 : 4 * C₂ / (1 / (L_2 T) ^ 2) = 4 * C₂ * (L_2 T) ^ 2 := by rw [one_div, div_inv_eq_mul]
    have h3 : 4 * (L_2 T) ^ 2 ≤ 4 * C₂ * (L_2 T) ^ 2 := by
      have := mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ C₂ by linarith) (show 0 ≤ 4 * (L_2 T) ^ 2 by positivity); linarith
    linarith
  have hCconst_le : 16 * (C_const + 1) ≤ genV0 C₂ β_K r K := by linarith
  have hV0_64 : 64 * C₂ ≤ genV0 C₂ β_K r K := by
    unfold genV0; rw [le_div_iff₀ hβ0_pos]
    have h1 : β0 ≤ 1 / 16 := hβ0_invL2.trans (div_le_div_of_nonneg_left zero_le_one (by norm_num) (by linarith))
    have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 64 * C₂ by positivity); linarith
  exact ⟨hβmin_le, hx_min_e4, hlog_x0, hx0_sp, hsmall_sp, hm0_le, hTiny_small, hB0_small,
    hV0_ge_4L2sq, hCconst_le, hV0_64⟩

private lemma sh_L2_tail_checks {k C₂ M_w C_const lam ε β_K β0 c_pos T : ℝ} {K : ℕ} {r : ℝ}
    (hk : 1 < k) (hC2 : 100 ≤ C₂) (hMw1 : 1 ≤ M_w) (hCconst : 0 ≤ C_const)
    (hlam0 : 0 < lam) (hlam1 : lam ≤ 1) (hε0 : 0 < ε) (hβK_sq : β_K ≤ 1 / (64 * k ^ 2 * C₂ ^ 2))
    (hTpos : 0 < T) (hLT : 0 < L_T T) (hL2_pos : 0 < L_2 T) (hL2_ge1 : 1 ≤ L_2 T)
    (hlogT_12 : 12 ≤ Real.log T) (hlog_2L2 : Real.log (2 * (L_2 T) ^ 2) ≤ 3 * L_2 T)
    (hβ0_pos : 0 < β0) (hβ0_invL2 : β0 ≤ 1 / (L_2 T) ^ 2) (hV0_ge_4L2sq : 4 * (L_2 T) ^ 2 ≤ genV0 C₂ β_K r K)
    (hL_ratio : (2 / 3 : ℝ) * Real.log T ≤ L_T T)
    (hL2_E : (384 * (2 * k + 1) / ε) ^ 2 ≤ L_2 T)
    (hL2_reg : 2 * M_w ^ 2 * Real.exp (96 * k * C₂ + 64 * C₂) ≤ L_2 T)
    (hlog_M2 : 2 * ((2 * k) * (Real.log 4 + 4) + 100 * (2 * k) ^ 2 * Real.exp k) ≤ Real.log T)
    (hL2_pow4 : (L_2 T) ^ 4 ≤ c_pos * (Real.log T) ^ (1 / 4 : ℝ))
    (hcpos_V : c_pos ≤ 1 / (6 * M_w + 2 * C_const + 1)) (hcpos_s : c_pos ≤ ε / 96)
    (hcpos_b : c_pos ≤ ε / (640 * (20 * (k ^ 2 + k + 10) * M_w + 3))) :
    3 * M_w * (Real.log T) ^ (3 / 4 : ℝ) + C_const ≤ C₂ / genBetaMin lam T ∧
    48 * (2 * k + 1) * β0 ^ (1 / 4 : ℝ) ≤ ε / 8 ∧
    8 * (L_2 T) ^ 2 * Real.log (2 * (L_2 T) ^ 2) ≤ (ε / 4) * Real.log T ∧
    640 * (20 * (k ^ 2 + k + 10) * M_w * L_2 T + L_2 T + 2) ≤ ε * Real.log T ∧
    2 * L_2 T + 4 ≤ (ε / 2) * Real.log T ∧
    (2 * k) * (Real.log (T ^ β_K) + Real.log 4 + 4) + 100 * (2 * k) ^ 2 * Real.exp ((2 * k) / 2) ≤ Real.log T ∧
    8 * M_w ^ 2 * L_2 T / (C₂ * genV0 C₂ β_K r K) ≤ Real.exp (-(96 * k * C₂ + 64 * C₂)) := by
  have hk0 : 0 < k := by linarith
  have hlogT_pos : 0 < Real.log T := by linarith
  have hlogT_rpow_le : (Real.log T) ^ (1 / 4 : ℝ) ≤ Real.log T :=
    (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)).trans_eq (Real.rpow_one _)
  have hL2_le4 : L_2 T ≤ (L_2 T) ^ 4 := by simpa using pow_le_pow_right₀ hL2_ge1 (show 1 ≤ 4 by norm_num)
  have hVmax_big : 3 * M_w * (Real.log T) ^ (3 / 4 : ℝ) + C_const ≤ C₂ / genBetaMin lam T := by
    have hL2_rpow : L_2 T ≤ (1 / (6 * M_w + 2 * C_const + 1)) * (Real.log T) ^ (1 / 4 : ℝ) :=
      hL2_le4.trans (hL2_pow4.trans (mul_le_mul_of_nonneg_right hcpos_V (Real.rpow_nonneg hlogT_pos.le _)))
    have h1 : (6 * M_w + 2 * C_const + 1) * L_2 T ≤ (Real.log T) ^ (1 / 4 : ℝ) := by
      rwa [one_div, inv_mul_eq_div, le_div_iff₀' (by linarith)] at hL2_rpow
    have hlog34_ge1 : (1 : ℝ) ≤ (Real.log T) ^ (3 / 4 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
    have hprod : (Real.log T) ^ (3 / 4 : ℝ) * (Real.log T) ^ (1 / 4 : ℝ) = Real.log T := by rw [← Real.rpow_add hlogT_pos]; norm_num
    have hC_l34 : C_const ≤ C_const * (Real.log T) ^ (3 / 4 : ℝ) := le_mul_of_one_le_right hCconst hlog34_ge1
    have hhalf : (3 * M_w + C_const) * L_2 T ≤ (2 / 3 : ℝ) * (Real.log T) ^ (1 / 4 : ℝ) := by
      have : (3 * M_w + C_const) * L_2 T ≤ (1 / 2 : ℝ) * ((6 * M_w + 2 * C_const + 1) * L_2 T) := by have := hL2_pos.le; linarith
      have : 0 ≤ (Real.log T) ^ (1 / 4 : ℝ) := Real.rpow_nonneg hlogT_pos.le _
      linarith
    unfold genBetaMin; rw [div_div_eq_mul_div, le_div_iff₀ (mul_pos hlam0 hL2_pos)]
    calc (3 * M_w * (Real.log T) ^ (3 / 4 : ℝ) + C_const) * (lam * L_2 T)
        ≤ ((3 * M_w + C_const) * (Real.log T) ^ (3 / 4 : ℝ)) * L_2 T :=
          mul_le_mul (by linarith) (mul_le_of_le_one_left hL2_pos.le hlam1) (by positivity) (by positivity)
      _ = (Real.log T) ^ (3 / 4 : ℝ) * ((3 * M_w + C_const) * L_2 T) := by ring
      _ ≤ (Real.log T) ^ (3 / 4 : ℝ) * ((2 / 3 : ℝ) * (Real.log T) ^ (1 / 4 : ℝ)) := mul_le_mul_of_nonneg_left hhalf (by positivity)
      _ = (2 / 3 : ℝ) * ((Real.log T) ^ (3 / 4 : ℝ) * (Real.log T) ^ (1 / 4 : ℝ)) := by ring
      _ = (2 / 3 : ℝ) * Real.log T := by rw [hprod]
      _ ≤ C₂ * L_T T := hL_ratio.trans (le_mul_of_one_le_left hLT.le (by linarith))
  have hElen0 : 48 * (2 * k + 1) * β0 ^ (1 / 4 : ℝ) ≤ ε / 8 := by
    have hβ0_4 : β0 ^ (1 / 4 : ℝ) ≤ (Real.sqrt (L_2 T))⁻¹ :=
      (by rw [← one_div]; exact Real.rpow_le_rpow hβ0_pos.le hβ0_invL2 (by norm_num) : β0 ^ (1 / 4 : ℝ) ≤ ((L_2 T) ^ 2)⁻¹ ^ (1 / 4 : ℝ)).trans_eq
        (by rw [Real.inv_rpow (sq_nonneg _), ← Real.rpow_natCast (L_2 T) 2, ← Real.rpow_mul hL2_pos.le, Real.sqrt_eq_rpow]; norm_num)
    have hsq_le : 384 * (2 * k + 1) / ε ≤ Real.sqrt (L_2 T) := (Real.le_sqrt (by positivity) hL2_pos.le).mpr hL2_E
    have hinv_le : (Real.sqrt (L_2 T))⁻¹ ≤ ε / (384 * (2 * k + 1)) := by
      rw [inv_eq_one_div, div_le_div_iff₀ (Real.sqrt_pos.mpr hL2_pos) (by positivity), one_mul]
      exact ((div_le_iff₀ hε0).mp hsq_le).trans_eq (mul_comm _ _)
    exact (mul_le_mul_of_nonneg_left (hβ0_4.trans hinv_le) (show 0 ≤ 48 * (2 * k + 1) by positivity)).trans_eq
      (by rw [mul_div_assoc', div_eq_div_iff (by positivity) (by norm_num)]; ring)
  have hSmallLen : 8 * (L_2 T) ^ 2 * Real.log (2 * (L_2 T) ^ 2) ≤ (ε / 4) * Real.log T := by
    have h1 : 8 * (L_2 T) ^ 2 * Real.log (2 * (L_2 T) ^ 2) ≤ 24 * (L_2 T) ^ 4 := by
      have := mul_le_mul_of_nonneg_left hlog_2L2 (show 0 ≤ 8 * (L_2 T) ^ 2 by positivity)
      have h34 : (L_2 T) ^ 3 ≤ (L_2 T) ^ 4 := pow_le_pow_right₀ hL2_ge1 (by norm_num)
      linarith
    have h2 : (L_2 T) ^ 4 ≤ (ε / 96) * Real.log T :=
      hL2_pow4.trans (mul_le_mul hcpos_s hlogT_rpow_le (Real.rpow_nonneg hlogT_pos.le _) (by positivity))
    exact h1.trans ((mul_le_mul_of_nonneg_left h2 (by norm_num)).trans_eq (by ring))
  have hlogT_big : 640 * (20 * (k ^ 2 + k + 10) * M_w * L_2 T + L_2 T + 2) ≤ ε * Real.log T := by
    set D_big : ℝ := 640 * (20 * (k ^ 2 + k + 10) * M_w + 3)
    have hDpos : 0 < D_big := by positivity
    have h2 : (L_2 T) ^ 4 ≤ (ε / D_big) * Real.log T :=
      hL2_pow4.trans (mul_le_mul hcpos_b hlogT_rpow_le (Real.rpow_nonneg hlogT_pos.le _) (by positivity))
    have h1 : 640 * (20 * (k ^ 2 + k + 10) * M_w * L_2 T + L_2 T + 2) ≤ D_big * L_2 T := by dsimp only [D_big]; linarith
    exact (h1.trans (mul_le_mul_of_nonneg_left hL2_le4 hDpos.le)).trans
      ((mul_le_mul_of_nonneg_left h2 hDpos.le).trans_eq (by rw [← mul_assoc, mul_div_cancel₀ _ hDpos.ne']))
  have hXlen_T : 2 * L_2 T + 4 ≤ (ε / 2) * Real.log T := by
    have : 0 ≤ 20 * (k ^ 2 + k + 10) * M_w * L_2 T := by positivity
    linarith
  have hkeff_2k : (2 * k) * (Real.log (T ^ β_K) + Real.log 4 + 4) + 100 * (2 * k) ^ 2 * Real.exp ((2 * k) / 2) ≤ Real.log T := by
    have h2kβ : 2 * k * β_K ≤ 1 / 2 := by
      have h1 := (mul_le_mul_of_nonneg_left hβK_sq (show 0 ≤ 2 * k by positivity)).trans_eq
        (by rw [mul_one_div, div_eq_div_iff (by positivity) (by positivity)]; ring : _ = 1 / (32 * k * C₂ ^ 2))
      have hk1 : (1 : ℝ) ≤ k * C₂ ^ 2 := one_le_mul_of_one_le_of_one_le hk.le (one_le_pow₀ (by linarith))
      exact h1.trans (div_le_div_of_nonneg_left zero_le_one zero_lt_two (by linarith))
    rw [Real.log_rpow hTpos, show (2 * k) / 2 = k by ring]
    have h2 := mul_le_mul_of_nonneg_right h2kβ hlogT_pos.le
    linarith
  have hreg4_small : 8 * M_w ^ 2 * L_2 T / (C₂ * genV0 C₂ β_K r K) ≤ Real.exp (-(96 * k * C₂ + 64 * C₂)) := by
    have hden : 4 * (L_2 T) ^ 2 ≤ C₂ * genV0 C₂ β_K r K := by
      have := mul_le_mul (show (1 : ℝ) ≤ C₂ by linarith) hV0_ge_4L2sq (by positivity) (by linarith); linarith
    calc 8 * M_w ^ 2 * L_2 T / (C₂ * genV0 C₂ β_K r K)
        ≤ 8 * M_w ^ 2 * L_2 T / (4 * (L_2 T) ^ 2) := div_le_div_of_nonneg_left (by positivity) (by positivity) hden
      _ = 2 * M_w ^ 2 / L_2 T := by rw [div_eq_div_iff (by positivity) hL2_pos.ne']; ring
      _ ≤ Real.exp (-(96 * k * C₂ + 64 * C₂)) := by
          rw [div_le_iff₀ hL2_pos, Real.exp_neg, inv_mul_eq_div, le_div_iff₀' (Real.exp_pos _)]; linarith
  exact ⟨hVmax_big, hElen0, hSmallLen, hlogT_big, hXlen_T, hkeff_2k, hreg4_small⟩

/-- **Pointwise-in-`(T, C₁)` Shaved Harper Discharge (`shaved_harper_B_L_at_T`):**
Given `k > 1`, `C₀ ≥ 1`, `C₁ ≥ shC1Threshold`, and explicit `L_2 T` / `log T` side-conditions
(satisfied BOTH for fixed `C₁` at large `T` AND for growing `C₁(T) = c (L_3 T)^{1/(2k)} (L_4 T)^{-2/k}`!),
produces the shaved `exp(A_big * C₁^{2k} * (log C₁)^4)` bound on `J_neg_subset k T (B_L T C₀ C₁)`! -/
theorem shaved_harper_B_L_at_T :
    ∃ C_bfm C_P T_bfm : ℝ, 0 < C_bfm ∧ 0 < C_P ∧ 1000 ≤ T_bfm ∧
      ∀ {k C₀ C₁ T : ℝ},
        RiemannHypothesis → 1 < k → 1 ≤ C₀ → shC1Threshold ≤ C₁ → T_bfm ≤ T →
        let lam := lamOpt C₁
        let C₂ := C2Opt C₁
        let M_w := 11 + Z_lam lam
        let C_const := 6 * Z_lam lam + C_P
        let r := 1 + 1 / (2 * k * C₂)
        let ε := 1 / (4 * k * C₂)
        let A_step := 2 * Real.sqrt (r - 1) * Real.exp (k * C₂ + 20)
        let β_K := (ε * (r - 1) / (768 * (2 * k + 1) * A_step)) ^ 2
        let c_β := Real.exp (-(128 * k * C₂ + 128))
        (max 1024 ((41 * (k ^ 2 + k + 10) * M_w ^ 3) ^ 5) ≤ L_2 T) →
        (max (4 / lam) (max (32 / (r - 1)) (6 * (10 + 2 * Z_lam lam))) ≤ L_2 T) →
        (max ((2 ^ sqStart (3 * k) : ℕ) : ℝ) (max (4 * (C_const + 1))
          (max ((384 * (2 * k + 1) / ε) ^ 2)
            (max (24000000 * k ^ 2 * C₂ ^ 2) (2 * M_w ^ 2 * Real.exp (96 * k * C₂ + 64 * C₂))))) ≤ L_2 T) →
        (max 12 (2 * ((2 * k) * (Real.log 4 + 4) + 100 * (2 * k) ^ 2 * Real.exp k)) ≤ Real.log T) →
        ((2 / 3 : ℝ) * Real.log T ≤ L_T T) →
        ((L_2 T) ^ 2 / L_T T ≤ β_K) →
        ((L_2 T) ^ 4 ≤ min 1 (min (min (c_β / (3 * r)) (1 / (6 * M_w + 2 * C_const + 1)))
          (min (ε / 96) (min (ε / (640 * (20 * (k ^ 2 + k + 10) * M_w + 3)))
            (1 / (204000 * k * C₂))))) * (Real.log T) ^ (1 / 4 : ℝ)) →
        J_neg_subset k T (B_L T C₀ C₁) ≤
          (2 * Real.pi * Real.exp (1 - Real.pi)) ^ (2 * k) * C₀ ^ k *
            (56 * C_bfm * Real.exp (2 * k * ((sqStart (3 * k) : ℝ) + 80) + 2)) *
            Real.exp ((256 * (768 * (2 * k + 1)) ^ 2 * k ^ 4 * Real.exp 40 +
              4 * (768 * (2 * k + 1)) ^ 2 * k ^ 3 * Real.exp 40 +
              2 * k * (6 + C_P) + 64 * k ^ 2) * C₁ ^ (2 * k) * (Real.log C₁) ^ 4) *
            T * (L_T T) ^ ((k - 1) ^ 2) := by
  obtain ⟨C_bfm, T_bfm, hCbfm, hTbfm, hJ_raw⟩ := shaved_harper_J_neg_subset_bound
  obtain ⟨C_P, hCP, hBFH_raw⟩ := bfh_general_lambda_prime_sq_on_B_Whit
  refine ⟨C_bfm, C_P, T_bfm, hCbfm, hCP, hTbfm, ?_⟩
  intro k C₀ C₁ T hRH hk hC₀ hC₁ hT_bfm
    lam C₂ M_w C_const r ε A_step β_K c_β
    hL2_a hL2_b hL2_c hlog_M hL_ratio hβK_lo hL2_pow4
  have hC₁0 : 0 < C₁ := lt_of_lt_of_le (Real.exp_pos 102) hC₁
  obtain ⟨hlam_ge, hlam4, hC2, hC2_le_log⟩ := sh_opt_lambda_C2_bounds hC₁
  have hlam0 : 0 < lam := lamOpt_pos hC₁0
  have hlam1 : lam ≤ 1 := by linarith
  have hZ_nn : 0 ≤ Z_lam lam := Z_lam_nonneg hlam0
  have hZ_le : Z_lam lam ≤ C₂ := by
    have h := C2OptLam_eq_Z_lam C₁ hlam0
    change C₂ = C₁ / (2 * Real.pi) * lam + Z_lam lam at h
    have : 0 ≤ C₁ / (2 * Real.pi) * lam := by positivity
    linarith
  have hMw1 : 1 ≤ M_w := by dsimp only [M_w]; linarith
  have hCconst : 0 ≤ C_const := by dsimp only [C_const]; positivity
  have hr_def : r = 1 + 1 / (2 * k * C₂) := rfl
  have hε_def : ε = 1 / (4 * k * C₂) := rfl
  have hA_def : A_step = 2 * Real.sqrt (r - 1) * Real.exp (k * C₂ + 20) := rfl
  have hβ_def : β_K = (ε * (r - 1) / (768 * (2 * k + 1) * A_step)) ^ 2 := rfl
  have hc_def : c_β = Real.exp (-(128 * k * C₂ + 128)) := rfl
  clear_value r ε A_step β_K c_β
  have hr_eq : r - 1 = 1 / (2 * k * C₂) := by rw [hr_def]; ring
  have hε_eq : ε = 1 / (4 * k * C₂) := hε_def
  obtain ⟨hε0, _hε4, hr1, hr2, hA1, hβK0, hβK_inv, hβK_sq, hβ64, hβ_hi, hβ_small,
    hElen1, hPeel_top, hPeel_low⟩ := sh_params_bounds hk hC2 hr_def hε_def hA_def hβ_def
  obtain ⟨hTopB_small, hLowB_small⟩ := sh_params_top_low_bounds hk hC2 hr_eq hε_eq hA_def hβ_def hε0 hr1 hA1
  have hc0 : 0 < c_β := by rw [hc_def]; exact Real.exp_pos _
  have hc1 : c_β ≤ 1 := by
    rw [hc_def]; apply Real.exp_le_one_iff.mpr
    have : 0 ≤ k * C₂ := by positivity
    linarith [show 128 * k * C₂ = 128 * (k * C₂) by ring]
  have hT1000 : 1000 ≤ T := le_trans hTbfm hT_bfm
  have hTpos : 0 < T := by linarith
  have hLT : 0 < L_T T := L_T_pos (by linarith [Real.pi_lt_four])
  have hLT_le : L_T T ≤ Real.log T := L_T_le_log hTpos
  have hL2_1024 : 1024 ≤ L_2 T := le_trans (le_max_left _ _) hL2_a
  have hL2_pos : 0 < L_2 T := by linarith
  have hL2_ge1 : (1 : ℝ) ≤ L_2 T := by linarith
  have hlogT_12 : 12 ≤ Real.log T := le_trans (le_max_left _ _) hlog_M
  set K := genK β_K r c_β T
  set β0 := genBeta β_K r K 0
  have hβ0_pos : 0 < β0 := genBeta_pos hβK0 hr1 K 0
  have hβ0_cβ : β0 ≤ c_β / (L_2 T) ^ 2 := genBeta_zero_le hβK0 hr1 hc0 (by linarith)
  have hβ0_invL2 : β0 ≤ 1 / (L_2 T) ^ 2 := hβ0_cβ.trans (div_le_div_of_nonneg_right hc1 (sq_nonneg _))
  have hβ0_ge : min β_K (c_β / (r * (L_2 T) ^ 2)) ≤ β0 := genBeta_zero_ge_min hβK0 hr1 hc0 (by linarith)
  set c_pos := min 1 (min (min (c_β / (3 * r)) (1 / (6 * M_w + 2 * C_const + 1)))
    (min (ε / 96) (min (ε / (640 * (20 * (k ^ 2 + k + 10) * M_w + 3))) (1 / (204000 * k * C₂)))))
  have hcpos_cβ : c_pos ≤ c_β / (3 * r) := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have hcpos_V : c_pos ≤ 1 / (6 * M_w + 2 * C_const + 1) := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have hcpos_s : c_pos ≤ ε / 96 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hcpos_b : c_pos ≤ ε / (640 * (20 * (k ^ 2 + k + 10) * M_w + 3)) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hcpos_t : c_pos ≤ 1 / (204000 * k * C₂) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  clear_value c_pos
  obtain ⟨hβmin_le, hx_min_e4, hlog_x0, hx0_sp, hsmall_sp, hm0_le, hTiny_small, hB0_small,
    hV0_ge_4L2sq, hCconst_le, hV0_64⟩ :=
    sh_L2_head_checks hk hC2 hlam0 hlam1 hZ_nn hr1 hc0 hc_def hTpos hLT hLT_le hL2_1024 hlogT_12
      hβ0_pos hβ0_cβ hβ0_invL2 hβ0_ge hL_ratio hβK_lo
      (le_trans (le_max_left _ _) hL2_b)
      (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hL2_b))
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hL2_b))
      (le_trans (le_max_left _ _) hL2_c)
      (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hL2_c))
      (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hL2_c))))
      hL2_pow4 hcpos_cβ hcpos_t
  obtain ⟨hVmax_big, hElen0, hSmallLen, hlogT_big, hXlen_T, hkeff_2k, hreg4_small⟩ :=
    sh_L2_tail_checks hk hC2 hMw1 hCconst hlam0 hlam1 hε0 hβK_sq hTpos hLT hL2_pos hL2_ge1 hlogT_12
      (log_two_mul_sq_le' hL2_ge1) hβ0_pos hβ0_invL2 hV0_ge_4L2sq hL_ratio
      (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hL2_c)))
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hL2_c))))
      (le_trans (le_max_right _ _) hlog_M) hL2_pow4 hcpos_V hcpos_s hcpos_b
  have hB1_le : 1 ≤ lam / (2 * Real.pi * β_K) := sh_B1_le hk hC₁0 hC2 hlam0 hlam_ge hβK0 hβK_inv
  have hBFH_S : ∀ ρ ∈ zerosFinset T, ρ ∈ B_Whit T C₀ C₁ 1 → ∀ β : ℝ, genBetaMin lam T ≤ β → β ≤ β_K →
      W_delta (alpha0 T) ρ.im ≤
        (P_x (T ^ β) (shiftDelta T lam β) (((1 / 2 : ℝ) : ℂ) + (ρ.im : ℂ) * Complex.I) +
         Q_sq_x (T ^ β) (shiftDelta T lam β) (((1 / 2 : ℝ) : ℂ) + (ρ.im : ℂ) * Complex.I)).re +
          C₂ / β + C_const := fun ρ hZ hWhit β hβ_lo hβ_hi' => by
    obtain ⟨_, hγ1, hγ2⟩ := mem_zerosFinset_iff.mp hZ
    have hβ_pos : 0 < β := lt_of_lt_of_le (genBetaMin_pos hlam0 hT1000) hβ_lo
    have hβ_le1 : β ≤ 1 := hβ_hi'.trans (by linarith)
    have hx2 : 2 ≤ T ^ β := (by linarith [Real.add_one_le_exp (4 : ℝ)] : (2 : ℝ) ≤ Real.exp 4).trans
      (hx_min_e4.trans (Real.rpow_le_rpow_of_exponent_le (by linarith) hβ_lo))
    have hb_lo : 1 ≤ lam / (2 * Real.pi * β) :=
      hB1_le.trans (div_le_div_of_nonneg_left hlam0.le (by positivity) (mul_le_mul_of_nonneg_left hβ_hi' (by positivity)))
    have hb_hi : lam / (2 * Real.pi * β) ≤ b_max T := by
      rw [← div_genBetaMin_eq_b_max hlam0 hT1000]
      exact div_le_div_of_nonneg_left hlam0.le (mul_pos (by positivity) (genBetaMin_pos hlam0 hT1000))
        (mul_le_mul_of_nonneg_left hβ_lo (by positivity))
    have hδ_le : (1 + lam / (2 * Real.pi * β)) * alpha0 T ≤ 3 / 2 := by
      have hα_pos : 0 < alpha0 T := alpha0_pos (by linarith [Real.pi_lt_four])
      have h1 : (1 + lam / (2 * Real.pi * β)) * alpha0 T ≤ (1 + b_max T) * alpha0 T :=
        mul_le_mul_of_nonneg_right (by linarith) hα_pos.le
      have h2 : b_max T * alpha0 T = 1 / L_2 T := by unfold b_max alpha0; field_simp [Real.pi_pos.ne', hLT.ne', hL2_pos.ne']
      have h3 : alpha0 T ≤ 1 := by unfold alpha0; rw [div_le_one hLT]; linarith [Real.pi_lt_four]
      have h4 : 1 / L_2 T ≤ 1 / 2 := div_le_div_of_nonneg_left zero_le_one zero_lt_two (by linarith)
      linarith
    have hpt := hBFH_raw hRH hT1000 hC₀ hC₁0.le le_rfl hWhit hγ1.le hγ2 hlam0 hβ_pos hβ_le1 hx2 hb_lo hb_hi hδ_le
    dsimp only at hpt; unfold shiftDelta
    change W_delta (alpha0 T) ρ.im ≤ _ + C2OptLam C₁ lam / β + (6 * Z_lam lam + C_P)
    linarith
  have hJ := hJ_raw hRH hk hC₀ (B_Whit_subset_B_2 T C₀ C₁ 1) (by linarith) le_rfl hC2 hCconst
    hβK0 hβ64 hr1 hr2 hr_eq hA1 hA_def.ge hMw1 hlam0 hlam4 hZ_le hε0 hε_eq hβ_hi hβ_small
    hPeel_top hPeel_low hTopB_small hLowB_small hc0 hc_def.le hT_bfm hL2_a hL_ratio hβ0_cβ
    hβmin_le hx_min_e4 hlog_x0 hx0_sp hsmall_sp hm0_le hTiny_small hB0_small hCconst_le hV0_64
    hVmax_big hElen0 hElen1 hSmallLen hlogT_big hXlen_T hkeff_2k hreg4_small
    (fun _ _ hle hu0 hu1 => abs_w_lambda_le_uniform hlam0 hle hu0 hu1) hBFH_S
  rw [B_Whit_one_eq_B_L] at hJ
  have hCconst_bd : C_const ≤ 6 * C₂ + C_P := by dsimp only [C_const]; linarith
  have hexp_tot := sh_exp_tot_le hk hC₁ hC2 hC2_le_log hCP hCconst_bd hβK0 hβ64 hβK_inv
  have hpre_nn : 0 ≤ (2 * Real.pi * Real.exp (1 - Real.pi)) ^ (2 * k) * C₀ ^ k *
      (56 * C_bfm * Real.exp (2 * k * ((sqStart (3 * k) : ℝ) + 80) + 2)) * T * (L_T T) ^ ((k - 1) ^ 2) := by positivity
  calc J_neg_subset k T (B_L T C₀ C₁)
      ≤ _ := hJ
    _ = ((2 * Real.pi * Real.exp (1 - Real.pi)) ^ (2 * k) * C₀ ^ k *
          (56 * C_bfm * Real.exp (2 * k * ((sqStart (3 * k) : ℝ) + 80) + 2)) * T * (L_T T) ^ ((k - 1) ^ 2)) *
        (Real.exp (2 * k * (C₂ / β_K + C_const) + 1 / (50 * β_K) + 64 * k ^ 2) * (2 * β_K) ^ (k ^ 2)) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left hexp_tot hpre_nn).trans_eq (by ring)

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Non-vacuity witness: `shaved_harper_B_L_at_T` provides positive `C_bfm, C_P` and `T_bfm ≥ 1000`. -/
example : ∃ C_bfm C_P T_bfm : ℝ, 0 < C_bfm ∧ 0 < C_P ∧ 1000 ≤ T_bfm := by
  obtain ⟨C_bfm, C_P, T_bfm, h1, h2, h3, _⟩ := shaved_harper_B_L_at_T
  exact ⟨C_bfm, C_P, T_bfm, h1, h2, h3⟩

end MultiscaleBulk.ShavedHarper
