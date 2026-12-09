/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import MultiscaleBulk.OptB2Closure.HeadlineClosures
import MultiscaleBulk.OptLambdaHarper.GenHarperDischarge
import MultiscaleBulk.Bulk.B2ShiftTransfer
import MultiscaleBulk.B2Collapse.HorMomentBFHThm13

/-!
# Paper B2-5 v2.0.0 — Growing `C₀^*(T)` Ceilings on `B_L` and `B_2` (`GrowingCeilings`)

100% pure-Mathlib (`Bucket B = 0`, zero `sorry`, zero custom axioms, zero proxies!) growing-`C₀^*(T)`
ceiling theorems under `RiemannHypothesis` alone:
1. `B_L_J_neg_uniform_C0`: `C₀`-uniform threshold `T₀` and constant `K_Har` (depending ONLY on `k, C₁`)
   yielding `J_neg_subset k T (B_L T C₀ C₁) ≤ C₀ ^ k * K_Har * T * (L_T T) ^ ((k - 1) ^ 2)` for ALL
   `T ≥ T₀` and ALL `C₀ ≥ 1`.
2. Four growing-`C₀^*(T)` regimes on `B_L(C₀(T), C₁)` at `k = 1`:
   - `B_L_growing_C0_O_T`: `C₀(T) = O(1) ⟹ J_{-1} = O(T)`;
   - `B_L_growing_C0_T_L2_o1`: `C₀(T) = L_2(T)^{o(1)} ⟹ J_{-1} ≤ T L_2(T)^{o(1)}`;
   - `B_L_growing_C0_T_LT_o1`: `C₀(T) = L_T(T)^{o(1)} ⟹ J_{-1} ≤ T L_T(T)^{o(1)}`;
   - `B_L_growing_C0_T_one_add_o1`: `C₀(T) = T^{o(1)} ⟹ J_{-1} ≤ T^{1 + o(1)}`.
3. Growing-`C₀^*(T)` regimes on `B_2(C₀(T))` at `k = 1` (zero `BLD`, zero `B_L`):
   - `B_2_growing_C0_O_T` & `B_2_growing_C0_T_L2_and_LT_o1`: `C₀(T) = O(1) ⟹ O(T)`
     (and hence `T L_2^{o(1)}` and `T L_T^{o(1)}`);
   - `B_2_growing_C0_exp_o_L2sq_T_one_add_o1`: `C₀(T) = exp(o(L_2(T)²)) ⟹ J_{-1}^{B₂}(T; C₀(T)) ≤ T^{1 + o(1)}`
     via `J_neg_B2_le_M_hor_shift_transfer` + `M_hor_total_one_at_delta1`!
-/

set_option autoImplicit false

open scoped BigOperators Classical
open Complex Real Finset Filter
open MultiscaleBulk.Bulk
open MultiscaleBulk.OptLambdaHarper
open MultiscaleBulk.B2Collapse
open MultiscaleBulk.CoreAux (C2Lin)
open MultiscaleBulk.OptAux (C2OptLam)
open HardGapBarrier1
open HardGapBarrier1.HadamardBFH
open HardGapBarrier1.HarperComb
open MicroWindow.SeamC
  (c_prime P_x Q_sq_x primeSet Z_lam Z_lam_nonneg W_delta)

namespace MultiscaleBulk.OptB2Closure

noncomputable section

/-! ## 1. Private Helpers -/

private lemma B_2_mono_C0 {T C₀ C₀' : ℝ} (h : C₀ ≤ C₀') : B_2 T C₀ ⊆ B_2 T C₀' :=
  fun _ ⟨hsimp, hle⟩ => ⟨hsimp, hle.trans h⟩

private lemma M_hor_subset_le_total (k T δ : ℝ) (S : Set ℂ) :
    M_hor_subset k T δ S ≤ M_hor_total k T δ := by
  unfold M_hor_total M_hor_subset
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (fun ρ hρ => by simp [(Finset.mem_filter.mp hρ).1])
    fun _ _ _ => by positivity

private lemma log_two_mul_sq_le_gc {L : ℝ} (hL : 1 ≤ L) :
    Real.log (2 * L ^ 2) ≤ 3 * L := by
  have hLpos : 0 < L := by linarith only [hL]
  rw [Real.log_mul (by norm_num) (pow_pos hLpos 2).ne', Real.log_pow]
  push_cast
  have h1 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have h2 : Real.log L ≤ L := by linarith [Real.log_le_sub_one_of_pos hLpos]
  linarith only [h1, h2, hL]

private lemma tendsto_L2_atTop : Tendsto (fun T : ℝ => MultiscaleBulk.Bulk.L_2 T) atTop atTop :=
  Real.tendsto_log_atTop.comp Real.tendsto_log_atTop

private lemma tendsto_LT_atTop : Tendsto (fun T : ℝ => MultiscaleBulk.Bulk.L_T T) atTop atTop :=
  Real.tendsto_log_atTop.comp (Tendsto.atTop_div_const (by positivity) tendsto_id)

/-! ## 2. `C₀`-Uniform `B_L(C₀, C₁)` Bound (`T₀` and `K_Har` Independent of `C₀`) -/

set_option maxHeartbeats 600000 in
/-- **`C₀`-Uniform `B_L(C₀, C₁)` Negative-Moment Closure (`B_L_J_neg_uniform_C0`):**
Under `RiemannHypothesis`, for EVERY `k > 0` and `C₁ ≥ 0`, there exist `K_Har > 0` and
`T₀ ≥ 1000` **strictly independent of `C₀`** such that for ALL `T ≥ T₀` and ALL `C₀ ≥ 1`:
`J_neg_subset k T (B_L T C₀ C₁) ≤ C₀ ^ k * K_Har * T * (L_T T) ^ ((k - 1) ^ 2)`. -/
theorem B_L_J_neg_uniform_C0 {k C₁ : ℝ} (hRH : RiemannHypothesis)
    (hk : 0 < k) (hC₁ : 0 ≤ C₁) :
    ∃ K_Har T₀ : ℝ, 0 < K_Har ∧ 1000 ≤ T₀ ∧
      ∀ {T C₀ : ℝ}, T₀ ≤ T → 1 ≤ C₀ →
        J_neg_subset k T (B_L T C₀ C₁) ≤
          C₀ ^ k * K_Har * T * (MultiscaleBulk.Bulk.L_T T) ^ ((k - 1) ^ 2) := by
  obtain ⟨C_bfm, T_bfm, hCbfm, hTbfm, hJ_raw⟩ := gen_harper_J_neg_subset_bound
  obtain ⟨C_P, hCP, hBFH_raw⟩ := bfh_general_lambda_prime_sq_on_B_Whit
  set C₂_grid : ℝ := max 1 (C2Lin C₁)
  have hC2 : 1 ≤ C₂_grid := le_max_left _ _
  have hC2_le : C2OptLam C₁ lamUnit ≤ C₂_grid := by
    rw [C2OptLam_golden_eq_C2Lin]; exact le_max_right _ _
  have hC2bfh0 : 0 ≤ C2OptLam C₁ lamUnit := by
    rw [C2OptLam_eq_Z_lam C₁ lamUnit_pos]
    exact add_nonneg (mul_nonneg (div_nonneg hC₁ (by positivity)) lamUnit_pos.le) (Z_lam_nonneg lamUnit_pos)
  set A_step : ℝ := Real.sqrt 2 * Real.exp (2 * (2 * k * C₂_grid + 2))
  have hA1 : 1 ≤ A_step :=
    one_le_mul_of_one_le_of_one_le (Real.one_le_sqrt.mpr (by norm_num))
      (Real.one_le_exp (by nlinarith only [hk, hC2]))
  have hA_step : 2 * (1 : ℝ) ^ 2 * ((2 : ℝ) - 1) / A_step ^ 2 ≤
      Real.exp (-2 * (k * C₂_grid * 2 + 2) / (1 - 2 * (1 / 4 : ℝ))) := by
    dsimp only [A_step]
    rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), ← Real.exp_nat_mul]
    have hexp_eq : -2 * (k * C₂_grid * 2 + 2) / (1 - 2 * (1 / 4 : ℝ)) =
        -(((2 : ℕ) : ℝ) * (2 * (2 * k * C₂_grid + 2))) := by push_cast; ring
    rw [hexp_eq, Real.exp_neg]
    have hpos : 0 < Real.exp (((2 : ℕ) : ℝ) * (2 * (2 * k * C₂_grid + 2))) := Real.exp_pos _
    field_simp [hpos.ne']; norm_num
  set β_hi : ℝ := min (1 / 64) (min (lamUnit / (2 * Real.pi))
    (min (1 / (4 * k)) ((1 / (3072 * (2 * k + 1) * A_step)) ^ 2)))
  have hβhi0 : 0 < β_hi := by
    dsimp only [β_hi]
    refine lt_min (by norm_num) (lt_min (div_pos lamUnit_pos (by positivity))
      (lt_min (div_pos zero_lt_one (by linarith only [hk])) (sq_pos_of_pos (by positivity))))
  have hβhi_64 : β_hi ≤ 1 / 64 := min_le_left _ _
  have hβhi_lam : β_hi ≤ lamUnit / (2 * Real.pi) := (min_le_right _ _).trans (min_le_left _ _)
  have hβhi_k : β_hi ≤ 1 / (4 * k) := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hβhi_E : β_hi ≤ (1 / (3072 * (2 * k + 1) * A_step)) ^ 2 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hElen1 : 96 * (2 * k + 1) * A_step / ((2 : ℝ) - 1) * Real.sqrt β_hi ≤ (1 / 4 : ℝ) / 8 := by
    have hsq : Real.sqrt β_hi ≤ 1 / (3072 * (2 * k + 1) * A_step) := by
      rw [Real.sqrt_le_left (by positivity)]; exact hβhi_E
    have hmul := mul_le_mul_of_nonneg_left hsq (show 0 ≤ 96 * (2 * k + 1) * A_step / ((2 : ℝ) - 1) by positivity)
    have hrew : 96 * (2 * k + 1) * A_step / ((2 : ℝ) - 1) * (1 / (3072 * (2 * k + 1) * A_step)) = (1 / 4 : ℝ) / 8 := by
      field_simp [(show 2 * k + 1 ≠ 0 by linarith only [hk]), (show A_step ≠ 0 by linarith only [hA1])]; ring
    linarith only [hmul, hrew]
  have hkeff : 4 * k * 1 * β_hi ≤ 1 := by
    have hmul := mul_le_mul_of_nonneg_left hβhi_k (show 0 ≤ 4 * k by positivity)
    have hrew : 4 * k * (1 / (4 * k)) = 1 := by field_simp [hk.ne']
    linarith only [hmul, hrew]
  have hB1_le : 1 ≤ lamUnit / (2 * Real.pi * β_hi) := by
    rw [one_le_div (by positivity)]
    have := (le_div_iff₀ (show 0 < 2 * Real.pi by positivity)).mp hβhi_lam
    linarith only [this]
  set C_const : ℝ := 6 * Z_lam lamUnit + C_P
  set c_β : ℝ := Real.exp (-(32 * k * C₂_grid + 16))
  have hCconst : 0 ≤ C_const := add_nonneg (mul_nonneg (by norm_num) (Z_lam_nonneg lamUnit_pos)) hCP.le
  have hc0 : 0 < c_β := Real.exp_pos _
  have hc1 : c_β ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith only [hk, hC2])
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  set M_L2_a : ℝ := max 1024 ((41 * (k ^ 2 + k + 10) * (1 : ℝ) ^ 3) ^ 5)
  set M_L2_b : ℝ := max 64 (max (4 / lamUnit) (max (32 / ((2 : ℝ) - 1)) (6 * (10 + 2 * Z_lam lamUnit))))
  set M_L2_c : ℝ := max ((2 ^ sqStart (3 * k) : ℕ) : ℝ)
    (max (4 * (C_const + 1)) (max ((384 * (2 * k + 1) * 1 / (1 / 4 : ℝ)) ^ 2)
      (max (1 / Real.log 2 + 2) (2 * (1 : ℝ) ^ 2 * Real.exp (96 * k * C₂_grid + 64 * C₂_grid)))))
  set M_L2 : ℝ := max M_L2_a (max M_L2_b M_L2_c)
  set M_log : ℝ := max 12 (2 * ((2 * k * 1) * (Real.log 4 + 4) + 100 * (2 * k * 1) ^ 2 * Real.exp (k * 1)))
  set c_pos1 : ℝ := min (c_β / 6) (1 / (6 + 2 * C_const + 1))
  set c_pos2 : ℝ := min ((1 / 4 : ℝ) / 96) ((1 / 4 : ℝ) / (640 * (20 * (k ^ 2 + k + 10) + 3)))
  set c_pos : ℝ := min (min 1 ((2 / 3 : ℝ) * β_hi)) (min c_pos1 c_pos2)
  have hcpos : 0 < c_pos := by
    dsimp only [c_pos, c_pos1, c_pos2]
    refine lt_min (lt_min zero_lt_one (by positivity)) (lt_min (lt_min (by positivity) (by positivity))
      (lt_min (by norm_num) (div_pos (by norm_num) (mul_pos (by norm_num) (by nlinarith only [hk])))))
  obtain ⟨T₀, hT₀_ge, hT₀⟩ := exists_large_T_for_harper T_bfm M_L2 M_log c_pos hcpos
  set K_Har : ℝ := (2 * Real.pi * Real.exp (1 - Real.pi)) ^ (2 * k) *
    (15 * C_bfm * Real.exp (2 * k * ((sqStart (3 * k) : ℝ) + 80) + 2) *
      Real.exp (2 * k * (C2OptLam C₁ lamUnit / β_hi + C_const) + k ^ 2 * 64) *
      (2 * β_hi) ^ (k ^ 2))
  refine ⟨K_Har, T₀, by positivity, hTbfm.trans ((le_max_right _ _).trans hT₀_ge), fun {T C₀} hT hC₀ => ?_⟩
  obtain ⟨hL2_M, hlog_M, hL_ratio, hL2_pow4⟩ := hT₀ T hT
  have hT_bfm : T_bfm ≤ T := ((le_max_right _ _).trans hT₀_ge).trans hT
  have hT1000 : 1000 ≤ T := hTbfm.trans hT_bfm
  have hT1 : (1 : ℝ) ≤ T := by linarith only [hT1000]
  have hTpos : 0 < T := by linarith only [hT1000]
  have hLT : 0 < L_T T := L_T_pos (by linarith [Real.pi_lt_four])
  have hLT_le : L_T T ≤ Real.log T := L_T_le_log hTpos
  have hL2_a : M_L2_a ≤ L_2 T := (le_max_left _ _).trans hL2_M
  have hL2_b : M_L2_b ≤ L_2 T := ((le_max_left _ _).trans (le_max_right _ _)).trans hL2_M
  have hL2_c : M_L2_c ≤ L_2 T := ((le_max_right _ _).trans (le_max_right _ _)).trans hL2_M
  have hL2_1024 : 1024 ≤ L_2 T := (le_max_left _ _).trans hL2_a
  have hL2_pos : 0 < L_2 T := by linarith only [hL2_1024]
  have hL2_ge1 : (1 : ℝ) ≤ L_2 T := by linarith only [hL2_1024]
  have hlogT_12 : 12 ≤ Real.log T := (le_max_left _ _).trans hlog_M
  have hlogT_pos : 0 < Real.log T := by linarith only [hlogT_12]
  have hlogT_rpow_le : (Real.log T) ^ (1 / 4 : ℝ) ≤ Real.log T :=
    (Real.rpow_le_rpow_of_exponent_le (by linarith only [hlogT_12]) (by norm_num)).trans_eq (Real.rpow_one _)
  have hβK_lo : (L_2 T) ^ 2 / L_T T ≤ β_hi := by
    have hc_b : c_pos ≤ (2 / 3 : ℝ) * β_hi := (min_le_left _ _).trans (min_le_right _ _)
    have hL2_24 : (L_2 T) ^ 2 ≤ (L_2 T) ^ 4 := pow_le_pow_right₀ hL2_ge1 (by norm_num)
    have h1 : (L_2 T) ^ 2 ≤ (2 / 3 : ℝ) * β_hi * Real.log T :=
      hL2_24.trans (hL2_pow4.trans (mul_le_mul hc_b hlogT_rpow_le (Real.rpow_nonneg hlogT_pos.le _) (by positivity)))
    rw [div_le_iff₀ hLT]; nlinarith only [h1, hL_ratio, hβhi0]
  set K := genK β_hi 2 c_β T
  set β0 := genBeta β_hi 2 K 0
  have hβ0_pos : 0 < β0 := genBeta_pos hβhi0 one_lt_two K 0
  have hβ0_cβ : β0 ≤ c_β / (L_2 T) ^ 2 := genBeta_zero_le hβhi0 one_lt_two hc0 (by linarith only [hT1000])
  have hβ0_invL2 : β0 ≤ 1 / (L_2 T) ^ 2 := hβ0_cβ.trans (div_le_div_of_nonneg_right hc1 (sq_nonneg _))
  have hβ0_ge : min β_hi (c_β / (2 * (L_2 T) ^ 2)) ≤ β0 := genBeta_zero_ge_min hβhi0 one_lt_two hc0 (by linarith only [hT1000])
  have hL2_4_cβ : (L_2 T) ^ 4 ≤ (c_β / 4) * L_T T := by
    have hc_b : c_pos ≤ c_β / 6 := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
    have h1 : (L_2 T) ^ 4 ≤ (c_β / 6) * Real.log T :=
      hL2_pow4.trans (mul_le_mul hc_b hlogT_rpow_le (Real.rpow_nonneg hlogT_pos.le _) (by positivity))
    have h2 : (c_β / 6) * Real.log T = (c_β / 4) * ((2 / 3 : ℝ) * Real.log T) := by ring
    exact h1.trans (h2 ▸ mul_le_mul_of_nonneg_left hL_ratio (by positivity))
  have hβ0_lb_sq : (L_2 T) ^ 2 / L_T T ≤ β0 := by
    refine (le_min hβK_lo ?_).trans hβ0_ge
    rw [div_le_div_iff₀ hLT (by positivity)]
    have h1 : (L_2 T) ^ 2 * (2 * (L_2 T) ^ 2) = 2 * (L_2 T) ^ 4 := by ring
    rw [h1]; nlinarith only [hL2_4_cβ, hc0, hLT]
  have hβmin_le : genBetaMin lamUnit T ≤ β0 :=
    (div_le_div_of_nonneg_right (by nlinarith only [lamUnit_le_one, hL2_1024]) hLT.le).trans hβ0_lb_sq
  have hlog_x0_lb : (L_2 T) ^ 2 ≤ Real.log (genCutoff β_hi 2 K T 0) := by
    rw [genCutoff, Real.log_rpow hTpos]
    calc (L_2 T) ^ 2 = ((L_2 T) ^ 2 / L_T T) * L_T T := (div_mul_cancel₀ _ hLT.ne').symm
      _ ≤ β0 * L_T T := mul_le_mul_of_nonneg_right hβ0_lb_sq hLT.le
      _ ≤ β0 * Real.log T := mul_le_mul_of_nonneg_left hLT_le hβ0_pos.le
  have hSvar_le : (64 : ℝ) ≤ L_2 T := (le_max_left _ _).trans hL2_b
  have hx_min_e4 : Real.exp 4 ≤ T ^ genBetaMin lamUnit T := by
    have h4lam : 4 / lamUnit ≤ L_2 T := ((le_max_left _ _).trans (le_max_right _ _)).trans hL2_b
    rw [Real.rpow_def_of_pos hTpos]; apply Real.exp_le_exp.mpr
    have h1 : 4 ≤ lamUnit * L_2 T := (div_le_iff₀' lamUnit_pos).mp h4lam
    have h2 : lamUnit * L_2 T ≤ (lamUnit * L_2 T / L_T T) * Real.log T :=
      (div_mul_cancel₀ _ hLT.ne').symm.trans_le (mul_le_mul_of_nonneg_left hLT_le (by positivity))
    change 4 ≤ Real.log T * genBetaMin lamUnit T; unfold genBetaMin; linarith only [h1, h2]
  have hlog_x0_pos : 0 < Real.log (genCutoff β_hi 2 K T 0) := lt_of_lt_of_le (sq_pos_of_pos hL2_pos) hlog_x0_lb
  have hlog_x0 : 32 / Real.log (genCutoff β_hi 2 K T 0) ≤ (2 : ℝ) - 1 := by
    rw [div_le_iff₀ hlog_x0_pos]; nlinarith only [hL2_1024, hlog_x0_lb]
  have hlog_2L2 : Real.log (2 * (L_2 T) ^ 2) ≤ 3 * L_2 T := log_two_mul_sq_le_gc hL2_ge1
  have hx0_sp : 2 * (L_2 T) ^ 2 ≤ genCutoff β_hi 2 K T 0 := by
    have hx0_pos : 0 < genCutoff β_hi 2 K T 0 := by unfold genCutoff; exact Real.rpow_pos_of_pos hTpos _
    rw [← Real.exp_log (mul_pos zero_lt_two (sq_pos_of_pos hL2_pos)), ← Real.exp_log hx0_pos]
    exact Real.exp_le_exp.mpr (by nlinarith only [hlog_2L2, hL2_1024, hlog_x0_lb])
  have hsmall_sp : (2 * Real.log (2 * (L_2 T) ^ 2) / Real.log (genCutoff β_hi 2 K T 0)) * (10 + 2 * Z_lam lamUnit) ≤ 1 := by
    have h6Z : 6 * (10 + 2 * Z_lam lamUnit) ≤ L_2 T :=
      ((le_max_right _ _).trans (le_max_right _ _)).trans ((le_max_right _ _).trans hL2_b)
    rw [div_mul_eq_mul_div, div_le_one hlog_x0_pos]
    have hZnn : 0 ≤ 10 + 2 * Z_lam lamUnit := by linarith [Z_lam_nonneg lamUnit_pos]
    calc 2 * Real.log (2 * (L_2 T) ^ 2) * (10 + 2 * Z_lam lamUnit)
        ≤ 2 * (3 * L_2 T) * (10 + 2 * Z_lam lamUnit) := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlog_2L2 zero_le_two) hZnn
      _ = (6 * (10 + 2 * Z_lam lamUnit)) * L_2 T := by ring
      _ ≤ (L_2 T) ^ 2 := by rw [sq]; exact mul_le_mul_of_nonneg_right h6Z hL2_pos.le
      _ ≤ Real.log (genCutoff β_hi 2 K T 0) := hlog_x0_lb
  have hm0_le : ((2 ^ sqStart (3 * k) : ℕ) : ℝ) ≤ 2 * (L_2 T) ^ 2 := by
    nlinarith only [(le_max_left _ _).trans hL2_c, hL2_1024]
  have hV0_ge_4L2sq : 4 * (L_2 T) ^ 2 ≤ genV0 C₂_grid β_hi 2 K := by
    unfold genV0
    have h1 := div_le_div_of_nonneg_left (show 0 ≤ 4 * C₂_grid by linarith only [hC2]) hβ0_pos hβ0_invL2
    rw [show 4 * C₂_grid / (1 / (L_2 T) ^ 2) = 4 * C₂_grid * (L_2 T) ^ 2 by field_simp [(sq_pos_of_pos hL2_pos).ne']] at h1
    nlinarith only [h1, hC2, sq_nonneg (L_2 T)]
  have hCconst_le : 16 * (C_const + 1) ≤ genV0 C₂_grid β_hi 2 K := by
    have h1 : 4 * (C_const + 1) ≤ L_2 T := (le_max_left _ _).trans ((le_max_right _ _).trans hL2_c)
    nlinarith only [h1, hL2_1024, hV0_ge_4L2sq]
  have hV0_64 : 64 * C₂_grid ≤ genV0 C₂_grid β_hi 2 K := by
    unfold genV0; rw [le_div_iff₀ hβ0_pos]
    have h1 : β0 ≤ 1 / 16 := hβ0_invL2.trans (div_le_div_of_nonneg_left zero_le_one (by norm_num) (by nlinarith only [hL2_1024]))
    nlinarith only [h1, hC2]
  have hVmax_big : 3 * 1 * (Real.log T) ^ (3 / 4 : ℝ) + C_const ≤ C₂_grid / genBetaMin lamUnit T := by
    have hc_V : c_pos ≤ 1 / (6 + 2 * C_const + 1) := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
    have hL2_le4 : L_2 T ≤ (L_2 T) ^ 4 := le_self_pow₀ hL2_ge1 (by decide)
    have h1 : (6 + 2 * C_const + 1) * L_2 T ≤ (Real.log T) ^ (1 / 4 : ℝ) := by
      have h0 := hL2_le4.trans (hL2_pow4.trans (mul_le_mul_of_nonneg_right hc_V (Real.rpow_nonneg hlogT_pos.le _)))
      rwa [one_div, inv_mul_eq_div, le_div_iff₀' (by linarith only [hCconst] : 0 < 6 + 2 * C_const + 1)] at h0
    have hlog34_ge1 : (1 : ℝ) ≤ (Real.log T) ^ (3 / 4 : ℝ) := Real.one_le_rpow (by linarith only [hlogT_12]) (by norm_num)
    unfold genBetaMin; rw [div_div_eq_mul_div, le_div_iff₀ (mul_pos lamUnit_pos hL2_pos)]
    have hA : 3 * 1 * (Real.log T) ^ (3 / 4 : ℝ) + C_const ≤ (3 + C_const) * (Real.log T) ^ (3 / 4 : ℝ) := by nlinarith only [hCconst, hlog34_ge1]
    have hB : lamUnit * L_2 T ≤ L_2 T := by nlinarith only [lamUnit_le_one, hL2_pos]
    have hC : (3 + C_const) * L_2 T ≤ (2 / 3 : ℝ) * (Real.log T) ^ (1 / 4 : ℝ) := by nlinarith only [h1, hCconst, hL2_pos]
    calc (3 * 1 * (Real.log T) ^ (3 / 4 : ℝ) + C_const) * (lamUnit * L_2 T)
        ≤ ((3 + C_const) * (Real.log T) ^ (3 / 4 : ℝ)) * L_2 T :=
          mul_le_mul hA hB (mul_nonneg lamUnit_pos.le hL2_pos.le) (mul_nonneg (by linarith only [hCconst]) (Real.rpow_nonneg hlogT_pos.le _))
      _ = (Real.log T) ^ (3 / 4 : ℝ) * ((3 + C_const) * L_2 T) := by ring
      _ ≤ (Real.log T) ^ (3 / 4 : ℝ) * ((2 / 3 : ℝ) * (Real.log T) ^ (1 / 4 : ℝ)) := mul_le_mul_of_nonneg_left hC (Real.rpow_nonneg hlogT_pos.le _)
      _ = (2 / 3 : ℝ) * Real.log T := by rw [mul_left_comm, ← Real.rpow_add hlogT_pos]; norm_num
      _ ≤ C₂_grid * L_T T := by nlinarith only [hL_ratio, hC2, hLT]
  have hElen0 : 48 * (2 * k + 1) * 1 * β0 ^ (1 / 4 : ℝ) ≤ (1 / 4 : ℝ) / 8 := by
    have hL2_E : (384 * (2 * k + 1) * 1 / (1 / 4 : ℝ)) ^ 2 ≤ L_2 T :=
      (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hL2_c))
    have hβ0_4 : β0 ^ (1 / 4 : ℝ) ≤ (Real.sqrt (L_2 T))⁻¹ := by
      calc β0 ^ (1 / 4 : ℝ) ≤ ((L_2 T) ^ 2)⁻¹ ^ (1 / 4 : ℝ) := by rw [← one_div]; exact Real.rpow_le_rpow hβ0_pos.le hβ0_invL2 (by norm_num)
        _ = (Real.sqrt (L_2 T))⁻¹ := by rw [Real.inv_rpow (sq_nonneg _), ← Real.rpow_natCast (L_2 T) 2, ← Real.rpow_mul hL2_pos.le, Real.sqrt_eq_rpow]; norm_num
    have hsq_le : 384 * (2 * k + 1) * 1 / (1 / 4 : ℝ) ≤ Real.sqrt (L_2 T) := by rw [Real.le_sqrt (by positivity) hL2_pos.le]; exact hL2_E
    have hinv_le : (Real.sqrt (L_2 T))⁻¹ ≤ (1 / 4 : ℝ) / (384 * (2 * k + 1) * 1) := by
      rw [inv_eq_one_div, div_le_div_iff₀ (Real.sqrt_pos.mpr hL2_pos) (by positivity)]
      have := (div_le_iff₀ (by norm_num : (0 : ℝ) < 1 / 4)).mp hsq_le; linarith only [this]
    have hmul := mul_le_mul_of_nonneg_left (hβ0_4.trans hinv_le) (show 0 ≤ 48 * (2 * k + 1) * 1 by positivity)
    have hrew : 48 * (2 * k + 1) * 1 * ((1 / 4 : ℝ) / (384 * (2 * k + 1) * 1)) = (1 / 4 : ℝ) / 8 := by
      field_simp [(show 2 * k + 1 ≠ 0 by linarith only [hk])]; ring
    linarith only [hmul, hrew]
  have hSmallLen : 8 * (L_2 T) ^ 2 * Real.log (2 * (L_2 T) ^ 2) ≤ ((1 / 4 : ℝ) / 4) * Real.log T := by
    have hc_s : c_pos ≤ (1 / 4 : ℝ) / 96 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    have h1 : 8 * (L_2 T) ^ 2 * Real.log (2 * (L_2 T) ^ 2) ≤ 24 * (L_2 T) ^ 4 := by
      have h0 := mul_le_mul_of_nonneg_left hlog_2L2 (show 0 ≤ 8 * (L_2 T) ^ 2 by positivity)
      have h34 : (L_2 T) ^ 3 ≤ (L_2 T) ^ 4 := pow_le_pow_right₀ hL2_ge1 (by norm_num)
      linarith only [h0, h34, show 8 * (L_2 T) ^ 2 * (3 * L_2 T) = 24 * (L_2 T) ^ 3 from by ring]
    have h2 : (L_2 T) ^ 4 ≤ ((1 / 4 : ℝ) / 96) * Real.log T :=
      hL2_pow4.trans (mul_le_mul hc_s hlogT_rpow_le (Real.rpow_nonneg hlogT_pos.le _) (by positivity))
    linarith only [h1, h2]
  have hlogT_big : 640 * (20 * (k ^ 2 + k + 10) * 1 * L_2 T + L_2 T + 2) ≤ (1 / 4 : ℝ) * Real.log T := by
    have hc_b : c_pos ≤ (1 / 4 : ℝ) / (640 * (20 * (k ^ 2 + k + 10) + 3)) :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    have hL2_le4 : L_2 T ≤ (L_2 T) ^ 4 := le_self_pow₀ hL2_ge1 (by decide)
    have h1 : 640 * (20 * (k ^ 2 + k + 10) * 1 * L_2 T + L_2 T + 2) ≤
        (640 * (20 * (k ^ 2 + k + 10) + 3)) * (L_2 T) ^ 4 := by
      have hpos : 0 ≤ 20 * (k ^ 2 + k + 10) + 3 := by nlinarith only [hk]
      nlinarith only [hL2_ge1, hL2_le4, hpos]
    have h2 := hL2_pow4.trans (mul_le_mul hc_b hlogT_rpow_le (Real.rpow_nonneg hlogT_pos.le _)
      (div_nonneg (by norm_num) (by nlinarith only [hk])))
    have hmul := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 640 * (20 * (k ^ 2 + k + 10) + 3) by nlinarith only [hk])
    have hrew : 640 * (20 * (k ^ 2 + k + 10) + 3) * ((1 / 4 : ℝ) / (640 * (20 * (k ^ 2 + k + 10) + 3)) * Real.log T) =
        (1 / 4 : ℝ) * Real.log T := by field_simp [(show (640 * (20 * (k ^ 2 + k + 10) + 3) : ℝ) ≠ 0 by nlinarith only [hk])]
    linarith only [h1, hmul, hrew]
  have hXlen_T : 2 * L_2 T + 4 ≤ ((1 / 4 : ℝ) / 2) * Real.log T := by
    have hnn : 0 ≤ 20 * (k ^ 2 + k + 10) * 1 * L_2 T := by positivity
    linarith only [hlogT_big, hnn, hL2_pos]
  have hkeff_logT : (2 * k * 1) * (Real.log 4 + 4) + 100 * (2 * k * 1) ^ 2 * Real.exp (k * 1) ≤ (1 / 2) * Real.log T := by
    linarith only [(le_max_right _ _).trans hlog_M]
  have hK_exp : ((K + 1 : ℕ) : ℝ) ≤ Real.exp (4 / β0) := by
    have hL2_r : 1 / Real.log 2 + 2 ≤ L_2 T :=
      (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hL2_c)))
    have hK_le := genK_le_max_bound hβhi0 (by linarith only [hβhi_64]) one_lt_two hc0 (hc1.trans (by nlinarith only [hL2_1024])) (by linarith only [hT1000])
    set X : ℝ := (L_2 T) ^ 2 / c_β
    have hX_ge_L2 : L_2 T ≤ X := by dsimp only [X]; rw [le_div_iff₀ hc0]; nlinarith only [hc1, hL2_1024]
    have hX_pos : 0 < X := lt_of_lt_of_le hL2_pos hX_ge_L2
    have h4β0 : 4 * X ≤ 4 / β0 := by
      have h1 := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 4) hβ0_pos hβ0_cβ
      rw [show 4 / (c_β / (L_2 T) ^ 2) = 4 * X by dsimp only [X]; field_simp [hc0.ne', (sq_pos_of_pos hL2_pos).ne']] at h1
      exact h1
    have h1 : ((K + 1 : ℕ) : ℝ) ≤ X / Real.log 2 + 2 := by
      push_cast; linarith only [hK_le, div_le_div_of_nonneg_right (by linarith [Real.log_le_sub_one_of_pos hX_pos] : Real.log X ≤ X) hlog2_pos.le]
    have h2 : X / Real.log 2 + 2 ≤ 4 * X ^ 2 := by
      have hmul := mul_le_mul_of_nonneg_left (by linarith only [hL2_r, hX_ge_L2] : 1 / Real.log 2 ≤ X) hX_pos.le
      rw [mul_one_div, ← sq] at hmul; nlinarith only [hmul, hX_ge_L2, hL2_1024]
    have h3 : 4 * X ^ 2 ≤ Real.exp (4 * X) := by
      have hsq := pow_le_pow_left₀ (by linarith only [hX_pos]) (by linarith [Real.add_one_le_exp (2 * X)] : 2 * X ≤ Real.exp (2 * X)) 2
      rw [← Real.exp_nat_mul, show ((2 : ℕ) : ℝ) * (2 * X) = 4 * X by push_cast; ring] at hsq
      nlinarith only [hsq, show (2 * X) ^ 2 = 4 * X ^ 2 from by ring]
    exact h1.trans (h2.trans (h3.trans (Real.exp_le_exp.mpr h4β0)))
  have hreg4_small : 8 * (1 : ℝ) ^ 2 * L_2 T / (C₂_grid * genV0 C₂_grid β_hi 2 K) ≤
      Real.exp (-(96 * k * C₂_grid + 64 * C₂_grid)) := by
    have hL2_reg : 2 * (1 : ℝ) ^ 2 * Real.exp (96 * k * C₂_grid + 64 * C₂_grid) ≤ L_2 T :=
      (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hL2_c)))
    have hden : 4 * (L_2 T) ^ 2 ≤ C₂_grid * genV0 C₂_grid β_hi 2 K := by nlinarith only [hC2, hV0_ge_4L2sq, sq_nonneg (L_2 T)]
    calc 8 * (1 : ℝ) ^ 2 * L_2 T / (C₂_grid * genV0 C₂_grid β_hi 2 K)
        ≤ 8 * (1 : ℝ) ^ 2 * L_2 T / (4 * (L_2 T) ^ 2) := div_le_div_of_nonneg_left (by positivity) (by positivity) hden
      _ = 2 * (1 : ℝ) ^ 2 / L_2 T := by field_simp [hL2_pos.ne']; ring
      _ ≤ Real.exp (-(96 * k * C₂_grid + 64 * C₂_grid)) := by
          rw [div_le_iff₀ hL2_pos, Real.exp_neg, inv_mul_eq_div, le_div_iff₀' (Real.exp_pos _)]; linarith only [hL2_reg]
  have hSvar_all : ∀ i ≤ K, ∑ p ∈ primeSet (genCutoff β_hi 2 K T i),
      ‖c_prime (genCutoff β_hi 2 K T i) (shiftDelta T lamUnit (genBeta β_hi 2 K i)) p‖ ^ 2 / (p : ℝ) ≤
        Real.log (Real.log (genCutoff β_hi 2 K T i)) + 64 := fun i _ =>
    prime_sum_c_prime_sq_le_of_M_w_one hT1000 lamUnit_pos (genBeta_pos hβhi0 one_lt_two K i)
      ((by linarith [Real.add_one_le_exp (4 : ℝ)] : (2 : ℝ) ≤ Real.exp 4).trans
        (hx_min_e4.trans (Real.rpow_le_rpow_of_exponent_le hT1 (hβmin_le.trans (genBeta_mono hβhi0 one_lt_two K (Nat.zero_le i))))))
      (fun _ _ hle hu0 hu1 => abs_w_lambda_le_one_of_ge_lamUnit hle hu0 hu1)
  have hBFH_S : ∀ ρ ∈ zerosFinset T, ρ ∈ B_L T C₀ C₁ →
      ∀ β : ℝ, genBetaMin lamUnit T ≤ β → β ≤ β_hi →
        W_delta (alpha0 T) ρ.im ≤
          (P_x (T ^ β) (shiftDelta T lamUnit β) (((1 / 2 : ℝ) : ℂ) + (ρ.im : ℂ) * Complex.I) +
           Q_sq_x (T ^ β) (shiftDelta T lamUnit β) (((1 / 2 : ℝ) : ℂ) + (ρ.im : ℂ) * Complex.I)).re +
            C2OptLam C₁ lamUnit / β + C_const := fun ρ hZ hBL β hβ_lo hβ_hi' => by
    obtain ⟨_, hγ1, hγ2⟩ := mem_zerosFinset_iff.mp hZ
    have hβ_pos : 0 < β := lt_of_lt_of_le (genBetaMin_pos lamUnit_pos hT1000) hβ_lo
    have hx2 : 2 ≤ T ^ β := (by linarith [Real.add_one_le_exp (4 : ℝ)] : (2 : ℝ) ≤ Real.exp 4).trans
      (hx_min_e4.trans (Real.rpow_le_rpow_of_exponent_le hT1 hβ_lo))
    have hb_lo : 1 ≤ lamUnit / (2 * Real.pi * β) :=
      hB1_le.trans (div_le_div_of_nonneg_left lamUnit_pos.le (by positivity) (mul_le_mul_of_nonneg_left hβ_hi' (by positivity)))
    have hb_hi : lamUnit / (2 * Real.pi * β) ≤ b_max T := by
      rw [← div_genBetaMin_eq_b_max lamUnit_pos hT1000]
      exact div_le_div_of_nonneg_left lamUnit_pos.le (mul_pos (by positivity) (genBetaMin_pos lamUnit_pos hT1000))
        (mul_le_mul_of_nonneg_left hβ_lo (by positivity))
    have hδ_le : (1 + lamUnit / (2 * Real.pi * β)) * alpha0 T ≤ 3 / 2 := by
      have hα_pos : 0 < alpha0 T := alpha0_pos (by linarith [Real.pi_lt_four])
      have h1 := mul_le_mul_of_nonneg_right (by linarith only [hb_hi] : 1 + lamUnit / (2 * Real.pi * β) ≤ 1 + b_max T) hα_pos.le
      have h2 : b_max T * alpha0 T = 1 / L_2 T := by unfold b_max alpha0; field_simp [Real.pi_pos.ne', hLT.ne', hL2_pos.ne']
      have h3 : alpha0 T ≤ 1 := by unfold alpha0; rw [div_le_one hLT]; linarith only [hL_ratio, hlogT_12, Real.pi_lt_four]
      have h4 : 1 / L_2 T ≤ 1 / 2 := div_le_div_of_nonneg_left zero_le_one zero_lt_two (by linarith only [hL2_1024])
      linarith only [h1, h2, h3, h4]
    have hWhit : ρ ∈ B_Whit T C₀ C₁ 1 := by rwa [B_Whit_one_eq_B_L]
    have hpt := hBFH_raw hRH hT1000 hC₀ hC₁ le_rfl hWhit hγ1.le hγ2 lamUnit_pos hβ_pos (by linarith only [hβ_hi', hβhi_64]) hx2 hb_lo hb_hi hδ_le
    dsimp only at hpt; unfold shiftDelta; linarith only [hpt]
  have hJ_out := hJ_raw hRH hk hC₀ (B_L_subset_B_2 T C₀ C₁) hC2bfh0 hC2_le hC2 hCconst hβhi0 (by linarith only [hβhi_64])
    one_lt_two le_rfl hA1 le_rfl lamUnit_pos lamUnit_le_one (by norm_num) le_rfl (by norm_num)
    (by linarith only [hβhi_64]) (by linarith only [hβhi_64]) hA_step hc0 le_rfl hT_bfm
    hL2_a hSvar_le hL_ratio hβ0_cβ hβmin_le hx_min_e4 hlog_x0 hx0_sp hsmall_sp hm0_le hCconst_le hV0_64
    hVmax_big hElen0 hElen1 hSmallLen hlogT_big hXlen_T hkeff hkeff_logT hK_exp hreg4_small
    (fun _ _ hle hu0 hu1 => abs_w_lambda_le_one_of_ge_lamUnit hle hu0 hu1) hSvar_all hBFH_S
  refine hJ_out.trans_eq ?_; dsimp only [K_Har]; ring

/-! ## 3. Four Growing `C₀^*(T)` Ceilings on `B_L(C₀(T), C₁)` at `k = 1` -/

/-- `B_L` Ceiling 1 (`O(T)`): `C₀(T) = O(1) ⟹ J_{-1}^{B_L}(T; C₀(T), C₁) = O(T)`. -/
theorem B_L_growing_C0_O_T {C₁ M : ℝ} {C₀ : ℝ → ℝ} (hRH : RiemannHypothesis)
    (hC₁ : 0 ≤ C₁) (hM : 1 ≤ M) (hC₀ : ∀ᶠ T : ℝ in atTop, 1 ≤ C₀ T ∧ C₀ T ≤ M) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ T : ℝ in atTop, J_neg_subset 1 T (B_L T (C₀ T) C₁) ≤ K * T := by
  obtain ⟨K_Har, T₀, hK, _, hbd⟩ := B_L_J_neg_uniform_C0 (k := 1) hRH zero_lt_one hC₁
  refine ⟨M * K_Har, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop T₀, eventually_gt_atTop (0 : ℝ), hC₀] with T hT hTpos ⟨hlo, hhi⟩
  have h1 := hbd hT hlo
  simp only [sub_self, sq, mul_zero, Real.rpow_zero, mul_one, Real.rpow_one] at h1
  exact h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hhi hK.le) hTpos.le)

/-- `B_L` Ceiling 2 (`T L_2^{o(1)}`): `C₀(T) = L_2(T)^{o(1)} ⟹ J_{-1}^{B_L}(T; C₀(T), C₁) ≤ T L_2(T)^{o(1)}`. -/
theorem B_L_growing_C0_T_L2_o1 {C₁ : ℝ} {C₀ : ℝ → ℝ} (hRH : RiemannHypothesis)
    (hC₁ : 0 ≤ C₁) (hC₀_ge1 : ∀ᶠ T : ℝ in atTop, 1 ≤ C₀ T)
    (hC₀_ub : ∀ η : ℝ, 0 < η → ∀ᶠ T : ℝ in atTop, C₀ T ≤ (MultiscaleBulk.Bulk.L_2 T) ^ η) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ T : ℝ in atTop,
      J_neg_subset 1 T (B_L T (C₀ T) C₁) ≤ T * (MultiscaleBulk.Bulk.L_2 T) ^ ε := by
  obtain ⟨K_Har, T₀, hK, _, hbd⟩ := B_L_J_neg_uniform_C0 (k := 1) hRH zero_lt_one hC₁
  intro ε hε
  filter_upwards [eventually_ge_atTop T₀, eventually_gt_atTop (0 : ℝ), hC₀_ge1, hC₀_ub (ε / 2) (half_pos hε),
    ((tendsto_rpow_atTop (half_pos hε)).comp tendsto_L2_atTop).eventually (eventually_ge_atTop K_Har),
    tendsto_L2_atTop.eventually (eventually_gt_atTop (0 : ℝ))] with T hT hTpos hlo hhi hKpow hL2pos
  have h1 := hbd hT hlo
  simp only [sub_self, sq, mul_zero, Real.rpow_zero, mul_one, Real.rpow_one] at h1
  calc J_neg_subset 1 T (B_L T (C₀ T) C₁)
      ≤ C₀ T * K_Har * T := h1
    _ ≤ (MultiscaleBulk.Bulk.L_2 T) ^ (ε / 2) * (MultiscaleBulk.Bulk.L_2 T) ^ (ε / 2) * T :=
        mul_le_mul_of_nonneg_right (mul_le_mul hhi hKpow hK.le (Real.rpow_nonneg hL2pos.le _)) hTpos.le
    _ = T * (MultiscaleBulk.Bulk.L_2 T) ^ ε := by rw [← Real.rpow_add hL2pos, mul_comm, show ε / 2 + ε / 2 = ε by ring]

/-- `B_L` Ceiling 3 (`T L_T^{o(1)}`): `C₀(T) = L_T(T)^{o(1)} ⟹ J_{-1}^{B_L}(T; C₀(T), C₁) ≤ T L_T(T)^{o(1)}`. -/
theorem B_L_growing_C0_T_LT_o1 {C₁ : ℝ} {C₀ : ℝ → ℝ} (hRH : RiemannHypothesis)
    (hC₁ : 0 ≤ C₁) (hC₀_ge1 : ∀ᶠ T : ℝ in atTop, 1 ≤ C₀ T)
    (hC₀_ub : ∀ η : ℝ, 0 < η → ∀ᶠ T : ℝ in atTop, C₀ T ≤ (MultiscaleBulk.Bulk.L_T T) ^ η) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ T : ℝ in atTop,
      J_neg_subset 1 T (B_L T (C₀ T) C₁) ≤ T * (MultiscaleBulk.Bulk.L_T T) ^ ε := by
  obtain ⟨K_Har, T₀, hK, _, hbd⟩ := B_L_J_neg_uniform_C0 (k := 1) hRH zero_lt_one hC₁
  intro ε hε
  filter_upwards [eventually_ge_atTop T₀, eventually_gt_atTop (0 : ℝ), hC₀_ge1, hC₀_ub (ε / 2) (half_pos hε),
    ((tendsto_rpow_atTop (half_pos hε)).comp tendsto_LT_atTop).eventually (eventually_ge_atTop K_Har),
    tendsto_LT_atTop.eventually (eventually_gt_atTop (0 : ℝ))] with T hT hTpos hlo hhi hKpow hLTpos
  have h1 := hbd hT hlo
  simp only [sub_self, sq, mul_zero, Real.rpow_zero, mul_one, Real.rpow_one] at h1
  calc J_neg_subset 1 T (B_L T (C₀ T) C₁)
      ≤ C₀ T * K_Har * T := h1
    _ ≤ (MultiscaleBulk.Bulk.L_T T) ^ (ε / 2) * (MultiscaleBulk.Bulk.L_T T) ^ (ε / 2) * T :=
        mul_le_mul_of_nonneg_right (mul_le_mul hhi hKpow hK.le (Real.rpow_nonneg hLTpos.le _)) hTpos.le
    _ = T * (MultiscaleBulk.Bulk.L_T T) ^ ε := by rw [← Real.rpow_add hLTpos, mul_comm, show ε / 2 + ε / 2 = ε by ring]

/-- `B_L` Ceiling 4 (`T^{1 + o(1)}`): `C₀(T) = T^{o(1)} ⟹ J_{-1}^{B_L}(T; C₀(T), C₁) ≤ T^{1 + o(1)}`. -/
theorem B_L_growing_C0_T_one_add_o1 {C₁ : ℝ} {C₀ : ℝ → ℝ} (hRH : RiemannHypothesis)
    (hC₁ : 0 ≤ C₁) (hC₀_ge1 : ∀ᶠ T : ℝ in atTop, 1 ≤ C₀ T)
    (hC₀_ub : ∀ η : ℝ, 0 < η → ∀ᶠ T : ℝ in atTop, C₀ T ≤ T ^ η) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ T : ℝ in atTop,
      J_neg_subset 1 T (B_L T (C₀ T) C₁) ≤ T ^ (1 + ε) := by
  obtain ⟨K_Har, T₀, hK, _, hbd⟩ := B_L_J_neg_uniform_C0 (k := 1) hRH zero_lt_one hC₁
  intro ε hε
  filter_upwards [eventually_ge_atTop T₀, eventually_gt_atTop (0 : ℝ), hC₀_ge1, hC₀_ub (ε / 2) (half_pos hε),
    (tendsto_rpow_atTop (half_pos hε)).eventually (eventually_ge_atTop K_Har)] with T hT hTpos hlo hhi hKpow
  have h1 := hbd hT hlo
  simp only [sub_self, sq, mul_zero, Real.rpow_zero, mul_one, Real.rpow_one] at h1
  calc J_neg_subset 1 T (B_L T (C₀ T) C₁)
      ≤ C₀ T * K_Har * T := h1
    _ ≤ T ^ (ε / 2) * T ^ (ε / 2) * T :=
        mul_le_mul_of_nonneg_right (mul_le_mul hhi hKpow hK.le (Real.rpow_nonneg hTpos.le _)) hTpos.le
    _ = T ^ (1 + ε) := by
        rw [show T ^ (ε / 2) * T ^ (ε / 2) * T = T ^ (ε / 2) * T ^ (ε / 2) * T ^ (1 : ℝ) by rw [Real.rpow_one],
          ← Real.rpow_add hTpos, ← Real.rpow_add hTpos]; congr 1; ring

/-! ## 4. Growing `C₀^*(T)` Ceilings on `B_2(C₀(T))` at `k = 1` (Zero `BLD`, Zero `B_L`) -/

/-- `B_2` Ceiling 1 (`O(T)`): `C₀(T) = O(1) ⟹ J_{-1}^{B_2}(T; C₀(T)) = O(T)` (zero `BLD`/`B_L`). -/
theorem B_2_growing_C0_O_T {M : ℝ} {C₀ : ℝ → ℝ} (hRH : RiemannHypothesis)
    (hM : 2 ≤ M) (hC₀ : ∀ᶠ T : ℝ in atTop, C₀ T ≤ M) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ T : ℝ in atTop, J_neg_subset 1 T (B_2 T (C₀ T)) ≤ K * T := by
  obtain ⟨K_B2, T₀, hK, _, hbd⟩ := J_neg_one_B2_O_T hM
  refine ⟨K_B2, hK, ?_⟩
  filter_upwards [eventually_ge_atTop T₀, hC₀] with T hT hhi
  exact (J_neg_subset_mono 1 T (B_2_mono_C0 hhi)).trans (hbd hRH hT)

/-- `B_2` Ceiling 2 & 3 (`T L_2^{o(1)}` & `T L_T^{o(1)}`): `C₀(T) = O(1)` immediately achieves
both `T L_2(T)^{o(1)}` and `T L_T(T)^{o(1)}` on `B_2(C₀(T))`. -/
theorem B_2_growing_C0_T_L2_and_LT_o1 {M : ℝ} {C₀ : ℝ → ℝ} (hRH : RiemannHypothesis)
    (hM : 2 ≤ M) (hC₀ : ∀ᶠ T : ℝ in atTop, C₀ T ≤ M) :
    (∀ ε : ℝ, 0 < ε → ∀ᶠ T : ℝ in atTop, J_neg_subset 1 T (B_2 T (C₀ T)) ≤ T * (MultiscaleBulk.Bulk.L_2 T) ^ ε) ∧
    (∀ ε : ℝ, 0 < ε → ∀ᶠ T : ℝ in atTop, J_neg_subset 1 T (B_2 T (C₀ T)) ≤ T * (MultiscaleBulk.Bulk.L_T T) ^ ε) := by
  obtain ⟨K, hK, hOT⟩ := B_2_growing_C0_O_T hRH hM hC₀
  refine ⟨fun ε hε => ?_, fun ε hε => ?_⟩
  · filter_upwards [hOT, eventually_gt_atTop (0 : ℝ),
      ((tendsto_rpow_atTop hε).comp tendsto_L2_atTop).eventually (eventually_ge_atTop K)] with T hT hTpos hL2
    exact hT.trans (by rw [mul_comm]; exact mul_le_mul_of_nonneg_left hL2 hTpos.le)
  · filter_upwards [hOT, eventually_gt_atTop (0 : ℝ),
      ((tendsto_rpow_atTop hε).comp tendsto_LT_atTop).eventually (eventually_ge_atTop K)] with T hT hTpos hLT
    exact hT.trans (by rw [mul_comm]; exact mul_le_mul_of_nonneg_left hLT hTpos.le)

/-- **`B_2` Ceiling 4 (`exp(o(L_2²)) ⟹ T^{1 + o(1)}`, `optimal-lambda closure` Thm. 2(1)):**
Under `RiemannHypothesis` alone (zero `BLD`, zero `B_L`), for ANY growing `C₀(T) ≥ 1` with
`C₀(T) = exp(o(L_2(T)²))` (i.e. `∀ η > 0, ∀ᶠ T, C₀ T ≤ exp(η * L_2(T)²)`):
`∀ ε > 0, ∀ᶠ T in atTop, J_neg_subset 1 T (B_2 T (C₀ T)) ≤ T ^ (1 + ε)`. -/
theorem B_2_growing_C0_exp_o_L2sq_T_one_add_o1 {C₀ : ℝ → ℝ} (hRH : RiemannHypothesis)
    (hC₀_ge1 : ∀ᶠ T : ℝ in atTop, 1 ≤ C₀ T)
    (hC₀_ub : ∀ η : ℝ, 0 < η → ∀ᶠ T : ℝ in atTop, C₀ T ≤ Real.exp (η * (MultiscaleBulk.Bulk.L_2 T) ^ 2)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ T : ℝ in atTop, J_neg_subset 1 T (B_2 T (C₀ T)) ≤ T ^ (1 + ε) := by
  obtain ⟨c_δ, K_hor, T_hor, hcδ, hKhor, hThor, hMhor⟩ := M_hor_total_one_at_delta1
  intro ε hε
  set c_sq : ℝ := (c_δ / (2 * Real.pi)) ^ 2
  have hcsq_pos : 0 < c_sq := by positivity
  set η : ℝ := min (ε / (12 * c_sq)) (ε / 12)
  have hη_pos : 0 < η := lt_min (div_pos hε (by positivity)) (div_pos hε (by norm_num))
  set K_const : ℝ := (2 * Real.pi * Real.exp (1 - Real.pi)) ^ (2 : ℝ) * Real.exp 2 * (K_hor / c_δ)
  have hKconst_pos : 0 < K_const := by positivity
  have hsqrt_tend : Tendsto (fun T : ℝ => (MultiscaleBulk.Bulk.L_T T) ^ (1 / 2 : ℝ) / MultiscaleBulk.Bulk.L_2 T) atTop atTop := by
    have h1 : ∀ᶠ T : ℝ in atTop, (MultiscaleBulk.Bulk.L_T T) ^ (1 / 4 : ℝ) ≤
        (MultiscaleBulk.Bulk.L_T T) ^ (1 / 2 : ℝ) / MultiscaleBulk.Bulk.L_2 T := by
      filter_upwards [eventually_B25_L2_le_LT_rpow (η := 1 / 4) (by norm_num),
        tendsto_LT_atTop.eventually (eventually_gt_atTop (0 : ℝ)),
        tendsto_L2_atTop.eventually (eventually_gt_atTop (0 : ℝ))] with T hL2 hLT hL2p
      rw [le_div_iff₀ hL2p]
      calc (MultiscaleBulk.Bulk.L_T T) ^ (1 / 4 : ℝ) * MultiscaleBulk.Bulk.L_2 T
          ≤ (MultiscaleBulk.Bulk.L_T T) ^ (1 / 4 : ℝ) * (MultiscaleBulk.Bulk.L_T T) ^ (1 / 4 : ℝ) :=
            mul_le_mul_of_nonneg_left hL2 (Real.rpow_nonneg hLT.le _)
        _ = (MultiscaleBulk.Bulk.L_T T) ^ (1 / 2 : ℝ) := by rw [← Real.rpow_add hLT]; norm_num
    exact tendsto_atTop_mono' atTop h1 ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp tendsto_LT_atTop)
  filter_upwards [eventually_ge_atTop (max T_hor 1000), hC₀_ge1, hC₀_ub η hη_pos,
    eventually_B25_L2_le_LT_rpow (η := 1 / 2) (by norm_num),
    hsqrt_tend.eventually (eventually_ge_atTop (4 * Real.pi / c_δ + 1)),
    (tendsto_rpow_atTop (div_pos hε (by norm_num : (0 : ℝ) < 4))).eventually (eventually_ge_atTop K_const),
    tendsto_L2_atTop.eventually (eventually_ge_atTop (1 : ℝ)),
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp tendsto_LT_atTop).eventually (eventually_ge_atTop (2 * c_δ))]
    with T hT hC0_1 hC0_hi hL2_sqrt hsqrt_big hT_eps4 hL2_1 hLT_cδ
  have hT_hor : T_hor ≤ T := (le_max_left _ _).trans hT
  have hT1000 : 1000 ≤ T := (le_max_right _ _).trans hT
  have hT_pos : 0 < T := by linarith only [hT1000]
  have hT_pi : 2 * Real.pi < T := by linarith [Real.pi_lt_four]
  have hLT_pos : 0 < MultiscaleBulk.Bulk.L_T T := L_T_pos hT_pi
  have hL2_pos : 0 < MultiscaleBulk.Bulk.L_2 T := by linarith only [hL2_1]
  have hα_pos : 0 < alpha0 T := alpha0_pos hT_pi
  set δ₁ : ℝ := c_δ * (MultiscaleBulk.Bulk.L_T T) ^ (-(1 / 2 : ℝ)) * (MultiscaleBulk.Bulk.L_2 T) ^ (-(1 : ℝ))
  set b : ℝ := δ₁ / alpha0 T - 1
  have h1b_eq : (1 + b) * alpha0 T = δ₁ := by dsimp only [b]; field_simp [hα_pos.ne']; ring
  have hδ1_div_α : δ₁ / alpha0 T = (c_δ / (2 * Real.pi)) * ((MultiscaleBulk.Bulk.L_T T) ^ (1 / 2 : ℝ) / MultiscaleBulk.Bulk.L_2 T) := by
    have hpow : (MultiscaleBulk.Bulk.L_T T) ^ (-(1 / 2 : ℝ)) * MultiscaleBulk.Bulk.L_T T = (MultiscaleBulk.Bulk.L_T T) ^ (1 / 2 : ℝ) := by
      conv_lhs => rhs; rw [← Real.rpow_one (MultiscaleBulk.Bulk.L_T T)]
      rw [← Real.rpow_add hLT_pos]; norm_num
    calc δ₁ / alpha0 T
        = (c_δ / (2 * Real.pi)) * (((MultiscaleBulk.Bulk.L_T T) ^ (-(1 / 2 : ℝ)) * MultiscaleBulk.Bulk.L_T T) / MultiscaleBulk.Bulk.L_2 T) := by
            dsimp only [δ₁]; unfold alpha0; rw [Real.rpow_neg_one]; field_simp [Real.pi_pos.ne', hLT_pos.ne', hL2_pos.ne']
      _ = (c_δ / (2 * Real.pi)) * ((MultiscaleBulk.Bulk.L_T T) ^ (1 / 2 : ℝ) / MultiscaleBulk.Bulk.L_2 T) := by rw [hpow]
  have hb_ge1 : 1 ≤ b := by
    dsimp only [b]; rw [hδ1_div_α]
    have hm := mul_le_mul_of_nonneg_left hsqrt_big (show 0 ≤ c_δ / (2 * Real.pi) by positivity)
    rw [mul_add, show c_δ / (2 * Real.pi) * (4 * Real.pi / c_δ) = 2 by field_simp [Real.pi_pos.ne', hcδ.ne']; ring] at hm
    linarith only [hm, show 0 ≤ c_δ / (2 * Real.pi) * 1 by positivity]
  have hδ1_le : δ₁ ≤ 3 / 2 := by
    dsimp only [δ₁]
    rw [Real.rpow_neg hLT_pos.le, Real.rpow_neg_one]
    have h1 : c_δ * ((MultiscaleBulk.Bulk.L_T T) ^ (1 / 2 : ℝ))⁻¹ ≤ 1 / 2 := by
      rw [mul_inv_le_iff₀ (Real.rpow_pos_of_pos hLT_pos _)]; dsimp only [Function.comp_apply] at hLT_cδ; linarith only [hLT_cδ]
    have h2 : (MultiscaleBulk.Bulk.L_2 T)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hL2_1
    have := mul_le_mul h1 h2 (inv_nonneg.mpr hL2_pos.le) (by norm_num)
    linarith only [this]
  have htr := J_neg_B2_le_M_hor_shift_transfer hRH zero_lt_one hC0_1 hT1000 hb_ge1 (by rw [h1b_eq]; exact hδ1_le)
    (Set.Subset.refl (B_2 T (C₀ T)))
  rw [h1b_eq] at htr
  have hM_sub : M_hor_subset 1 T δ₁ (B_2 T (C₀ T)) ≤ M_hor_total 1 T δ₁ :=
    M_hor_subset_le_total 1 T δ₁ (B_2 T (C₀ T))
  have hM_tot : M_hor_total 1 T δ₁ ≤ (K_hor / c_δ) * T * (MultiscaleBulk.Bulk.L_T T) ^ (2 : ℝ) := by
    have h1 := hMhor hRH hT_hor
    have hδ1_inv : δ₁⁻¹ = c_δ⁻¹ * (MultiscaleBulk.Bulk.L_T T) ^ (1 / 2 : ℝ) * MultiscaleBulk.Bulk.L_2 T := by
      dsimp only [δ₁]; rw [mul_inv, mul_inv, Real.rpow_neg hLT_pos.le, inv_inv, Real.rpow_neg_one, inv_inv]
    have hpow : (MultiscaleBulk.Bulk.L_T T) ^ (1 / 2 : ℝ) * MultiscaleBulk.Bulk.L_2 T ≤ MultiscaleBulk.Bulk.L_T T := by
      calc _ ≤ (MultiscaleBulk.Bulk.L_T T) ^ (1 / 2 : ℝ) * (MultiscaleBulk.Bulk.L_T T) ^ (1 / 2 : ℝ) :=
            mul_le_mul_of_nonneg_left hL2_sqrt (Real.rpow_nonneg hLT_pos.le _)
        _ = MultiscaleBulk.Bulk.L_T T := by rw [← Real.rpow_add hLT_pos]; norm_num
    have hsq : MultiscaleBulk.Bulk.L_T T * MultiscaleBulk.Bulk.L_T T = (MultiscaleBulk.Bulk.L_T T) ^ (2 : ℝ) := by rw [Real.rpow_two]; ring
    calc M_hor_total 1 T δ₁ ≤ K_hor * T * MultiscaleBulk.Bulk.L_T T * δ₁⁻¹ := h1
      _ = (K_hor / c_δ) * T * MultiscaleBulk.Bulk.L_T T * ((MultiscaleBulk.Bulk.L_T T) ^ (1 / 2 : ℝ) * MultiscaleBulk.Bulk.L_2 T) := by rw [hδ1_inv]; ring
      _ ≤ (K_hor / c_δ) * T * MultiscaleBulk.Bulk.L_T T * MultiscaleBulk.Bulk.L_T T := mul_le_mul_of_nonneg_left hpow (by positivity)
      _ = (K_hor / c_δ) * T * (MultiscaleBulk.Bulk.L_T T) ^ (2 : ℝ) := by rw [mul_assoc, hsq]
  have hlogC0_le : Real.log (C₀ T) ≤ η * (MultiscaleBulk.Bulk.L_2 T) ^ 2 := by
    rw [← Real.log_exp (η * (MultiscaleBulk.Bulk.L_2 T) ^ 2)]; exact Real.log_le_log (by linarith only [hC0_1]) hC0_hi
  have hlog1b_pi : Real.log (1 + b) ≤ Real.pi * b := by
    have h1 : Real.log (1 + b) ≤ b := by linarith [Real.log_le_sub_one_of_pos (by linarith only [hb_ge1] : (0 : ℝ) < 1 + b)]
    nlinarith only [h1, hb_ge1, Real.pi_gt_three]
  have hb_sq_le : b ^ 2 + 2 * b ≤ 3 * (c_sq * (MultiscaleBulk.Bulk.L_T T / (MultiscaleBulk.Bulk.L_2 T) ^ 2)) := by
    have h1 : b ^ 2 + 2 * b ≤ 3 * (1 + b) ^ 2 := by nlinarith only [hb_ge1]
    have h1b_sq : (1 + b) ^ 2 = c_sq * (MultiscaleBulk.Bulk.L_T T / (MultiscaleBulk.Bulk.L_2 T) ^ 2) := by
      have h1b : 1 + b = (c_δ / (2 * Real.pi)) * ((MultiscaleBulk.Bulk.L_T T) ^ (1 / 2 : ℝ) / MultiscaleBulk.Bulk.L_2 T) := by
        dsimp only [b]; linarith only [hδ1_div_α]
      dsimp only [c_sq]
      rw [h1b, mul_pow, div_pow ((MultiscaleBulk.Bulk.L_T T) ^ (1 / 2 : ℝ)),
        ← Real.rpow_natCast ((MultiscaleBulk.Bulk.L_T T) ^ (1 / 2 : ℝ)) 2, ← Real.rpow_mul hLT_pos.le]; norm_num
    linarith only [h1, h1b_sq]
  have hC0_exp : C₀ T * Real.exp (2 * ((1 / 2 : ℝ) * (b ^ 2 + 2 * b) * Real.log (C₀ T) + Real.log (1 + b) - Real.pi * b + 1)) ≤
      Real.exp 2 * T ^ (3 * ε / 4) := by
    have hC0_eq : C₀ T = Real.exp (Real.log (C₀ T)) := (Real.exp_log (by linarith only [hC0_1])).symm
    rw [hC0_eq, Real.log_exp, ← Real.exp_add, show Real.exp 2 * T ^ (3 * ε / 4) = Real.exp (2 + (3 * ε / 4) * Real.log T) by
      rw [Real.rpow_def_of_pos hT_pos, ← Real.exp_add]; congr 1; ring]
    refine Real.exp_le_exp.mpr ?_
    have hlogC0_nn : 0 ≤ Real.log (C₀ T) := Real.log_nonneg hC0_1
    have hprod_le : (b ^ 2 + 2 * b) * Real.log (C₀ T) ≤ (3 * c_sq * η) * MultiscaleBulk.Bulk.L_T T := by
      calc (b ^ 2 + 2 * b) * Real.log (C₀ T)
          ≤ (3 * (c_sq * (MultiscaleBulk.Bulk.L_T T / (MultiscaleBulk.Bulk.L_2 T) ^ 2))) * (η * (MultiscaleBulk.Bulk.L_2 T) ^ 2) :=
            mul_le_mul hb_sq_le hlogC0_le hlogC0_nn (by positivity)
        _ = (3 * c_sq * η) * MultiscaleBulk.Bulk.L_T T := by field_simp [(sq_pos_of_pos hL2_pos).ne']
    have h3cη : 3 * c_sq * η ≤ ε / 4 := by
      have h1 : η ≤ ε / (12 * c_sq) := min_le_left _ _
      have hm := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 3 * c_sq by positivity)
      rw [show 3 * c_sq * (ε / (12 * c_sq)) = ε / 4 by field_simp [hcsq_pos.ne']; ring] at hm
      exact hm
    have hlogC0_eps : Real.log (C₀ T) ≤ (ε / 4) * Real.log T := by
      have hL2sq_LT : (MultiscaleBulk.Bulk.L_2 T) ^ 2 ≤ MultiscaleBulk.Bulk.L_T T := by
        calc (MultiscaleBulk.Bulk.L_2 T) ^ 2 ≤ ((MultiscaleBulk.Bulk.L_T T) ^ (1 / 2 : ℝ)) ^ 2 := pow_le_pow_left₀ hL2_pos.le hL2_sqrt 2
          _ = MultiscaleBulk.Bulk.L_T T := by rw [← Real.rpow_natCast, ← Real.rpow_mul hLT_pos.le]; norm_num
      have hη_le : η ≤ ε / 12 := min_le_right _ _
      have hLT_le := L_T_le_log hT_pos
      nlinarith only [hlogC0_le, hL2sq_LT, hη_le, hLT_le, hLT_pos, hε]
    have hLT_le := L_T_le_log hT_pos
    nlinarith only [hprod_le, h3cη, hlogC0_eps, hlog1b_pi, hLT_le, hLT_pos, hε]
  have hLT_cancel : (MultiscaleBulk.Bulk.L_T T) ^ (-(2 * (1 : ℝ))) * (MultiscaleBulk.Bulk.L_T T) ^ (2 : ℝ) = 1 := by
    rw [← Real.rpow_add hLT_pos]; norm_num
  have htr1 : J_neg_subset 1 T (B_2 T (C₀ T)) ≤
      (2 * Real.pi * Real.exp (1 - Real.pi)) ^ (2 : ℝ) * (C₀ T * Real.exp (2 * ((1 / 2 : ℝ) * (b ^ 2 + 2 * b) * Real.log (C₀ T) + Real.log (1 + b) - Real.pi * b + 1))) *
        ((K_hor / c_δ) * T) := by
    have hstep := htr.trans (mul_le_mul_of_nonneg_left (hM_sub.trans hM_tot) (by positivity))
    calc J_neg_subset 1 T (B_2 T (C₀ T))
        ≤ _ := hstep
      _ = (2 * Real.pi * Real.exp (1 - Real.pi)) ^ (2 : ℝ) *
            (C₀ T * Real.exp (2 * ((1 / 2 : ℝ) * (b ^ 2 + 2 * b) * Real.log (C₀ T) + Real.log (1 + b) - Real.pi * b + 1))) *
            ((K_hor / c_δ) * T) * ((MultiscaleBulk.Bulk.L_T T) ^ (-(2 * (1 : ℝ))) * (MultiscaleBulk.Bulk.L_T T) ^ (2 : ℝ)) := by
          rw [Real.rpow_one, mul_one]; ring
      _ = _ := by rw [hLT_cancel, mul_one]
  calc J_neg_subset 1 T (B_2 T (C₀ T))
      ≤ (2 * Real.pi * Real.exp (1 - Real.pi)) ^ (2 : ℝ) * (Real.exp 2 * T ^ (3 * ε / 4)) * ((K_hor / c_δ) * T) :=
        htr1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hC0_exp (by positivity)) (by positivity))
    _ = K_const * (T * T ^ (3 * ε / 4)) := by dsimp only [K_const]; ring
    _ ≤ T ^ (ε / 4) * (T * T ^ (3 * ε / 4)) := mul_le_mul_of_nonneg_right hT_eps4 (by positivity)
    _ = T ^ (1 + ε) := by
        rw [show T ^ (ε / 4) * (T * T ^ (3 * ε / 4)) = T ^ (1 : ℝ) * T ^ (ε / 4) * T ^ (3 * ε / 4) by rw [Real.rpow_one]; ring,
          ← Real.rpow_add hT_pos, ← Real.rpow_add hT_pos]; congr 1; ring

/-! ## 5. Concrete Non-Vacuity Witness -/

/-- Concrete non-vacuity witness for `GrowingCeilings`:
under RH, `C₀(T) = 2` achieves `O(T)` on `B_L(2, 10)` and `B_2(2)`, and `C₀(T) = exp(L_2(T))`
achieves `T^{1 + o(1)}` on `B_2(exp(L_2(T)))`! -/
example (hRH : RiemannHypothesis) :
    (∃ K : ℝ, 0 < K ∧ ∀ᶠ T : ℝ in atTop, J_neg_subset 1 T (B_L T 2 10) ≤ K * T) ∧
    (∃ K : ℝ, 0 < K ∧ ∀ᶠ T : ℝ in atTop, J_neg_subset 1 T (B_2 T 2) ≤ K * T) ∧
    (∀ ε : ℝ, 0 < ε → ∀ᶠ T : ℝ in atTop, J_neg_subset 1 T (B_2 T (Real.exp (MultiscaleBulk.Bulk.L_2 T))) ≤ T ^ (1 + ε)) := by
  refine ⟨B_L_growing_C0_O_T (M := 2) hRH (by norm_num) (by norm_num) (Eventually.of_forall fun _ => ⟨by norm_num, le_rfl⟩),
    B_2_growing_C0_O_T (M := 2) hRH le_rfl (Eventually.of_forall fun _ => le_rfl),
    B_2_growing_C0_exp_o_L2sq_T_one_add_o1 hRH ?_ ?_⟩
  · filter_upwards [tendsto_L2_atTop.eventually (eventually_ge_atTop (0 : ℝ))] with T hL2
    exact Real.one_le_exp hL2
  · intro η hη
    filter_upwards [tendsto_L2_atTop.eventually (eventually_ge_atTop (1 / η))] with T hL2
    refine Real.exp_le_exp.mpr ?_
    have h1 : 1 ≤ η * MultiscaleBulk.Bulk.L_2 T := (div_le_iff₀' hη).mp hL2
    nlinarith only [h1, hL2, show 0 < 1 / η from by positivity]

end

end MultiscaleBulk.OptB2Closure
