/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import MultiscaleBulk.OptB2Closure.OptLambdaSeamCCaseB
import MultiscaleBulk.OptB2Closure.OptLambdaExtremeBlocks

/-!
# Paper B2-5 v2.0.0 — General-`k` Optimal-`λ_*` Seam (c) Integral (`OptLambdaSeamC`)

100% pure-Mathlib (`Bucket B = 0`, zero `sorry`, standard axioms only) Seam (c) integral bound on
`[B_k * L_2 T, V0 C0' T]` (`B_k = max 60 (12 * (2 k + 3))`) for ALL `0 < k ≤ κ_H / 2`
(`κ_H = α_H / (α_H - 1) ≥ 2`) under `HasPolyShiftDom`:

- `opt_lambda_seam_c_integral_disc`:
  `∫ V in (B_k * L_2 T)..(V0 C0' T), (2 * k) * exp (2 * k * V) * P_disc_sub T S {t | V < W_delta (alpha0 T) t} ≤ ε * (alpha0 T) ^ (-(k ^ 2))`.

Combines `opt_seam_c_case_a_k_disc` (`OptLambdaSeamCCaseA`), `opt_seam_c_case_b_bin_le`
(`OptLambdaSeamCCaseB`), `opt_seam_c_tilted_moment_k_disc`, and `bfh_lemma23_variance_P1`.
-/

set_option autoImplicit false

open scoped BigOperators Classical
open Complex Real Finset MeasureTheory Set Filter
open MultiscaleBulk.Bulk
open HardGapBarrier1
open MicroWindow
open MicroWindow.SeamC
  (W_delta L_delta P_disc E_disc P_x Q_sq_x P_1 c_prime primeSet x0 beta0 V0
   bfh_lemma23_variance_P1 bfh_lemma24_disc_moment bfh_lemma24_sq_disc_moment P_disc_mono)

namespace MultiscaleBulk.OptB2Closure

noncomputable section

private lemma log_T_ge_L2_pow35 {T : ℝ}
    (hL2_huge : (10 ^ 20 : ℝ) ≤ MicroWindow.SeamC.L_2 T) (hlogT_pos : 0 < Real.log T) :
    1000 * (MicroWindow.SeamC.L_2 T) ^ 35 ≤ Real.log T := by
  have hL2_pos : 0 < MicroWindow.SeamC.L_2 T := by linarith only [hL2_huge]
  have h39 := pow_le_pow_left₀ (by positivity)
    (by linarith only [Real.add_one_le_exp (MicroWindow.SeamC.L_2 T / 39)] :
      MicroWindow.SeamC.L_2 T / 39 ≤ Real.exp (MicroWindow.SeamC.L_2 T / 39)) 39
  rw [← Real.exp_nat_mul, show ((39 : ℕ) : ℝ) * (MicroWindow.SeamC.L_2 T / 39) = MicroWindow.SeamC.L_2 T by norm_num; ring,
    show Real.exp (MicroWindow.SeamC.L_2 T) = Real.log T from Real.exp_log hlogT_pos,
    div_pow, div_le_iff₀ (by positivity)] at h39
  have h1 : 1000 * (39 : ℝ) ^ 39 ≤ (MicroWindow.SeamC.L_2 T) ^ 4 := by
    have h39_3 : (39 : ℝ) ^ 3 ≤ (10 ^ 5 : ℝ) := by norm_num
    have h39_39 : (39 : ℝ) ^ 39 ≤ (10 ^ 5 : ℝ) ^ 13 := by
      have := pow_le_pow_left₀ (by positivity) h39_3 13
      rwa [← pow_mul] at this
    have h2 : (10 ^ 20 : ℝ) ^ 4 ≤ (MicroWindow.SeamC.L_2 T) ^ 4 := pow_le_pow_left₀ (by positivity) hL2_huge 4
    have h10 : 1000 * (10 ^ 5 : ℝ) ^ 13 ≤ (10 ^ 20 : ℝ) ^ 4 := by
      rw [← pow_mul, ← pow_mul, show (1000 : ℝ) = 10 ^ 3 by norm_num, ← pow_add]
      exact pow_le_pow_right₀ (by norm_num) (by decide)
    linarith only [h39_39, h2, h10]
  have hm := mul_le_mul_of_nonneg_left h1 (pow_nonneg hL2_pos.le 35)
  have hr1 : (MicroWindow.SeamC.L_2 T) ^ 35 * (1000 * (39 : ℝ) ^ 39) = 1000 * (MicroWindow.SeamC.L_2 T) ^ 35 * (39 : ℝ) ^ 39 := by ring
  have hr2 : (MicroWindow.SeamC.L_2 T) ^ 35 * (MicroWindow.SeamC.L_2 T) ^ 4 = (MicroWindow.SeamC.L_2 T) ^ 39 := by ring
  exact le_of_mul_le_mul_right ((by linarith only [hm, hr1, hr2] : _ ≤ (MicroWindow.SeamC.L_2 T) ^ 39).trans h39) (by positivity)

private lemma intervalIntegrable_two_k_exp_mul_anti_le1 {k a b : ℝ} {f : ℝ → ℝ}
    (hk : 0 < k) (hab : a ≤ b) (hf_anti : Antitone f) (hf_nn : ∀ V, 0 ≤ f V) (hf_le1 : ∀ V, f V ≤ 1) :
    IntervalIntegrable (fun V => (2 * k) * Real.exp (2 * k * V) * f V) volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
  have hmeas : AEStronglyMeasurable (fun V => (2 * k) * Real.exp (2 * k * V) * f V) (volume.restrict (Set.Ioc a b)) :=
    ((continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))).aestronglyMeasurable).mul
      hf_anti.measurable.aestronglyMeasurable
  have hbd : IntegrableOn (fun V => (2 * k) * Real.exp (2 * k * V)) (Set.Ioc a b) volume :=
    (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))).integrableOn_Ioc
  exact hbd.mono' hmeas (Filter.Eventually.of_forall fun V => by
    rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (hf_nn V))]
    exact mul_le_of_le_one_right (by positivity) (hf_le1 V))

private lemma P_disc_le_one (T : ℝ) (E : Set ℝ) : P_disc T E ≤ 1 := by
  unfold P_disc
  by_cases hN0 : Zeta23.Ncount T (2 * T) = 0
  · simp [hN0]
  · rw [div_le_one (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN0))]
    have hNeq : (Zeta23.Ncount T (2 * T) : ℝ) = ∑ ρ ∈ (Zeta23.zerosIn_finite T (2 * T)).toFinset, (Zeta23.zeroMult ρ : ℝ) := by
      rw [Zeta23.Ncount, finsum_mem_eq_finite_toFinset_sum _ (Zeta23.zerosIn_finite T (2 * T))]; push_cast; rfl
    rw [hNeq]; exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => Nat.cast_nonneg _

set_option maxHeartbeats 1200000 in
/-- **General-`k` Optimal-`λ_*` Seam (c) Integral under `HasPolyShiftDom`:**
Under `RiemannHypothesis`, for ANY `α_H ∈ (1, 2]`, `A_H > 0`, `D_H ≥ 0` (`κ_H = α_H / (α_H - 1)`),
ANY `0 < k ≤ κ_H / 2`, ANY `C0' ≥ 1`, and ANY `ε > 0`, with `B_k = max 60 (12 * (2 * k + 3))`:
`∫ V in (B_k * L_2 T)..(V0 C0' T), (2 * k) * exp (2 * k * V) * P_disc_sub T S {t | V < W_delta (alpha0 T) t} ≤ ε * (alpha0 T) ^ (-(k ^ 2))`. -/
theorem opt_lambda_seam_c_integral_disc {α_H A_H D_H k C0' ε : ℝ}
    (hα1 : 1 < α_H) (hα2 : α_H ≤ 2) (hA : 0 < A_H) (hD : 0 ≤ D_H)
    (hk0 : 0 < k) (hk_le : k ≤ (α_H / (α_H - 1)) / 2) (hC0' : 1 ≤ C0') (hε : 0 < ε) :
    ∃ T₀ : ℝ, Real.exp (Real.exp (Real.exp (Real.exp 3))) ≤ T₀ ∧
      ∀ {T : ℝ} {S : Set ℂ},
        RiemannHypothesis → T₀ ≤ T → HasPolyShiftDom T S α_H A_H D_H →
        let B_k : ℝ := max 60 (12 * (2 * k + 3))
        ∫ V in (B_k * MultiscaleBulk.Bulk.L_2 T)..(V0 C0' T),
          (2 * k) * Real.exp (2 * k * V) * P_disc_sub T S {t | V < W_delta (alpha0 T) t} ≤
            ε * (alpha0 T) ^ (-(k ^ 2)) := by
  set c : ℝ := 2 * Real.pi
  have hc : 0 < c := by positivity
  set κ_H : ℝ := α_H / (α_H - 1)
  have hκ_ge2 : 2 ≤ κ_H := by dsimp only [κ_H]; rw [le_div_iff₀ (by linarith only [hα1])]; linarith only [hα2]
  set B_k : ℝ := max 60 (12 * (2 * k + 3))
  have hBk60 : 60 ≤ B_k := le_max_left _ _
  have hBk_k : 12 * (2 * k + 3) ≤ B_k := le_max_right _ _
  obtain ⟨C_U, hCU_pos, hmaj⟩ := W_delta_opt_lambda_majorant
  obtain ⟨T_A, hTA_e4, hCaseA⟩ := opt_seam_c_case_a_k_disc hc hC0' hk0 hBk60 hBk_k (half_pos hε)
  obtain ⟨C_t, T_t, hCt1, _, hTilt_all⟩ := opt_seam_c_tilted_moment_k_disc hc hk0
  obtain ⟨C_v, T_v, hCv_pos, _, hVarP1⟩ := bfh_lemma23_variance_P1 hc
  obtain ⟨C_d1, T_d1, _, _, hMomP_all⟩ := bfh_lemma24_disc_moment
  obtain ⟨C_d2, T_d2, _, _, hMomSq_all⟩ := bfh_lemma24_sq_disc_moment
  set C_M : ℝ := max 1 (max C_d1 C_d2)
  have hCM1 : 1 ≤ C_M := le_max_left _ _
  set K_sig : ℝ := 225 * 3000 * (8 * (κ_H + 1) + 1)
  set K_logM : ℝ := max (10 ^ 6 * κ_H * K_sig) (8 * κ_H * (C_opt_shift α_H A_H D_H + 10) + 100)
  set K_param : ℝ := α_H * A_H + (2 * Real.pi * (α_H * A_H) ^ (-(1 / α_H))) ^ κ_H + 10
  set K_all : ℝ := 1000 * (κ_H * (1 + (α_H * A_H) ^ (-(1 / α_H))) + C_U + K_param + C0' +
    C_v + C_M + C_t + B_k + k + 1 / k + 1 / ε + Real.exp (2 * k + 2) + 100)
  set L4_req : ℝ := max (100 : ℝ) (max (K_logM + 10) (max (Real.log K_all) (Real.log (Real.exp K_logM + 100))))
  set T₀ : ℝ := max (max (max T_A T_t) (max T_v (max T_d1 T_d2))) (Real.exp (Real.exp (Real.exp (Real.exp L4_req))))
  have hT₀_e4 : Real.exp (Real.exp (Real.exp (Real.exp 3))) ≤ T₀ :=
    hTA_e4.trans (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _))
  refine ⟨T₀, hT₀_e4, fun {T S} hRH hT hdom => ?_⟩
  dsimp only
  have hTA : T_A ≤ T := (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans hT
  have hTt : T_t ≤ T := (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans hT
  have hTv : T_v ≤ T := (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans hT
  have hTd1 : T_d1 ≤ T := (((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans (le_max_left _ _)).trans hT
  have hTd2 : T_d2 ≤ T := (((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans (le_max_left _ _)).trans hT
  have hTe4 : Real.exp (Real.exp (Real.exp (Real.exp L4_req))) ≤ T := (le_max_right _ _).trans hT
  -- Log-tower inequalities from `hTe4`
  have hlogT_ge : Real.exp (Real.exp (Real.exp L4_req)) ≤ Real.log T := by
    rw [← Real.log_exp (Real.exp (Real.exp (Real.exp L4_req)))]; exact Real.log_le_log (Real.exp_pos _) hTe4
  have hL2_ge : Real.exp (Real.exp L4_req) ≤ MicroWindow.SeamC.L_2 T := by
    unfold MicroWindow.SeamC.L_2; rw [← Real.log_exp (Real.exp (Real.exp L4_req))]; exact Real.log_le_log (Real.exp_pos _) hlogT_ge
  have hL3_ge : Real.exp L4_req ≤ MicroWindow.SeamC.L_3 T := by
    unfold MicroWindow.SeamC.L_3; rw [← Real.log_exp (Real.exp L4_req)]; exact Real.log_le_log (Real.exp_pos _) hL2_ge
  have hL4_ge : L4_req ≤ MicroWindow.SeamC.L_4 T := by
    unfold MicroWindow.SeamC.L_4; rw [← Real.log_exp L4_req]; exact Real.log_le_log (Real.exp_pos _) hL3_ge
  have hL4_100 : (100 : ℝ) ≤ MicroWindow.SeamC.L_4 T := (le_max_left _ _).trans hL4_ge
  have hL4_pos : 0 < MicroWindow.SeamC.L_4 T := by linarith only [hL4_100]
  have hL3_pos : 0 < MicroWindow.SeamC.L_3 T := lt_of_lt_of_le (Real.exp_pos _) hL3_ge
  have hL2_pos : 0 < MicroWindow.SeamC.L_2 T := lt_of_lt_of_le (Real.exp_pos _) hL2_ge
  have hlogT_pos : 0 < Real.log T := lt_of_lt_of_le (Real.exp_pos _) hlogT_ge
  have hL3_Kall : K_all ≤ MicroWindow.SeamC.L_3 T := by
    have h2 := Real.exp_le_exp.mpr (((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hL4_ge)
    rwa [Real.exp_log (by positivity), show Real.exp (MicroWindow.SeamC.L_4 T) = MicroWindow.SeamC.L_3 T from Real.exp_log hL3_pos] at h2
  have hL3_expK : Real.exp K_logM + 100 ≤ MicroWindow.SeamC.L_3 T := by
    have h2 := Real.exp_le_exp.mpr (((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hL4_ge)
    rwa [Real.exp_log (by positivity), show Real.exp (MicroWindow.SeamC.L_4 T) = MicroWindow.SeamC.L_3 T from Real.exp_log hL3_pos] at h2
  have hL4_big : 120000 ≤ MicroWindow.SeamC.L_4 T := by
    have hK : (120000 : ℝ) ≤ K_logM := le_trans (by dsimp only [K_sig]; nlinarith only [hκ_ge2]) (le_max_left _ _)
    linarith only [hK, ((le_max_left _ _).trans (le_max_right _ _)).trans hL4_ge]
  have hL3_ge_L4_4 : 1000 * (MicroWindow.SeamC.L_4 T) ^ 4 ≤ MicroWindow.SeamC.L_3 T := by
    have hs := Real.sum_le_exp_of_nonneg hL4_pos.le 6; simp [Finset.sum_range_succ, Nat.factorial] at hs
    rw [show Real.exp (MicroWindow.SeamC.L_4 T) = MicroWindow.SeamC.L_3 T from Real.exp_log hL3_pos] at hs
    have h5 : 1000 * (MicroWindow.SeamC.L_4 T) ^ 4 ≤ (MicroWindow.SeamC.L_4 T) ^ 5 / 120 := by
      nlinarith only [hL4_big, pow_nonneg hL4_pos.le 4, show (MicroWindow.SeamC.L_4 T) ^ 5 = MicroWindow.SeamC.L_4 T * (MicroWindow.SeamC.L_4 T) ^ 4 by ring]
    nlinarith only [hs, h5, pow_nonneg hL4_pos.le 2, pow_nonneg hL4_pos.le 3, pow_nonneg hL4_pos.le 4]
  have hL4_4_ge : (10 ^ 8 : ℝ) ≤ (MicroWindow.SeamC.L_4 T) ^ 4 :=
    (show (10 ^ 8 : ℝ) = (100 : ℝ) ^ 4 by norm_num).trans_le (pow_le_pow_left₀ (by norm_num) hL4_100 4)
  have hL2_ge_L3_4 : 1000 * (MicroWindow.SeamC.L_3 T) ^ 4 ≤ MicroWindow.SeamC.L_2 T := by
    have hs := Real.sum_le_exp_of_nonneg hL3_pos.le 6; simp [Finset.sum_range_succ, Nat.factorial] at hs
    rw [show Real.exp (MicroWindow.SeamC.L_3 T) = MicroWindow.SeamC.L_2 T from Real.exp_log hL2_pos] at hs
    have hL3_120k : (120000 : ℝ) ≤ MicroWindow.SeamC.L_3 T := by linarith only [hL3_ge_L4_4, hL4_4_ge]
    have h5 : 1000 * (MicroWindow.SeamC.L_3 T) ^ 4 ≤ (MicroWindow.SeamC.L_3 T) ^ 5 / 120 := by
      nlinarith only [hL3_120k, pow_nonneg hL3_pos.le 4, show (MicroWindow.SeamC.L_3 T) ^ 5 = MicroWindow.SeamC.L_3 T * (MicroWindow.SeamC.L_3 T) ^ 4 by ring]
    nlinarith only [hs, h5, pow_nonneg hL3_pos.le 2, pow_nonneg hL3_pos.le 3, pow_nonneg hL3_pos.le 4]
  have hL2_huge : (10 ^ 20 : ℝ) ≤ MicroWindow.SeamC.L_2 T := by
    have hL3_1e6 : (10 ^ 6 : ℝ) ≤ MicroWindow.SeamC.L_3 T := by linarith only [hL3_ge_L4_4, hL4_4_ge]
    have h2 : (10 ^ 24 : ℝ) ≤ (MicroWindow.SeamC.L_3 T) ^ 4 :=
      (show (10 ^ 24 : ℝ) = (10 ^ 6 : ℝ) ^ 4 by norm_num).trans_le (pow_le_pow_left₀ (by positivity) hL3_1e6 4)
    linarith only [hL2_ge_L3_4, h2]
  have hL2_1 : 1 ≤ MicroWindow.SeamC.L_2 T := le_trans (by norm_num) hL2_huge
  have hLT_ge_L2_35 : 1000 * (MicroWindow.SeamC.L_2 T) ^ 35 ≤ Real.log T := log_T_ge_L2_pow35 hL2_huge hlogT_pos
  have hLT_ge_L2_31 : 1000 * (MicroWindow.SeamC.L_2 T) ^ 31 ≤ Real.log T :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL2_1 (by decide : 31 ≤ 35)) (by norm_num)).trans hLT_ge_L2_35
  have hT1000 : 1000 ≤ T := by
    have hlog1000 : 1000 ≤ Real.log T := le_trans (by have := one_le_pow₀ hL2_1 (n := 31); linarith only [this]) hLT_ge_L2_31
    linarith only [Real.add_one_le_exp (Real.log T), Real.exp_log (lt_of_lt_of_le (Real.exp_pos _) hTe4), hlog1000]
  have hT_pos : 0 < T := by linarith only [hT1000]
  have hT_pi : 2 * Real.pi < T := by linarith [Real.pi_lt_four]
  have hLT_pos : 0 < MultiscaleBulk.Bulk.L_T T := L_T_pos hT_pi
  have hhalf_LT : Real.log T / 2 ≤ MultiscaleBulk.Bulk.L_T T := half_log_le_L_T (by linarith only [hT1000])
  set δ : ℝ := alpha0 T
  have hδ_pos : 0 < δ := alpha0_pos hT_pi
  have hδ_lb : c / MicroWindow.SeamC.L_T T ≤ δ := (alpha0_micro_window_bounds hT1000 (le_trans (by norm_num) hL2_huge)).1
  have hδ_half : δ ≤ 1 / 2 := by
    unfold δ alpha0; rw [div_le_div_iff₀ hLT_pos (by norm_num)]
    have h1 : (100 : ℝ) ≤ MultiscaleBulk.Bulk.L_T T := by
      have := one_le_pow₀ hL2_1 (n := 31); linarith only [hhalf_LT, hLT_ge_L2_31, this]
    linarith [Real.pi_lt_four]
  have hδ_rpow_ge1 : 1 ≤ δ ^ (-(k ^ 2)) := by
    rw [Real.rpow_neg hδ_pos.le, one_le_inv₀ (Real.rpow_pos_of_pos hδ_pos _)]
    exact Real.rpow_le_one hδ_pos.le (by linarith only [hδ_half]) (sq_nonneg k)
  have hL2_eq : MultiscaleBulk.Bulk.L_2 T = MicroWindow.SeamC.L_2 T := rfl
  have hL3_1 : 1 ≤ MicroWindow.SeamC.L_3 T := by linarith only [hL3_ge_L4_4, hL4_4_ge]
  have hnn_a : 0 ≤ (α_H * A_H) ^ (-(1 / α_H)) := by positivity
  have hKp_pos : 0 < K_param := by positivity
  have hki_pos : 0 < 1 / k := by positivity
  have hεi_pos : 0 < 1 / ε := by positivity
  have hK_sub : 1000 * (κ_H * (1 + (α_H * A_H) ^ (-(1 / α_H))) + C_U + K_param +
      C_v + C_M + C_t + k + 1 / k + 1 / ε + Real.exp (2 * k + 2) + 100) ≤ MicroWindow.SeamC.L_3 T := by
    refine le_trans ?_ hL3_Kall; dsimp only [K_all]; linarith only [hC0', hBk60]
  have hV0_ge : B_k * MicroWindow.SeamC.L_2 T ≤ V0 C0' T := by
    unfold V0
    have hBk_K : B_k ≤ MicroWindow.SeamC.L_3 T := by
      refine le_trans ?_ hL3_Kall; dsimp only [K_all]
      nlinarith only [hκ_ge2, hCU_pos, hC0', hCv_pos, hCM1, hCt1, hBk60, hk0, hki_pos, hεi_pos, Real.exp_pos (2 * k + 2), hnn_a, hKp_pos]
    have hL4_sq : (MicroWindow.SeamC.L_4 T) ^ 2 ≤ MicroWindow.SeamC.L_3 T := by
      linarith only [hL3_ge_L4_4, pow_le_pow_right₀ (by linarith only [hL4_100] : (1 : ℝ) ≤ MicroWindow.SeamC.L_4 T) (by decide : 2 ≤ 4), pow_nonneg hL4_pos.le 2]
    have hsq : B_k ≤ (MicroWindow.SeamC.L_3 T / MicroWindow.SeamC.L_4 T) ^ 2 := by
      rw [div_pow, le_div_iff₀ (pow_pos hL4_pos 2)]
      exact (mul_le_mul hBk_K hL4_sq (pow_nonneg hL4_pos.le 2) hL3_pos.le).trans_eq (sq _).symm
    have hC0_sq : B_k ≤ C0' * (MicroWindow.SeamC.L_3 T / MicroWindow.SeamC.L_4 T) ^ 2 := by nlinarith only [hC0', hsq, hBk60]
    exact (mul_le_mul_of_nonneg_right hC0_sq hL2_pos.le).trans_eq (by ring)
  have hV0_le_L2sq : V0 C0' T ≤ (MicroWindow.SeamC.L_2 T) ^ 2 := by
    unfold V0
    have hC0'_L3 : C0' ≤ MicroWindow.SeamC.L_3 T := by
      refine le_trans ?_ hL3_Kall; dsimp only [K_all]
      nlinarith only [hκ_ge2, hCU_pos, hC0', hCv_pos, hCM1, hCt1, hBk60, hk0, hki_pos, hεi_pos, Real.exp_pos (2 * k + 2), hnn_a, hKp_pos]
    have h1 : C0' * (MicroWindow.SeamC.L_3 T / MicroWindow.SeamC.L_4 T) ^ 2 ≤ (MicroWindow.SeamC.L_3 T) ^ 3 :=
      (mul_le_mul hC0'_L3 (pow_le_pow_left₀ (by positivity) (div_le_self hL3_pos.le (by linarith only [hL4_100])) 2) (sq_nonneg _) hL3_pos.le).trans_eq (by ring)
    have h3_le : (MicroWindow.SeamC.L_3 T) ^ 3 ≤ MicroWindow.SeamC.L_2 T := by
      linarith only [hL2_ge_L3_4, pow_le_pow_right₀ hL3_1 (by decide : 3 ≤ 4), pow_nonneg hL3_pos.le 3]
    have := mul_le_mul_of_nonneg_left (h1.trans h3_le) hL2_pos.le
    linarith only [this, show C0' * MicroWindow.SeamC.L_2 T * (MicroWindow.SeamC.L_3 T / MicroWindow.SeamC.L_4 T) ^ 2 =
      MicroWindow.SeamC.L_2 T * (C0' * (MicroWindow.SeamC.L_3 T / MicroWindow.SeamC.L_4 T) ^ 2) by ring,
      show MicroWindow.SeamC.L_2 T * MicroWindow.SeamC.L_2 T = (MicroWindow.SeamC.L_2 T) ^ 2 by ring]
  -- Variance bound for `P_1`
  have hexp_sigP1 : Real.exp (k ^ 2 * ∑ p ∈ primeSet (x0 T), ‖c_prime (x0 T) δ p‖ ^ 2 / (p : ℝ)) ≤
      δ ^ (-(k ^ 2)) * Real.exp (k ^ 2 * C_v * (1 + (MicroWindow.SeamC.L_3 T) ^ 2)) := by
    have hsigP1 := (hVarP1 hTv hδ_lb hδ_half).trans (add_le_add (min_le_left _ _) le_rfl)
    have h1 := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hsigP1 (sq_nonneg k))
    rw [mul_add, Real.exp_add] at h1
    have hLδ_eq : Real.exp (k ^ 2 * L_delta δ) = δ ^ (-(k ^ 2)) := by
      unfold L_delta; rw [mul_comm (k ^ 2), ← Real.rpow_def_of_pos (one_div_pos.mpr hδ_pos),
        one_div, Real.inv_rpow hδ_pos.le, ← Real.rpow_neg hδ_pos.le]
    rw [hLδ_eq] at h1; exact h1.trans_eq (by congr 2; ring)
  -- Case A bound
  have hCaseA_bd : ∫ V in (B_k * MicroWindow.SeamC.L_2 T)..(V0 C0' T),
      (2 * k) * Real.exp (2 * k * V) * P_disc T {t | V / 2 < ‖P_1 T δ (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖} ≤
      (ε / 2) * δ ^ (-(k ^ 2)) :=
    (hCaseA hRH hTA hδ_lb hδ_half).trans (le_mul_of_one_le_right (by positivity) hδ_rpow_ge1)
  -- Pointwise Case B bound via `opt_seam_c_case_b_bin_le`
  have hCaseB_pt : ∀ V ∈ Set.Icc (B_k * MicroWindow.SeamC.L_2 T) (V0 C0' T),
      (2 * k) * Real.exp (2 * k * V) * P_disc_sub T S {t | V < W_delta δ t ∧ ‖P_1 T δ (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ≤ V / 2} ≤
        (ε / (2 * (MicroWindow.SeamC.L_2 T) ^ 2)) * δ ^ (-(k ^ 2)) := fun V hV => by
    have hV_lo60 : 60 * MicroWindow.SeamC.L_2 T ≤ V := (mul_le_mul_of_nonneg_right hBk60 hL2_pos.le).trans hV.1
    have hV_hi : V ≤ (MicroWindow.SeamC.L_2 T) ^ 2 := hV.2.trans hV0_le_L2sq
    have hV_pos : 0 < V := by linarith only [hV_lo60, hL2_huge]
    have h2kV : 1 ≤ 2 * k * V := by
      have hk_inv : 1 / k ≤ MicroWindow.SeamC.L_3 T := by
        nlinarith only [hK_sub, hκ_ge2, hCU_pos, hCv_pos, hCM1, hCt1, hk0, hki_pos, hεi_pos, Real.exp_pos (2 * k + 2), hnn_a, hKp_pos]
      have h1 : 1 / k ≤ V := hk_inv.trans (by
        have h3_le : MicroWindow.SeamC.L_3 T ≤ MicroWindow.SeamC.L_2 T := by
          nlinarith only [hL2_ge_L3_4, le_self_pow₀ hL3_1 (n := 4) (by decide), hL3_pos]
        linarith only [h3_le, hV_lo60, hL2_pos])
      have h2 := mul_le_mul_of_nonneg_left h1 hk0.le
      rw [mul_one_div_cancel hk0.ne'] at h2; linarith only [h2]
    have hlogx0_eq : Real.log (x0 T) = Real.log T / (MicroWindow.SeamC.L_2 T) ^ 30 := by
      unfold x0 beta0; rw [Real.log_rpow hT_pos, show -(30 : ℝ) = -((30 : ℕ) : ℝ) by norm_num,
        Real.rpow_neg hL2_pos.le, Real.rpow_natCast, ← div_eq_inv_mul]
    have hx0_ge2 : 2 ≤ x0 T := by
      have hx0_pos : 0 < x0 T := Real.rpow_pos_of_pos hT_pos _
      have hlogx0_ge : 1000 * MicroWindow.SeamC.L_2 T ≤ Real.log (x0 T) := by
        rw [hlogx0_eq, le_div_iff₀ (pow_pos hL2_pos 30)]
        linarith only [hLT_ge_L2_31, show 1000 * MicroWindow.SeamC.L_2 T * (MicroWindow.SeamC.L_2 T) ^ 30 = 1000 * (MicroWindow.SeamC.L_2 T) ^ 31 by ring]
      rw [← Real.exp_log hx0_pos]; exact (by linarith [Real.add_one_le_exp (4 : ℝ)] : (2 : ℝ) ≤ Real.exp 4).trans (Real.exp_le_exp.mpr (by linarith only [hlogx0_ge, hL2_huge]))
    set N : ℕ := ⌊4 * k * V⌋₊
    set X_tilt : ℝ := (T / (Real.log T) ^ 4) / ((⌊x0 T⌋₊ : ℝ) ^ N)
    have hflx0_1 : (1 : ℝ) ≤ (⌊x0 T⌋₊ : ℝ) := by exact_mod_cast Nat.le_floor (by norm_num; linarith only [hx0_ge2])
    have hflx0_pos : (0 : ℝ) < (⌊x0 T⌋₊ : ℝ) := by linarith only [hflx0_1]
    have hXtilt_pos : 0 < X_tilt := div_pos (div_pos hT_pos (pow_pos hlogT_pos 4)) (pow_pos hflx0_pos N)
    have hXtilt_len : ((⌊x0 T⌋₊ ^ N : ℕ) : ℝ) * X_tilt ≤ T / (MicroWindow.SeamC.L_T T) ^ 4 := by
      dsimp only [X_tilt]; push_cast; rw [mul_div_cancel₀ _ (pow_pos hflx0_pos N).ne']; rfl
    have hXtilt_leT : X_tilt ≤ T :=
      (div_le_self (div_nonneg hT_pos.le (pow_nonneg hlogT_pos.le 4)) (one_le_pow₀ hflx0_1)).trans
        (div_le_self hT_pos.le (one_le_pow₀ (by have := one_le_pow₀ hL2_1 (n := 31); linarith only [hLT_ge_L2_31, this])))
    set ε_X : ℝ := 4 * MicroWindow.SeamC.L_2 T / MultiscaleBulk.Bulk.L_T T + 8 * k / (MicroWindow.SeamC.L_2 T) ^ 28
    have hlogXtilt_lo : (1 - ε_X) * MultiscaleBulk.Bulk.L_T T ≤ Real.log X_tilt := by
      have hlog_eq : Real.log X_tilt = Real.log T - 4 * MicroWindow.SeamC.L_2 T - (N : ℝ) * Real.log (⌊x0 T⌋₊ : ℝ) := by
        dsimp only [X_tilt]
        rw [Real.log_div (div_pos hT_pos (pow_pos hlogT_pos 4)).ne' (pow_pos hflx0_pos N).ne',
          Real.log_div hT_pos.ne' (pow_pos hlogT_pos 4).ne', Real.log_pow, Real.log_pow]
        unfold MicroWindow.SeamC.L_2; push_cast; ring
      have hNlog : (N : ℝ) * Real.log (⌊x0 T⌋₊ : ℝ) ≤ (8 * k / (MicroWindow.SeamC.L_2 T) ^ 28) * MultiscaleBulk.Bulk.L_T T := by
        have hN_le : (N : ℝ) ≤ 4 * k * (MicroWindow.SeamC.L_2 T) ^ 2 := (Nat.floor_le (by positivity)).trans (by nlinarith only [hV_hi, hk0])
        have hfl_le : Real.log (⌊x0 T⌋₊ : ℝ) ≤ Real.log (x0 T) := Real.log_le_log hflx0_pos (Nat.floor_le (by linarith only [hx0_ge2]))
        calc (N : ℝ) * Real.log (⌊x0 T⌋₊ : ℝ)
            ≤ (4 * k * (MicroWindow.SeamC.L_2 T) ^ 2) * (Real.log T / (MicroWindow.SeamC.L_2 T) ^ 30) := by
              rw [← hlogx0_eq]; exact mul_le_mul hN_le hfl_le (Real.log_nonneg hflx0_1) (by positivity)
          _ = (4 * k / (MicroWindow.SeamC.L_2 T) ^ 28) * Real.log T := by field_simp [hL2_pos.ne']
          _ ≤ (8 * k / (MicroWindow.SeamC.L_2 T) ^ 28) * MultiscaleBulk.Bulk.L_T T := by
              have h1 := mul_le_mul_of_nonneg_left hhalf_LT (show 0 ≤ 8 * k / (MicroWindow.SeamC.L_2 T) ^ 28 by positivity)
              linarith only [h1, show 8 * k / (MicroWindow.SeamC.L_2 T) ^ 28 * (Real.log T / 2) = 4 * k / (MicroWindow.SeamC.L_2 T) ^ 28 * Real.log T by ring]
      rw [hlog_eq]
      have hrew : (1 - ε_X) * MultiscaleBulk.Bulk.L_T T = MultiscaleBulk.Bulk.L_T T - 4 * MicroWindow.SeamC.L_2 T -
          (8 * k / (MicroWindow.SeamC.L_2 T) ^ 28) * MultiscaleBulk.Bulk.L_T T := by dsimp only [ε_X]; field_simp [hLT_pos.ne']; ring
      linarith only [hrew, hNlog, L_T_le_log hT_pos]
    have hεX_small : ε_X ≤ 1 / (MicroWindow.SeamC.L_2 T) ^ 20 := by
      have hk_L2 : 8 * k ≤ (MicroWindow.SeamC.L_2 T) ^ 7 := by
        have hk_L3 : k ≤ MicroWindow.SeamC.L_3 T := by
          nlinarith only [hK_sub, hκ_ge2, hCU_pos, hCv_pos, hCM1, hCt1, hk0, hki_pos, hεi_pos, Real.exp_pos (2 * k + 2), hnn_a, hKp_pos]
        have h1 : 8 * k ≤ MicroWindow.SeamC.L_2 T := by
          nlinarith only [hk_L3, hL2_ge_L3_4, le_self_pow₀ hL3_1 (n := 4) (by decide), hL3_pos]
        exact h1.trans (le_self_pow₀ hL2_1 (by decide))
      have ht1 : 4 * MicroWindow.SeamC.L_2 T / MultiscaleBulk.Bulk.L_T T ≤ 1 / (2 * (MicroWindow.SeamC.L_2 T) ^ 20) := by
        rw [div_le_div_iff₀ hLT_pos (by positivity)]
        have h21 : 8 * (MicroWindow.SeamC.L_2 T) ^ 21 ≤ MultiscaleBulk.Bulk.L_T T := by
          linarith only [hhalf_LT, hLT_ge_L2_31, pow_le_pow_right₀ hL2_1 (by decide : 21 ≤ 31), pow_nonneg hL2_pos.le 21]
        linarith only [h21, show 4 * MicroWindow.SeamC.L_2 T * (2 * (MicroWindow.SeamC.L_2 T) ^ 20) = 8 * (MicroWindow.SeamC.L_2 T) ^ 21 by ring]
      have ht2 : 8 * k / (MicroWindow.SeamC.L_2 T) ^ 28 ≤ 1 / (2 * (MicroWindow.SeamC.L_2 T) ^ 20) := by
        rw [div_le_div_iff₀ (pow_pos hL2_pos 28) (by positivity)]
        have h2 : 2 * (8 * k) ≤ (MicroWindow.SeamC.L_2 T) ^ 8 := by
          have : 2 * (MicroWindow.SeamC.L_2 T) ^ 7 ≤ (MicroWindow.SeamC.L_2 T) ^ 8 := by rw [pow_succ]; nlinarith only [hL2_huge, pow_nonneg hL2_pos.le 7]
          linarith only [hk_L2, this]
        have := mul_le_mul_of_nonneg_right h2 (pow_nonneg hL2_pos.le 20)
        linarith only [this, show 2 * (8 * k) * (MicroWindow.SeamC.L_2 T) ^ 20 = 8 * k * (2 * (MicroWindow.SeamC.L_2 T) ^ 20) by ring,
          show (MicroWindow.SeamC.L_2 T) ^ 8 * (MicroWindow.SeamC.L_2 T) ^ 20 = 1 * (MicroWindow.SeamC.L_2 T) ^ 28 by ring]
      dsimp only [ε_X]
      linarith only [ht1, ht2, show 1 / (2 * (MicroWindow.SeamC.L_2 T) ^ 20) + 1 / (2 * (MicroWindow.SeamC.L_2 T) ^ 20) = 1 / (MicroWindow.SeamC.L_2 T) ^ 20 by ring]
    have hXtilt_gt1 : 1 < X_tilt := by
      have hε_half : ε_X ≤ 1 / 4 := hεX_small.trans (by
        rw [div_le_div_iff₀ (pow_pos hL2_pos 20) (by norm_num)]
        linarith only [(show (4 : ℝ) ≤ MicroWindow.SeamC.L_2 T by linarith only [hL2_huge]).trans (le_self_pow₀ hL2_1 (n := 20) (by decide))])
      rw [← Real.exp_log hXtilt_pos, ← Real.exp_zero]; exact Real.exp_lt_exp.mpr (by nlinarith only [hlogXtilt_lo, hε_half, hLT_pos])
    have hslice : {t | V < W_delta δ t ∧ ‖P_1 T δ (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ≤ V / 2} ⊆
        ⋃ m ∈ Finset.range (⌊V⌋₊ + 1),
          {t | V < W_delta δ t ∧ (V / 2 - (m : ℝ)) - 1 ≤ (P_1 T δ (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)).re ∧
            (P_1 T δ (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)).re ≤ V / 2 - (m : ℝ) ∧
            ‖P_1 T δ (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ≤ V / 2} := by
      intro t ⟨hW, hP⟩
      have habs := abs_le.mp ((Complex.abs_re_le_norm _).trans hP)
      set d : ℝ := V / 2 - (P_1 T δ (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)).re
      refine Set.mem_iUnion₂.mpr ⟨⌊d⌋₊, Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.floor_mono (show d ≤ V by dsimp only [d]; linarith only [habs.1]))), hW, ?_, ?_, hP⟩
      · have hlt := Nat.lt_floor_add_one d; dsimp only [d] at hlt; linarith only [hlt]
      · have hle := Nat.floor_le (show 0 ≤ d by dsimp only [d]; linarith only [habs.2]); dsimp only [d] at hle; linarith only [hle]
    have hsub_u : P_disc_sub T S {t | V < W_delta δ t ∧ ‖P_1 T δ (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ≤ V / 2} ≤
        ∑ m ∈ Finset.range (⌊V⌋₊ + 1), P_disc_sub T S {t | V < W_delta δ t ∧
          (V / 2 - (m : ℝ)) - 1 ≤ (P_1 T δ (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)).re ∧
          (P_1 T δ (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)).re ≤ V / 2 - (m : ℝ) ∧
          ‖P_1 T δ (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ≤ V / 2} := by
      refine (P_disc_sub_mono T S hslice).trans ?_
      have hiU : ∀ (s : Finset ℕ) (E : ℕ → Set ℝ), P_disc_sub T S (⋃ m ∈ s, E m) ≤ ∑ m ∈ s, P_disc_sub T S (E m) := fun s E => by
        induction s using Finset.induction_on with
        | empty => simp only [Finset.notMem_empty, Set.iUnion_of_empty, Set.iUnion_empty, Finset.sum_empty]; unfold P_disc_sub; simp
        | @insert a s ha ih => rw [Finset.set_biUnion_insert, Finset.sum_insert ha]; exact (P_disc_sub_union_le T S _ _).trans (add_le_add le_rfl ih)
      exact hiU _ _
    have hTe4_simple : Real.exp 4 ≤ T := (Real.exp_le_exp.mpr (by
      linarith only [Real.add_one_le_exp L4_req, Real.add_one_le_exp (Real.exp L4_req),
        Real.add_one_le_exp (Real.exp (Real.exp L4_req)), show (100 : ℝ) ≤ L4_req from le_max_left _ _])).trans hTe4
    have hMomP : ∀ {S' : Finset ℕ}, (∀ p ∈ S', Nat.Prime p) → ∀ {B q : ℕ}, 1 ≤ B → (∀ p ∈ S', p ≤ B) →
        ∀ coeff : ℕ → ℂ, 1 ≤ q → ((B ^ q : ℕ) : ℝ) ≤ T / (MicroWindow.SeamC.L_T T) ^ 4 →
        E_disc T (fun t => ‖∑ p ∈ S', coeff p * (p : ℂ) ^ (-(((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I))‖ ^ (2 * q)) ≤
          C_M * (Nat.factorial q : ℝ) * (∑ p ∈ S', ‖coeff p‖ ^ 2 / (p : ℝ)) ^ q := fun {S'} hpr {B q} hB1 hSB coeff hq1 hlen => by
      by_cases hB2 : 2 ≤ B
      · have h2Bq : 2 ≤ B ^ q := le_trans hB2 (Nat.le_self_pow (by omega) B)
        have h1 := hMomP_all hRH hpr hB1 hSB coeff hTd1 h2Bq (bfm_len_cond_of_log_pow4 hTe4_simple (one_le_pow₀ hB1) hlen)
        exact h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right 1 _)) (Nat.cast_nonneg _))
          (pow_nonneg (Finset.sum_nonneg fun _ _ => div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)) _))
      · have hS'_emp : S' = ∅ := by ext p; simp only [Finset.notMem_empty, iff_false]; intro hp; have := (hpr p hp).two_le; have := hSB p hp; omega
        subst hS'_emp; have hE0 : E_disc T (fun t => ‖∑ p ∈ (∅ : Finset ℕ), coeff p * (p : ℂ) ^ (-(((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I))‖ ^ (2 * q)) = 0 := by
          unfold E_disc; simp [show 2 * q ≠ 0 by omega]
        rw [hE0]; positivity
    have hMomSq : ∀ {S' : Finset ℕ}, (∀ p ∈ S', Nat.Prime p) → ∀ {B q : ℕ}, 1 ≤ B → (∀ p ∈ S', p ≤ B) →
        ∀ coeff : ℕ → ℂ, 1 ≤ q → ((B ^ (2 * q) : ℕ) : ℝ) ≤ T / (MicroWindow.SeamC.L_T T) ^ 4 →
        E_disc T (fun t => ‖∑ p ∈ S', coeff p * ((p ^ 2 : ℕ) : ℂ) ^ (-(((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I))‖ ^ (2 * q)) ≤
          C_M * (Nat.factorial q : ℝ) * (∑ p ∈ S', ‖coeff p‖ ^ 2 / ((p : ℝ) ^ 2)) ^ q := fun {S'} hpr {B q} hB1 hSB coeff hq1 hlen => by
      by_cases hB2 : 2 ≤ B
      · have h2Bq : 2 ≤ B ^ (2 * q) := le_trans hB2 (Nat.le_self_pow (by omega) B)
        have h1 := hMomSq_all hRH hpr hB1 hSB coeff hTd2 h2Bq (bfm_len_cond_of_log_pow4 hTe4_simple (one_le_pow₀ hB1) hlen)
        exact h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right 1 _)) (Nat.cast_nonneg _))
          (pow_nonneg (Finset.sum_nonneg fun _ _ => div_nonneg (sq_nonneg _) (sq_nonneg _)) _))
      · have hS'_emp : S' = ∅ := by ext p; simp only [Finset.notMem_empty, iff_false]; intro hp; have := (hpr p hp).two_le; have := hSB p hp; omega
        subst hS'_emp; have hE0 : E_disc T (fun t => ‖∑ p ∈ (∅ : Finset ℕ), coeff p * ((p ^ 2 : ℕ) : ℂ) ^ (-(((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I))‖ ^ (2 * q)) = 0 := by
          unfold E_disc; simp [show 2 * q ≠ 0 by omega]
        rw [hE0]; positivity
    have hbin_bd : ∀ m ∈ Finset.range (⌊V⌋₊ + 1),
        (2 * k) * Real.exp (2 * k * V) * P_disc_sub T S {t | V < W_delta δ t ∧
            (V / 2 - (m : ℝ)) - 1 ≤ (P_1 T δ (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)).re ∧
            (P_1 T δ (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)).re ≤ V / 2 - (m : ℝ) ∧
            ‖P_1 T δ (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ≤ V / 2} ≤
          (ε / (4 * (MicroWindow.SeamC.L_2 T) ^ 4)) * δ ^ (-(k ^ 2)) := fun m hm =>
      opt_seam_c_case_b_bin_le hRH hα1 hα2 hA hD hk0 hk_le hε hCU_pos hCv_pos hCM1 hCt1 hT1000 hdom
        hL4_100 hL4_big hL3_ge_L4_4 hL2_ge_L3_4 hL2_huge hLT_ge_L2_35 hL3_expK hK_sub hδ_lb hδ_half
        hV_lo60 hV_hi h2kV
        ((Nat.cast_le.mpr (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm))).trans (Nat.floor_le hV_pos.le))
        hXtilt_gt1 hXtilt_leT hXtilt_len (by positivity) hεX_small hlogXtilt_lo hexp_sigP1
        (fun {x'} hx2' hxT' hβ1' hlam1' hδ1' {ρ₀} hS' hlo' hhi' =>
          hmaj hRH hT1000 hx2' hxT' hα1 hα2 hA hD hdom hβ1' hlam1' hδ1' hS' hlo' hhi')
        hMomP hMomSq
        (fun {Q} hQ hdisj {B_Q q} hBQ hQB coeff hlen => hTilt_all hRH hTt hδ_lb hδ_half hQ hdisj hBQ hQB coeff hlen)
    have hmul_slice : (2 * k) * Real.exp (2 * k * V) * P_disc_sub T S {t | V < W_delta δ t ∧ ‖P_1 T δ (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ≤ V / 2} ≤
        ∑ _m ∈ Finset.range (⌊V⌋₊ + 1), (ε / (4 * (MicroWindow.SeamC.L_2 T) ^ 4)) * δ ^ (-(k ^ 2)) :=
      (mul_le_mul_of_nonneg_left hsub_u (show 0 ≤ (2 * k) * Real.exp (2 * k * V) by positivity)).trans
        (by rw [Finset.mul_sum]; exact Finset.sum_le_sum hbin_bd)
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hmul_slice
    have hcard : ((⌊V⌋₊ + 1 : ℕ) : ℝ) ≤ 2 * (MicroWindow.SeamC.L_2 T) ^ 2 := by
      push_cast; linarith only [Nat.floor_le hV_pos.le, hV_hi, one_le_pow₀ hL2_1 (n := 2)]
    exact hmul_slice.trans ((mul_le_mul_of_nonneg_right hcard (by positivity)).trans_eq (by field_simp [hL2_pos.ne']; ring))
  -- Integrate Case A + Case B over `[B_k * L_2 T, V0 C0' T]`
  have hint_lhs := intervalIntegrable_two_k_exp_mul_anti_le1 (f := fun V => P_disc_sub T S {t | V < W_delta δ t}) hk0 hV0_ge
    (fun _ _ hab => P_disc_sub_mono T S fun _ ht => lt_of_le_of_lt hab ht)
    (fun _ => P_disc_sub_nonneg T S _) (fun _ => (P_disc_sub_le_P_disc T S _).trans (P_disc_le_one T _))
  have hint_A := intervalIntegrable_two_k_exp_mul_anti_le1
    (f := fun V => P_disc T {t | V / 2 < ‖P_1 T δ (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖}) hk0 hV0_ge
    (fun a b hab => P_disc_mono T fun _ ht => lt_of_le_of_lt (show a / 2 ≤ b / 2 by linarith only [hab]) ht)
    (fun _ => by unfold P_disc; positivity) (fun _ => P_disc_le_one T _)
  have hint_B : IntervalIntegrable (fun _ : ℝ => (ε / (2 * (MicroWindow.SeamC.L_2 T) ^ 2)) * δ ^ (-(k ^ 2)))
      volume (B_k * MicroWindow.SeamC.L_2 T) (V0 C0' T) := intervalIntegrable_const
  have hpt_AB : ∀ V ∈ Set.Icc (B_k * MicroWindow.SeamC.L_2 T) (V0 C0' T),
      (2 * k) * Real.exp (2 * k * V) * P_disc_sub T S {t | V < W_delta δ t} ≤
        (2 * k) * Real.exp (2 * k * V) * P_disc T {t | V / 2 < ‖P_1 T δ (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖} +
        (ε / (2 * (MicroWindow.SeamC.L_2 T) ^ 2)) * δ ^ (-(k ^ 2)) := fun V hV => by
    have hsplit_AB : {t | V < W_delta δ t} ⊆ {t | V / 2 < ‖P_1 T δ (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖} ∪
        {t | V < W_delta δ t ∧ ‖P_1 T δ (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ≤ V / 2} := fun t ht =>
      if hA : V / 2 < ‖P_1 T δ (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ then Or.inl hA else Or.inr ⟨ht, not_lt.mp hA⟩
    have h1 := (P_disc_sub_mono T S hsplit_AB).trans ((P_disc_sub_union_le T S _ _).trans (add_le_add (P_disc_sub_le_P_disc T S _) le_rfl))
    have hmul := mul_le_mul_of_nonneg_left h1 (show 0 ≤ (2 * k) * Real.exp (2 * k * V) by positivity)
    rw [mul_add] at hmul; exact hmul.trans (add_le_add le_rfl (hCaseB_pt V hV))
  rw [hL2_eq]
  have hmono := intervalIntegral.integral_mono_on hV0_ge hint_lhs (hint_A.add hint_B) hpt_AB
  rw [intervalIntegral.integral_add hint_A hint_B, intervalIntegral.integral_const, smul_eq_mul] at hmono
  have hB_int : (V0 C0' T - B_k * MicroWindow.SeamC.L_2 T) * ((ε / (2 * (MicroWindow.SeamC.L_2 T) ^ 2)) * δ ^ (-(k ^ 2))) ≤
      (ε / 2) * δ ^ (-(k ^ 2)) := by
    have hlen : V0 C0' T - B_k * MicroWindow.SeamC.L_2 T ≤ (MicroWindow.SeamC.L_2 T) ^ 2 := by
      linarith only [hV0_le_L2sq, show 0 ≤ B_k * MicroWindow.SeamC.L_2 T by positivity]
    exact (mul_le_mul_of_nonneg_right hlen (by positivity)).trans_eq (by field_simp [hL2_pos.ne'])
  linarith only [hmono, hCaseA_bd, hB_int]

/-! ## 3. Concrete Non-Vacuity Witness -/

/-- Concrete non-vacuity witness for `OptLambdaSeamC`:
instantiates `opt_lambda_seam_c_integral_disc` at `α_H = 2, A_H = 1, D_H = 1, k = 1, C0' = 10^7, ε = 1`. -/
example : ∃ T₀ : ℝ, Real.exp (Real.exp (Real.exp (Real.exp 3))) ≤ T₀ := by
  obtain ⟨T₀, hT₀, _⟩ := opt_lambda_seam_c_integral_disc (α_H := 2) (A_H := 1) (D_H := 1)
    (k := 1) (C0' := 10 ^ 7) (ε := 1) one_lt_two le_rfl one_pos zero_le_one one_pos (by norm_num) (by norm_num) one_pos
  exact ⟨T₀, hT₀⟩

end
end MultiscaleBulk.OptB2Closure
