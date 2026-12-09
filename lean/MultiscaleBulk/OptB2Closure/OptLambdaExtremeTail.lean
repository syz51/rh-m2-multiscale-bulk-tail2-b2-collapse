/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import MultiscaleBulk.OptB2Closure.OptLambdaExtremeBlocks

/-!
# Paper B2-5 v2.0.0 — Optimal-`λ_*` BFH Lem. 7.1 & Homogeneous BFM Extreme Tail (`OptLambdaExtremeTail`)

100% pure-Mathlib (`Bucket B = 0`, zero `sorry`, standard axioms only) optimal-`λ_*` extreme-regime
tail on `[V₀(C₀', T), C_* L_T]` under `HasPolyShiftDom T S α_H A_H D_H` (`α_H ∈ (1, 2]`,
`κ_H = α_H / (α_H - 1) ≥ 2`):

1. `opt_lambda_extreme_tail_prob_disc`: RH pointwise extreme tail
   `P_disc_sub T S {t | V < W_delta (alpha0 T) t} ≤ C_71 * exp(-κ_H V - κ_H V / (2 log V))`
   on `[V0 C0' T, C_star * L_T T]`.
2. `opt_lambda_extreme_tail_integral_disc`: integrated extreme tail `≤ ε` against `(2 k) e^{2 k V}`
   for ALL `0 < k ≤ κ_H / 2`.
-/

set_option autoImplicit false

open scoped BigOperators ArithmeticFunction Classical
open Complex Real Finset MeasureTheory Set Filter
open HardGapBarrier1
open HardGapBarrier1.HarperComb
open MultiscaleBulk.Bulk
open MicroWindow.SeamC
  (W_delta P_disc E_disc Z_lam P_x Q_sq_x c_prime c_primeSq
   primeSet primeIoc V0 bfh_lemma24_disc_moment bfh_lemma24_sq_disc_moment
   sum_inv_sq_Ico_le_two div_log_mono P_disc_mono P_disc_union_le finset_union_bound)

namespace MultiscaleBulk.OptB2Closure

noncomputable section

/-! ## 1. Headline Range-4 Pointwise & Integrated Extreme Tails -/

set_option maxHeartbeats 600000 in
/-- **Range-4 Pointwise Extreme Tail (Optimal-`λ_*` `BFH` Lem. 7.1 + Homogeneous `BFM`):**
Under `RiemannHypothesis`, for ANY `α_H ∈ (1, 2]`, `A_H > 0`, `D_H ≥ 0` (`κ_H = α_H / (α_H - 1) ≥ 2`),
and `C_* ≥ 1`, there exist `C_71 > 0`, `C0'_min ≥ 10^7`, and `T₀ ≥ exp(exp(exp(exp 3)))` such that
for ALL `T ≥ T₀`, any `S` obeying `HasPolyShiftDom T S α_H A_H D_H`, `C0'_min ≤ C0'`, and
`V ∈ [V0 C0' T, C_* L_T T]`:
`P_disc_sub T S {t | V < W_delta (alpha0 T) t} ≤ C_71 * exp(-κ_H * V - κ_H * V / (2 * log V))`. -/
theorem opt_lambda_extreme_tail_prob_disc {α_H A_H D_H C_star : ℝ}
    (hα1 : 1 < α_H) (hα2 : α_H ≤ 2) (hA : 0 < A_H) (hD : 0 ≤ D_H) (hCs : 1 ≤ C_star) :
    ∃ C_71 C0'_min T₀ : ℝ, 0 < C_71 ∧ (10 ^ 7 : ℝ) ≤ C0'_min ∧
      Real.exp (Real.exp (Real.exp (Real.exp 3))) ≤ T₀ ∧
      ∀ {T C0' V : ℝ} {S : Set ℂ},
        RiemannHypothesis → T₀ ≤ T → HasPolyShiftDom T S α_H A_H D_H →
        C0'_min ≤ C0' → V0 C0' T ≤ V → V ≤ C_star * L_T T →
        P_disc_sub T S {t | V < W_delta (alpha0 T) t} ≤
          C_71 * Real.exp (-(α_H / (α_H - 1)) * V - (α_H / (α_H - 1)) * V / (2 * Real.log V)) := by
  obtain ⟨C_U, hCU_pos, hmaj⟩ := W_delta_opt_lambda_majorant
  obtain ⟨C_d1, T_d1, hCd1, _, hdisc1⟩ := bfh_lemma24_disc_moment
  obtain ⟨C_d2, T_d2, hCd2, _, hdisc2⟩ := bfh_lemma24_sq_disc_moment
  set κ_H : ℝ := α_H / (α_H - 1)
  have hα_pos : 0 < α_H := by linarith
  have hκ_ge2 : 2 ≤ κ_H := by dsimp only [κ_H]; rw [le_div_iff₀ (by linarith)]; linarith
  have hκ_pos : 0 < κ_H := by linarith
  set C_M : ℝ := max 1 (max C_d1 C_d2)
  have hCM_ge1 : 1 ≤ C_M := le_max_left _ _
  have hCM_pos : 0 < C_M := by linarith
  set C_71 : ℝ := 10 * C_M
  set C0'_min : ℝ := max (10 ^ 7 : ℝ) (10 ^ 10 * κ_H)
  set K_sig : ℝ := 225 * 3000 * (8 * (κ_H * (2 * C_star)) + 1)
  have hKsig_ge : 900 ≤ K_sig := by dsimp only [K_sig]; nlinarith [hκ_ge2, hCs]
  set K_param : ℝ := α_H * A_H + (2 * Real.pi * (α_H * A_H) ^ (-(1 / α_H))) ^ κ_H + 10
  set K_logM : ℝ := max (10 ^ 6 * κ_H * K_sig) (8 * κ_H * (C_opt_shift α_H A_H D_H + 10) + 100)
  set K_all : ℝ := 1000 * (C_star * κ_H * (1 + (α_H * A_H) ^ (-(1 / α_H))) + C_U + K_param + C0'_min + 100)
  set L4_req : ℝ := max (100 : ℝ) (max (K_logM + 10) (max (Real.log K_all) (Real.log (Real.exp K_logM + 100))))
  set T₀ : ℝ := max (max (max T_d1 T_d2) 1000) (Real.exp (Real.exp (Real.exp (Real.exp L4_req))))
  have hT₀_e4 : Real.exp (Real.exp (Real.exp (Real.exp 3))) ≤ T₀ :=
    (Real.exp_le_exp.mpr (Real.exp_le_exp.mpr (Real.exp_le_exp.mpr (Real.exp_le_exp.mpr
      (le_trans (by norm_num) (le_max_left _ _)))))).trans (le_max_right _ _)
  refine ⟨C_71, C0'_min, T₀, by positivity, le_max_left _ _, hT₀_e4,
    fun {T C0' V S} hRH hT hdom hC0' hV_lo hV_hi => ?_⟩
  have hTd1 : T_d1 ≤ T := ((le_max_left _ _).trans (le_max_left _ _)).trans ((le_max_left _ _).trans hT)
  have hTd2 : T_d2 ≤ T := ((le_max_right _ _).trans (le_max_left _ _)).trans ((le_max_left _ _).trans hT)
  have hT1000 : 1000 ≤ T := (le_max_right _ _).trans ((le_max_left _ _).trans hT)
  have hTe4 : Real.exp (Real.exp (Real.exp (Real.exp L4_req))) ≤ T := (le_max_right _ _).trans hT
  have hT_pos : 0 < T := by linarith
  have hT_pi : 2 * Real.pi < T := by linarith [Real.pi_lt_four]
  have hLT_pos : 0 < L_T T := L_T_pos hT_pi
  have hlogT_ge : Real.exp (Real.exp (Real.exp L4_req)) ≤ Real.log T := by
    rw [← Real.log_exp (Real.exp (Real.exp (Real.exp L4_req)))]; exact Real.log_le_log (Real.exp_pos _) hTe4
  have hL2_ge : Real.exp (Real.exp L4_req) ≤ L_2 T := by
    unfold L_2; rw [← Real.log_exp (Real.exp (Real.exp L4_req))]; exact Real.log_le_log (Real.exp_pos _) hlogT_ge
  have hL3_ge : Real.exp L4_req ≤ L_3 T := by
    unfold L_3; rw [← Real.log_exp (Real.exp L4_req)]; exact Real.log_le_log (Real.exp_pos _) hL2_ge
  have hL4_ge : L4_req ≤ L_4 T := by
    unfold L_4; rw [← Real.log_exp L4_req]; exact Real.log_le_log (Real.exp_pos _) hL3_ge
  have hL4_100 : (100 : ℝ) ≤ L_4 T := (le_max_left _ _).trans hL4_ge
  have hL4_pos : 0 < L_4 T := by linarith
  have hL3_pos : 0 < L_3 T := lt_of_lt_of_le (Real.exp_pos _) hL3_ge
  have hL2_pos : 0 < L_2 T := lt_of_lt_of_le (Real.exp_pos _) hL2_ge
  have hlogT_pos : 0 < Real.log T := lt_of_lt_of_le (Real.exp_pos _) hlogT_ge
  have hL3_big : K_all ≤ L_3 T := by
    have h1 : Real.log K_all ≤ L_4 T := ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hL4_ge
    have h2 := Real.exp_le_exp.mpr h1
    rwa [Real.exp_log (by positivity), show Real.exp (L_4 T) = L_3 T from Real.exp_log hL3_pos] at h2
  have hL3_expK : Real.exp K_logM + 100 ≤ L_3 T := by
    have h1 : Real.log (Real.exp K_logM + 100) ≤ L_4 T :=
      ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hL4_ge
    have h2 := Real.exp_le_exp.mpr h1
    rwa [Real.exp_log (by positivity), show Real.exp (L_4 T) = L_3 T from Real.exp_log hL3_pos] at h2
  have hL4_big : 120000 ≤ L_4 T := by
    have hK : (120000 : ℝ) ≤ K_logM := le_trans (by nlinarith [hκ_ge2, hKsig_ge]) (le_max_left _ _)
    have h4 : K_logM + 10 ≤ L_4 T := ((le_max_left _ _).trans (le_max_right _ _)).trans hL4_ge
    linarith
  have hL3_ge_L4_4 : 1000 * (L_4 T) ^ 4 ≤ L_3 T := by
    have hs := Real.sum_le_exp_of_nonneg hL4_pos.le 6
    simp [Finset.sum_range_succ, Nat.factorial] at hs
    rw [show Real.exp (L_4 T) = L_3 T from Real.exp_log hL3_pos] at hs
    have h5 : 1000 * (L_4 T) ^ 4 ≤ (L_4 T) ^ 5 / 120 := by
      nlinarith [hL4_big, pow_nonneg hL4_pos.le 4, show (L_4 T) ^ 5 = L_4 T * (L_4 T) ^ 4 by ring]
    nlinarith [hs, h5, pow_nonneg hL4_pos.le 2, pow_nonneg hL4_pos.le 3, pow_nonneg hL4_pos.le 4]
  have hL2_ge_L3_4 : 1000 * (L_3 T) ^ 4 ≤ L_2 T := by
    have hs := Real.sum_le_exp_of_nonneg hL3_pos.le 6
    simp [Finset.sum_range_succ, Nat.factorial] at hs
    rw [show Real.exp (L_3 T) = L_2 T from Real.exp_log hL2_pos] at hs
    have hL4_4 : (1000 : ℝ) ≤ (L_4 T) ^ 4 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hL4_100 4)
    have hL3_120k : (120000 : ℝ) ≤ L_3 T := by linarith only [hL3_ge_L4_4, hL4_4]
    have h5 : 1000 * (L_3 T) ^ 4 ≤ (L_3 T) ^ 5 / 120 := by
      nlinarith only [hL3_120k, pow_nonneg hL3_pos.le 4, show (L_3 T) ^ 5 = L_3 T * (L_3 T) ^ 4 from by ring]
    nlinarith only [hs, h5, hL3_pos, pow_nonneg hL3_pos.le 2, pow_nonneg hL3_pos.le 3, pow_nonneg hL3_pos.le 4]
  have hLT_ge_L2_4 : 1000 * (L_2 T) ^ 4 ≤ L_T T := by
    have hs := Real.sum_le_exp_of_nonneg hL2_pos.le 6
    simp [Finset.sum_range_succ, Nat.factorial] at hs
    rw [show Real.exp (L_2 T) = Real.log T from Real.exp_log hlogT_pos] at hs
    have hhalf := half_log_le_L_T (by linarith : (100 : ℝ) ≤ T)
    have hL4_4 : (1000 : ℝ) ≤ (L_4 T) ^ 4 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hL4_100 4)
    have hL3_4 : (1000 : ℝ) ≤ (L_3 T) ^ 4 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) (by linarith only [hL3_ge_L4_4, hL4_4] : (100 : ℝ) ≤ L_3 T) 4)
    have hL2_240k : (240000 : ℝ) ≤ L_2 T := by linarith only [hL2_ge_L3_4, hL3_4]
    have h5 : 2000 * (L_2 T) ^ 4 ≤ (L_2 T) ^ 5 / 120 := by
      nlinarith only [hL2_240k, pow_nonneg hL2_pos.le 4, show (L_2 T) ^ 5 = L_2 T * (L_2 T) ^ 4 from by ring]
    nlinarith only [hs, hhalf, h5, hL2_pos, pow_nonneg hL2_pos.le 2, pow_nonneg hL2_pos.le 3, pow_nonneg hL2_pos.le 4]
  -- Core parameters `X_max`, `V_base`, `M`, `x`, `δ₁`, `w`
  set X_max : ℝ := T / (Real.log T) ^ 4
  have hXmax_pos : 0 < X_max := div_pos hT_pos (pow_pos hlogT_pos 4)
  have hlogX_eq : Real.log X_max = Real.log T - 4 * L_2 T := by
    dsimp only [X_max]; rw [Real.log_div hT_pos.ne' (pow_pos hlogT_pos 4).ne', Real.log_pow]
    unfold L_2; push_cast; ring
  have hL2_1000 : (1000 : ℝ) ≤ L_2 T := by
    have h1 : (1000 : ℝ) ≤ (L_4 T) ^ 4 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hL4_100 4)
    have h2 : (1000 : ℝ) ≤ (L_3 T) ^ 4 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) (by linarith only [hL3_ge_L4_4, h1] : (100 : ℝ) ≤ L_3 T) 4)
    linarith only [hL2_ge_L3_4, h2]
  have hC0'_107 : (10 ^ 7 : ℝ) ≤ C0'_min := le_max_left _ _
  have hXmax_leT : X_max ≤ T := div_le_self hT_pos.le (one_le_pow₀ (by
    have hL2_4 : (1000 : ℝ) ≤ (L_2 T) ^ 4 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hL2_1000 4)
    linarith only [hLT_ge_L2_4, hL2_4, L_T_le_log hT_pos]))
  set V_base : ℝ := V0 C0'_min T
  have hV_base_le : V_base ≤ V := by
    have h1 : V_base ≤ V0 C0' T := by
      unfold V_base V0
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC0' hL2_pos.le) (sq_nonneg _)
    exact h1.trans hV_lo
  have hL3_div_L4 : 1000 * (L_4 T) ^ 3 ≤ L_3 T / L_4 T := by
    rw [le_div_iff₀ hL4_pos]
    have heq : 1000 * (L_4 T) ^ 3 * L_4 T = 1000 * (L_4 T) ^ 4 := by ring
    linarith only [hL3_ge_L4_4, heq]
  have hL3_div_L4_ge1 : 1 ≤ L_3 T / L_4 T := by
    have h4 : (1 : ℝ) ≤ (L_4 T) ^ 3 := one_le_pow₀ (by linarith only [hL4_100])
    linarith only [hL3_div_L4, h4]
  have hV0_def : ∀ c : ℝ, V0 c T = c * L_2 T * (L_3 T / L_4 T) ^ 2 := fun _ => rfl
  have hVb_ge_L2 : C0'_min * L_2 T ≤ V_base := by
    dsimp only [V_base]; rw [hV0_def]
    have hsq1 : (1 : ℝ) ≤ (L_3 T / L_4 T) ^ 2 := one_le_pow₀ hL3_div_L4_ge1
    nlinarith only [hsq1, show 0 ≤ C0'_min * L_2 T from by positivity]
  have hV_ge_L2 : C0'_min * L_2 T ≤ V := hVb_ge_L2.trans hV_base_le
  have hV_pos : 0 < V := by nlinarith only [hV_ge_L2, hL2_pos, hC0'_107]
  have hVb_e : Real.exp 1 ≤ V_base := by
    nlinarith only [hVb_ge_L2, Real.exp_one_lt_d9, hC0'_107, hL2_1000]
  set M : ℕ := ⌊Real.log V⌋₊
  have hlogV_ge_L3 : L_3 T ≤ Real.log V := by
    unfold L_3; exact Real.log_le_log hL2_pos (by nlinarith only [hV_ge_L2, hC0'_107, hL2_pos])
  have hM_ge_expK : Real.exp K_logM ≤ (M : ℝ) := by
    linarith [Nat.sub_one_lt_floor (Real.log V), hlogV_ge_L3, hL3_expK]
  have hM_ge100 : (100 : ℝ) ≤ (M : ℝ) := by
    have h1 : (100 : ℝ) ≤ K_logM := le_trans (by nlinarith only [hκ_ge2, hKsig_ge]) (le_max_left _ _)
    linarith only [Real.add_one_le_exp K_logM, hM_ge_expK, h1]
  have hM_pos : (0 : ℝ) < (M : ℝ) := by linarith only [hM_ge100]
  have hM1 : 1 ≤ M := by exact_mod_cast (by linarith only [hM_ge100] : (1 : ℝ) ≤ (M : ℝ))
  have hlogM_ge_K : K_logM ≤ Real.log (M : ℝ) := by
    rw [← Real.log_exp K_logM]; exact Real.log_le_log (Real.exp_pos _) hM_ge_expK
  have hlogM_pos : 0 < Real.log (M : ℝ) := by
    have h1 : (100 : ℝ) ≤ K_logM := le_trans (by nlinarith only [hκ_ge2, hKsig_ge]) (le_max_left _ _)
    linarith only [hlogM_ge_K, h1]
  have hlogM_ge_halfL4 : (1 / 2 : ℝ) * L_4 T ≤ Real.log (M : ℝ) := by
    have h1 : (1 / 2 : ℝ) * L_3 T ≤ (M : ℝ) := by
      have hL4_4 : (1000 : ℝ) ≤ (L_4 T) ^ 4 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hL4_100 4)
      have hL3_10 : 10 ≤ L_3 T := by linarith only [hL3_ge_L4_4, hL4_4]
      linarith only [Nat.sub_one_lt_floor (Real.log V), hlogV_ge_L3, hL3_10]
    have h2 := Real.log_le_log (by positivity) h1
    rw [Real.log_mul (by norm_num) hL3_pos.ne', one_div, Real.log_inv] at h2
    change -Real.log 2 + L_4 T ≤ Real.log (M : ℝ) at h2
    linarith [Real.log_two_lt_d9, hL4_100]
  have hKp_pos : 0 < K_param := by dsimp only [K_param]; positivity
  have hC0'_pos : 0 < C0'_min := by linarith only [hC0'_107]
  have hL3_100 : (100 : ℝ) ≤ L_3 T := by
    have h4 : (1000 : ℝ) ≤ (L_4 T) ^ 4 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hL4_100 4)
    linarith only [hL3_ge_L4_4, h4]
  have hM_le_2L2 : (M : ℝ) ≤ 2 * L_2 T := by
    have hV_le_LT2 : V ≤ (L_T T) ^ 2 := by
      have h1 : C_star ≤ L_T T := by
        have hCs_K : C_star ≤ K_all := by
          dsimp only [K_all]; have hnn : 0 ≤ (α_H * A_H) ^ (-(1 / α_H)) := by positivity
          have hck : C_star ≤ C_star * κ_H := by nlinarith only [hκ_ge2, hCs]
          have hck2 : C_star * κ_H ≤ C_star * κ_H * (1 + (α_H * A_H) ^ (-(1 / α_H))) := by
            nlinarith only [hnn, show 0 ≤ C_star * κ_H from by positivity]
          linarith only [hck, hck2, hCs, hCU_pos, hKp_pos, hC0'_pos]
        have hL3_L2 : L_3 T ≤ L_2 T := by
          have hpow := le_self_pow₀ (by linarith only [hL3_100] : (1 : ℝ) ≤ L_3 T) (by decide : 4 ≠ 0)
          linarith only [hL2_ge_L3_4, hpow, hL3_pos]
        have hL2_LT : L_2 T ≤ L_T T := by
          have hpow := le_self_pow₀ (by linarith only [hL2_1000] : (1 : ℝ) ≤ L_2 T) (by decide : 4 ≠ 0)
          linarith only [hLT_ge_L2_4, hpow, hL2_pos]
        linarith only [hCs_K, hL3_big, hL3_L2, hL2_LT]
      nlinarith only [hV_hi, h1, hLT_pos]
    have hlogV_le : Real.log V ≤ 2 * L_2 T := by
      calc Real.log V ≤ Real.log ((L_T T) ^ 2) := Real.log_le_log hV_pos hV_le_LT2
        _ = 2 * Real.log (L_T T) := by rw [Real.log_pow]; push_cast; ring
        _ ≤ 2 * L_2 T := by unfold L_2; linarith only [Real.log_le_log hLT_pos (L_T_le_log hT_pos)]
    exact (Nat.floor_le (Real.log_nonneg (by linarith only [hVb_e, hV_base_le, Real.exp_one_gt_d9]))).trans hlogV_le
  have hV_L3L2 : L_3 T * L_2 T ≤ V := by
    have h1' : (L_4 T) ^ 2 ≤ L_3 T := by
      have hpow : (L_4 T) ^ 2 ≤ (L_4 T) ^ 4 := pow_le_pow_right₀ (by linarith only [hL4_100]) (by decide)
      linarith only [hL3_ge_L4_4, hpow, pow_nonneg hL4_pos.le 2]
    have h2' : L_3 T ≤ C0'_min * (L_3 T / L_4 T) ^ 2 := by
      have hle : L_3 T ≤ (L_3 T / L_4 T) ^ 2 := by rw [div_pow, le_div_iff₀ (pow_pos hL4_pos 2)]; nlinarith only [h1', hL3_pos]
      nlinarith only [hle, hC0'_107, hL3_pos]
    have hVb_eq : V_base = C0'_min * L_2 T * (L_3 T / L_4 T) ^ 2 := hV0_def C0'_min
    have hm := mul_le_mul_of_nonneg_right h2' hL2_pos.le
    linarith only [hV_base_le, hVb_eq, hm, show C0'_min * (L_3 T / L_4 T) ^ 2 * L_2 T = C0'_min * L_2 T * (L_3 T / L_4 T) ^ 2 from by ring]
  set ε_X : ℝ := 4 * L_2 T / L_T T
  have hlogX_lo : (1 - ε_X) * L_T T ≤ Real.log X_max := by
    rw [hlogX_eq]
    have h1 : (1 - ε_X) * L_T T = L_T T - 4 * L_2 T := by dsimp only [ε_X]; field_simp [hLT_pos.ne']
    linarith only [h1, L_T_le_log hT_pos]
  have hε_M : ε_X ≤ Real.log (M : ℝ) / (32 * (M : ℝ)) := by
    dsimp only [ε_X]; rw [div_le_div_iff₀ hLT_pos (by positivity)]
    have h1 : 4 * L_2 T * (32 * (M : ℝ)) ≤ 256 * (L_2 T) ^ 2 := by nlinarith only [hM_le_2L2, hL2_pos]
    have hL2_1 : (1 : ℝ) ≤ L_2 T := by linarith only [hL2_1000]
    have h2 : 256 * (L_2 T) ^ 2 ≤ L_T T := by
      have hpow : (L_2 T) ^ 2 ≤ (L_2 T) ^ 4 := pow_le_pow_right₀ hL2_1 (by decide)
      linarith only [hLT_ge_L2_4, hpow, sq_nonneg (L_2 T)]
    have h3 : L_T T * 1 ≤ L_T T * Real.log (M : ℝ) := mul_le_mul_of_nonneg_left (by
      have hK100 : (100 : ℝ) ≤ K_logM := le_trans (by nlinarith only [hκ_ge2, hKsig_ge]) (le_max_left _ _)
      linarith only [hlogM_ge_K, hK100]) hLT_pos.le
    linarith only [h1, h2, h3]
  have hε_half : ε_X ≤ 1 / 4 := hε_M.trans (by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [Real.log_le_sub_one_of_pos hM_pos])
  have hX_gt1 : 1 < X_max := by
    rw [← Real.exp_log hXmax_pos, ← Real.exp_zero]; exact Real.exp_lt_exp.mpr (by nlinarith only [hlogX_lo, hε_half, hLT_pos])
  have hlogX_ge_half : (1 / 2 : ℝ) * L_T T ≤ Real.log X_max := by nlinarith only [hlogX_lo, hε_half, hLT_pos]
  have hlogX_le_2LT : Real.log X_max ≤ 2 * L_T T := by
    rw [hlogX_eq]; linarith only [half_log_le_L_T (by linarith only [hT1000] : (100 : ℝ) ≤ T), hL2_pos]
  have hW_lo_CU : 64 * (C_U + 4) * (M : ℝ) ≤ V := by
    have hCU_L3 : 128 * (C_U + 4) ≤ L_3 T := by
      have hK : 128 * (C_U + 4) ≤ K_all := by
        dsimp only [K_all]
        have hnn : 0 ≤ C_star * κ_H * (1 + (α_H * A_H) ^ (-(1 / α_H))) := by positivity
        linarith only [hnn, hCU_pos, hKp_pos, hC0'_pos]
      linarith only [hK, hL3_big]
    nlinarith only [hM_le_2L2, hV_L3L2, hCU_L3, hCU_pos, hL2_pos]
  have hM_ge_prod : 40 * Real.pi * (1 + (α_H * A_H) ^ (-(1 / α_H))) * κ_H * C_star ≤ (M : ℝ) := by
    have h1 : 40 * Real.pi * (1 + (α_H * A_H) ^ (-(1 / α_H))) * κ_H * C_star + 10 ≤ K_all := by
      dsimp only [K_all]
      have hnn : 0 ≤ C_star * κ_H * (1 + (α_H * A_H) ^ (-(1 / α_H))) := by positivity
      have hpi : 40 * Real.pi ≤ 160 := by linarith [Real.pi_lt_four]
      have hcomm : 40 * Real.pi * (1 + (α_H * A_H) ^ (-(1 / α_H))) * κ_H * C_star =
          (40 * Real.pi) * (C_star * κ_H * (1 + (α_H * A_H) ^ (-(1 / α_H)))) := by ring
      have h2 : 40 * Real.pi * (1 + (α_H * A_H) ^ (-(1 / α_H))) * κ_H * C_star ≤
          160 * (C_star * κ_H * (1 + (α_H * A_H) ^ (-(1 / α_H)))) := by
        nlinarith only [hpi, hnn, hcomm]
      nlinarith only [h2, hCU_pos, hKp_pos, hC0'_pos, hnn]
    linarith only [Nat.sub_one_lt_floor (Real.log V), hlogV_ge_L3, hL3_big, h1]
  have hlogx_lb : 20 * Real.pi * (1 + (α_H * A_H) ^ (-(1 / α_H))) ≤ ((M : ℝ) / (κ_H * V)) * Real.log X_max := by
    have h1 : ((M : ℝ) / (κ_H * (C_star * L_T T))) * ((1 / 2 : ℝ) * L_T T) ≤
        ((M : ℝ) / (κ_H * V)) * Real.log X_max :=
      mul_le_mul (div_le_div_of_nonneg_left hM_pos.le (by positivity) (mul_le_mul_of_nonneg_left hV_hi hκ_pos.le))
        hlogX_ge_half (by positivity) (by positivity)
    have h2 : ((M : ℝ) / (κ_H * (C_star * L_T T))) * ((1 / 2 : ℝ) * L_T T) =
        (M : ℝ) / (2 * κ_H * C_star) := by field_simp [hLT_pos.ne', hκ_pos.ne', (by linarith : C_star ≠ 0)]
    rw [h2] at h1
    have h3 : 20 * Real.pi * (1 + (α_H * A_H) ^ (-(1 / α_H))) ≤ (M : ℝ) / (2 * κ_H * C_star) := by
      rw [le_div_iff₀ (by positivity)]
      linarith [hM_ge_prod, show 20 * Real.pi * (1 + (α_H * A_H) ^ (-(1 / α_H))) * (2 * κ_H * C_star) =
        40 * Real.pi * (1 + (α_H * A_H) ^ (-(1 / α_H))) * κ_H * C_star by ring]
    exact h3.trans h1
  have hlogx_ge2 : 2 ≤ ((M : ℝ) / (κ_H * V)) * Real.log X_max := by
    have h2le : (2 : ℝ) ≤ 20 * Real.pi * (1 + (α_H * A_H) ^ (-(1 / α_H))) := by
      have hnn : 0 ≤ (α_H * A_H) ^ (-(1 / α_H)) := by positivity
      nlinarith only [Real.pi_gt_three, hnn]
    linarith only [h2le, hlogx_lb]
  have hβ_ub_M : ((M : ℝ) / (κ_H * V)) * Real.log X_max / L_T T ≤ 4 * (M : ℝ) / (κ_H * V) := by
    rw [div_le_iff₀ hLT_pos]
    have h1 := mul_le_mul_of_nonneg_left hlogX_le_2LT (show 0 ≤ (M : ℝ) / (κ_H * V) by positivity)
    linarith only [h1, show (M : ℝ) / (κ_H * V) * (2 * L_T T) = 2 * (M : ℝ) / (κ_H * V) * L_T T from by ring,
      show 4 * (M : ℝ) / (κ_H * V) * L_T T = 2 * (2 * (M : ℝ) / (κ_H * V) * L_T T) from by ring,
      show 0 ≤ 2 * (M : ℝ) / (κ_H * V) * L_T T from by positivity]
  have hβ_small : K_param * (((M : ℝ) / (κ_H * V)) * Real.log X_max / L_T T) ≤ 1 := by
    have h1 : K_param * (4 * (M : ℝ) / (κ_H * V)) ≤ 1 := by
      rw [mul_div_assoc', div_le_one (by positivity)]
      have hKP_L3 : 8 * K_param ≤ L_3 T := by
        have hK : 8 * K_param ≤ K_all := by
          dsimp only [K_all]; have hnn : 0 ≤ C_star * κ_H * (1 + (α_H * A_H) ^ (-(1 / α_H))) := by positivity
          linarith only [hnn, hCU_pos, hKp_pos, hC0'_pos]
        linarith only [hK, hL3_big]
      have h1' : 4 * K_param * (M : ℝ) ≤ 8 * K_param * L_2 T := by nlinarith only [hM_le_2L2, hKp_pos]
      have h2' : 8 * K_param * L_2 T ≤ L_3 T * L_2 T := mul_le_mul_of_nonneg_right hKP_L3 hL2_pos.le
      have h3' : L_3 T * L_2 T ≤ κ_H * V := by nlinarith only [hV_L3L2, hκ_ge2, hV_pos]
      linarith only [h1', h2', h3', show K_param * (4 * (M : ℝ)) = 4 * K_param * (M : ℝ) from by ring]
    exact (mul_le_mul_of_nonneg_left hβ_ub_M hKp_pos.le).trans h1
  have hδ1_le : (1 + optBStar α_H A_H (((M : ℝ) / (κ_H * V)) * Real.log X_max / L_T T)) * alpha0 T ≤ 3 / 2 := by
    set β' := ((M : ℝ) / (κ_H * V)) * Real.log X_max / L_T T
    have hβ'_pos : 0 < β' := div_pos (by linarith) hLT_pos
    have hβ'_le1 : β' ≤ 1 := by
      have hK10 : (10 : ℝ) ≤ K_param := by
        dsimp only [K_param]
        have h1 : 0 ≤ α_H * A_H := by positivity
        have h2 : 0 ≤ (2 * Real.pi * (α_H * A_H) ^ (-(1 / α_H))) ^ κ_H := by positivity
        linarith only [h1, h2]
      nlinarith only [mul_le_mul_of_nonneg_right hK10 hβ'_pos.le, hβ_small, hβ'_pos]
    have hb_le : optBStar α_H A_H β' ≤ (α_H * A_H) ^ (-(1 / α_H)) * (1 / β') := by
      unfold optBStar; rw [Real.mul_rpow (by positivity) hβ'_pos.le]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [Real.rpow_neg hβ'_pos.le, one_div β']
      refine inv_anti₀ hβ'_pos ?_
      calc β' = β' ^ (1 : ℝ) := (Real.rpow_one β').symm
        _ ≤ β' ^ (1 / α_H) := Real.rpow_le_rpow_of_exponent_ge hβ'_pos hβ'_le1 ((div_le_one hα_pos).mpr hα1.le)
    have hinv_α0 : (1 / β') * alpha0 T = 2 * Real.pi / (((M : ℝ) / (κ_H * V)) * Real.log X_max) := by
      dsimp only [β']; unfold alpha0; field_simp [hLT_pos.ne', (by linarith only [hlogx_ge2] : ((M : ℝ) / (κ_H * V)) * Real.log X_max ≠ 0)]
    have hba : optBStar α_H A_H β' * alpha0 T ≤ 1 / 2 := by
      calc optBStar α_H A_H β' * alpha0 T
          ≤ ((α_H * A_H) ^ (-(1 / α_H)) * (1 / β')) * alpha0 T := mul_le_mul_of_nonneg_right hb_le (alpha0_pos hT_pi).le
        _ = (α_H * A_H) ^ (-(1 / α_H)) * (2 * Real.pi / (((M : ℝ) / (κ_H * V)) * Real.log X_max)) := by rw [mul_assoc, hinv_α0]
        _ ≤ 1 / 2 := by
            rw [mul_div_assoc', div_le_iff₀ (by linarith only [hlogx_ge2])]
            nlinarith only [hlogx_lb, Real.pi_pos, Real.rpow_pos_of_pos (mul_pos hα_pos hA) (-(1 / α_H))]
    have hα0_le1 : alpha0 T ≤ 1 := by
      unfold alpha0; rw [div_le_one hLT_pos]
      have hL2_4 : (1000 : ℝ) ≤ (L_2 T) ^ 4 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hL2_1000 4)
      linarith only [hLT_ge_L2_4, hL2_4, Real.pi_lt_four]
    linarith only [hba, hα0_le1]
  -- Invoke `opt_lambda_main_gap_le`
  obtain ⟨hδ1_pos, hδ1_ub, hx2, hxT, hZ_2M, hgap⟩ :=
    opt_lambda_main_gap_le hRH hT1000 hα1 hα2 hA hD hCU_pos hdom hX_gt1 hXmax_leT (by positivity)
      hε_half hlogX_lo hV_pos rfl
      ((Real.exp_le_exp.mpr (le_max_right _ _)).trans hM_ge_expK) hε_M hW_lo_CU hlogx_ge2 hβ_small hδ1_le
      (fun {x'} hx2' hxT' hb1 hlam1 hd1 {ρ₀} hS hlo hhi =>
        hmaj hRH hT1000 hx2' hxT' hα1 hα2 hA hD hdom hb1 hlam1 hd1 hS hlo hhi)
  set x : ℝ := X_max ^ ((M : ℝ) / (κ_H * V))
  set β : ℝ := Real.log x / L_T T
  set δ₁ : ℝ := (1 + optBStar α_H A_H β) * alpha0 T
  set w : ℝ := V * Real.log (M : ℝ) / (16 * (M : ℝ))
  have hw_pos : 0 < w := div_pos (mul_pos hV_pos hlogM_pos) (by positivity)
  set y : ℕ → ℝ := fun k => X_max ^ ((k : ℝ) / (κ_H * V))
  -- Pointwise decomposition of `S ∩ {V < W_delta (alpha0 T)}` into `Q_0`, `Q_sq_hi`, and `⋃_{1 ≤ r < M} Q_r`
  have hQsq_sm : ∀ t : ℝ, ‖∑ p ∈ primeSet (min (Real.sqrt x) (V ^ 2)),
      c_primeSq x δ₁ p * ((p ^ 2 : ℕ) : ℂ) ^ (-(((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I))‖ ≤ w := fun t => by
    have hL2_100 : (100 : ℝ) ≤ L_2 T := by
      have h1 : (1000 : ℝ) ≤ (L_4 T) ^ 4 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hL4_100 4)
      have h2 : (1000 : ℝ) ≤ (L_3 T) ^ 4 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) (by linarith only [hL3_ge_L4_4, h1] : (100 : ℝ) ≤ L_3 T) 4)
      linarith only [hL2_ge_L3_4, h2]
    have h1 := Q_sq_small_det_le hx2 hδ1_pos (show (10 : ℝ) ≤ V by nlinarith only [hV_ge_L2, hC0'_107, hL2_100]) hZ_2M t
    have hlogV_lt : Real.log V < (M : ℝ) + 1 := Nat.lt_floor_add_one _
    have h2 : (11 + 2 * (M : ℝ)) * (1 + 2 * Real.log V) ≤ 10 * (M : ℝ) ^ 2 := by nlinarith only [hM_ge100, hlogV_lt]
    have h3 : 10 * (M : ℝ) ^ 2 ≤ w := by
      dsimp only [w]; rw [le_div_iff₀ (by positivity)]
      have hM3 : 160 * (M : ℝ) ^ 3 ≤ V := by
        have hlogV_geM : (M : ℝ) ≤ Real.log V := Nat.floor_le (Real.log_nonneg (by linarith only [hVb_e, hV_base_le, Real.exp_one_gt_d9]))
        have hV_exp : Real.exp (M : ℝ) ≤ V := by rw [← Real.exp_log hV_pos]; exact Real.exp_le_exp.mpr hlogV_geM
        have hs := Real.sum_le_exp_of_nonneg hM_pos.le 5
        simp [Finset.sum_range_succ, Nat.factorial] at hs
        have hM4 : 160 * (M : ℝ) ^ 3 ≤ (M : ℝ) ^ 4 / 24 := by
          have hM4k : (4000 : ℝ) ≤ (M : ℝ) := by
            have hK : (4000 : ℝ) ≤ K_logM := le_trans (by nlinarith only [hκ_ge2, hKsig_ge]) (le_max_left _ _)
            linarith only [Real.add_one_le_exp K_logM, hM_ge_expK, hK]
          nlinarith only [hM4k, pow_nonneg hM_pos.le 3, show (M : ℝ) ^ 4 = (M : ℝ) * (M : ℝ) ^ 3 from by ring]
        nlinarith only [hs, hV_exp, hM4, hM_pos, pow_nonneg hM_pos.le 2, pow_nonneg hM_pos.le 3]
      have hlogM_ge1 : (1 : ℝ) ≤ Real.log (M : ℝ) := by
        have hK1 : (1 : ℝ) ≤ K_logM := le_trans (by nlinarith only [hκ_ge2, hKsig_ge]) (le_max_left _ _)
        linarith only [hlogM_ge_K, hK1]
      have h4 : V * 1 ≤ V * Real.log (M : ℝ) := mul_le_mul_of_nonneg_left hlogM_ge1 hV_pos.le
      linarith only [hM3, h4, show 10 * (M : ℝ) ^ 2 * (16 * (M : ℝ)) = 160 * (M : ℝ) ^ 3 from by ring]
    exact h1.trans (h2.trans h3)
  set E_0 : Set ℝ := {t ∈ Set.Icc T (2 * T) | w / 4 <
    ‖∑ p ∈ primeSet (y 1), c_prime x δ₁ p * (p : ℂ) ^ (-(((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I))‖}
  set E_sq : Set ℝ := {t ∈ Set.Icc T (2 * T) | w / 4 <
    ‖∑ p ∈ primeIoc (V ^ 2) (Real.sqrt x), c_primeSq x δ₁ p * ((p ^ 2 : ℕ) : ℂ) ^ (-(((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I))‖}
  set E_r : ℕ → Set ℝ := fun r => {t ∈ Set.Icc T (2 * T) | w / (4 * (((M - r : ℕ) : ℝ) ^ 2)) <
    ‖∑ p ∈ primeIoc (y r) (y (r + 1)), c_prime x δ₁ p * (p : ℂ) ^ (-(((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I))‖}
  have hpointwise : ∀ ρ ∈ zerosFinset T, ρ ∈ S → V < W_delta (alpha0 T) ρ.im →
      ρ.im ∈ E_0 ∪ E_sq ∪ (⋃ r ∈ Finset.Ico 1 M, E_r r) := fun ρ hZ hS hgt => by
    have hγ := (mem_zerosFinset_iff.mp hZ).2
    have hIcc : ρ.im ∈ Set.Icc T (2 * T) := ⟨hγ.1.le, hγ.2⟩
    have h1 := hgap hS hγ.1.le hγ.2
    have hsum_gt : 2 * w < (P_x x δ₁ (((1 / 2 : ℝ) : ℂ) + (ρ.im : ℂ) * Complex.I) +
        Q_sq_x x δ₁ (((1 / 2 : ℝ) : ℂ) + (ρ.im : ℂ) * Complex.I)).re := by linarith
    have hsplitP := P_x_split_dyadic (δ := δ₁) hX_gt1 (mul_pos hκ_pos hV_pos) hM1 ρ.im
    have hsplitQ := Q_sq_split_at_Vsq x δ₁ V ρ.im
    by_contra hnot
    simp only [Set.mem_union, Set.mem_iUnion, not_or, not_exists] at hnot
    obtain ⟨⟨hn0, hnsq⟩, hnr⟩ := hnot
    have hle0 : ‖∑ p ∈ primeSet (y 1), c_prime x δ₁ p * (p : ℂ) ^ (-(((1 / 2 : ℝ) : ℂ) + (ρ.im : ℂ) * Complex.I))‖ ≤ w / 4 := by
      by_contra hlt; push Not at hlt; exact hn0 ⟨hIcc, hlt⟩
    have hlesq : ‖∑ p ∈ primeIoc (V ^ 2) (Real.sqrt x),
        c_primeSq x δ₁ p * ((p ^ 2 : ℕ) : ℂ) ^ (-(((1 / 2 : ℝ) : ℂ) + (ρ.im : ℂ) * Complex.I))‖ ≤ w / 4 := by
      by_contra hlt; push Not at hlt; exact hnsq ⟨hIcc, hlt⟩
    have hler : ∀ r ∈ Finset.Ico 1 M,
        ‖∑ p ∈ primeIoc (y r) (y (r + 1)), c_prime x δ₁ p * (p : ℂ) ^ (-(((1 / 2 : ℝ) : ℂ) + (ρ.im : ℂ) * Complex.I))‖ ≤
          w / (4 * (((M - r : ℕ) : ℝ) ^ 2)) := fun r hr => by
      by_contra hlt; push Not at hlt; exact hnr r hr ⟨hIcc, hlt⟩
    have hsum_r : ∑ r ∈ Finset.Ico 1 M,
        ‖∑ p ∈ primeIoc (y r) (y (r + 1)), c_prime x δ₁ p * (p : ℂ) ^ (-(((1 / 2 : ℝ) : ℂ) + (ρ.im : ℂ) * Complex.I))‖ ≤
        w / 2 := by
      calc _ ≤ ∑ r ∈ Finset.Ico 1 M, (w / 4) * ((1 : ℝ) / (((M - r : ℕ) : ℝ) ^ 2)) :=
            Finset.sum_le_sum fun r hr => by linarith [hler r hr, show (w / 4) * ((1 : ℝ) / (((M - r : ℕ) : ℝ) ^ 2)) = w / (4 * (((M - r : ℕ) : ℝ) ^ 2)) by ring]
        _ = (w / 4) * ∑ r ∈ Finset.Ico 1 M, (1 : ℝ) / (((M - r : ℕ) : ℝ) ^ 2) := (Finset.mul_sum _ _ _).symm
        _ ≤ (w / 4) * 2 := mul_le_mul_of_nonneg_left (sum_inv_sq_Ico_le_two M) (by positivity)
        _ = w / 2 := by ring
    have hnorm_P : ‖P_x x δ₁ (((1 / 2 : ℝ) : ℂ) + (ρ.im : ℂ) * Complex.I)‖ ≤ (3 / 4 : ℝ) * w := by
      have hP_eq : P_x x δ₁ (((1 / 2 : ℝ) : ℂ) + (ρ.im : ℂ) * Complex.I) =
          (∑ p ∈ primeSet (y 1), c_prime x δ₁ p * (p : ℂ) ^ (-(((1 / 2 : ℝ) : ℂ) + (ρ.im : ℂ) * Complex.I))) +
          ∑ r ∈ Finset.Ico 1 M, ∑ p ∈ primeIoc (y r) (y (r + 1)),
            c_prime x δ₁ p * (p : ℂ) ^ (-(((1 / 2 : ℝ) : ℂ) + (ρ.im : ℂ) * Complex.I)) := by
        simpa only [y, Nat.cast_one] using hsplitP
      rw [hP_eq]
      exact (norm_add_le _ _).trans (by linarith [norm_sum_le (Finset.Ico 1 M) (fun r =>
        ∑ p ∈ primeIoc (y r) (y (r + 1)), c_prime x δ₁ p * (p : ℂ) ^ (-(((1 / 2 : ℝ) : ℂ) + (ρ.im : ℂ) * Complex.I)))])
    have hnorm_Q : ‖Q_sq_x x δ₁ (((1 / 2 : ℝ) : ℂ) + (ρ.im : ℂ) * Complex.I)‖ ≤ (5 / 4 : ℝ) * w := by
      rw [hsplitQ]; exact (norm_add_le _ _).trans (by linarith [hQsq_sm ρ.im])
    have hre : (P_x x δ₁ (((1 / 2 : ℝ) : ℂ) + (ρ.im : ℂ) * Complex.I) +
        Q_sq_x x δ₁ (((1 / 2 : ℝ) : ℂ) + (ρ.im : ℂ) * Complex.I)).re ≤ 2 * w :=
      (Complex.re_le_norm _).trans ((norm_add_le _ _).trans (by linarith))
    linarith
  have hP_red : P_disc_sub T S {t | V < W_delta (alpha0 T) t} ≤
      P_disc T E_0 + P_disc T E_sq + ∑ r ∈ Finset.Ico 1 M, P_disc T (E_r r) :=
    (P_disc_sub_le_of_pointwise hpointwise).trans
      ((P_disc_union_le T _ _).trans (add_le_add (P_disc_union_le T _ _)
        (finset_union_bound (fun hsub => P_disc_mono T hsub) (P_disc_union_le T) (P_disc_empty_eq T) _ _)))
  -- Common discrete RH moment handlers
  have hTe4_simple : Real.exp 4 ≤ T := (Real.exp_le_exp.mpr (by
    linarith only [Real.add_one_le_exp L4_req, Real.add_one_le_exp (Real.exp L4_req),
      Real.add_one_le_exp (Real.exp (Real.exp L4_req)), show (100 : ℝ) ≤ L4_req from le_max_left _ _])).trans hTe4
  have hMomP : ∀ {S' : Finset ℕ}, (∀ p ∈ S', Nat.Prime p) → ∀ {B q' : ℕ}, 1 ≤ B →
      (∀ p ∈ S', p ≤ B) → ∀ c' : ℕ → ℂ, 1 ≤ q' → ((B ^ q' : ℕ) : ℝ) ≤ X_max →
      E_disc T (fun t => ‖∑ p ∈ S', c' p * (p : ℂ) ^ (-(((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I))‖ ^ (2 * q')) ≤
        C_M * (Nat.factorial q' : ℝ) * (∑ p ∈ S', ‖c' p‖ ^ 2 / (p : ℝ)) ^ q' := fun {S'} hS' {B q'} hB hSB c' hq hBq => by
    by_cases hB2 : 2 ≤ B
    · have h2Bq : 2 ≤ B ^ q' := le_trans hB2 (Nat.le_self_pow (by omega) B)
      have h1 := hdisc1 hRH hS' hB hSB c' hTd1 h2Bq (bfm_len_cond_of_log_pow4 hTe4_simple (one_le_pow₀ hB) hBq)
      have hle : C_d1 ≤ C_M := (le_max_left _ _).trans (le_max_right _ _)
      exact h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hle (Nat.cast_nonneg _))
        (pow_nonneg (Finset.sum_nonneg fun _ _ => by positivity) _))
    · have hS'_emp : S' = ∅ := by
        ext p; simp only [Finset.notMem_empty, iff_false]
        intro hp; have := (hS' p hp).two_le; have := hSB p hp; omega
      subst hS'_emp
      have hE0 : E_disc T (fun t => ‖∑ p ∈ (∅ : Finset ℕ), c' p * (p : ℂ) ^ (-(((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I))‖ ^ (2 * q')) = 0 := by
        unfold E_disc; simp [show 2 * q' ≠ 0 by omega]
      rw [hE0]; positivity
  have hMomSq : ∀ {S' : Finset ℕ}, (∀ p ∈ S', Nat.Prime p) → ∀ {B q' : ℕ}, 1 ≤ B →
      (∀ p ∈ S', p ≤ B) → ∀ c' : ℕ → ℂ, 1 ≤ q' → ((B ^ (2 * q') : ℕ) : ℝ) ≤ X_max →
      E_disc T (fun t => ‖∑ p ∈ S', c' p * ((p ^ 2 : ℕ) : ℂ) ^ (-(((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I))‖ ^ (2 * q')) ≤
        C_M * (Nat.factorial q' : ℝ) * (∑ p ∈ S', ‖c' p‖ ^ 2 / ((p : ℝ) ^ 2)) ^ q' := fun {S'} hS' {B q'} hB hSB c' hq hBq => by
    by_cases hB2 : 2 ≤ B
    · have h2Bq : 2 ≤ B ^ (2 * q') := le_trans hB2 (Nat.le_self_pow (by omega) B)
      have h1 := hdisc2 hRH hS' hB hSB c' hTd2 h2Bq (bfm_len_cond_of_log_pow4 hTe4_simple (one_le_pow₀ hB) hBq)
      have hle : C_d2 ≤ C_M := (le_max_right _ _).trans (le_max_right _ _)
      exact h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hle (Nat.cast_nonneg _))
        (pow_nonneg (Finset.sum_nonneg fun _ _ => by positivity) _))
    · have hS'_emp : S' = ∅ := by
        ext p; simp only [Finset.notMem_empty, iff_false]
        intro hp; have := (hS' p hp).two_le; have := hSB p hp; omega
      subst hS'_emp
      have hE0 : E_disc T (fun t => ‖∑ p ∈ (∅ : Finset ℕ), c' p * ((p ^ 2 : ℕ) : ℂ) ^ (-(((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I))‖ ^ (2 * q')) = 0 := by
        unfold E_disc; simp [show 2 * q' ≠ 0 by omega]
      rw [hE0]; positivity
  -- Block 1 (`Q_0`), Block 2 (`Q_{sq, > V^2}`), and Block 3 (`Q_r`) via `OptLambdaExtremeBlocks`
  have hL3_1000 : 1000 ≤ L_3 T := by
    have h4 : (1000 : ℝ) ≤ (L_4 T) ^ 4 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hL4_100 4)
    linarith only [hL3_ge_L4_4, h4]
  have hlogVb_le : Real.log V_base ≤ 2 * L_3 T := by
    have h1 : C0'_min * (L_3 T / L_4 T) ^ 2 ≤ L_2 T := by
      have hC0_L3 : C0'_min ≤ L_3 T := by
        have : C0'_min ≤ K_all := by
          dsimp only [K_all]; have : 0 ≤ C_star * κ_H * (1 + (α_H * A_H) ^ (-(1 / α_H))) := by positivity
          nlinarith only [this, hCU_pos, show 0 < K_param by positivity, show (0 : ℝ) < C0'_min by positivity]
        linarith only [this, hL3_big]
      have hdiv : (L_3 T / L_4 T) ^ 2 ≤ (L_3 T) ^ 2 := by
        rw [div_pow]; exact div_le_self (sq_nonneg _) (one_le_pow₀ (by linarith only [hL4_100]))
      have h3 : C0'_min * (L_3 T / L_4 T) ^ 2 ≤ (L_3 T) ^ 3 := by
        have := mul_le_mul hC0_L3 hdiv (sq_nonneg _) hL3_pos.le
        linarith only [this, show L_3 T * (L_3 T) ^ 2 = (L_3 T) ^ 3 by ring]
      nlinarith only [h3, hL2_ge_L3_4, hL3_1000, pow_nonneg hL3_pos.le 3, show (L_3 T) ^ 4 = L_3 T * (L_3 T) ^ 3 by ring]
    have hVb_le : V_base ≤ (L_2 T) ^ 2 := by dsimp only [V_base]; rw [hV0_def]; nlinarith only [h1, hL2_pos]
    calc Real.log V_base ≤ Real.log ((L_2 T) ^ 2) := Real.log_le_log (by linarith only [hVb_e, Real.exp_pos 1]) hVb_le
      _ = 2 * L_3 T := by rw [Real.log_pow]; change (2 : ℕ) * L_3 T = 2 * L_3 T; push_cast; ring
  have hE0_le : P_disc T E_0 ≤ C_M * Real.exp (-κ_H * V - κ_H * V / (2 * Real.log V)) := by
    have h1 := opt_extreme_Q0_prob_le (T := T) (X_max := X_max) (C_M := C_M) (κ_H := κ_H)
      (C0'_min := C0'_min) (V := V) (δ₁ := δ₁) (M := M)
      hCM_pos hκ_ge2 (le_max_left _ _) (le_max_right _ _) hL4_100 hL3_1000 hL2_1000
      hX_gt1 (by rw [hlogX_eq]; linarith only [hL2_pos]) hV_base_le hV_ge_L2 hlogVb_le hVb_e
      rfl hM_ge100 hlogM_ge_halfL4 hδ1_pos hx2 hZ_2M hMomP
    simpa only [E_0, y, Nat.cast_one, x, w] using h1
  have hV_M3 : 1000 * (M : ℝ) ^ 3 ≤ V := by
    have hlogV_geM : (M : ℝ) ≤ Real.log V := Nat.floor_le (by linarith only [hlogV_ge_L3, hL3_pos])
    have hV_expM : Real.exp (M : ℝ) ≤ V := by rw [← Real.exp_log hV_pos]; exact Real.exp_le_exp.mpr hlogV_geM
    have hs := Real.sum_le_exp_of_nonneg hM_pos.le 5
    simp [Finset.sum_range_succ, Nat.factorial] at hs
    have hM24k : (24000 : ℝ) ≤ (M : ℝ) := by
      have hK : (24000 : ℝ) ≤ K_logM := le_trans (by nlinarith only [hκ_ge2, hKsig_ge]) (le_max_left _ _)
      linarith only [Real.add_one_le_exp K_logM, hM_ge_expK, hK]
    have hM4 : 1000 * (M : ℝ) ^ 3 ≤ (M : ℝ) ^ 4 / 24 := by
      nlinarith only [hM24k, pow_nonneg hM_pos.le 3, show (M : ℝ) ^ 4 = (M : ℝ) * (M : ℝ) ^ 3 by ring]
    nlinarith only [hs, hV_expM, hM4, hM_pos, pow_nonneg hM_pos.le 2, pow_nonneg hM_pos.le 3]
  have hEsq_le : P_disc T E_sq ≤ C_M * Real.exp (-κ_H * V - κ_H * V / (2 * Real.log V)) := by
    have hlogM_big : 10 ^ 6 * κ_H ≤ Real.log (M : ℝ) :=
      le_trans (le_trans (by nlinarith only [hKsig_ge, hκ_ge2]) (le_max_left _ _)) hlogM_ge_K
    have h1 := opt_extreme_Qsq_prob_le (T := T) (X_max := X_max) (C_M := C_M) (κ_H := κ_H)
      (V := V) (δ₁ := δ₁) (M := M) hCM_pos hκ_ge2 hX_gt1 hV_pos rfl hM_ge100 hlogM_big hV_M3
      hδ1_pos hx2 hZ_2M hMomSq
    simpa only [E_sq, x, w] using h1
  have hsum_Er : ∑ r ∈ Finset.Ico 1 M, P_disc T (E_r r) ≤
      C_M * Real.exp (-κ_H * V - κ_H * V / (2 * Real.log V)) := by
    have hV_logX : κ_H * V / Real.log X_max ≤ κ_H * (2 * C_star) := by
      rw [div_le_iff₀ (Real.log_pos hX_gt1)]
      have hV2 : V ≤ (2 * C_star) * Real.log X_max := by nlinarith only [hV_hi, hlogX_ge_half, hCs]
      nlinarith only [hV2, hκ_pos]
    have h1 := opt_extreme_Qr_sum_prob_le (T := T) (X_max := X_max) (C_M := C_M) (κ_H := κ_H)
      (C_star := 2 * C_star) (K_sig := K_sig) (V := V) (δ₁ := δ₁) (M := M)
      hCM_pos hκ_ge2 (by linarith only [hCs]) rfl hX_gt1 hV_pos hV_logX rfl
      ((Real.exp_le_exp.mpr (le_max_left _ _)).trans hM_ge_expK) hδ1_pos hZ_2M hMomP
    simpa only [E_r, y, x, w] using h1
  have hexp_pos : 0 < Real.exp (-κ_H * V - κ_H * V / (2 * Real.log V)) := Real.exp_pos _
  have htot : P_disc_sub T S {t | V < W_delta (alpha0 T) t} ≤
      3 * C_M * Real.exp (-κ_H * V - κ_H * V / (2 * Real.log V)) := by linarith only [hP_red, hE0_le, hEsq_le, hsum_Er]
  dsimp only [C_71]; nlinarith only [htot, hCM_pos, hexp_pos]

/-- **Range-4 Integrated Extreme Tail for ALL `0 < k ≤ κ_H / 2`:**
Under `RiemannHypothesis`, for ANY `α_H ∈ (1, 2]`, `A_H > 0`, `D_H ≥ 0`, `C_* ≥ 1`, `ε > 0`,
and `0 < k ≤ (α_H / (α_H - 1)) / 2`:
`∫ V in (V0 C0' T)..(C_* L_T T), (2 k) * exp(2 k V) * P_disc_sub T S {t | V < W_delta (alpha0 T) t} ≤ ε`. -/
theorem opt_lambda_extreme_tail_integral_disc {α_H A_H D_H C_star k ε : ℝ}
    (hα1 : 1 < α_H) (hα2 : α_H ≤ 2) (hA : 0 < A_H) (hD : 0 ≤ D_H) (hCs : 1 ≤ C_star)
    (hk0 : 0 < k) (hk_le : 2 * k ≤ α_H / (α_H - 1)) (hε : 0 < ε) :
    ∃ C0'_min T₀ : ℝ, (10 ^ 7 : ℝ) ≤ C0'_min ∧
      Real.exp (Real.exp (Real.exp (Real.exp 3))) ≤ T₀ ∧
      ∀ {T C0' : ℝ} {S : Set ℂ},
        RiemannHypothesis → T₀ ≤ T → HasPolyShiftDom T S α_H A_H D_H →
        C0'_min ≤ C0' →
        ∫ V in (V0 C0' T)..(C_star * L_T T),
          (2 * k) * Real.exp (2 * k * V) * P_disc_sub T S {t | V < W_delta (alpha0 T) t} ≤ ε := by
  obtain ⟨C_71, C0'_min, T_71, hC71, hC0'_ge, hT71_e4, hprob⟩ :=
    opt_lambda_extreme_tail_prob_disc hα1 hα2 hA hD hCs
  set κ_H : ℝ := α_H / (α_H - 1)
  have hκ_ge2 : 2 ≤ κ_H := by dsimp only [κ_H]; rw [le_div_iff₀ (by linarith)]; linarith
  set L2_req : ℝ := max (Real.exp (Real.exp 3)) (max (2 * k * C_71 * C_star / ε + 10) 100)
  set T₀ : ℝ := max T_71 (Real.exp (Real.exp L2_req))
  refine ⟨C0'_min, T₀, hC0'_ge, hT71_e4.trans (le_max_left _ _), fun {T C0' S} hRH hT hdom hC0' => ?_⟩
  have hT71 : T_71 ≤ T := (le_max_left _ _).trans hT
  have hTe2 : Real.exp (Real.exp L2_req) ≤ T := (le_max_right _ _).trans hT
  have hT_pos : 0 < T := lt_of_lt_of_le (Real.exp_pos _) hTe2
  have hlogT_ge : Real.exp L2_req ≤ Real.log T := by rw [← Real.log_exp (Real.exp L2_req)]; exact Real.log_le_log (Real.exp_pos _) hTe2
  have hL2_ge : L2_req ≤ L_2 T := by unfold L_2; rw [← Real.log_exp L2_req]; exact Real.log_le_log (Real.exp_pos _) hlogT_ge
  have hL2_100 : (100 : ℝ) ≤ L_2 T := ((le_max_right _ _).trans (le_max_right _ _)).trans hL2_ge
  have hL2_pos : 0 < L_2 T := by linarith
  have hlogT_pos : 0 < Real.log T := lt_of_lt_of_le (Real.exp_pos _) hlogT_ge
  have hL3_ge : Real.exp 3 ≤ L_3 T := by
    unfold L_3; rw [← Real.log_exp (Real.exp 3)]; exact Real.log_le_log (Real.exp_pos _) ((le_max_left _ _).trans hL2_ge)
  have hL4_ge : 3 ≤ L_4 T := by
    unfold L_4; rw [← Real.log_exp 3]; exact Real.log_le_log (Real.exp_pos _) hL3_ge
  have hL3_pos : 0 < L_3 T := lt_of_lt_of_le (Real.exp_pos 3) hL3_ge
  have hL4_pos : 0 < L_4 T := by linarith only [hL4_ge]
  have hC0'_pos : 0 < C0' := by linarith only [hC0'_ge, hC0']
  have hf_anti : Antitone (fun V : ℝ => P_disc_sub T S {t | V < W_delta (alpha0 T) t}) := fun V₁ V₂ hV =>
    P_disc_sub_mono T S fun t ht => lt_of_le_of_lt hV ht
  have hf_nn : ∀ V : ℝ, 0 ≤ P_disc_sub T S {t | V < W_delta (alpha0 T) t} := fun _ => P_disc_sub_nonneg T S _
  by_cases horder : V0 C0' T ≤ C_star * L_T T
  · have hL3_gt_L4 : (L_4 T) ^ 2 ≤ L_3 T := by
      have hsum := Real.sum_le_exp_of_nonneg hL4_pos.le 5
      simp [Finset.sum_range_succ, Nat.factorial] at hsum
      rw [show Real.exp (L_4 T) = L_3 T from Real.exp_log hL3_pos] at hsum
      nlinarith only [hsum, hL4_pos, pow_nonneg hL4_pos.le 2, pow_nonneg hL4_pos.le 3]
    have hL3_div_L4 : 1 ≤ L_3 T / L_4 T := (one_le_div hL4_pos).mpr (by nlinarith only [hL3_gt_L4, hL4_ge])
    have hV0_def : ∀ c : ℝ, V0 c T = c * L_2 T * (L_3 T / L_4 T) ^ 2 := fun _ => rfl
    have hVb_le_V0 : V0 (10 ^ 7 : ℝ) T ≤ V0 C0' T := by
      rw [hV0_def, hV0_def]; exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hC0'_ge.trans hC0') hL2_pos.le) (sq_nonneg _)
    have hVb_ge_L2 : (10 ^ 7 : ℝ) * L_2 T ≤ V0 (10 ^ 7 : ℝ) T := by
      rw [hV0_def]; nlinarith only [one_le_pow₀ hL3_div_L4 (n := 2), hL2_pos]
    have hVb_e : Real.exp 1 ≤ V0 (10 ^ 7 : ℝ) T := by linarith only [hVb_ge_L2, hL2_100, Real.exp_one_lt_d9]
    have hV_div_log : ∀ V ∈ Set.Icc (V0 C0' T) (C_star * L_T T), 3 * L_2 T ≤ V / Real.log V := fun V hV => by
      have hmono := div_log_mono hVb_e (hVb_le_V0.trans hV.1)
      have hlogVb_pos : 0 < Real.log (V0 (10 ^ 7 : ℝ) T) := Real.log_pos (by linarith only [hVb_e, Real.exp_one_gt_d9])
      have hlogVb_5 : Real.log (V0 (10 ^ 7 : ℝ) T) ≤ 5 * L_3 T := by
        rw [hV0_def]
        have hL3_18 : 18 ≤ L_3 T := by
          have hs := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 3) 6
          simp [Finset.sum_range_succ, Nat.factorial] at hs; norm_num at hs; linarith only [hs, hL3_ge]
        have hpos1 : (10 ^ 7 : ℝ) * L_2 T ≠ 0 := (mul_pos (by norm_num) hL2_pos).ne'
        have hpos2 : (L_3 T / L_4 T) ^ 2 ≠ 0 := (pow_pos (div_pos hL3_pos hL4_pos) 2).ne'
        rw [Real.log_mul hpos1 hpos2, Real.log_mul (by norm_num) hL2_pos.ne', Real.log_pow, Real.log_pow]
        have h10_le : Real.log 10 ≤ 3 := by
          have h10 : (10 : ℝ) ≤ Real.exp 3 := by
            have hs := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 3) 5
            simp [Finset.sum_range_succ, Nat.factorial] at hs; norm_num at hs; linarith only [hs]
          calc Real.log 10 ≤ Real.log (Real.exp 3) := Real.log_le_log (by norm_num) h10
            _ = 3 := Real.log_exp 3
        have h2 : Real.log (L_3 T / L_4 T) ≤ L_3 T :=
          (Real.log_le_sub_one_of_pos (div_pos hL3_pos hL4_pos)).trans
            (by linarith only [div_le_self hL3_pos.le (show 1 ≤ L_4 T by linarith only [hL4_ge])])
        change (7 : ℕ) * Real.log 10 + L_3 T + (2 : ℕ) * Real.log (L_3 T / L_4 T) ≤ 5 * L_3 T
        push_cast; linarith only [h10_le, h2, hL3_18]
      have hVb_nn : 0 ≤ V0 (10 ^ 7 : ℝ) T := by linarith only [hVb_e, Real.exp_pos 1]
      have hdiv := div_le_div_of_nonneg_left hVb_nn hlogVb_pos hlogVb_5
      have hval : V0 (10 ^ 7 : ℝ) T / (5 * L_3 T) = (10 ^ 7 / 5 : ℝ) * L_2 T * (L_3 T / (L_4 T) ^ 2) := by
        rw [hV0_def]; field_simp [hL3_pos.ne', hL4_pos.ne']
      have h10 : 1 ≤ L_3 T / (L_4 T) ^ 2 := (one_le_div (pow_pos hL4_pos 2)).mpr hL3_gt_L4
      have h3L2 : 3 * L_2 T ≤ V0 (10 ^ 7 : ℝ) T / (5 * L_3 T) := by rw [hval]; nlinarith only [h10, hL2_pos]
      exact h3L2.trans (hdiv.trans hmono)
    have hpt : ∀ V ∈ Set.Icc (V0 C0' T) (C_star * L_T T),
        (2 * k) * Real.exp (2 * k * V) * P_disc_sub T S {t | V < W_delta (alpha0 T) t} ≤
          (2 * k * C_71) / (Real.log T) ^ 3 := fun V hV => by
      have hp := hprob hRH hT71 hdom hC0' hV.1 hV.2
      have hv := hV_div_log V hV
      have hV_nn : 0 ≤ V := by linarith [hVb_e, hVb_le_V0, hV.1, Real.exp_pos 1]
      have hlogV_pos : 0 < Real.log V := Real.log_pos (by linarith [hVb_e, hVb_le_V0, hV.1, Real.exp_one_gt_d9])
      have hexp_le : 2 * k * V + (-κ_H * V - κ_H * V / (2 * Real.log V)) ≤ -(3 * L_2 T) := by
        have h1 : (2 * k - κ_H) * V ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) hV_nn
        have h2 : 3 * L_2 T ≤ κ_H * V / (2 * Real.log V) := by
          have : V / Real.log V ≤ κ_H * V / (2 * Real.log V) := by
            rw [show κ_H * V / (2 * Real.log V) = (κ_H / 2) * (V / Real.log V) by ring]
            nlinarith [hκ_ge2, div_nonneg hV_nn hlogV_pos.le]
          linarith
        linarith
      calc (2 * k) * Real.exp (2 * k * V) * P_disc_sub T S {t | V < W_delta (alpha0 T) t}
          ≤ (2 * k) * Real.exp (2 * k * V) * (C_71 * Real.exp (-κ_H * V - κ_H * V / (2 * Real.log V))) :=
            mul_le_mul_of_nonneg_left hp (by positivity)
        _ = (2 * k * C_71) * Real.exp (2 * k * V + (-κ_H * V - κ_H * V / (2 * Real.log V))) := by
            rw [Real.exp_add]; ring
        _ ≤ (2 * k * C_71) * Real.exp (-(3 * L_2 T)) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_le) (by positivity)
        _ = (2 * k * C_71) / (Real.log T) ^ 3 := by
            rw [Real.exp_neg, show 3 * L_2 T = (3 : ℕ) * L_2 T by push_cast; ring, Real.exp_nat_mul,
              show Real.exp (L_2 T) = Real.log T from Real.exp_log hlogT_pos, div_eq_mul_inv]
    have hint := intervalIntegral.integral_mono_on horder
      (intervalIntegrable_two_k_exp_mul_antitone hk0 hf_anti hf_nn _ _) intervalIntegrable_const hpt
    rw [intervalIntegral.integral_const, smul_eq_mul] at hint
    have hlen : C_star * L_T T - V0 C0' T ≤ C_star * Real.log T := by
      have hV0_nn : 0 ≤ V0 C0' T := by rw [hV0_def]; positivity
      have hLT_le := L_T_le_log hT_pos
      nlinarith only [hV0_nn, hLT_le, hCs]
    have hlogT_ge_L2 : L_2 T ≤ Real.log T := by
      linarith only [Real.add_one_le_exp (L_2 T), show Real.exp (L_2 T) = Real.log T from Real.exp_log hlogT_pos]
    have hlogT2_ge : 2 * k * C_71 * C_star / ε ≤ (Real.log T) ^ 2 := by
      have h1 : 2 * k * C_71 * C_star / ε ≤ L_2 T := by
        have h2 := ((le_max_left (2 * k * C_71 * C_star / ε + 10) 100).trans (le_max_right _ _)).trans hL2_ge
        linarith only [h2]
      nlinarith only [h1, hlogT_ge_L2, hL2_100]
    have hfinal : C_star * Real.log T * ((2 * k * C_71) / (Real.log T) ^ 3) ≤ ε := by
      rw [show C_star * Real.log T * ((2 * k * C_71) / (Real.log T) ^ 3) =
        (2 * k * C_71 * C_star) / (Real.log T) ^ 2 by field_simp [hlogT_pos.ne']]
      rw [div_le_iff₀ (pow_pos hlogT_pos 2)]
      have hmul := (div_le_iff₀ hε).mp hlogT2_ge
      linarith only [hmul, show (Real.log T) ^ 2 * ε = ε * (Real.log T) ^ 2 from by ring]
    exact hint.trans ((mul_le_mul_of_nonneg_right hlen (by positivity)).trans hfinal)
  · push Not at horder
    rw [intervalIntegral.integral_symm]
    have hnn : 0 ≤ ∫ V in (C_star * L_T T)..(V0 C0' T),
        (2 * k) * Real.exp (2 * k * V) * P_disc_sub T S {t | V < W_delta (alpha0 T) t} :=
      intervalIntegral.integral_nonneg horder.le fun V _ => mul_nonneg (by positivity) (hf_nn V)
    linarith

/-! ## 3. Concrete Non-Vacuity Witness -/

/-- Concrete non-vacuity witness for `OptLambdaExtremeTail`:
existence of the `k = 1` integrated optimal-`λ_*` extreme tail (`≤ 1`) on `B_2(2)`. -/
example :
    ∃ C0'_min T₀ : ℝ, (10 ^ 7 : ℝ) ≤ C0'_min ∧
      Real.exp (Real.exp (Real.exp (Real.exp 3))) ≤ T₀ ∧
      ∀ {T C0' : ℝ} {S : Set ℂ},
        RiemannHypothesis → T₀ ≤ T → HasPolyShiftDom T S 2 ((3 / 2 : ℝ) * Real.log 2) 1 →
        C0'_min ≤ C0' →
        ∫ V in (V0 C0' T)..(1 * L_T T),
          (2 * (1 : ℝ)) * Real.exp (2 * (1 : ℝ) * V) * P_disc_sub T S {t | V < W_delta (alpha0 T) t} ≤ 1 :=
  opt_lambda_extreme_tail_integral_disc (α_H := 2) (A_H := (3 / 2 : ℝ) * Real.log 2) (D_H := 1)
    (C_star := 1) (k := 1) (ε := 1) (by norm_num) le_rfl (by positivity) (by norm_num) le_rfl
    one_pos (by norm_num) one_pos

end

end MultiscaleBulk.OptB2Closure
