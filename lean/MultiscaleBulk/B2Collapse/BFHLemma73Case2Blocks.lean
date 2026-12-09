/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import MultiscaleBulk.B2Collapse.BFHLemma73Case1
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Paper B2-5 `B25B2Collapse` — BFH Lemma 7.3 Case 2 Block Estimates (`BFHLemma73Case2Blocks`)

Modular helper blocks for BFH [246] Lemma 7.3 Case 2 (`BFHLemma73Case2`):
1. `eventually_L2_pow_le_LT_rpow` & `bfh73_logV_sub_2kJ_ge`: log-asymptotic and Case 2
   `log V - 2 k J ≥ C_dyad + 2` comparison.
2. `bfh73_case2_event_cover`: pointwise decomposition of `{W_delta δ t > V}` into `Q_0`,
   `Q_{sq, > V^2}`, and the dyadic blocks `Q_j` (`1 ≤ j < J`).
3. `bfh73_case2_Q0_bound` & `bfh73_case2_Qsq_bound`: discrete RH Markov bounds for `Q_0`
   and `Q_{sq, > V^2}`.
-/

set_option autoImplicit false

open scoped BigOperators ArithmeticFunction Classical
open Complex Real Finset MeasureTheory Set Filter
open MicroWindow.SeamC
open MicroWindow.LargeLambda
open HardGapBarrier1
open HardGapBarrier1.HadamardBFH
open HardGapBarrier1.LandauGonek
open HardGapBarrier1.HarperComb

namespace MultiscaleBulk.B2Collapse

noncomputable section

/-! ## 1. Elementary Asymptotic & Log Helpers -/

/-- For every `η > 0` and `m : ℕ`, eventually `(L_2 T) ^ m ≤ (L_T T) ^ η`. -/
lemma eventually_L2_pow_le_LT_rpow {η : ℝ} (hη : 0 < η) (m : ℕ) :
    ∃ T_η : ℝ, 100 ≤ T_η ∧ ∀ {T : ℝ}, T_η ≤ T → (L_2 T) ^ m ≤ (L_T T) ^ η := by
  have hα : 0 < η / ((m : ℝ) + 1) := div_pos hη (by positivity)
  have htend : Tendsto (fun u : ℝ => Real.log u / u ^ (η / ((m : ℝ) + 1))) atTop (nhds 0) :=
    (isLittleO_log_rpow_atTop hα).tendsto_div_nhds_zero
  obtain ⟨U₀, hU₀⟩ := eventually_atTop.mp (htend.eventually (Metric.ball_mem_nhds 0 one_pos))
  set T_η : ℝ := max 100 (Real.exp (max U₀ (Real.exp 1)))
  refine ⟨T_η, le_max_left _ _, fun {T} hT => ?_⟩
  have hT_exp : Real.exp (max U₀ (Real.exp 1)) ≤ T := (le_max_right _ _).trans hT
  have hLT_ge : max U₀ (Real.exp 1) ≤ L_T T := by
    unfold L_T; rw [← Real.log_exp (max U₀ (Real.exp 1))]
    exact Real.log_le_log (Real.exp_pos _) hT_exp
  have hLT_pos : 0 < L_T T := lt_of_lt_of_le (lt_of_lt_of_le (Real.exp_pos 1) (le_max_right _ _)) hLT_ge
  have hLT_ge1 : 1 ≤ L_T T := by linarith [Real.add_one_le_exp (1 : ℝ), le_max_right U₀ (Real.exp 1)]
  have hL2_nn : 0 ≤ L_2 T := Real.log_nonneg hLT_ge1
  have hball := hU₀ (L_T T) ((le_max_left _ _).trans hLT_ge)
  rw [Real.dist_eq, sub_zero] at hball
  have hdiv_le : L_2 T / (L_T T) ^ (η / ((m : ℝ) + 1)) ≤ 1 := (le_abs_self _).trans hball.le
  have hL2_le : L_2 T ≤ (L_T T) ^ (η / ((m : ℝ) + 1)) :=
    (div_le_one (Real.rpow_pos_of_pos hLT_pos _)).mp hdiv_le
  calc (L_2 T) ^ m ≤ ((L_T T) ^ (η / ((m : ℝ) + 1))) ^ m := pow_le_pow_left₀ hL2_nn hL2_le m
    _ = (L_T T) ^ ((m : ℝ) * (η / ((m : ℝ) + 1))) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hLT_pos.le]; ring_nf
    _ ≤ (L_T T) ^ η := Real.rpow_le_rpow_of_exponent_le hLT_ge1 (by
        rw [show (m : ℝ) * (η / ((m : ℝ) + 1)) = η * ((m : ℝ) / ((m : ℝ) + 1)) by ring]
        have h1 : (m : ℝ) / ((m : ℝ) + 1) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
        nlinarith)

lemma log_le_half_self {t : ℝ} (ht : 0 < t) : Real.log t ≤ t / 2 := by
  have h1 : Real.log t = Real.log 2 + Real.log (t / 2) := by
    rw [← Real.log_mul (by norm_num) (by positivity)]; congr 1; ring
  have h2 : Real.log (t / 2) ≤ t / 2 - 1 := Real.log_le_sub_one_of_pos (by positivity)
  linarith [Real.log_two_lt_d9]

/-- Elementary `log V - 2 k J ≥ C_dyad + 2` bound for BFH Lemma 7.3 Case 2 (`k > 1/2`). -/
lemma bfh73_logV_sub_2kJ_ge {k C_star C_dyad T δ V : ℝ} {J : ℕ}
    (hk : 1 / 2 < k) (hCs : 1 ≤ C_star) (hCd_nn : 0 ≤ C_dyad)
    (hLT_pos : 0 < L_T T) (hL2_pos : 0 < L_2 T) (hδ_pos : 0 < δ) (hV_pos : 0 < V)
    (hV_ub : V ≤ C_star * L_T T)
    (hlogV_ge : ((1 - 1 / (2 * k)) / 2) * L_2 T ≤ Real.log V)
    (hL2_big : 4 * (C_dyad + 2) / (1 - 1 / (2 * k)) ≤ L_2 T)
    (hJeJ : (δ * L_T T) * (J : ℝ) * Real.exp (J : ℝ) ≤ 2 * Real.exp 5 * V)
    (hδ_ck : (2 * Real.exp (5 + (C_dyad + 2) / (2 * k)) * C_star ^ (1 - 1 / (2 * k)) /
        ((1 - 1 / (2 * k)) / (8 * k)) + 1) * (L_T T) ^ (-(1 / (2 * k))) * (L_2 T) ^ (-(1 : ℝ)) ≤ δ) :
    C_dyad + 2 ≤ Real.log V - 2 * k * (J : ℝ) := by
  set η : ℝ := 1 - 1 / (2 * k)
  have hη : 0 < η := by
    dsimp only [η]; rw [sub_pos, div_lt_one (by linarith)]; linarith
  have hc1_pos : 0 < η / (8 * k) := div_pos hη (by linarith)
  by_contra hlt
  push Not at hlt
  have hJ_gt : (Real.log V - C_dyad - 2) / (2 * k) < (J : ℝ) := by
    rw [div_lt_iff₀ (by linarith)]; linarith
  have hlogV_sub : (η / 4) * L_2 T ≤ Real.log V - C_dyad - 2 := by
    have h1 : C_dyad + 2 ≤ (η / 4) * L_2 T := by
      have := mul_le_mul_of_nonneg_left hL2_big (show 0 ≤ η / 4 by positivity)
      have hsimp : η / 4 * (4 * (C_dyad + 2) / η) = C_dyad + 2 := by field_simp [hη.ne']
      linarith
    linarith
  have hJ_L2 : (η / (8 * k)) * L_2 T < (J : ℝ) := by
    have h1 : (η / (8 * k)) * L_2 T ≤ (Real.log V - C_dyad - 2) / (2 * k) := by
      rw [le_div_iff₀ (by linarith)]; nlinarith [show (η / (8 * k)) * L_2 T * (2 * k) = (η / 4) * L_2 T by field_simp [(by linarith : k ≠ 0)]; ring]
    linarith
  have heJ_gt : Real.exp (-(C_dyad + 2) / (2 * k)) * V ^ (1 / (2 * k)) < Real.exp (J : ℝ) := by
    have h1 : Real.exp ((Real.log V - C_dyad - 2) / (2 * k)) < Real.exp (J : ℝ) := Real.exp_lt_exp.mpr hJ_gt
    have h2 : Real.exp ((Real.log V - C_dyad - 2) / (2 * k)) =
        Real.exp (-(C_dyad + 2) / (2 * k)) * V ^ (1 / (2 * k)) := by
      rw [Real.rpow_def_of_pos hV_pos, ← Real.exp_add]; congr 1; ring
    rwa [h2] at h1
  have hprod_lt : (δ * L_T T) * ((η / (8 * k)) * L_2 T) * (Real.exp (-(C_dyad + 2) / (2 * k)) * V ^ (1 / (2 * k))) <
      2 * Real.exp 5 * V := by
    have h1 : (δ * L_T T) * ((η / (8 * k)) * L_2 T) < (δ * L_T T) * (J : ℝ) :=
      mul_lt_mul_of_pos_left hJ_L2 (mul_pos hδ_pos hLT_pos)
    have h2 := mul_lt_mul'' h1 heJ_gt (by positivity) (by positivity)
    exact lt_of_lt_of_le h2 hJeJ
  have hV_rpow_split : V = V ^ (1 / (2 * k)) * V ^ η := by
    rw [← Real.rpow_add hV_pos]; dsimp only [η]; rw [show 1 / (2 * k) + (1 - 1 / (2 * k)) = 1 by ring, Real.rpow_one]
  have hV_eta_le : V ^ η ≤ C_star ^ η * (L_T T) ^ η := by
    rw [← Real.mul_rpow (by linarith) hLT_pos.le]
    exact Real.rpow_le_rpow hV_pos.le hV_ub hη.le
  have hV_inv_pos : 0 < V ^ (1 / (2 * k)) := Real.rpow_pos_of_pos hV_pos _
  have hcancel : (δ * L_T T) * ((η / (8 * k)) * L_2 T) * Real.exp (-(C_dyad + 2) / (2 * k)) <
      2 * Real.exp 5 * (C_star ^ η * (L_T T) ^ η) := by
    have h1 : ((δ * L_T T) * ((η / (8 * k)) * L_2 T) * Real.exp (-(C_dyad + 2) / (2 * k))) * V ^ (1 / (2 * k)) <
        (2 * Real.exp 5 * V ^ η) * V ^ (1 / (2 * k)) := by
      have hL : ((δ * L_T T) * ((η / (8 * k)) * L_2 T) * Real.exp (-(C_dyad + 2) / (2 * k))) * V ^ (1 / (2 * k)) =
          (δ * L_T T) * ((η / (8 * k)) * L_2 T) * (Real.exp (-(C_dyad + 2) / (2 * k)) * V ^ (1 / (2 * k))) := by ring
      have hR : (2 * Real.exp 5 * V ^ η) * V ^ (1 / (2 * k)) = 2 * Real.exp 5 * V := by
        conv_rhs => rw [hV_rpow_split]
        ring
      linarith
    have h2 := lt_of_mul_lt_mul_right h1 hV_inv_pos.le
    have h3 : 2 * Real.exp 5 * V ^ η ≤ 2 * Real.exp 5 * (C_star ^ η * (L_T T) ^ η) :=
      mul_le_mul_of_nonneg_left hV_eta_le (by positivity)
    exact lt_of_lt_of_le h2 h3
  -- Compare with `hδ_ck`
  have hLT_split : (L_T T) ^ (-(1 / (2 * k))) * L_T T = (L_T T) ^ η := by
    conv_lhs => arg 2; rw [← Real.rpow_one (L_T T)]
    rw [← Real.rpow_add hLT_pos]; dsimp only [η]; congr 1; ring
  have hL2_inv : (L_2 T) ^ (-(1 : ℝ)) * L_2 T = 1 := by
    rw [Real.rpow_neg_one, inv_mul_cancel₀ hL2_pos.ne']
  have hexp_cancel : Real.exp (5 + (C_dyad + 2) / (2 * k)) * Real.exp (-(C_dyad + 2) / (2 * k)) = Real.exp 5 := by
    rw [← Real.exp_add]; congr 1; ring
  have hlow : 2 * Real.exp 5 * (C_star ^ η * (L_T T) ^ η) ≤
      (δ * L_T T) * ((η / (8 * k)) * L_2 T) * Real.exp (-(C_dyad + 2) / (2 * k)) := by
    have hmul := mul_le_mul_of_nonneg_right hδ_ck
      (show 0 ≤ L_T T * ((η / (8 * k)) * L_2 T) * Real.exp (-(C_dyad + 2) / (2 * k)) by positivity)
    have hLHS : ((2 * Real.exp (5 + (C_dyad + 2) / (2 * k)) * C_star ^ η / (η / (8 * k)) + 1) *
          (L_T T) ^ (-(1 / (2 * k))) * (L_2 T) ^ (-(1 : ℝ))) *
        (L_T T * ((η / (8 * k)) * L_2 T) * Real.exp (-(C_dyad + 2) / (2 * k))) =
        2 * Real.exp 5 * (C_star ^ η * (L_T T) ^ η) +
          (L_T T) ^ η * (η / (8 * k)) * Real.exp (-(C_dyad + 2) / (2 * k)) := by
      have h1 : (L_T T) ^ (-(1 / (2 * k))) * (L_2 T) ^ (-(1 : ℝ)) * (L_T T * ((η / (8 * k)) * L_2 T)) =
          (L_T T) ^ η * (η / (8 * k)) := by
        calc _ = ((L_T T) ^ (-(1 / (2 * k))) * L_T T) * ((L_2 T) ^ (-(1 : ℝ)) * L_2 T) * (η / (8 * k)) := by ring
          _ = (L_T T) ^ η * 1 * (η / (8 * k)) := by rw [hLT_split, hL2_inv]
          _ = _ := by ring
      have h2 : (2 * Real.exp (5 + (C_dyad + 2) / (2 * k)) * C_star ^ η / (η / (8 * k))) *
          ((L_T T) ^ η * (η / (8 * k))) * Real.exp (-(C_dyad + 2) / (2 * k)) =
          2 * Real.exp 5 * (C_star ^ η * (L_T T) ^ η) := by
        have hne : η / (8 * k) ≠ 0 := hc1_pos.ne'
        calc _ = 2 * (Real.exp (5 + (C_dyad + 2) / (2 * k)) * Real.exp (-(C_dyad + 2) / (2 * k))) *
              (C_star ^ η * (L_T T) ^ η) * ((η / (8 * k)) / (η / (8 * k))) := by ring
          _ = 2 * Real.exp 5 * (C_star ^ η * (L_T T) ^ η) * 1 := by rw [hexp_cancel, div_self hne]
          _ = _ := by ring
      calc _ = (2 * Real.exp (5 + (C_dyad + 2) / (2 * k)) * C_star ^ η / (η / (8 * k)) + 1) *
              ((L_T T) ^ (-(1 / (2 * k))) * (L_2 T) ^ (-(1 : ℝ)) * (L_T T * ((η / (8 * k)) * L_2 T))) *
              Real.exp (-(C_dyad + 2) / (2 * k)) := by ring
        _ = (2 * Real.exp (5 + (C_dyad + 2) / (2 * k)) * C_star ^ η / (η / (8 * k)) + 1) *
              ((L_T T) ^ η * (η / (8 * k))) * Real.exp (-(C_dyad + 2) / (2 * k)) := by rw [h1]
        _ = (2 * Real.exp (5 + (C_dyad + 2) / (2 * k)) * C_star ^ η / (η / (8 * k))) *
              ((L_T T) ^ η * (η / (8 * k))) * Real.exp (-(C_dyad + 2) / (2 * k)) +
              (L_T T) ^ η * (η / (8 * k)) * Real.exp (-(C_dyad + 2) / (2 * k)) := by ring
        _ = _ := by rw [h2]
    have hRHS : δ * (L_T T * ((η / (8 * k)) * L_2 T) * Real.exp (-(C_dyad + 2) / (2 * k))) =
        (δ * L_T T) * ((η / (8 * k)) * L_2 T) * Real.exp (-(C_dyad + 2) / (2 * k)) := by ring
    have hextra : 0 ≤ (L_T T) ^ η * (η / (8 * k)) * Real.exp (-(C_dyad + 2) / (2 * k)) := by positivity
    linarith
  linarith


/-! ## 2. Case 2 Event Cover & `Q_0` / `Q_{sq, > V^2}` Markov Bounds -/

/-- Pointwise cover of `{t ∈ [T, 2T] | V < W_delta δ t}` by `Q_0`, `Q_{sq, > V^2}`, and
dyadic prime blocks `Q_j` (`1 ≤ j < J`). -/
lemma bfh73_case2_event_cover {T δ V X_max C_U : ℝ} {J : ℕ}
    (hRH : RiemannHypothesis)
    (hT200 : Real.exp (Real.exp (Real.exp 200)) ≤ T)
    (hT_pos : 0 < T) (hLT_pos : 0 < L_T T) (hL2_pos : 0 < L_2 T)
    (hL2_1 : 1 ≤ L_2 T) (hL2_huge : (10 ^ 26 : ℝ) ≤ L_2 T)
    (hδ_pos : 0 < δ) (hδ_ub : δ ≤ 1 / 2) (hδLT_ge : (L_2 T) ^ 14 ≤ δ * L_T T)
    (hV_L214 : (L_2 T) ^ 14 ≤ V) (hV_pos : 0 < V) (hlogV_le : Real.log V ≤ 2 * L_2 T)
    (hJ_ge10 : 10 ≤ J) (_hJ_pos : (0 : ℝ) < (J : ℝ)) (hJ_le_4L2 : (J : ℝ) ≤ 4 * L_2 T)
    (hXmax_pos : 0 < X_max) (hXmax_gt1 : 1 < X_max) (hlogX_pos : 0 < Real.log X_max)
    (hLT_div_logX : L_T T / Real.log X_max ≤ 1 + 1 / (2 * (J : ℝ)))
    (hx2 : 2 ≤ X_max ^ ((J : ℝ) / V)) (hx_le_T : X_max ^ ((J : ℝ) / V) ≤ T)
    (hlogx_ge2 : 2 ≤ Real.log (X_max ^ ((J : ℝ) / V)))
    (hZ_le : Z_lam (δ * Real.log (X_max ^ ((J : ℝ) / V))) ≤ (J : ℝ) - 2)
    (hCU_le : C_U ≤ L_2 T)
    (hU : ∀ {t x δ : ℝ}, RiemannHypothesis → 12 ≤ t → 2 ≤ x → x ≤ t → 1 / t ≤ δ → δ ≤ 3 / 2 →
      W_delta δ t ≤ (P_x x δ (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I) +
        Q_sq_x x δ (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)).re +
        (Real.log (t / (2 * Real.pi)) / Real.log x + 6) * Z_lam (δ * Real.log x) + C_U) :
    let x : ℝ := X_max ^ ((J : ℝ) / V)
    let y : ℕ → ℝ := fun m => X_max ^ ((m : ℝ) / V)
    {t ∈ Set.Icc T (2 * T) | V < W_delta δ t} ⊆
      {t ∈ Set.Icc T (2 * T) | V / (4 * (J : ℝ)) < ‖∑ p ∈ primeSet (y 1),
        c_prime x δ p * (p : ℂ) ^ (-(((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I))‖} ∪
      {t ∈ Set.Icc T (2 * T) | V / (4 * (J : ℝ)) < ‖∑ p ∈ primeIoc (V ^ 2) (Real.sqrt x),
        c_primeSq x δ p * ((p ^ 2 : ℕ) : ℂ) ^ (-(((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I))‖} ∪
      ⋃ j ∈ Finset.Ico 1 J, {t ∈ Set.Icc T (2 * T) | V / (16 * (J : ℝ) * ((J - j : ℕ) : ℝ) ^ 2) <
        ‖∑ p ∈ primeIoc (y j) (y (j + 1)),
          c_prime x δ p * (p : ℂ) ^ (-(((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I))‖} := by
  intro x y
  have hlogx_eq : Real.log x = ((J : ℝ) / V) * Real.log X_max := Real.log_rpow hXmax_pos _
  have hL2_14 : (L_2 T) ^ 14 ≤ (L_2 T) ^ 14 := le_rfl
  intro t ⟨ht, hWgt⟩
  have ht12 : 12 ≤ t := by
    have h100 : (100 : ℝ) ≤ T := by
      have h1 : (201 : ℝ) ≤ Real.exp 200 := by linarith [Real.add_one_le_exp (200 : ℝ)]
      have h2 : (202 : ℝ) ≤ Real.exp (Real.exp 200) := by linarith [Real.add_one_le_exp (Real.exp 200)]
      linarith [hT200, Real.add_one_le_exp (Real.exp (Real.exp 200))]
    linarith [ht.1]
  have hδ_1t : 1 / t ≤ δ := by
    have hLT_le : L_T T ≤ T := (Real.log_le_sub_one_of_pos hT_pos).trans (by linarith)
    have h1 : 1 / L_T T ≤ δ := by
      rw [div_le_iff₀ hLT_pos]; exact (one_le_pow₀ hL2_1).trans (hL2_14.trans hδLT_ge)
    exact ((one_div_le_one_div_of_le hT_pos ht.1).trans (one_div_le_one_div_of_le hLT_pos hLT_le)).trans h1
  have hbase := hU hRH ht12 hx2 (hx_le_T.trans ht.1) hδ_1t (by linarith)
  have hlogt_le : Real.log (t / (2 * Real.pi)) ≤ L_T T := by
    unfold L_T; refine Real.log_le_log (div_pos (by linarith) (by positivity)) ?_
    rw [div_le_iff₀ (by positivity)]; nlinarith [Real.pi_gt_three, ht.2, hT_pos]
  have hZ_nn : 0 ≤ Z_lam (δ * Real.log x) := Z_lam_nonneg (mul_pos hδ_pos (by linarith))
  have hZ_term : (Real.log (t / (2 * Real.pi)) / Real.log x) * Z_lam (δ * Real.log x) ≤ V - 3 * V / (2 * (J : ℝ)) := by
    have hratio : Real.log (t / (2 * Real.pi)) / Real.log x ≤ (V / (J : ℝ)) * (L_T T / Real.log X_max) := by
      rw [hlogx_eq]
      have h1 := div_le_div_of_nonneg_right hlogt_le (show 0 ≤ ((J : ℝ) / V) * Real.log X_max by positivity)
      have h2 : L_T T / (((J : ℝ) / V) * Real.log X_max) = (V / (J : ℝ)) * (L_T T / Real.log X_max) := by
        field_simp [_hJ_pos.ne', hV_pos.ne', hlogX_pos.ne']
      linarith
    have hprod : (L_T T / Real.log X_max) * Z_lam (δ * Real.log x) ≤ (J : ℝ) - 3 / 2 := by
      have h1 := mul_le_mul hLT_div_logX hZ_le hZ_nn (by positivity)
      have h2 : (1 + 1 / (2 * (J : ℝ))) * ((J : ℝ) - 2) = (J : ℝ) - 3 / 2 - 1 / (J : ℝ) := by
        field_simp [_hJ_pos.ne']; ring
      have h3 : 0 ≤ 1 / (J : ℝ) := by positivity
      linarith
    calc _ ≤ (V / (J : ℝ)) * ((L_T T / Real.log X_max) * Z_lam (δ * Real.log x)) := by
          rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hratio hZ_nn
      _ ≤ (V / (J : ℝ)) * ((J : ℝ) - 3 / 2) := mul_le_mul_of_nonneg_left hprod (by positivity)
      _ = V - 3 * V / (2 * (J : ℝ)) := by field_simp [_hJ_pos.ne']
  set s : ℂ := ((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I
  -- Split `P_x` across `y 1, ..., y J = x`
  have hP_part : P_x x δ s =
      (∑ p ∈ primeSet (y 1), c_prime x δ p * (p : ℂ) ^ (-s)) +
      ∑ j ∈ Finset.Ico 1 J, ∑ p ∈ primeIoc (y j) (y (j + 1)), c_prime x δ p * (p : ℂ) ^ (-s) := by
    unfold P_x
    have hy_mono : Monotone y := fun a b hab =>
      Real.rpow_le_rpow_of_exponent_le hXmax_gt1.le (div_le_div_of_nonneg_right (by exact_mod_cast hab) hV_pos.le)
    have hyJ : y J = x := rfl
    have hU_eq : primeSet x = primeSet (y 1) ∪ (Finset.Ico 1 J).biUnion (fun j => primeIoc (y j) (y (j + 1))) := by
      ext p; simp only [primeSet, primeIoc, Finset.mem_union, Finset.mem_biUnion, Finset.mem_Ico, Finset.mem_filter,
        Finset.mem_Icc, Finset.mem_Ioc]
      constructor
      · rintro ⟨⟨h2, hpx⟩, hpr⟩
        by_cases hp1 : p ≤ ⌊y 1⌋₊
        · exact Or.inl ⟨⟨h2, hp1⟩, hpr⟩
        · push Not at hp1; right
          have hEx : ∃ m ∈ Finset.Icc 1 J, p ≤ ⌊y m⌋₊ := ⟨J, Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩, by simpa [hyJ] using hpx⟩
          set m := Nat.find (show ∃ m, 1 ≤ m ∧ m ≤ J ∧ p ≤ ⌊y m⌋₊ from ⟨J, by omega, le_rfl, by simpa [hyJ] using hpx⟩)
          have hm := Nat.find_spec (show ∃ m, 1 ≤ m ∧ m ≤ J ∧ p ≤ ⌊y m⌋₊ from ⟨J, by omega, le_rfl, by simpa [hyJ] using hpx⟩)
          have hm2 : 2 ≤ m := by
            by_contra h; have hm1 : m = 1 := by omega
            have hle1 : p ≤ ⌊y 1⌋₊ := by
              have htmp : p ≤ ⌊y m⌋₊ := hm.2.2
              rwa [hm1] at htmp
            omega
          have hprev : ⌊y (m - 1)⌋₊ < p := by
            by_contra hle; push Not at hle
            exact Nat.find_min _ (by omega : m - 1 < m) ⟨by omega, by omega, hle⟩
          exact ⟨m - 1, ⟨by omega, by omega⟩, ⟨hprev, by rw [Nat.sub_add_cancel (by omega : 1 ≤ m)]; exact hm.2.2⟩, hpr⟩
      · rintro (⟨⟨h2, h1⟩, hpr⟩ | ⟨j, ⟨_, hjJ⟩, ⟨_, hle⟩, hpr⟩)
        · exact ⟨⟨h2, h1.trans (Nat.floor_mono (hy_mono (by omega : 1 ≤ J)))⟩, hpr⟩
        · exact ⟨⟨hpr.two_le, hle.trans (Nat.floor_mono (hy_mono (by omega : j + 1 ≤ J)))⟩, hpr⟩
    have hdisj0 : Disjoint (primeSet (y 1)) ((Finset.Ico 1 J).biUnion (fun j => primeIoc (y j) (y (j + 1)))) :=
      Finset.disjoint_left.mpr fun p h1 h2 => by
        obtain ⟨j, hj, hpj⟩ := Finset.mem_biUnion.mp h2
        have a := (Finset.mem_Icc.mp (Finset.mem_filter.mp h1).1).2
        have b := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hpj).1).1
        have hfl : ⌊y 1⌋₊ ≤ ⌊y j⌋₊ := Nat.floor_mono (hy_mono (Finset.mem_Ico.mp hj).1)
        omega
    have hpw : Set.PairwiseDisjoint (Finset.Ico 1 J : Set ℕ) (fun j => primeIoc (y j) (y (j + 1))) := fun i _ j _ hij =>
      Finset.disjoint_left.mpr fun p hi hj => by
        have hi' := Finset.mem_Ioc.mp (Finset.mem_filter.mp hi).1
        have hj' := Finset.mem_Ioc.mp (Finset.mem_filter.mp hj).1
        rcases lt_or_gt_of_ne hij with hlt | hgt
        · have hfl : ⌊y (i + 1)⌋₊ ≤ ⌊y j⌋₊ := Nat.floor_mono (hy_mono (by omega))
          omega
        · have hfl : ⌊y (j + 1)⌋₊ ≤ ⌊y i⌋₊ := Nat.floor_mono (hy_mono (by omega))
          omega
    rw [hU_eq, Finset.sum_union hdisj0, Finset.sum_biUnion hpw]
  -- Split `Q_sq_x` at `V^2`
  have hQ_part : Q_sq_x x δ s =
      (∑ p ∈ primeSet (min (V ^ 2) (Real.sqrt x)), c_primeSq x δ p * ((p ^ 2 : ℕ) : ℂ) ^ (-s)) +
      ∑ p ∈ primeIoc (V ^ 2) (Real.sqrt x), c_primeSq x δ p * ((p ^ 2 : ℕ) : ℂ) ^ (-s) := by
    unfold Q_sq_x
    have hfl : ⌊min (V ^ 2) (Real.sqrt x)⌋₊ = min ⌊V ^ 2⌋₊ ⌊Real.sqrt x⌋₊ := by
      rcases le_total (V ^ 2) (Real.sqrt x) with h | h
      · rw [min_eq_left h, min_eq_left (Nat.floor_mono h)]
      · rw [min_eq_right h, min_eq_right (Nat.floor_mono h)]
    have hpart : primeSet (Real.sqrt x) = primeSet (min (V ^ 2) (Real.sqrt x)) ∪ primeIoc (V ^ 2) (Real.sqrt x) := by
      ext p; simp only [primeSet, primeIoc, Finset.mem_union, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
      rw [hfl]
      constructor
      · rintro ⟨⟨h2, hle⟩, hpr⟩; by_cases hV2 : p ≤ ⌊V ^ 2⌋₊
        · exact Or.inl ⟨⟨h2, le_min hV2 hle⟩, hpr⟩
        · exact Or.inr ⟨⟨by omega, hle⟩, hpr⟩
      · rintro (⟨⟨h2, hle⟩, hpr⟩ | ⟨⟨_, hle⟩, hpr⟩)
        · exact ⟨⟨h2, hle.trans (min_le_right _ _)⟩, hpr⟩
        · exact ⟨⟨hpr.two_le, hle⟩, hpr⟩
    have hdisj : Disjoint (primeSet (min (V ^ 2) (Real.sqrt x))) (primeIoc (V ^ 2) (Real.sqrt x)) :=
      Finset.disjoint_left.mpr fun p h1 h2 => by
        have a := (Finset.mem_Icc.mp (Finset.mem_filter.mp h1).1).2
        have b := (Finset.mem_Ioc.mp (Finset.mem_filter.mp h2).1).1
        rw [hfl] at a; have := a.trans (min_le_left _ _); omega
    rw [hpart, Finset.sum_union hdisj]
  have hQsm : (∑ p ∈ primeSet (min (V ^ 2) (Real.sqrt x)),
      c_primeSq x δ p * ((p ^ 2 : ℕ) : ℂ) ^ (-s)).re ≤ (11 + (J : ℝ)) * (1 + 2 * Real.log V) := by
    refine (Complex.re_le_norm _).trans ((norm_sum_le _ _).trans ?_)
    have hterm : ∀ p ∈ primeSet (min (V ^ 2) (Real.sqrt x)),
        ‖c_primeSq x δ p * ((p ^ 2 : ℕ) : ℂ) ^ (-s)‖ ≤ (11 + (J : ℝ)) * ((1 : ℝ) / (p : ℝ)) := fun p hp => by
      have hpr := primeSet_prime _ p hp
      have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpr.pos
      have hp_le : (p : ℝ) ≤ Real.sqrt x :=
        (le_trans (by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2)
          (Nat.floor_le (le_min (sq_nonneg _) (Real.sqrt_nonneg _)))).trans (min_le_right _ _)
      have hp2_le : (p : ℝ) ^ 2 ≤ x := (Real.le_sqrt hp_pos.le (by linarith)).mp hp_le
      have hcpow : ‖((p ^ 2 : ℕ) : ℂ) ^ (-s)‖ = 1 / (p : ℝ) := by
        have hp2_pos : (0 : ℝ) < ((p ^ 2 : ℕ) : ℝ) := by exact_mod_cast Nat.pow_pos hpr.pos
        rw [show ((p ^ 2 : ℕ) : ℂ) = (((p ^ 2 : ℕ) : ℝ) : ℂ) by norm_cast, Complex.norm_cpow_eq_rpow_re_of_pos hp2_pos]
        simp only [s, Complex.neg_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
          mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero]
        rw [Nat.cast_pow, Real.rpow_neg (sq_nonneg _), ← Real.sqrt_eq_rpow, Real.sqrt_sq hp_pos.le, one_div]
      have hc : ‖c_primeSq x δ p‖ ≤ 11 + (J : ℝ) := by
        unfold c_primeSq
        rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos (pow_pos hp_pos 2) _)]
        have hrp : ((p : ℝ) ^ 2) ^ (-δ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (one_le_pow₀ (by exact_mod_cast hpr.one_le)) (by linarith)
        have hb := abs_b_delta_prime_sq_le hpr hp2_le hδ_pos
        have hu_le : 2 * Real.log (p : ℝ) / Real.log x ≤ 1 := by
          rw [div_le_one (by linarith), show 2 * Real.log (p : ℝ) = Real.log ((p : ℝ) ^ 2) by rw [Real.log_pow]; push_cast; ring]
          exact Real.log_le_log (pow_pos hp_pos 2) hp2_le
        have h2u : (2 * Real.log (p : ℝ) / Real.log x) * (1 - 2 * Real.log (p : ℝ) / Real.log x) ≤ 1 := by
          nlinarith only [sq_nonneg (2 * Real.log (p : ℝ) / Real.log x - 1 / 2)]
        have hZ_nn' : 0 ≤ Z_lam (δ * Real.log x) := Z_lam_nonneg (mul_pos hδ_pos (by linarith only [hlogx_ge2]))
        calc |b_delta (p ^ 2) x δ| * ((p : ℝ) ^ 2) ^ (-δ) ≤ |b_delta (p ^ 2) x δ| * 1 := mul_le_mul_of_nonneg_left hrp (abs_nonneg _)
          _ ≤ 11 + (J : ℝ) := by rw [mul_one]; nlinarith only [hb, hu_le, h2u, hZ_le, hZ_nn']
      rw [norm_mul, hcpow]; exact mul_le_mul_of_nonneg_right hc (by positivity)
    have hsubI : primeSet (min (V ^ 2) (Real.sqrt x)) ⊆ Finset.Icc 1 ⌊V ^ 2⌋₊ := fun p hp => by
      have h1 := Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1
      exact Finset.mem_Icc.mpr ⟨by omega, h1.2.trans (Nat.floor_mono (min_le_left _ _))⟩
    have hL2_le14 : L_2 T ≤ (L_2 T) ^ 14 := by simpa using pow_le_pow_right₀ hL2_1 (by norm_num : 1 ≤ 14)
    have hV2_ge1 : 1 ≤ ⌊V ^ 2⌋₊ := Nat.le_floor (by push_cast; nlinarith only [hV_L214, hL2_le14, hL2_huge])
    have hlogfl : Real.log (⌊V ^ 2⌋₊ : ℝ) ≤ 2 * Real.log V := by
      calc Real.log (⌊V ^ 2⌋₊ : ℝ) ≤ Real.log (V ^ 2) := Real.log_le_log (by exact_mod_cast hV2_ge1) (Nat.floor_le (sq_nonneg V))
        _ = 2 * Real.log V := by rw [Real.log_pow]; push_cast; ring
    calc _ ≤ (11 + (J : ℝ)) * ∑ n ∈ Finset.Icc 1 ⌊V ^ 2⌋₊, (1 : ℝ) / (n : ℝ) := by
          refine (Finset.sum_le_sum hterm).trans ?_
          rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum_of_subset_of_nonneg hsubI fun _ _ _ => by positivity) (by positivity)
      _ ≤ (11 + (J : ℝ)) * (1 + Real.log (⌊V ^ 2⌋₊ : ℝ)) :=
          mul_le_mul_of_nonneg_left (sum_inv_Icc_le_one_add_log _ hV2_ge1) (by positivity)
      _ ≤ (11 + (J : ℝ)) * (1 + 2 * Real.log V) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  -- Show `6 Z + C_U + Qsm ≤ 3 V / (4 J)` so remaining prime sum exceeds `3 V / (4 J)`
  have hrem_le : 6 * Z_lam (δ * Real.log x) + C_U + (11 + (J : ℝ)) * (1 + 2 * Real.log V) ≤ 3 * V / (4 * (J : ℝ)) := by
    have hLHS : 6 * Z_lam (δ * Real.log x) + C_U + (11 + (J : ℝ)) * (1 + 2 * Real.log V) ≤ 50 * (L_2 T) ^ 2 := by
      nlinarith only [hZ_le, hJ_le_4L2, _hJ_pos, hCU_le, hlogV_le, hL2_huge, hL2_pos]
    have hRHS : 50 * (L_2 T) ^ 2 * (4 * (J : ℝ)) ≤ 3 * V := by
      have h4 : (L_2 T) ^ 4 ≤ (L_2 T) ^ 14 := pow_le_pow_right₀ hL2_1 (by norm_num : 4 ≤ 14)
      have h3 : (L_2 T) ^ 3 ≤ (L_2 T) ^ 4 := pow_le_pow_right₀ hL2_1 (by norm_num : 3 ≤ 4)
      have hmul : 50 * (L_2 T) ^ 2 * (4 * (J : ℝ)) ≤ 800 * (L_2 T) ^ 3 := by nlinarith only [hJ_le_4L2, hL2_pos]
      have h800 : 800 * (L_2 T) ^ 3 ≤ (L_2 T) ^ 4 := by
        have h34 : (L_2 T) ^ 3 * L_2 T = (L_2 T) ^ 4 := by ring
        nlinarith only [hL2_huge, h34, pow_pos hL2_pos 3]
      linarith only [hmul, h800, h4, hV_L214, hV_pos]
    rw [le_div_iff₀ (by positivity)]; nlinarith only [hLHS, hRHS, _hJ_pos]
  have hsum_gt : 3 * V / (4 * (J : ℝ)) <
      ‖∑ p ∈ primeSet (y 1), c_prime x δ p * (p : ℂ) ^ (-s)‖ +
      ‖∑ p ∈ primeIoc (V ^ 2) (Real.sqrt x), c_primeSq x δ p * ((p ^ 2 : ℕ) : ℂ) ^ (-s)‖ +
      ∑ j ∈ Finset.Ico 1 J, ‖∑ p ∈ primeIoc (y j) (y (j + 1)), c_prime x δ p * (p : ℂ) ^ (-s)‖ := by
    rw [Complex.add_re, hP_part, hQ_part, Complex.add_re, Complex.add_re] at hbase
    have hZ_dist : (Real.log (t / (2 * Real.pi)) / Real.log x + 6) * Z_lam (δ * Real.log x) =
        (Real.log (t / (2 * Real.pi)) / Real.log x) * Z_lam (δ * Real.log x) + 6 * Z_lam (δ * Real.log x) := by ring
    rw [hZ_dist] at hbase
    have hP0 := Complex.re_le_norm (∑ p ∈ primeSet (y 1), c_prime x δ p * (p : ℂ) ^ (-s))
    have hPj := (Complex.re_le_norm _).trans (norm_sum_le (Finset.Ico 1 J)
      (fun j => ∑ p ∈ primeIoc (y j) (y (j + 1)), c_prime x δ p * (p : ℂ) ^ (-s)))
    have hQgt := Complex.re_le_norm (∑ p ∈ primeIoc (V ^ 2) (Real.sqrt x), c_primeSq x δ p * ((p ^ 2 : ℕ) : ℂ) ^ (-s))
    have hfrac : 3 * V / (2 * (J : ℝ)) = 3 * V / (4 * (J : ℝ)) + 3 * V / (4 * (J : ℝ)) := by ring
    linarith only [hbase, hZ_term, hQsm, hrem_le, hP0, hPj, hQgt, hWgt, hfrac]
  by_contra hnot
  simp only [Set.mem_union, Set.mem_iUnion, Set.mem_ofPred_eq, not_or, not_exists, not_and, not_lt] at hnot
  have h0 := hnot.1.1 ht
  have hq := hnot.1.2 ht
  have hj_sum : ∑ j ∈ Finset.Ico 1 J, ‖∑ p ∈ primeIoc (y j) (y (j + 1)), c_prime x δ p * (p : ℂ) ^ (-s)‖ ≤
      V / (8 * (J : ℝ)) := by
    calc _ ≤ ∑ j ∈ Finset.Ico 1 J, V / (16 * (J : ℝ) * ((J - j : ℕ) : ℝ) ^ 2) :=
          Finset.sum_le_sum fun j hj => hnot.2 j hj ht
      _ = (V / (16 * (J : ℝ))) * ∑ j ∈ Finset.Ico 1 J, (1 : ℝ) / (((J - j : ℕ) : ℝ) ^ 2) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
      _ ≤ (V / (16 * (J : ℝ))) * 2 := mul_le_mul_of_nonneg_left (sum_inv_sq_Ico_le_two J) (by positivity)
      _ = V / (8 * (J : ℝ)) := by ring
  have htot_le : V / (4 * (J : ℝ)) + V / (4 * (J : ℝ)) + V / (8 * (J : ℝ)) ≤ 3 * V / (4 * (J : ℝ)) := by
    have hdiff : 3 * V / (4 * (J : ℝ)) - (V / (4 * (J : ℝ)) + V / (4 * (J : ℝ)) + V / (8 * (J : ℝ))) =
        V / (8 * (J : ℝ)) := by ring
    linarith only [hdiff, show (0 : ℝ) ≤ V / (8 * (J : ℝ)) by positivity]
  linarith only [hsum_gt, h0, hq, hj_sum, htot_le]

/-- Discrete RH Markov bound for the initial prime block `Q_0` (`p ≤ X_max ^ (1 / V)`). -/
lemma bfh73_case2_Q0_bound {k T δ V X_max C_M : ℝ} {J : ℕ}
    (hk : 0 < k) (hCM : 1 ≤ C_M)
    (hL2_pos : 0 < L_2 T) (hL2_1 : 1 ≤ L_2 T) (hL2_huge : (10 ^ 26 : ℝ) ≤ L_2 T)
    (hδ_pos : 0 < δ) (hδ_ub : δ ≤ 1 / 2)
    (hV_L214 : (L_2 T) ^ 14 ≤ V) (hV_pos : 0 < V)
    (hJ_ge10 : 10 ≤ J) (hJ_pos : (0 : ℝ) < (J : ℝ)) (hJ_le_4L2 : (J : ℝ) ≤ 4 * L_2 T)
    (hXmax_pos : 0 < X_max) (hXmax_gt1 : 1 < X_max) (hlogX_pos : 0 < Real.log X_max)
    (hlogX_le_LT : Real.log X_max ≤ L_T T)
    (hlogx_ge2 : 2 ≤ Real.log (X_max ^ ((J : ℝ) / V)))
    (hZ_le : Z_lam (δ * Real.log (X_max ^ ((J : ℝ) / V))) ≤ (J : ℝ) - 2)
    (he_le : Real.exp (2 * k + 4) ≤ L_2 T)
    (hMomP : ∀ {S : Finset ℕ}, (∀ p ∈ S, Nat.Prime p) → ∀ {B q : ℕ}, 1 ≤ B →
      (∀ p ∈ S, p ≤ B) → ∀ coeff : ℕ → ℂ, 1 ≤ q → ((B ^ q : ℕ) : ℝ) ≤ X_max →
      E_disc T (fun t => ‖∑ p ∈ S, coeff p * (p : ℂ) ^ (-(((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I))‖ ^ (2 * q)) ≤
        C_M * (Nat.factorial q : ℝ) * (∑ p ∈ S, ‖coeff p‖ ^ 2 / (p : ℝ)) ^ q) :
    let x : ℝ := X_max ^ ((J : ℝ) / V)
    let y : ℕ → ℝ := fun m => X_max ^ ((m : ℝ) / V)
    P_disc T {t ∈ Set.Icc T (2 * T) | V / (4 * (J : ℝ)) < ‖∑ p ∈ primeSet (y 1),
      c_prime x δ p * (p : ℂ) ^ (-(((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I))‖} ≤
      C_M * Real.exp (-2 * k * V - 3 * L_2 T) := by
  intro x y
  have hlogx_eq : Real.log x = ((J : ℝ) / V) * Real.log X_max := Real.log_rpow hXmax_pos _
  set q0 : ℕ := ⌊V⌋₊
  have hL2_le14 : L_2 T ≤ (L_2 T) ^ 14 := by simpa using pow_le_pow_right₀ hL2_1 (by norm_num : 1 ≤ 14)
  have hV_ge1 : 1 ≤ V := by linarith only [hV_L214, hL2_le14, hL2_huge]
  have hq0_ge1 : 1 ≤ q0 := Nat.le_floor (by push_cast; exact hV_ge1)
  have hm := markov_prime_block_le (T := T) (C_M := C_M) (lam := V / (4 * (J : ℝ))) (coeff := c_prime x δ)
    (X_max := X_max) (by linarith) (by positivity) hq0_ge1 (primeSet_prime (y 1))
    (fun h => P_disc_mono T h) (by unfold P_disc; simp) (fun f a ha hnn _ => markov_disc_Icc ha hnn) hMomP
    (fun {B} _ hB => by
      rcases hB with ⟨p, hp, rfl⟩
      have hp_le : (p : ℝ) ≤ y 1 := le_trans (by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2)
        (Nat.floor_le (by positivity))
      calc ((p ^ q0 : ℕ) : ℝ) = (p : ℝ) ^ q0 := by push_cast; rfl
        _ ≤ (y 1) ^ q0 := pow_le_pow_left₀ (Nat.cast_nonneg _) hp_le q0
        _ = X_max ^ ((q0 : ℝ) / V) := by dsimp only [y]; rw [← Real.rpow_natCast, ← Real.rpow_mul hXmax_pos.le]; congr 1; ring
        _ ≤ X_max ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hXmax_gt1.le ((div_le_one hV_pos).mpr (Nat.floor_le hV_pos.le))
        _ = X_max := Real.rpow_one X_max)
  have hsig0 : ∑ p ∈ primeSet (y 1), ‖c_prime x δ p‖ ^ 2 / (p : ℝ) ≤ 20 * L_2 T := by
    have hterm : ∀ p ∈ primeSet (y 1), ‖c_prime x δ p‖ ^ 2 / (p : ℝ) ≤ 16 * ((p : ℝ) ^ (-(1 + 2 * δ))) := fun p hp => by
      have hpr := primeSet_prime _ p hp
      have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpr.pos
      have hpy1 : (p : ℝ) ≤ y 1 := le_trans (by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2)
        (Nat.floor_le (by positivity))
      have hpx : (p : ℝ) ≤ x := hpy1.trans (Real.rpow_le_rpow_of_exponent_le hXmax_gt1.le
        (div_le_div_of_nonneg_right (by exact_mod_cast (by omega : 1 ≤ J)) hV_pos.le))
      have hu_le : Real.log (p : ℝ) / Real.log x ≤ 1 / (J : ℝ) := by
        rw [div_le_div_iff₀ (by linarith) hJ_pos, hlogx_eq]
        have hlp : Real.log (p : ℝ) ≤ (1 / V) * Real.log X_max := by
          have := Real.log_le_log hp_pos hpy1; dsimp only [y] at this; rwa [Real.log_rpow hXmax_pos, Nat.cast_one] at this
        have := mul_le_mul_of_nonneg_right hlp hJ_pos.le
        linarith [show (1 / V * Real.log X_max) * (J : ℝ) = 1 * ((J : ℝ) / V * Real.log X_max) by ring]
      have hb := (abs_b_delta_prime_add_one_le hpr hpx hδ_pos).2
      have hZ_nn : 0 ≤ Z_lam (δ * Real.log x) := Z_lam_nonneg (mul_pos hδ_pos (by linarith))
      have hu_nn : 0 ≤ Real.log (p : ℝ) / Real.log x := div_nonneg (Real.log_nonneg (by exact_mod_cast hpr.one_le)) (by linarith)
      have hb4 : |b_delta p x δ| ≤ 4 := by
        have h1 : 10 * (Real.log (p : ℝ) / Real.log x) ≤ 1 := by
          have hJ10 : (10 : ℝ) ≤ (J : ℝ) := by exact_mod_cast hJ_ge10
          have h10 : 10 * (1 / (J : ℝ)) ≤ 1 := by rw [show 10 * (1 / (J : ℝ)) = 10 / (J : ℝ) by ring, div_le_one hJ_pos]; exact hJ10
          linarith only [hu_le, h10]
        have h2 : 2 * (Real.log (p : ℝ) / Real.log x) * (1 - Real.log (p : ℝ) / Real.log x) * Z_lam (δ * Real.log x) ≤ 2 := by
          have ha : (Real.log (p : ℝ) / Real.log x) * (1 - Real.log (p : ℝ) / Real.log x) ≤ 1 / (J : ℝ) := by nlinarith
          have hb' := mul_le_mul ha (by linarith : Z_lam (δ * Real.log x) ≤ (J : ℝ)) hZ_nn (by positivity)
          rw [show 1 / (J : ℝ) * (J : ℝ) = 1 by field_simp [hJ_pos.ne']] at hb'
          linarith [show 2 * (Real.log (p : ℝ) / Real.log x) * (1 - Real.log (p : ℝ) / Real.log x) * Z_lam (δ * Real.log x) =
            2 * ((Real.log (p : ℝ) / Real.log x) * (1 - Real.log (p : ℝ) / Real.log x) * Z_lam (δ * Real.log x)) by ring]
        linarith
      have hpow_eq : ((p : ℝ) ^ (-δ)) ^ 2 / (p : ℝ) = (p : ℝ) ^ (-(1 + 2 * δ)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hp_pos.le, div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hp_pos]
        congr 1; push_cast; ring
      unfold c_prime
      rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hp_pos _), mul_pow, sq_abs,
        show b_delta p x δ ^ 2 * ((p : ℝ) ^ (-δ)) ^ 2 / (p : ℝ) = b_delta p x δ ^ 2 * (((p : ℝ) ^ (-δ)) ^ 2 / (p : ℝ)) by ring, hpow_eq]
      exact mul_le_mul_of_nonneg_right (by rw [← sq_abs]; nlinarith [abs_nonneg (b_delta p x δ)]) (Real.rpow_nonneg hp_pos.le _)
    by_cases hy2 : 2 ≤ y 1
    · have h1 := sum_inv_prime_rpow_le hy2 hδ_pos hδ_ub
      change ∑ p ∈ primeSet (y 1), (p : ℝ) ^ (-(1 + 2 * δ)) ≤ _ at h1
      have hlog_y1 : Real.log (y 1) ≤ L_T T := by
        dsimp only [y]; rw [Real.log_rpow hXmax_pos, Nat.cast_one]
        have : (1 / V) * Real.log X_max ≤ 1 * L_T T :=
          mul_le_mul ((div_le_one hV_pos).mpr hV_ge1) hlogX_le_LT hlogX_pos.le zero_le_one
        linarith only [this]
      have hmin : Real.log (min (Real.log (y 1)) (1 / δ)) ≤ L_2 T := by
        unfold L_2; refine Real.log_le_log (lt_min (Real.log_pos (by linarith)) (one_div_pos.mpr hδ_pos)) ?_
        exact (min_le_left _ _).trans hlog_y1
      calc _ ≤ 16 * ∑ p ∈ primeSet (y 1), (p : ℝ) ^ (-(1 + 2 * δ)) := by
            rw [Finset.mul_sum]; exact Finset.sum_le_sum hterm
        _ ≤ 16 * (L_2 T + 90) := mul_le_mul_of_nonneg_left (by linarith only [h1, hmin]) (by norm_num)
        _ ≤ 20 * L_2 T := by linarith only [hL2_huge]
    · push Not at hy2
      have hemp : primeSet (y 1) = ∅ := by
        ext p; simp only [primeSet, Finset.mem_filter, Finset.mem_Icc, Finset.notMem_empty, iff_false, not_and]
        intro ⟨h2, hfl⟩ _; have : (p : ℝ) < 2 := (le_trans (by exact_mod_cast hfl) (Nat.floor_le (by positivity))).trans_lt hy2
        exact absurd (by exact_mod_cast h2 : (2 : ℝ) ≤ (p : ℝ)) (not_le.mpr this)
      rw [hemp, Finset.sum_empty]; positivity
  have hbase : (q0 : ℝ) * (∑ p ∈ primeSet (y 1), ‖c_prime x δ p‖ ^ 2 / (p : ℝ)) / (V / (4 * (J : ℝ))) ^ 2 ≤
      Real.exp (-(2 * k + 4)) := by
    have hnum : (q0 : ℝ) * (∑ p ∈ primeSet (y 1), ‖c_prime x δ p‖ ^ 2 / (p : ℝ)) ≤ V * (20 * L_2 T) :=
      mul_le_mul (Nat.floor_le hV_pos.le) hsig0 (Finset.sum_nonneg fun _ _ => by positivity) hV_pos.le
    have hrew : V * (20 * L_2 T) / (V / (4 * (J : ℝ))) ^ 2 = 320 * (J : ℝ) ^ 2 * L_2 T / V := by
      field_simp [hV_pos.ne', hJ_pos.ne']; ring
    have hdiv : 320 * (J : ℝ) ^ 2 * L_2 T / V ≤ Real.exp (-(2 * k + 4)) := by
      rw [Real.exp_neg, div_le_iff₀ hV_pos, mul_comm (Real.exp _)⁻¹, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _)]
      have h4 : (L_2 T) ^ 4 ≤ (L_2 T) ^ 14 := pow_le_pow_right₀ hL2_1 (by norm_num : 4 ≤ 14)
      have hJ2 : (J : ℝ) ^ 2 ≤ 16 * (L_2 T) ^ 2 := by nlinarith only [hJ_le_4L2, hJ_pos]
      have h1 : 320 * (J : ℝ) ^ 2 * L_2 T * Real.exp (2 * k + 4) ≤ 320 * (16 * (L_2 T) ^ 2) * L_2 T * L_2 T := by
        have ha := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hJ2 (by norm_num : (0 : ℝ) ≤ 320)) hL2_pos.le
        exact mul_le_mul ha he_le (Real.exp_pos _).le (by positivity)
      have h5 : (L_2 T) ^ 5 ≤ (L_2 T) ^ 14 := pow_le_pow_right₀ hL2_1 (by norm_num : 5 ≤ 14)
      have h45 : (L_2 T) ^ 4 * L_2 T = (L_2 T) ^ 5 := by ring
      have hbig : 320 * (16 * (L_2 T) ^ 2) * L_2 T * L_2 T ≤ (L_2 T) ^ 5 := by
        have h4p : 0 < (L_2 T) ^ 4 := pow_pos hL2_pos 4
        have hrew4 : 320 * (16 * (L_2 T) ^ 2) * L_2 T * L_2 T = 5120 * (L_2 T) ^ 4 := by ring
        nlinarith only [hrew4, h45, hL2_huge, h4p]
      linarith only [h1, hbig, h5, hV_L214]
    exact (div_le_div_of_nonneg_right hnum (sq_nonneg _)).trans (hrew.le.trans hdiv)
  have hpow : ((q0 : ℝ) * (∑ p ∈ primeSet (y 1), ‖c_prime x δ p‖ ^ 2 / (p : ℝ)) / (V / (4 * (J : ℝ))) ^ 2) ^ q0 ≤
      Real.exp (-2 * k * V - 3 * L_2 T) := by
    have h1 := pow_le_pow_left₀ (by positivity) hbase q0
    rw [← Real.exp_nat_mul] at h1
    have hq0_ge : V - 1 ≤ (q0 : ℝ) := by linarith [Nat.lt_floor_add_one V]
    have hexp : (q0 : ℝ) * (-(2 * k + 4)) ≤ -2 * k * V - 3 * L_2 T := by
      have h2 : (V - 1) * (2 * k + 4) ≤ (q0 : ℝ) * (2 * k + 4) := mul_le_mul_of_nonneg_right hq0_ge (by positivity)
      have h3 : 2 * k + 4 ≤ L_2 T := by linarith only [Real.add_one_le_exp (2 * k + 4), he_le]
      have hL2_V : L_2 T ≤ V := hL2_le14.trans hV_L214
      nlinarith only [h2, h3, hL2_V, hL2_huge]
    exact h1.trans (Real.exp_le_exp.mpr hexp)
  exact hm.trans (mul_le_mul_of_nonneg_left hpow (by linarith))

/-- Discrete RH Markov bound for the prime-square tail block `Q_{sq, > V^2}` (`V^2 < p ≤ √x`). -/
lemma bfh73_case2_Qsq_bound {k T δ V X_max C_M C_dyad : ℝ} {J : ℕ}
    (hCM : 1 ≤ C_M) (hCd_nn : 0 ≤ C_dyad)
    (hL2_pos : 0 < L_2 T) (hL2_1 : 1 ≤ L_2 T) (hL2_huge : (10 ^ 26 : ℝ) ≤ L_2 T)
    (hδ_pos : 0 < δ)
    (hV_L214 : (L_2 T) ^ 14 ≤ V) (hV_pos : 0 < V) (hlogV_nn : 0 ≤ Real.log V)
    (hJ_pos : (0 : ℝ) < (J : ℝ)) (hJ_le_4L2 : (J : ℝ) ≤ 4 * L_2 T)
    (hXmax_pos : 0 < X_max) (hXmax_gt1 : 1 < X_max)
    (hlogx_ge2 : 2 ≤ Real.log (X_max ^ ((J : ℝ) / V)))
    (hZ_le : Z_lam (δ * Real.log (X_max ^ ((J : ℝ) / V))) ≤ (J : ℝ) - 2)
    (hcommon_exp : -((V / (J : ℝ) - 1) * (Real.log V - C_dyad)) ≤ -2 * k * V - 4 * L_2 T)
    (hMomSq : ∀ {S : Finset ℕ}, (∀ p ∈ S, Nat.Prime p) → ∀ {B q : ℕ}, 1 ≤ B →
      (∀ p ∈ S, p ≤ B) → ∀ coeff : ℕ → ℂ, 1 ≤ q → ((B ^ (2 * q) : ℕ) : ℝ) ≤ X_max →
      E_disc T (fun t => ‖∑ p ∈ S, coeff p * ((p ^ 2 : ℕ) : ℂ) ^ (-(((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I))‖ ^ (2 * q)) ≤
        C_M * (Nat.factorial q : ℝ) * (∑ p ∈ S, ‖coeff p‖ ^ 2 / ((p : ℝ) ^ 2)) ^ q) :
    let x : ℝ := X_max ^ ((J : ℝ) / V)
    P_disc T {t ∈ Set.Icc T (2 * T) | V / (4 * (J : ℝ)) < ‖∑ p ∈ primeIoc (V ^ 2) (Real.sqrt x),
      c_primeSq x δ p * ((p ^ 2 : ℕ) : ℂ) ^ (-(((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I))‖} ≤
      C_M * Real.exp (-2 * k * V - 3 * L_2 T) := by
  intro x
  have hx_pos : 0 < x := Real.rpow_pos_of_pos hXmax_pos _
  have hL2_le14 : L_2 T ≤ (L_2 T) ^ 14 := by simpa using pow_le_pow_right₀ hL2_1 (by norm_num : 1 ≤ 14)
  have hL2_sq14 : (L_2 T) ^ 2 ≤ (L_2 T) ^ 14 := pow_le_pow_right₀ hL2_1 (by norm_num : 2 ≤ 14)
  set qsq : ℕ := ⌊V / (J : ℝ)⌋₊
  have hVJ_ge2 : 2 ≤ V / (J : ℝ) := by
    rw [le_div_iff₀ hJ_pos]
    nlinarith only [hJ_le_4L2, hL2_huge, hL2_sq14, hV_L214]
  have hqsq_ge1 : 1 ≤ qsq := Nat.le_floor (by push_cast; linarith)
  have hm := markov_primeSq_block_le (T := T) (C_M := C_M) (lam := V / (4 * (J : ℝ))) (coeff := c_primeSq x δ)
    (X_max := X_max) (by linarith) (by positivity) hqsq_ge1 (primeIoc_prime (V ^ 2) (Real.sqrt x))
    (fun h => P_disc_mono T h) (by unfold P_disc; simp) (fun f a ha hnn _ => markov_disc_Icc ha hnn) hMomSq
    (fun {B} _ hB => by
      rcases hB with ⟨p, hp, rfl⟩
      have hp_le : (p : ℝ) ≤ Real.sqrt x := le_trans (by exact_mod_cast (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).2)
        (Nat.floor_le (Real.sqrt_nonneg _))
      calc ((p ^ (2 * qsq) : ℕ) : ℝ) = ((p : ℝ) ^ 2) ^ qsq := by push_cast; rw [pow_mul]
        _ ≤ x ^ qsq := pow_le_pow_left₀ (sq_nonneg _) ((Real.le_sqrt (Nat.cast_nonneg _) hx_pos.le).mp hp_le) qsq
        _ = X_max ^ (((J : ℝ) * (qsq : ℝ)) / V) := by
            dsimp only [x]; rw [← Real.rpow_natCast, ← Real.rpow_mul hXmax_pos.le]; congr 1; ring
        _ ≤ X_max ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hXmax_gt1.le ((div_le_one hV_pos).mpr (by
            have := mul_le_mul_of_nonneg_left (Nat.floor_le (div_nonneg hV_pos.le hJ_pos.le)) hJ_pos.le
            rwa [mul_div_cancel₀ _ hJ_pos.ne'] at this))
        _ = X_max := Real.rpow_one X_max)
  have hsig_sq : ∑ p ∈ primeIoc (V ^ 2) (Real.sqrt x), ‖c_primeSq x δ p‖ ^ 2 / ((p : ℝ) ^ 2) ≤
      2 * (11 + (J : ℝ)) ^ 2 / V ^ 2 := by
    have hterm : ∀ p ∈ primeIoc (V ^ 2) (Real.sqrt x),
        ‖c_primeSq x δ p‖ ^ 2 / ((p : ℝ) ^ 2) ≤ (11 + (J : ℝ)) ^ 2 * ((1 : ℝ) / ((p : ℝ) ^ 2)) := fun p hp => by
      have hpr := primeIoc_prime _ _ p hp
      have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpr.pos
      have hp_le : (p : ℝ) ≤ Real.sqrt x := le_trans (by exact_mod_cast (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).2)
        (Nat.floor_le (Real.sqrt_nonneg _))
      have hp2_le : (p : ℝ) ^ 2 ≤ x := (Real.le_sqrt hp_pos.le hx_pos.le).mp hp_le
      have hc : ‖c_primeSq x δ p‖ ≤ 11 + (J : ℝ) := by
        unfold c_primeSq
        rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos (pow_pos hp_pos 2) _)]
        have hrp : ((p : ℝ) ^ 2) ^ (-δ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (one_le_pow₀ (by exact_mod_cast hpr.one_le)) (by linarith)
        have hb := abs_b_delta_prime_sq_le hpr hp2_le hδ_pos
        have hu_le : 2 * Real.log (p : ℝ) / Real.log x ≤ 1 := by
          rw [div_le_one (by linarith only [hlogx_ge2]), show 2 * Real.log (p : ℝ) = Real.log ((p : ℝ) ^ 2) by rw [Real.log_pow]; push_cast; ring]
          exact Real.log_le_log (pow_pos hp_pos 2) hp2_le
        have h2u : (2 * Real.log (p : ℝ) / Real.log x) * (1 - 2 * Real.log (p : ℝ) / Real.log x) ≤ 1 := by
          nlinarith only [sq_nonneg (2 * Real.log (p : ℝ) / Real.log x - 1 / 2)]
        have hZ_nn : 0 ≤ Z_lam (δ * Real.log x) := Z_lam_nonneg (mul_pos hδ_pos (by linarith only [hlogx_ge2]))
        calc |b_delta (p ^ 2) x δ| * ((p : ℝ) ^ 2) ^ (-δ) ≤ |b_delta (p ^ 2) x δ| * 1 := mul_le_mul_of_nonneg_left hrp (abs_nonneg _)
          _ ≤ 11 + (J : ℝ) := by rw [mul_one]; nlinarith only [hb, hu_le, h2u, hZ_le, hZ_nn]
      rw [mul_one_div]; exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hc 2) (sq_nonneg _)
    have hV2_ge2 : 2 ≤ V ^ 2 := by nlinarith only [hV_L214, hL2_le14, hL2_huge]
    have hfl_ge1 : 1 ≤ ⌊V ^ 2⌋₊ := Nat.le_floor (by push_cast; linarith)
    have hfl_half : V ^ 2 / 2 ≤ (⌊V ^ 2⌋₊ : ℝ) := by linarith [Nat.lt_floor_add_one (V ^ 2)]
    calc _ ≤ (11 + (J : ℝ)) ^ 2 * ∑ n ∈ Finset.Ioc ⌊V ^ 2⌋₊ ⌊Real.sqrt x⌋₊, (1 : ℝ) / ((n : ℝ) ^ 2) := by
          refine (Finset.sum_le_sum hterm).trans ?_
          rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum_of_subset_of_nonneg (fun p hp => (Finset.mem_filter.mp hp).1) fun _ _ _ => by positivity) (sq_nonneg _)
      _ ≤ (11 + (J : ℝ)) ^ 2 * (1 / (⌊V ^ 2⌋₊ : ℝ)) :=
          mul_le_mul_of_nonneg_left (sum_inv_sq_Ioc_le _ _ hfl_ge1) (sq_nonneg _)
      _ ≤ (11 + (J : ℝ)) ^ 2 * (2 / V ^ 2) := by
          refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
          rw [div_le_div_iff₀ (by exact_mod_cast hfl_ge1) (sq_pos_of_pos hV_pos)]; linarith
      _ = 2 * (11 + (J : ℝ)) ^ 2 / V ^ 2 := by ring
  have hbase : (qsq : ℝ) * (∑ p ∈ primeIoc (V ^ 2) (Real.sqrt x), ‖c_primeSq x δ p‖ ^ 2 / ((p : ℝ) ^ 2)) /
      (V / (4 * (J : ℝ))) ^ 2 ≤ Real.exp (-Real.log V) := by
    have hnum := mul_le_mul (Nat.floor_le (div_nonneg hV_pos.le hJ_pos.le)) hsig_sq
      (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
    have hrew : (V / (J : ℝ)) * (2 * (11 + (J : ℝ)) ^ 2 / V ^ 2) / (V / (4 * (J : ℝ))) ^ 2 =
        32 * (J : ℝ) * (11 + (J : ℝ)) ^ 2 / V ^ 3 := by field_simp [hV_pos.ne', hJ_pos.ne']; ring
    have hle_invV : 32 * (J : ℝ) * (11 + (J : ℝ)) ^ 2 / V ^ 3 ≤ 1 / V := by
      rw [div_le_div_iff₀ (pow_pos hV_pos 3) hV_pos]
      have h1 : 32 * (J : ℝ) * (11 + (J : ℝ)) ^ 2 ≤ V ^ 2 := by
        have h4 : (L_2 T) ^ 4 ≤ (L_2 T) ^ 14 := pow_le_pow_right₀ hL2_1 (by norm_num : 4 ≤ 14)
        have hJ_le : 11 + (J : ℝ) ≤ 5 * L_2 T := by linarith only [hJ_le_4L2, hL2_huge]
        have hsq : (11 + (J : ℝ)) ^ 2 ≤ 25 * (L_2 T) ^ 2 := by nlinarith only [hJ_le, hJ_pos, hL2_pos]
        have hprod : 32 * (J : ℝ) * (11 + (J : ℝ)) ^ 2 ≤ 32 * (4 * L_2 T) * (25 * (L_2 T) ^ 2) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hJ_le_4L2 (by norm_num)) hsq (sq_nonneg _) (by positivity)
        have h34 : 32 * (4 * L_2 T) * (25 * (L_2 T) ^ 2) ≤ (L_2 T) ^ 4 := by
          have hrew4 : 32 * (4 * L_2 T) * (25 * (L_2 T) ^ 2) = 3200 * (L_2 T) ^ 3 := by ring
          have hm4 : (L_2 T) ^ 3 * L_2 T = (L_2 T) ^ 4 := by ring
          nlinarith only [hrew4, hm4, hL2_huge, pow_pos hL2_pos 3]
        have hV_ge_L4 : (L_2 T) ^ 4 ≤ V := h4.trans hV_L214
        have hV_ge1 : 1 ≤ V := by linarith only [hV_L214, hL2_le14, hL2_huge]
        nlinarith only [hprod, h34, hV_ge_L4, hV_ge1]
      nlinarith [hV_pos]
    rw [Real.exp_neg, Real.exp_log hV_pos, ← one_div]
    exact (div_le_div_of_nonneg_right hnum (sq_nonneg _)).trans (hrew.le.trans hle_invV)
  have hpow : ((qsq : ℝ) * (∑ p ∈ primeIoc (V ^ 2) (Real.sqrt x), ‖c_primeSq x δ p‖ ^ 2 / ((p : ℝ) ^ 2)) /
      (V / (4 * (J : ℝ))) ^ 2) ^ qsq ≤ Real.exp (-2 * k * V - 3 * L_2 T) := by
    have h1 := pow_le_pow_left₀ (by positivity) hbase qsq
    rw [← Real.exp_nat_mul] at h1
    have hqsq_ge : V / (J : ℝ) - 1 ≤ (qsq : ℝ) := by linarith [Nat.lt_floor_add_one (V / (J : ℝ))]
    have hexp : (qsq : ℝ) * (-Real.log V) ≤ -2 * k * V - 3 * L_2 T := by
      have ha : (V / (J : ℝ) - 1) * (Real.log V - C_dyad) ≤ (qsq : ℝ) * Real.log V := by
        have hb := mul_le_mul_of_nonneg_right hqsq_ge hlogV_nn
        have hc : (V / (J : ℝ) - 1) * (Real.log V - C_dyad) ≤ (V / (J : ℝ) - 1) * Real.log V :=
          mul_le_mul_of_nonneg_left (by linarith) (by linarith)
        exact hc.trans hb
      linarith
    exact h1.trans (Real.exp_le_exp.mpr hexp)
  exact hm.trans (mul_le_mul_of_nonneg_left hpow (by linarith))

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Non-vacuity witness: `eventually_L2_pow_le_LT_rpow` instantiates cleanly at `η = 1/4, m = 14`. -/
example : ∃ T_η : ℝ, 100 ≤ T_η ∧ ∀ {T : ℝ}, T_η ≤ T → (L_2 T) ^ 14 ≤ (L_T T) ^ (1 / 4 : ℝ) :=
  eventually_L2_pow_le_LT_rpow (by norm_num) 14

end MultiscaleBulk.B2Collapse
