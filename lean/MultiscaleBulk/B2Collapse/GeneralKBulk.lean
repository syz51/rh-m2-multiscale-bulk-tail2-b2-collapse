/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import MultiscaleBulk.B2Collapse.GeneralKHoloTilt
import MicroWindow.LargeLambda.LargeLambdaThm1Aux
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Paper B2-5 `B25B2Collapse` — General-`k` Large-`Λ` Discrete Bulk Bound (`GeneralKBulk`)

Proves the pure-Mathlib (`Bucket B = 0`) general-`k` (`k > 0`) discrete RH bulk estimate
at arbitrary logarithmic cutoff `M = A₀ * L_2 T` (`A₀ ≥ max (60 * (k + 1)) (1 / k)`):
1. `exp_two_k_min_W_delta_pointwise_le`: pointwise majorization of
   `exp (2 * k * min (W_delta δ t) (A₀ * L_2 T))` into `2q`-th powers of `P_{x_big}`, `Q_{> M₀(k)}`,
   and the holomorphic product tilt `‖E_N(k P_{x_big}) · E_N(k Q_{> M₀(k)})‖²`.
2. `general_k_tail_ratio_le_one`: exact factorial/moment decay at `q = ⌊4 k A₀ L_2 T⌋₊`.
3. `general_k_bulk_disc`: under `RiemannHypothesis`, for all `T ≥ T_bulk(k, A₀)` and
   `(L_2 T)^13 / L_T T ≤ δ ≤ 1/2`:
   `E_disc T (fun t => Real.exp (2 * k * min (W_delta δ t) (A₀ * L_2 T))) ≤ C_bulk * δ ^ (-(k ^ 2))`.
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

/-! ## 1. Pointwise Majorization & Moment Ratio Decay for General `k > 0` -/

/-- Pointwise majorization of `exp (2 * k * min (W_delta δ t) (A₀ * L_2 T))` on `[T, 2T]`
for arbitrary `k > 0` and `A₀ ≥ max (60 * (k + 1)) (1 / k)`. -/
lemma exp_two_k_min_W_delta_pointwise_le {k A₀ C_big T δ t : ℝ} (hk : 0 < k)
    (hA₀_lo : 1 / k ≤ A₀) (hT : Real.exp (Real.exp (Real.exp 200)) ≤ T)
    (hδ_lb : (L_2 T) ^ 13 / L_T T ≤ δ) (hδ_ub : δ ≤ 1 / 2) (ht : t ∈ Set.Icc T (2 * T))
    (hW : W_delta δ t ≤
      (P_x (x_big T) δ (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I) +
        Q_sq_x (x_big T) δ (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)).re + C_big)
    (q : ℕ) :
    let s : ℂ := ((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I
    let M₀ : ℕ := holTiltCutoff k
    let N := ⌊8 * k * A₀ * L_2 T⌋₊
    let Q_gt : ℂ := ∑ p ∈ primeIoc (M₀ : ℝ) (Real.sqrt (x_big T)),
      c_primeSq (x_big T) δ p * ((p ^ 2 : ℕ) : ℂ) ^ (-s)
    Real.exp (2 * k * min (W_delta δ t) (A₀ * L_2 T)) ≤
      (Real.exp (2 * k * A₀ * L_2 T) / (A₀ * L_2 T) ^ (2 * q)) * ‖P_x (x_big T) δ s‖ ^ (2 * q) +
      (Real.exp (2 * k * A₀ * L_2 T) / (A₀ * L_2 T) ^ (2 * q)) * ‖Q_gt‖ ^ (2 * q) +
      (16 * Real.exp (2 * k * (C_big + 6 * (M₀ : ℝ)))) *
        ‖truncExp N ((k : ℂ) * P_x (x_big T) δ s) * truncExp N ((k : ℂ) * Q_gt)‖ ^ 2 := by
  intro s M₀ N Q_gt
  obtain ⟨_, _, hL2_pos, _, hL2_huge, _, _, _, _, _, hx2, _⟩ := large_lambda_tower_L3 hT
  obtain ⟨hδ_pos, _, _, _, hZ1, _, _⟩ := large_lambda_Z_and_err_le hT hδ_lb hδ_ub ht
  have hA₀_pos : 0 < A₀ := lt_of_lt_of_le (one_div_pos.mpr hk) hA₀_lo
  have hM_pos : 0 < A₀ * L_2 T := mul_pos hA₀_pos hL2_pos
  have hkA₀ : 1 ≤ k * A₀ := by
    have := mul_le_mul_of_nonneg_left hA₀_lo hk.le
    rwa [mul_one_div_cancel hk.ne'] at this
  have hnn1 : 0 ≤ (Real.exp (2 * k * A₀ * L_2 T) / (A₀ * L_2 T) ^ (2 * q)) * ‖P_x (x_big T) δ s‖ ^ (2 * q) := by positivity
  have hnn2 : 0 ≤ (Real.exp (2 * k * A₀ * L_2 T) / (A₀ * L_2 T) ^ (2 * q)) * ‖Q_gt‖ ^ (2 * q) := by positivity
  have hnn3 : 0 ≤ (16 * Real.exp (2 * k * (C_big + 6 * (M₀ : ℝ)))) *
      ‖truncExp N ((k : ℂ) * P_x (x_big T) δ s) * truncExp N ((k : ℂ) * Q_gt)‖ ^ 2 := by positivity
  by_cases hP : A₀ * L_2 T < ‖P_x (x_big T) δ s‖
  · have hpow : (A₀ * L_2 T) ^ (2 * q) ≤ ‖P_x (x_big T) δ s‖ ^ (2 * q) :=
      pow_le_pow_left₀ hM_pos.le hP.le _
    have hge1 : Real.exp (2 * k * A₀ * L_2 T) ≤
        (Real.exp (2 * k * A₀ * L_2 T) / (A₀ * L_2 T) ^ (2 * q)) * ‖P_x (x_big T) δ s‖ ^ (2 * q) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (pow_pos hM_pos _)]
      exact mul_le_mul_of_nonneg_left hpow (Real.exp_pos _).le
    have hmin : Real.exp (2 * k * min (W_delta δ t) (A₀ * L_2 T)) ≤ Real.exp (2 * k * A₀ * L_2 T) :=
      Real.exp_le_exp.mpr (by rw [mul_assoc (2 * k)]; exact mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity))
    linarith
  · by_cases hQ : A₀ * L_2 T < ‖Q_gt‖
    · have hpow : (A₀ * L_2 T) ^ (2 * q) ≤ ‖Q_gt‖ ^ (2 * q) := pow_le_pow_left₀ hM_pos.le hQ.le _
      have hge1 : Real.exp (2 * k * A₀ * L_2 T) ≤
          (Real.exp (2 * k * A₀ * L_2 T) / (A₀ * L_2 T) ^ (2 * q)) * ‖Q_gt‖ ^ (2 * q) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ (pow_pos hM_pos _)]
        exact mul_le_mul_of_nonneg_left hpow (Real.exp_pos _).le
      have hmin : Real.exp (2 * k * min (W_delta δ t) (A₀ * L_2 T)) ≤ Real.exp (2 * k * A₀ * L_2 T) :=
        Real.exp_le_exp.mpr (by rw [mul_assoc (2 * k)]; exact mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity))
      linarith
    · push Not at hP hQ
      have hQ_split : Q_sq_x (x_big T) δ s =
          (∑ p ∈ primeSet (min (M₀ : ℝ) (Real.sqrt (x_big T))),
            c_primeSq (x_big T) δ p * ((p ^ 2 : ℕ) : ℂ) ^ (-s)) + Q_gt := by
        unfold Q_sq_x Q_gt
        have hfl : ⌊min (M₀ : ℝ) (Real.sqrt (x_big T))⌋₊ = min M₀ ⌊Real.sqrt (x_big T)⌋₊ := by
          rcases le_total (M₀ : ℝ) (Real.sqrt (x_big T)) with h | h
          · rw [min_eq_left h, Nat.floor_natCast, min_eq_left (Nat.le_floor (by exact_mod_cast h))]
          · rw [min_eq_right h, min_eq_right (Nat.floor_le_of_le (by exact_mod_cast h))]
        have hpart : primeSet (Real.sqrt (x_big T)) =
            primeSet (min (M₀ : ℝ) (Real.sqrt (x_big T))) ∪ primeIoc (M₀ : ℝ) (Real.sqrt (x_big T)) := by
          ext p; simp only [primeSet, primeIoc, Finset.mem_union, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
          rw [hfl, Nat.floor_natCast]
          constructor
          · rintro ⟨⟨h2, hle⟩, hpr⟩
            by_cases hM : p ≤ M₀
            · exact Or.inl ⟨⟨h2, le_min hM hle⟩, hpr⟩
            · exact Or.inr ⟨⟨by omega, hle⟩, hpr⟩
          · rintro (⟨⟨h2, hle⟩, hpr⟩ | ⟨⟨hM, hle⟩, hpr⟩)
            · exact ⟨⟨h2, hle.trans (min_le_right _ _)⟩, hpr⟩
            · exact ⟨⟨hpr.two_le, hle⟩, hpr⟩
        have hdisj : Disjoint (primeSet (min (M₀ : ℝ) (Real.sqrt (x_big T))))
            (primeIoc (M₀ : ℝ) (Real.sqrt (x_big T))) := Finset.disjoint_left.mpr fun p h1 h2 => by
          have a := (Finset.mem_Icc.mp (Finset.mem_filter.mp h1).1).2
          have b := (Finset.mem_Ioc.mp (Finset.mem_filter.mp h2).1).1
          rw [hfl] at a; rw [Nat.floor_natCast] at b
          have := a.trans (min_le_left _ _); omega
        rw [hpart, Finset.sum_union hdisj]
      have hQsm : (∑ p ∈ primeSet (min (M₀ : ℝ) (Real.sqrt (x_big T))),
          c_primeSq (x_big T) δ p * ((p ^ 2 : ℕ) : ℂ) ^ (-s)).re ≤ 6 * (M₀ : ℝ) :=
        (Complex.re_le_norm _).trans (norm_Q_sq_small_le (M := M₀) hx2 hδ_pos hZ1 t)
      have hW_bd : W_delta δ t ≤ (P_x (x_big T) δ s).re + Q_gt.re + (C_big + 6 * (M₀ : ℝ)) := by
        rw [hQ_split, Complex.add_re, Complex.add_re] at hW; linarith
      have hV1 : 1 ≤ 4 * k * A₀ * L_2 T := by nlinarith only [hkA₀, hL2_huge]
      have hN_eq : N = ⌊2 * (4 * k * A₀ * L_2 T)⌋₊ := by dsimp only [N]; congr 1; ring
      have hP_bd : ‖(k : ℂ) * P_x (x_big T) δ s‖ ≤ (4 * k * A₀ * L_2 T) / 4 := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hk]
        nlinarith only [hk, hP]
      have hQ_bd : ‖(k : ℂ) * Q_gt‖ ≤ (4 * k * A₀ * L_2 T) / 4 := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hk]
        nlinarith only [hk, hQ]
      have hEP := exp_two_re_le_four_norm_truncExp_sq hV1 hP_bd
      have hEQ := exp_two_re_le_four_norm_truncExp_sq hV1 hQ_bd
      rw [← hN_eq] at hEP hEQ
      have hreP : 2 * ((k : ℂ) * P_x (x_big T) δ s).re = 2 * k * (P_x (x_big T) δ s).re := by
        rw [Complex.re_ofReal_mul]; ring
      have hreQ : 2 * ((k : ℂ) * Q_gt).re = 2 * k * Q_gt.re := by
        rw [Complex.re_ofReal_mul]; ring
      rw [hreP] at hEP; rw [hreQ] at hEQ
      have hmain : Real.exp (2 * k * min (W_delta δ t) (A₀ * L_2 T)) ≤
          (16 * Real.exp (2 * k * (C_big + 6 * (M₀ : ℝ)))) *
            ‖truncExp N ((k : ℂ) * P_x (x_big T) δ s) * truncExp N ((k : ℂ) * Q_gt)‖ ^ 2 := by
        calc Real.exp (2 * k * min (W_delta δ t) (A₀ * L_2 T))
            ≤ Real.exp (2 * k * W_delta δ t) :=
              Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity))
          _ ≤ Real.exp (2 * k * ((P_x (x_big T) δ s).re + Q_gt.re + (C_big + 6 * (M₀ : ℝ)))) :=
              Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hW_bd (by positivity))
          _ = Real.exp (2 * k * (C_big + 6 * (M₀ : ℝ))) *
                (Real.exp (2 * k * (P_x (x_big T) δ s).re) * Real.exp (2 * k * Q_gt.re)) := by
              rw [show 2 * k * ((P_x (x_big T) δ s).re + Q_gt.re + (C_big + 6 * (M₀ : ℝ))) =
                2 * k * (C_big + 6 * (M₀ : ℝ)) + (2 * k * (P_x (x_big T) δ s).re + 2 * k * Q_gt.re) by ring,
                Real.exp_add, Real.exp_add]
          _ ≤ Real.exp (2 * k * (C_big + 6 * (M₀ : ℝ))) *
                ((4 * ‖truncExp N ((k : ℂ) * P_x (x_big T) δ s)‖ ^ 2) *
                 (4 * ‖truncExp N ((k : ℂ) * Q_gt)‖ ^ 2)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul hEP hEQ (Real.exp_pos _).le (by positivity)) (Real.exp_pos _).le
          _ = (16 * Real.exp (2 * k * (C_big + 6 * (M₀ : ℝ)))) *
                ‖truncExp N ((k : ℂ) * P_x (x_big T) δ s) * truncExp N ((k : ℂ) * Q_gt)‖ ^ 2 := by
              rw [norm_mul, mul_pow]; ring
      linarith

/-- Moment ratio decay at `q = ⌊4 * k * A₀ * L_2 T⌋₊`:
for `A₀ ≥ max (60 * (k + 1)) (1 / k)` and `0 ≤ σsq ≤ 2 * L_2 T`:
`(exp (2 k A₀ L_2 T) / (A₀ L_2 T)^{2q}) * q! * σsq^q ≤ 1`. -/
lemma general_k_tail_ratio_le_one {k A₀ T σsq : ℝ} (hk : 0 < k)
    (hA₀_k : 60 * (k + 1) ≤ A₀) (hA₀_inv : 1 / k ≤ A₀)
    (hT : Real.exp (Real.exp (Real.exp 200)) ≤ T) (hσ0 : 0 ≤ σsq) (hσ : σsq ≤ 2 * L_2 T) :
    let q := ⌊4 * k * A₀ * L_2 T⌋₊
    (Real.exp (2 * k * A₀ * L_2 T) / (A₀ * L_2 T) ^ (2 * q)) * ((Nat.factorial q : ℝ) * σsq ^ q) ≤ 1 := by
  intro q
  obtain ⟨_, _, hL2_pos, _, hL2_huge, _, _, _, _, _, _, _⟩ := large_lambda_tower_L3 hT
  have hA₀_pos : 0 < A₀ := by linarith
  have hkA₀ : 1 ≤ k * A₀ := by
    have := mul_le_mul_of_nonneg_left hA₀_inv hk.le; rwa [mul_one_div_cancel hk.ne'] at this
  have hq_le : (q : ℝ) ≤ 4 * k * A₀ * L_2 T := Nat.floor_le (by positivity)
  have hq_ge : 2 * k * A₀ * L_2 T ≤ (q : ℝ) := by
    have h1 : 4 * k * A₀ * L_2 T - 1 ≤ (q : ℝ) := by linarith [Nat.lt_floor_add_one (4 * k * A₀ * L_2 T)]
    nlinarith only [h1, hkA₀, hL2_huge]
  have hfac : (Nat.factorial q : ℝ) ≤ (q : ℝ) ^ q := by exact_mod_cast Nat.factorial_le_pow q
  have hbase : (q : ℝ) * σsq / (A₀ * L_2 T) ^ 2 ≤ 1 / 3 := by
    rw [div_le_iff₀ (by positivity)]
    have h1 : (q : ℝ) * σsq ≤ (4 * k * A₀ * L_2 T) * (2 * L_2 T) := mul_le_mul hq_le hσ hσ0 (by positivity)
    have h2 : 8 * k ≤ (1 / 3 : ℝ) * A₀ := by linarith
    have h3 : (8 * k) * (A₀ * (L_2 T) ^ 2) ≤ ((1 / 3 : ℝ) * A₀) * (A₀ * (L_2 T) ^ 2) :=
      mul_le_mul_of_nonneg_right h2 (by positivity)
    nlinarith only [h1, h3]
  have hpow_eq : ((q : ℝ) ^ q * σsq ^ q) / (A₀ * L_2 T) ^ (2 * q) = ((q : ℝ) * σsq / (A₀ * L_2 T) ^ 2) ^ q := by
    rw [← mul_pow, pow_mul, ← div_pow]
  have h3_le : (1 / 3 : ℝ) ≤ Real.exp (-1) := by
    rw [Real.exp_neg, one_div, inv_le_inv₀ (by norm_num) (Real.exp_pos 1)]
    linarith [Real.exp_one_lt_d9]
  calc (Real.exp (2 * k * A₀ * L_2 T) / (A₀ * L_2 T) ^ (2 * q)) * ((Nat.factorial q : ℝ) * σsq ^ q)
      ≤ Real.exp (2 * k * A₀ * L_2 T) * (((q : ℝ) ^ q * σsq ^ q) / (A₀ * L_2 T) ^ (2 * q)) := by
        rw [div_mul_eq_mul_div, mul_div_assoc]
        exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right hfac (pow_nonneg hσ0 q)) (by positivity)) (Real.exp_pos _).le
    _ = Real.exp (2 * k * A₀ * L_2 T) * ((q : ℝ) * σsq / (A₀ * L_2 T) ^ 2) ^ q := by rw [hpow_eq]
    _ ≤ Real.exp (2 * k * A₀ * L_2 T) * (Real.exp (-1)) ^ q :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (hbase.trans h3_le) q) (Real.exp_pos _).le
    _ = Real.exp (2 * k * A₀ * L_2 T - (q : ℝ)) := by rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring
    _ ≤ Real.exp 0 := Real.exp_le_exp.mpr (by linarith only [hq_ge])
    _ = 1 := Real.exp_zero

/-! ## 2. General-`k` Discrete RH Bulk Theorem (`E_disc`) -/

private lemma bulk_len_bounds {k A₀ T : ℝ} {B₁ q : ℕ} (hk : 0 < k) (hA₀_pos : 0 < A₀)
    (hT200 : Real.exp (Real.exp (Real.exp 200)) ≤ T)
    (hL2_q : 16 * k * A₀ + 10 ≤ L_2 T)
    (hB1 : 1 ≤ B₁) (hB_le : (B₁ : ℝ) ≤ x_big T) (hq_le : (q : ℝ) ≤ 4 * k * A₀ * L_2 T) :
    ((B₁ ^ (2 * q) : ℕ) : ℝ) * (Real.log (((B₁ ^ (2 * q) : ℕ) : ℝ) * T)) ^ 2 ≤ T ∧
    ((B₁ ^ q : ℕ) : ℝ) * (Real.log (((B₁ ^ q : ℕ) : ℝ) * T)) ^ 2 ≤ T := by
  obtain ⟨hT_pos, hLT_pos, hL2_pos, _, hL2_huge, _, hL2_31, hlogx, _, _, _, _⟩ := large_lambda_tower_L3 hT200
  have hB2q_div : ((B₁ ^ (2 * q) : ℕ) : ℝ) ≤ T / (L_T T) ^ 4 := by
    have hpos : (0 : ℝ) < ((B₁ ^ (2 * q) : ℕ) : ℝ) := by exact_mod_cast pow_pos hB1 (2 * q)
    rw [le_div_iff₀ (pow_pos hLT_pos 4)]
    have hlog1 : Real.log ((B₁ ^ (2 * q) : ℕ) : ℝ) ≤ (1 / 2 : ℝ) * L_T T := by
      have hpow_le : ((B₁ ^ (2 * q) : ℕ) : ℝ) ≤ (x_big T) ^ (2 * q) := by
        push_cast; exact pow_le_pow_left₀ (Nat.cast_nonneg _) hB_le (2 * q)
      calc Real.log ((B₁ ^ (2 * q) : ℕ) : ℝ) ≤ Real.log ((x_big T) ^ (2 * q)) := Real.log_le_log hpos hpow_le
        _ = (2 * (q : ℝ)) * Real.log (x_big T) := by rw [Real.log_pow]; push_cast; ring
        _ ≤ (8 * k * A₀ * L_2 T) * (L_T T / (L_2 T) ^ 12) := by
            rw [hlogx]; exact mul_le_mul_of_nonneg_right (by linarith only [hq_le]) (by positivity)
        _ = (8 * k * A₀ / (L_2 T) ^ 11) * L_T T := by field_simp [hL2_pos.ne']
        _ ≤ (1 / 2 : ℝ) * L_T T := by
            refine mul_le_mul_of_nonneg_right ?_ hLT_pos.le
            rw [div_le_iff₀ (pow_pos hL2_pos 11)]
            have h2 : L_2 T ≤ (L_2 T) ^ 11 := by simpa using pow_le_pow_right₀ (by linarith only [hL2_huge] : (1 : ℝ) ≤ L_2 T) (by norm_num : 1 ≤ 11)
            linarith only [hL2_q, h2]
    have hlog2 : Real.log ((L_T T) ^ 4) ≤ (1 / 2 : ℝ) * L_T T := by
      rw [Real.log_pow]; change 4 * L_2 T ≤ (1 / 2 : ℝ) * L_T T
      have h2 : (L_2 T) ^ 2 ≤ (L_2 T) ^ 31 := pow_le_pow_right₀ (by linarith only [hL2_huge] : (1 : ℝ) ≤ L_2 T) (by norm_num : 2 ≤ 31)
      nlinarith only [hL2_huge, h2, hL2_31]
    have hsum_log : Real.log (((B₁ ^ (2 * q) : ℕ) : ℝ) * (L_T T) ^ 4) ≤ Real.log T := by
      rw [Real.log_mul hpos.ne' (pow_pos hLT_pos 4).ne']; unfold L_T at *; linarith only [hlog1, hlog2]
    have h3 := Real.exp_le_exp.mpr hsum_log
    rwa [Real.exp_log (mul_pos hpos (pow_pos hLT_pos 4)), Real.exp_log hT_pos] at h3
  have hT1 : (1 : ℝ) ≤ T := by linarith [hT200, Real.add_one_le_exp (Real.exp (Real.exp 200)), Real.exp_pos (Real.exp 200)]
  have hB2q_len : ((B₁ ^ (2 * q) : ℕ) : ℝ) * (Real.log (((B₁ ^ (2 * q) : ℕ) : ℝ) * T)) ^ 2 ≤ T := by
    have hLT4 : 4 ≤ L_T T := by
      have h2 : L_2 T ≤ (L_2 T) ^ 31 := by simpa using pow_le_pow_right₀ (by linarith only [hL2_huge] : (1 : ℝ) ≤ L_2 T) (by norm_num : 1 ≤ 31)
      linarith only [hL2_huge, h2, hL2_31]
    have hX1 : 1 ≤ B₁ ^ (2 * q) := one_le_pow₀ hB1
    have hX_pos : (0 : ℝ) < ((B₁ ^ (2 * q) : ℕ) : ℝ) := by exact_mod_cast hX1
    have hX_le_T : ((B₁ ^ (2 * q) : ℕ) : ℝ) ≤ T := hB2q_div.trans (div_le_self hT_pos.le (one_le_pow₀ (by linarith only [hLT4])))
    have hlogXT : Real.log (((B₁ ^ (2 * q) : ℕ) : ℝ) * T) ≤ 2 * L_T T := by
      rw [Real.log_mul hX_pos.ne' hT_pos.ne']
      have := Real.log_le_log hX_pos hX_le_T; unfold L_T at *; linarith only [this]
    have hsq : (Real.log (((B₁ ^ (2 * q) : ℕ) : ℝ) * T)) ^ 2 ≤ 4 * (L_T T) ^ 2 := by
      have hnn : 0 ≤ Real.log (((B₁ ^ (2 * q) : ℕ) : ℝ) * T) :=
        Real.log_nonneg (by nlinarith only [show (1 : ℝ) ≤ ((B₁ ^ (2 * q) : ℕ) : ℝ) by exact_mod_cast hX1, hT1])
      have := pow_le_pow_left₀ hnn hlogXT 2; linarith only [this]
    calc ((B₁ ^ (2 * q) : ℕ) : ℝ) * (Real.log (((B₁ ^ (2 * q) : ℕ) : ℝ) * T)) ^ 2
        ≤ (T / (L_T T) ^ 4) * (4 * (L_T T) ^ 2) := mul_le_mul hB2q_div hsq (sq_nonneg _) (by positivity)
      _ = T * (4 / (L_T T) ^ 2) := by field_simp [hLT_pos.ne']
      _ ≤ T * 1 := mul_le_mul_of_nonneg_left ((div_le_one (by positivity)).mpr (by nlinarith only [hLT4])) hT_pos.le
      _ = T := mul_one T
  have hBq_len : ((B₁ ^ q : ℕ) : ℝ) * (Real.log (((B₁ ^ q : ℕ) : ℝ) * T)) ^ 2 ≤ T := by
    have hle : B₁ ^ q ≤ B₁ ^ (2 * q) := Nat.pow_le_pow_right hB1 (by omega)
    have hleR : ((B₁ ^ q : ℕ) : ℝ) ≤ ((B₁ ^ (2 * q) : ℕ) : ℝ) := by exact_mod_cast hle
    have hlog_le : Real.log (((B₁ ^ q : ℕ) : ℝ) * T) ≤ Real.log (((B₁ ^ (2 * q) : ℕ) : ℝ) * T) :=
      Real.log_le_log (by positivity) (mul_le_mul_of_nonneg_right hleR hT_pos.le)
    have hlog_nn : 0 ≤ Real.log (((B₁ ^ q : ℕ) : ℝ) * T) :=
      Real.log_nonneg (by nlinarith only [show (1 : ℝ) ≤ ((B₁ ^ q : ℕ) : ℝ) by exact_mod_cast one_le_pow₀ hB1, hT1])
    exact (mul_le_mul hleR (pow_le_pow_left₀ hlog_nn hlog_le 2) (sq_nonneg _) (Nat.cast_nonneg _)).trans hB2q_len
  exact ⟨hB2q_len, hBq_len⟩

/-- **General-`k` Discrete RH Bulk Bound at Cutoff `A₀ * L_2 T`:**
For any `k > 0` and `A₀ ≥ max (60 * (k + 1)) (1 / k)`, there exist `C_bulk > 0` and
`T_bulk ≥ exp (exp (exp 200))` such that under `RiemannHypothesis`, for all `T ≥ T_bulk`
and `(L_2 T)^13 / L_T T ≤ δ ≤ 1/2`:
`E_disc T (fun t => Real.exp (2 * k * min (W_delta δ t) (A₀ * L_2 T))) ≤ C_bulk * δ ^ (-(k ^ 2))`. -/
theorem general_k_bulk_disc {k A₀ : ℝ} (hk : 0 < k)
    (hA₀_k : 60 * (k + 1) ≤ A₀) (hA₀_inv : 1 / k ≤ A₀) :
    ∃ C_bulk T_bulk : ℝ, 0 < C_bulk ∧ Real.exp (Real.exp (Real.exp 200)) ≤ T_bulk ∧
      (RiemannHypothesis → ∀ {T δ : ℝ}, T_bulk ≤ T →
        (L_2 T) ^ 13 / L_T T ≤ δ → δ ≤ 1 / 2 →
        E_disc T (fun t => Real.exp (2 * k * min (W_delta δ t) (A₀ * L_2 T))) ≤
          C_bulk * δ ^ (-(k ^ 2))) := by
  obtain ⟨C_big, hCbig, hWbig⟩ := W_delta_le_x_big
  obtain ⟨C_d1, T_d1, hCd1, _, hdisc1⟩ := bfh_lemma24_disc_moment
  obtain ⟨C_d2, T_d2, hCd2, _, hdisc2⟩ := bfh_lemma24_sq_disc_moment
  have hkA₀ : 1 ≤ k * A₀ := by
    have := mul_le_mul_of_nonneg_left hA₀_inv hk.le; rwa [mul_one_div_cancel hk.ne'] at this
  have hCN1 : 1 ≤ 8 * k * A₀ := by linarith
  obtain ⟨C_hd, T_hd, hChd, hThd, hhd⟩ := general_k_hol_tilt_disc hk hCN1
  set M₀ : ℕ := holTiltCutoff k
  set L2_q : ℝ := 16 * k * A₀ + 10
  set T_bulk : ℝ := max (max T_hd (max T_d1 T_d2)) (Real.exp (Real.exp L2_q))
  set C_bulk : ℝ := C_d1 + C_d2 + 16 * Real.exp (2 * k * (C_big + 6 * (M₀ : ℝ))) * C_hd
  refine ⟨C_bulk, T_bulk, by positivity, hThd.trans ((le_max_left _ _).trans (le_max_left _ _)),
    fun hRH {T δ} hT hδ_lb hδ_ub => ?_⟩
  have hThd_T : T_hd ≤ T := ((le_max_left _ _).trans (le_max_left _ _)).trans hT
  have hT200 : Real.exp (Real.exp (Real.exp 200)) ≤ T := hThd.trans hThd_T
  have hTd1 : T_d1 ≤ T := (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans hT
  have hTd2 : T_d2 ≤ T := (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans hT
  have hT_L2 : Real.exp (Real.exp L2_q) ≤ T := (le_max_right _ _).trans hT
  obtain ⟨hT_pos, hLT_pos, hL2_pos, _, hL2_huge, _, hL2_31, hlogx, _, _, hx2, _⟩ := large_lambda_tower_L3 hT200
  obtain ⟨hδ_pos, _, _, _, hZ1, hLδ_le, _⟩ := large_lambda_Z_and_err_le hT200 hδ_lb hδ_ub ⟨le_rfl, by linarith⟩
  have hL2_q_le : L2_q ≤ L_2 T := by
    have h1 : Real.exp L2_q ≤ Real.log T := by
      rw [← Real.log_exp (Real.exp L2_q)]; exact Real.log_le_log (Real.exp_pos _) hT_L2
    unfold L_2; rw [← Real.log_exp L2_q]; exact Real.log_le_log (Real.exp_pos _) h1
  have hδ_rpow_ge1 : 1 ≤ δ ^ (-(k ^ 2)) := by
    rw [Real.rpow_neg hδ_pos.le, one_le_inv₀ (Real.rpow_pos_of_pos hδ_pos _)]
    exact Real.rpow_le_one hδ_pos.le (by linarith) (sq_nonneg k)
  set q := ⌊4 * k * A₀ * L_2 T⌋₊
  set N := ⌊8 * k * A₀ * L_2 T⌋₊
  set P₁ := primeSet (x_big T)
  set P₂ := primeIoc (M₀ : ℝ) (Real.sqrt (x_big T))
  set B₁ := ⌊x_big T⌋₊
  have hB1 : 1 ≤ B₁ := Nat.le_floor (by push_cast; linarith only [hx2])
  have hB1_2 : 2 ≤ B₁ := Nat.le_floor (by push_cast; exact hx2)
  have hq_pos : 1 ≤ q := Nat.le_floor (by push_cast; nlinarith only [hkA₀, hL2_huge])
  set Q_gt : ℝ → ℂ := fun t => ∑ p ∈ P₂, c_primeSq (x_big T) δ p *
    ((p ^ 2 : ℕ) : ℂ) ^ (-(((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I))
  set F1 : ℝ → ℝ := fun t => ‖P_x (x_big T) δ (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ (2 * q)
  set F2 : ℝ → ℝ := fun t => ‖Q_gt t‖ ^ (2 * q)
  set F3 : ℝ → ℝ := fun t => ‖truncExp N ((k : ℂ) * P_x (x_big T) δ (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)) *
    truncExp N ((k : ℂ) * Q_gt t)‖ ^ 2
  have hE_split : E_disc T (fun t => Real.exp (2 * k * min (W_delta δ t) (A₀ * L_2 T))) ≤
      (Real.exp (2 * k * A₀ * L_2 T) / (A₀ * L_2 T) ^ (2 * q)) * E_disc T F1 +
      (Real.exp (2 * k * A₀ * L_2 T) / (A₀ * L_2 T) ^ (2 * q)) * E_disc T F2 +
      (16 * Real.exp (2 * k * (C_big + 6 * (M₀ : ℝ)))) * E_disc T F3 := by
    unfold E_disc
    rw [mul_div_assoc', mul_div_assoc', mul_div_assoc', ← add_div, ← add_div,
      Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun ρ hρ => ?_) (Nat.cast_nonneg _)
    have hρ' := (Set.Finite.mem_toFinset (Zeta23.zerosIn_finite T (2 * T))).mp hρ
    have hht : ρ.im ∈ Set.Icc T (2 * T) := ⟨hρ'.2.1.le, hρ'.2.2⟩
    have hpt := exp_two_k_min_W_delta_pointwise_le hk hA₀_inv hT200 hδ_lb hδ_ub hht
      (hWbig hRH hT200 hδ_lb hδ_ub hht) q
    have hmul := mul_le_mul_of_nonneg_left hpt (Nat.cast_nonneg (Zeta23.zeroMult ρ))
    linarith
  have hA₀_pos : 0 < A₀ := by linarith only [hA₀_k, hk]
  obtain ⟨hB2q_len, hBq_len⟩ := bulk_len_bounds hk hA₀_pos hT200 hL2_q_le hB1
    (Nat.floor_le (by linarith only [hx2])) (Nat.floor_le (by positivity))
  have hP_bd : (Real.exp (2 * k * A₀ * L_2 T) / (A₀ * L_2 T) ^ (2 * q)) * E_disc T F1 ≤ C_d1 := by
    have h1 := hdisc1 hRH (primeSet_prime _) hB1 (fun p hp => (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2)
      (c_prime (x_big T) δ) hTd1 (hB1_2.trans (Nat.le_self_pow (by omega) B₁)) hBq_len
    have hvar : ∑ p ∈ P₁, ‖c_prime (x_big T) δ p‖ ^ 2 / (p : ℝ) ≤ 2 * L_2 T := by
      have hv := variance_x_big_le hT200 hδ_lb hδ_ub; linarith only [hv, hLδ_le, hL2_huge]
    have hrat := general_k_tail_ratio_le_one hk hA₀_k hA₀_inv hT200 (Finset.sum_nonneg fun _ _ => by positivity) hvar
    calc (Real.exp (2 * k * A₀ * L_2 T) / (A₀ * L_2 T) ^ (2 * q)) * E_disc T F1
        ≤ (Real.exp (2 * k * A₀ * L_2 T) / (A₀ * L_2 T) ^ (2 * q)) *
            (C_d1 * ((Nat.factorial q : ℝ) * (∑ p ∈ P₁, ‖c_prime (x_big T) δ p‖ ^ 2 / (p : ℝ)) ^ q)) :=
          mul_le_mul_of_nonneg_left (by rw [← mul_assoc]; exact h1) (by positivity)
      _ = C_d1 * ((Real.exp (2 * k * A₀ * L_2 T) / (A₀ * L_2 T) ^ (2 * q)) *
            ((Nat.factorial q : ℝ) * (∑ p ∈ P₁, ‖c_prime (x_big T) δ p‖ ^ 2 / (p : ℝ)) ^ q)) := by ring
      _ ≤ C_d1 * 1 := mul_le_mul_of_nonneg_left hrat hCd1.le
      _ = C_d1 := mul_one _
  have hQ_bd : (Real.exp (2 * k * A₀ * L_2 T) / (A₀ * L_2 T) ^ (2 * q)) * E_disc T F2 ≤ C_d2 := by
    have hP₂B : ∀ p ∈ P₂, p ≤ B₁ := fun p hp => by
      have hpsq : (p : ℝ) ≤ Real.sqrt (x_big T) :=
        le_trans (by exact_mod_cast (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).2) (Nat.floor_le (Real.sqrt_nonneg _))
      exact Nat.le_floor (hpsq.trans (by rw [Real.sqrt_le_left (by linarith)]; nlinarith))
    have h1 := hdisc2 hRH (primeIoc_prime _ _) hB1 hP₂B (c_primeSq (x_big T) δ)
      hTd2 (hB1_2.trans (Nat.le_self_pow (by omega) B₁)) hB2q_len
    have hvar : ∑ p ∈ P₂, ‖c_primeSq (x_big T) δ p‖ ^ 2 / ((p : ℝ) ^ 2) ≤ 2 * L_2 T := by
      have hM1 : 1 ≤ M₀ := by have := holTiltCutoff_ge_400 k; omega
      have hv := variance_Q_sq_gt_le hM1 hx2 hδ_pos hZ1
      have h36 : 36 / (M₀ : ℝ) ≤ 36 := div_le_self (by norm_num) (by exact_mod_cast hM1)
      linarith only [hv, h36, hL2_huge]
    have hrat := general_k_tail_ratio_le_one hk hA₀_k hA₀_inv hT200 (Finset.sum_nonneg fun _ _ => by positivity) hvar
    calc (Real.exp (2 * k * A₀ * L_2 T) / (A₀ * L_2 T) ^ (2 * q)) * E_disc T F2
        ≤ (Real.exp (2 * k * A₀ * L_2 T) / (A₀ * L_2 T) ^ (2 * q)) *
            (C_d2 * ((Nat.factorial q : ℝ) * (∑ p ∈ P₂, ‖c_primeSq (x_big T) δ p‖ ^ 2 / ((p : ℝ) ^ 2)) ^ q)) :=
          mul_le_mul_of_nonneg_left (by rw [← mul_assoc]; exact h1) (by positivity)
      _ = C_d2 * ((Real.exp (2 * k * A₀ * L_2 T) / (A₀ * L_2 T) ^ (2 * q)) *
            ((Nat.factorial q : ℝ) * (∑ p ∈ P₂, ‖c_primeSq (x_big T) δ p‖ ^ 2 / ((p : ℝ) ^ 2)) ^ q)) := by ring
      _ ≤ C_d2 * 1 := mul_le_mul_of_nonneg_left hrat hCd2.le
      _ = C_d2 := mul_one _
  have hH_bd : E_disc T F3 ≤ C_hd * δ ^ (-(k ^ 2)) := hhd hRH hThd_T hδ_lb hδ_ub
  have hPQ_rpow : C_d1 + C_d2 ≤ (C_d1 + C_d2) * δ ^ (-(k ^ 2)) := by nlinarith only [hδ_rpow_ge1, hCd1, hCd2]
  have hH_mul : (16 * Real.exp (2 * k * (C_big + 6 * (M₀ : ℝ)))) * E_disc T F3 ≤
      (16 * Real.exp (2 * k * (C_big + 6 * (M₀ : ℝ))) * C_hd) * δ ^ (-(k ^ 2)) := by
    have hm := mul_le_mul_of_nonneg_left hH_bd (by positivity : 0 ≤ 16 * Real.exp (2 * k * (C_big + 6 * (M₀ : ℝ))))
    linarith only [hm]
  dsimp only [C_bulk]
  linarith only [hE_split, hP_bd, hQ_bd, hPQ_rpow, hH_mul]

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Non-vacuity witness: `general_k_bulk_disc` instantiates cleanly at `k = 1, A₀ = 200`. -/
example : ∃ C_bulk T_bulk : ℝ, 0 < C_bulk ∧ Real.exp (Real.exp (Real.exp 200)) ≤ T_bulk := by
  obtain ⟨C_bulk, T_bulk, hC, hT, _⟩ := general_k_bulk_disc (k := 1) (A₀ := 200) one_pos (by norm_num) (by norm_num)
  exact ⟨C_bulk, T_bulk, hC, hT⟩

end MultiscaleBulk.B2Collapse
