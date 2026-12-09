/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import MicroWindow.LargeLambda.HolomorphicProdTilt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Paper B2-5 `B25B2Collapse` — General-`k` Local Holomorphic Tilt Factors (`GeneralKHoloTiltLocal`)

Generalizes `F141LargeLambda.HolomorphicProd{Diag,Shift,Tilt}` from `k = 1/2` to arbitrary
`k > 0` (100% pure Mathlib, `Bucket B = 0`, zero `sorry`, standard axioms):
1. `holTiltRadius k` & `holTiltCutoff k`: prime-square cutoff `M₀(k) = (20 * (⌈k⌉₊ + 1))²`
   ensuring `u_p / √p + v_p / p ≤ 1` for all `p > M₀(k)` when `u_p ≤ 12 k` and `v_p ≤ 6 k`.
2. `local_diag_factor_k_le` & `local_shift_factor_k_le`: prime-local diagonal and shift
   majorants for arbitrary `k > 0` (consumed by `GeneralKHoloTilt`).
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

/-! ## 1. General-`k` Prime-Square Cutoff & Local Diagonal / Shift Factors -/

/-- Prime-square cutoff radius `R₀(k) = 20 * (⌈k⌉₊ + 1)`. -/
def holTiltRadius (k : ℝ) : ℕ := 20 * (Nat.ceil k + 1)

/-- Prime-square cutoff `M₀(k) = R₀(k)²`, guaranteeing `20 * (k + 1) < √p` for `p > M₀(k)`. -/
def holTiltCutoff (k : ℝ) : ℕ := (holTiltRadius k) ^ 2

lemma holTiltRadius_ge {k : ℝ} : 20 * (k + 1) ≤ (holTiltRadius k : ℝ) := by
  unfold holTiltRadius
  push_cast
  have h1 : k ≤ (Nat.ceil k : ℝ) := Nat.le_ceil k
  linarith

lemma holTiltCutoff_ge_400 (k : ℝ) : 400 ≤ holTiltCutoff k := by
  unfold holTiltCutoff holTiltRadius
  have h1 : 20 ≤ 20 * (Nat.ceil k + 1) := by omega
  nlinarith

private lemma sum_sq_le_sq_sum_k {ι : Type*} (s : Finset ι) (f : ι → ℝ) (hf : ∀ i ∈ s, 0 ≤ f i) :
    ∑ i ∈ s, (f i) ^ 2 ≤ (∑ i ∈ s, f i) ^ 2 := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, add_sq]
    have hfa := hf a (Finset.mem_insert_self a s)
    have hsum_nn : 0 ≤ ∑ i ∈ s, f i := Finset.sum_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hih := ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    nlinarith

/-- General-`k` local diagonal factor bound:
- If `p ≤ M₀(k)` (`v p = 0`): `≤ exp ((u p)² / p)`.
- If `p > M₀(k)` (`u p ≤ 12 k`, `v p ≤ 6 k`): `≤ exp ((u p)² / p + 4 (12 k + 1)^4 / p²)`. -/
lemma local_diag_factor_k_le {k : ℝ} (hk : 0 < k) {u v : ℕ → ℝ}
    (hu : ∀ p, 0 ≤ u p) (hv : ∀ p, 0 ≤ v p) {p : ℕ} (hp : Nat.Prime p) (E : ℕ)
    (hu_le : u p ≤ 12 * k)
    (hv_case : (p ≤ holTiltCutoff k ∧ v p = 0) ∨ (holTiltCutoff k < p ∧ v p ≤ 6 * k)) :
    ∑ e ∈ Finset.range (E + 1), (alphaCoeff u v p e) ^ 2 / (p : ℝ) ^ e ≤
      Real.exp ((u p) ^ 2 / (p : ℝ) +
        if holTiltCutoff k < p then 4 * (12 * k + 1) ^ 4 / ((p : ℝ) ^ 2) else 0) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  rcases hv_case with ⟨hpM, hv0⟩ | ⟨hpM, hv_le⟩
  · have hnot : ¬(holTiltCutoff k < p) := by omega
    simp only [hnot, ↓reduceIte, add_zero]
    have hterm : ∀ e ∈ Finset.range (E + 1),
        (alphaCoeff u v p e) ^ 2 / (p : ℝ) ^ e ≤ ((u p) ^ 2 / (p : ℝ)) ^ e / (Nat.factorial e : ℝ) := fun e _ => by
      have ha_eq : alphaCoeff u v p e = (u p) ^ e / (Nat.factorial e : ℝ) := by
        unfold alphaCoeff
        rw [Finset.sum_eq_single 0]
        · simp
        · intro j _ hj; simp [hv0, zero_pow hj]
        · intro h; exact absurd (Finset.mem_range.mpr (Nat.succ_pos _)) h
      rw [ha_eq, div_pow, div_pow, ← pow_mul, mul_comm e 2, pow_mul, div_div, div_div]
      have hfac : (Nat.factorial e : ℝ) ≤ (Nat.factorial e : ℝ) ^ 2 := by
        have h1 : (1 : ℝ) ≤ (Nat.factorial e : ℝ) := by exact_mod_cast Nat.factorial_pos e
        nlinarith
      exact div_le_div_of_nonneg_left (pow_nonneg (sq_nonneg _) e) (by positivity)
        (by nlinarith [pow_nonneg hp_pos.le e])
    exact (Finset.sum_le_sum hterm).trans (Real.sum_le_exp_of_nonneg (by positivity) (E + 1))
  · simp only [hpM, ↓reduceIte]
    set t : ℝ := 1 / Real.sqrt (p : ℝ)
    have ht_pos : 0 < t := by positivity
    have htsq : t ^ 2 = 1 / (p : ℝ) := by dsimp only [t]; rw [div_pow, one_pow, Real.sq_sqrt hp_pos.le]
    have hsqrt_gt : 20 * (k + 1) < Real.sqrt (p : ℝ) := by
      have h1 : (holTiltRadius k : ℝ) < Real.sqrt (p : ℝ) := by
        rw [Real.lt_sqrt (Nat.cast_nonneg _)]
        have : (holTiltRadius k) ^ 2 < p := hpM
        exact_mod_cast this
      linarith [holTiltRadius_ge (k := k)]
    have ht_le : t ≤ 1 / (20 * (k + 1)) :=
      one_div_le_one_div_of_le (by positivity) hsqrt_gt.le
    have hx_le1 : u p * t + v p * t ^ 2 ≤ 1 := by
      have h1 : u p * t ≤ 12 * k / (20 * (k + 1)) := by
        calc u p * t ≤ (12 * k) * (1 / (20 * (k + 1))) := mul_le_mul hu_le ht_le ht_pos.le (by positivity)
          _ = 12 * k / (20 * (k + 1)) := by ring
      have h1' : 12 * k / (20 * (k + 1)) ≤ 3 / 5 := by
        rw [div_le_iff₀ (by positivity)]; linarith
      have h2 : v p * t ^ 2 ≤ 6 * k / (20 * (k + 1)) := by
        have ht1 : t ≤ 1 := ht_le.trans ((div_le_one (by positivity)).mpr (by linarith))
        have htsq_le : t ^ 2 ≤ t := by nlinarith
        calc v p * t ^ 2 ≤ (6 * k) * t := mul_le_mul hv_le htsq_le (sq_nonneg t) (by positivity)
          _ ≤ (6 * k) * (1 / (20 * (k + 1))) := mul_le_mul_of_nonneg_left ht_le (by positivity)
          _ = 6 * k / (20 * (k + 1)) := by ring
      have h2' : 6 * k / (20 * (k + 1)) ≤ 3 / 10 := by
        rw [div_le_iff₀ (by positivity)]; linarith
      linarith
    have hx_le_lin : u p * t + v p * t ^ 2 ≤ (12 * k + 3 / 10) * t := by
      have hvt : v p * t ≤ 3 / 10 := by
        calc v p * t ≤ (6 * k) * (1 / (20 * (k + 1))) := mul_le_mul hv_le ht_le ht_pos.le (by positivity)
          _ = 6 * k / (20 * (k + 1)) := by ring
          _ ≤ 3 / 10 := by rw [div_le_iff₀ (by positivity)]; linarith
      nlinarith [hu p, ht_pos]
    have hsplit : ∑ e ∈ Finset.range (E + 1), (alphaCoeff u v p e) ^ 2 / (p : ℝ) ^ e ≤
        1 + (u p) ^ 2 / (p : ℝ) + ∑ e ∈ Finset.Ico 2 (E + 1), (alphaCoeff u v p e) ^ 2 / (p : ℝ) ^ e := by
      cases E with
      | zero => simp [alphaCoeff_zero]; positivity
      | succ E' =>
        cases E' with
        | zero => simp [Finset.sum_range_succ, alphaCoeff_zero, alphaCoeff_one]
        | succ E'' =>
          have hrc : Finset.range (E'' + 2 + 1) = insert 0 (insert 1 (Finset.Ico 2 (E'' + 2 + 1))) := by
            ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
          rw [hrc, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
          simp [alphaCoeff_zero, alphaCoeff_one, add_assoc]
    have htail_sum : ∑ e ∈ Finset.Ico 2 (E + 1), alphaCoeff u v p e * t ^ e ≤
        2 * (12 * k + 1) ^ 2 / (p : ℝ) := by
      have hfull := sum_alphaCoeff_mul_pow_le_exp hu hv p E ht_pos.le
      have hsub : ∑ e ∈ Finset.Ico 2 (E + 1), alphaCoeff u v p e * t ^ e ≤
          Real.exp (u p * t + v p * t ^ 2) - 1 - u p * t := by
        cases E with
        | zero => simp; linarith [Real.add_one_le_exp (u p * t + v p * t ^ 2), mul_nonneg (hv p) (sq_nonneg t)]
        | succ E' =>
          cases E' with
          | zero => simp; linarith [Real.add_one_le_exp (u p * t + v p * t ^ 2), mul_nonneg (hv p) (sq_nonneg t)]
          | succ E'' =>
            have hrc : Finset.range (E'' + 2 + 1) = insert 0 (insert 1 (Finset.Ico 2 (E'' + 2 + 1))) := by
              ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
            rw [hrc, Finset.sum_insert (by simp), Finset.sum_insert (by simp)] at hfull
            simp only [alphaCoeff_zero, pow_zero, mul_one, alphaCoeff_one, pow_one] at hfull
            linarith
      have hexp := exp_sub_one_sub_le_two_sq (add_nonneg (mul_nonneg (hu p) ht_pos.le) (mul_nonneg (hv p) (sq_nonneg t))) hx_le1
      have hsq : (u p * t + v p * t ^ 2) ^ 2 ≤ (12 * k + 3 / 10) ^ 2 * t ^ 2 := by
        have := pow_le_pow_left₀ (add_nonneg (mul_nonneg (hu p) ht_pos.le) (mul_nonneg (hv p) (sq_nonneg t))) hx_le_lin 2
        rwa [mul_pow] at this
      have hquad : 2 * (12 * k + 3 / 10) ^ 2 + 6 * k ≤ 2 * (12 * k + 1) ^ 2 := by nlinarith
      calc ∑ e ∈ Finset.Ico 2 (E + 1), alphaCoeff u v p e * t ^ e
          ≤ 2 * (u p * t + v p * t ^ 2) ^ 2 + v p * t ^ 2 := by linarith
        _ ≤ 2 * ((12 * k + 3 / 10) ^ 2 * t ^ 2) + (6 * k) * t ^ 2 :=
            add_le_add (mul_le_mul_of_nonneg_left hsq (by norm_num)) (mul_le_mul_of_nonneg_right hv_le (sq_nonneg t))
        _ = (2 * (12 * k + 3 / 10) ^ 2 + 6 * k) * t ^ 2 := by ring
        _ ≤ (2 * (12 * k + 1) ^ 2) * t ^ 2 := mul_le_mul_of_nonneg_right hquad (sq_nonneg t)
        _ = 2 * (12 * k + 1) ^ 2 / (p : ℝ) := by rw [htsq]; ring
    have htail_sq : ∑ e ∈ Finset.Ico 2 (E + 1), (alphaCoeff u v p e) ^ 2 / (p : ℝ) ^ e ≤
        4 * (12 * k + 1) ^ 4 / ((p : ℝ) ^ 2) := by
      have hrew : ∀ e ∈ Finset.Ico 2 (E + 1),
          (alphaCoeff u v p e) ^ 2 / (p : ℝ) ^ e = (alphaCoeff u v p e * t ^ e) ^ 2 := fun e _ => by
        dsimp only [t]
        rw [mul_pow, ← pow_mul, mul_comm e 2, pow_mul, div_pow, one_pow, Real.sq_sqrt hp_pos.le,
          one_div_pow, mul_one_div]
      rw [Finset.sum_congr rfl hrew]
      have h1 := sum_sq_le_sq_sum_k (Finset.Ico 2 (E + 1)) (fun e => alphaCoeff u v p e * t ^ e)
        fun e _ => mul_nonneg (alphaCoeff_nonneg hu hv p e) (pow_nonneg ht_pos.le e)
      have h2 := pow_le_pow_left₀ (Finset.sum_nonneg fun e _ => mul_nonneg (alphaCoeff_nonneg hu hv p e) (pow_nonneg ht_pos.le e))
        htail_sum 2
      have h3 : (2 * (12 * k + 1) ^ 2 / (p : ℝ)) ^ 2 = 4 * (12 * k + 1) ^ 4 / ((p : ℝ) ^ 2) := by ring
      linarith
    have hsum_le : 1 + (u p) ^ 2 / (p : ℝ) + ∑ e ∈ Finset.Ico 2 (E + 1), (alphaCoeff u v p e) ^ 2 / (p : ℝ) ^ e ≤
        1 + ((u p) ^ 2 / (p : ℝ) + 4 * (12 * k + 1) ^ 4 / ((p : ℝ) ^ 2)) := by linarith
    exact hsplit.trans (hsum_le.trans (by linarith [Real.add_one_le_exp ((u p) ^ 2 / (p : ℝ) + 4 * (12 * k + 1) ^ 4 / ((p : ℝ) ^ 2))]))

/-- General-`k` local prime-shift factor bound:
- If `p ≤ M₀(k)` (`v p = 0`): `≤ exp (24 * k)`.
- If `p > M₀(k)` (`u p ≤ 12 k`, `v p ≤ 6 k`): `≤ 12 k / p + 6 (12 k + 1)² / p^(3/2)`. -/
lemma local_shift_factor_k_le {k : ℝ} (hk : 0 < k) {u v : ℕ → ℝ}
    (hu : ∀ p, 0 ≤ u p) (hv : ∀ p, 0 ≤ v p) {p : ℕ} (hp : Nat.Prime p) (E : ℕ)
    (hu_le : u p ≤ 12 * k)
    (hv_case : (p ≤ holTiltCutoff k ∧ v p = 0) ∨ (holTiltCutoff k < p ∧ v p ≤ 6 * k)) :
    ∑ r ∈ Finset.Icc 1 E, ∑ e ∈ Finset.range (E + 1),
        alphaCoeff u v p (e + r) * alphaCoeff u v p e / (p : ℝ) ^ (e + r) ≤
      if holTiltCutoff k < p then
        12 * k / (p : ℝ) + 6 * (12 * k + 1) ^ 2 / (p : ℝ) ^ (3 / 2 : ℝ)
      else Real.exp (24 * k) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hp_ge1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.one_le
  set t : ℝ := 1 / Real.sqrt (p : ℝ)
  have ht_pos : 0 < t := by positivity
  have ht1 : t ≤ 1 := by
    dsimp only [t]; rw [div_le_one (Real.sqrt_pos.mpr hp_pos), Real.one_le_sqrt]; exact hp_ge1
  have htsq : t ^ 2 = 1 / (p : ℝ) := by dsimp only [t]; rw [div_pow, one_pow, Real.sq_sqrt hp_pos.le]
  have hpow_ge : ∀ r e : ℕ, 1 ≤ r → 1 / (p : ℝ) ^ (e + r) ≤ t * t ^ (e + r) * t ^ e := fun r e hr => by
    have h1 : t * t ^ (e + r) * t ^ e = t ^ (2 * e + r + 1) := by
      rw [← pow_succ', ← pow_add]; congr 1; omega
    have h2 : 1 / (p : ℝ) ^ (e + r) = t ^ (2 * (e + r)) := by
      dsimp only [t]; rw [pow_mul, div_pow, one_pow, Real.sq_sqrt hp_pos.le, one_div_pow]
    rw [h1, h2]
    exact pow_le_pow_of_le_one ht_pos.le ht1 (by omega)
  rcases hv_case with ⟨hpM, hv0⟩ | ⟨hpM, hv_le⟩
  · have hnot : ¬(holTiltCutoff k < p) := by omega
    simp only [hnot, ↓reduceIte]
    have hterm : ∀ r ∈ Finset.Icc 1 E, ∀ e ∈ Finset.range (E + 1),
        alphaCoeff u v p (e + r) * alphaCoeff u v p e / (p : ℝ) ^ (e + r) ≤
          (alphaCoeff u v p (e + r) * t ^ (e + r)) * (alphaCoeff u v p e * t ^ e) := fun r hr e _ => by
      have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
      have h1 : 1 / (p : ℝ) ^ (e + r) ≤ t ^ (e + r) * t ^ e := by
        have h := hpow_ge r e hr1
        have h2 : t * t ^ (e + r) * t ^ e ≤ 1 * t ^ (e + r) * t ^ e :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ht1 (pow_nonneg ht_pos.le _)) (pow_nonneg ht_pos.le _)
        linarith
      rw [div_eq_mul_one_div]
      calc alphaCoeff u v p (e + r) * alphaCoeff u v p e * (1 / (p : ℝ) ^ (e + r))
          ≤ alphaCoeff u v p (e + r) * alphaCoeff u v p e * (t ^ (e + r) * t ^ e) :=
            mul_le_mul_of_nonneg_left h1 (mul_nonneg (alphaCoeff_nonneg hu hv p _) (alphaCoeff_nonneg hu hv p _))
        _ = (alphaCoeff u v p (e + r) * t ^ (e + r)) * (alphaCoeff u v p e * t ^ e) := by ring
    have hsum1 : ∑ r ∈ Finset.Icc 1 E, ∑ e ∈ Finset.range (E + 1),
        alphaCoeff u v p (e + r) * alphaCoeff u v p e / (p : ℝ) ^ (e + r) ≤
        (∑ s ∈ Finset.range (2 * E + 1), alphaCoeff u v p s * t ^ s) *
          (∑ e ∈ Finset.range (E + 1), alphaCoeff u v p e * t ^ e) := by
      calc _ ≤ ∑ r ∈ Finset.Icc 1 E, ∑ e ∈ Finset.range (E + 1),
              (alphaCoeff u v p (e + r) * t ^ (e + r)) * (alphaCoeff u v p e * t ^ e) :=
            Finset.sum_le_sum fun r hr => Finset.sum_le_sum fun e he => hterm r hr e he
        _ = ∑ e ∈ Finset.range (E + 1), (alphaCoeff u v p e * t ^ e) *
              (∑ r ∈ Finset.Icc 1 E, alphaCoeff u v p (e + r) * t ^ (e + r)) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun e _ => ?_
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun r _ => by ring
        _ ≤ ∑ e ∈ Finset.range (E + 1), (alphaCoeff u v p e * t ^ e) *
              (∑ s ∈ Finset.range (2 * E + 1), alphaCoeff u v p s * t ^ s) := by
            refine Finset.sum_le_sum fun e he => mul_le_mul_of_nonneg_left ?_ (mul_nonneg (alphaCoeff_nonneg hu hv p e) (by positivity))
            have heE : e ≤ E := Nat.lt_succ_iff.mp (Finset.mem_range.mp he)
            have hmaps : ∀ r ∈ Finset.Icc 1 E, e + r ∈ Finset.range (2 * E + 1) := fun r hr =>
              Finset.mem_range.mpr (by have := (Finset.mem_Icc.mp hr).2; omega)
            have hinj : Set.InjOn (fun r => e + r) (Finset.Icc 1 E : Set ℕ) := fun _ _ _ _ h => Nat.add_left_cancel h
            calc ∑ r ∈ Finset.Icc 1 E, alphaCoeff u v p (e + r) * t ^ (e + r)
                = ∑ s ∈ (Finset.Icc 1 E).image (fun r => e + r), alphaCoeff u v p s * t ^ s := by
                  rw [Finset.sum_image (f := fun s => alphaCoeff u v p s * t ^ s) (fun x hx y hy h => hinj hx hy h)]
              _ ≤ ∑ s ∈ Finset.range (2 * E + 1), alphaCoeff u v p s * t ^ s :=
                  Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hmaps)
                    fun s _ _ => mul_nonneg (alphaCoeff_nonneg hu hv p s) (by positivity)
        _ = _ := by rw [← Finset.sum_mul, mul_comm]
    have he1 := sum_alphaCoeff_mul_pow_le_exp hu hv p (2 * E) ht_pos.le
    have he2 := sum_alphaCoeff_mul_pow_le_exp hu hv p E ht_pos.le
    have hut : u p * t + v p * t ^ 2 ≤ 12 * k := by rw [hv0, zero_mul, add_zero]; nlinarith [hu p, ht_pos]
    calc _ ≤ Real.exp (u p * t + v p * t ^ 2) * Real.exp (u p * t + v p * t ^ 2) :=
          hsum1.trans (mul_le_mul he1 he2 (Finset.sum_nonneg fun _ _ => mul_nonneg (alphaCoeff_nonneg hu hv p _) (by positivity)) (Real.exp_pos _).le)
      _ = Real.exp (2 * (u p * t + v p * t ^ 2)) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp (24 * k) := Real.exp_le_exp.mpr (by linarith)
  · simp only [hpM, ↓reduceIte]
    have hsqrt_gt : 20 * (k + 1) < Real.sqrt (p : ℝ) := by
      have h1 : (holTiltRadius k : ℝ) < Real.sqrt (p : ℝ) := by
        rw [Real.lt_sqrt (Nat.cast_nonneg _)]; exact_mod_cast hpM
      linarith [holTiltRadius_ge (k := k)]
    have ht_le : t ≤ 1 / (20 * (k + 1)) := one_div_le_one_div_of_le (by positivity) hsqrt_gt.le
    have hx_le1 : u p * t + v p * t ^ 2 ≤ 1 := by
      have h1 : u p * t ≤ 12 * k / (20 * (k + 1)) := by
        calc u p * t ≤ (12 * k) * (1 / (20 * (k + 1))) := mul_le_mul hu_le ht_le ht_pos.le (by positivity)
          _ = 12 * k / (20 * (k + 1)) := by ring
      have h1' : 12 * k / (20 * (k + 1)) ≤ 3 / 5 := by rw [div_le_iff₀ (by positivity)]; linarith
      have h2 : v p * t ^ 2 ≤ 6 * k / (20 * (k + 1)) := by
        have htsq_le : t ^ 2 ≤ t := by nlinarith
        calc v p * t ^ 2 ≤ (6 * k) * t := mul_le_mul hv_le htsq_le (sq_nonneg t) (by positivity)
          _ ≤ (6 * k) * (1 / (20 * (k + 1))) := mul_le_mul_of_nonneg_left ht_le (by positivity)
          _ = 6 * k / (20 * (k + 1)) := by ring
      have h2' : 6 * k / (20 * (k + 1)) ≤ 3 / 10 := by rw [div_le_iff₀ (by positivity)]; linarith
      linarith
    have hx_le_lin : u p * t + v p * t ^ 2 ≤ (12 * k + 3 / 10) * t := by
      have hvt : v p * t ≤ 3 / 10 := by
        calc v p * t ≤ (6 * k) * (1 / (20 * (k + 1))) := mul_le_mul hv_le ht_le ht_pos.le (by positivity)
          _ = 6 * k / (20 * (k + 1)) := by ring
          _ ≤ 3 / 10 := by rw [div_le_iff₀ (by positivity)]; linarith
      nlinarith [hu p, ht_pos]
    have hsplit : ∑ r ∈ Finset.Icc 1 E, ∑ e ∈ Finset.range (E + 1),
        alphaCoeff u v p (e + r) * alphaCoeff u v p e / (p : ℝ) ^ (e + r) ≤
        u p / (p : ℝ) +
          t * (∑ s ∈ Finset.Ico 2 (2 * E + 1), alphaCoeff u v p s * t ^ s) *
            (∑ e ∈ Finset.range (E + 1), alphaCoeff u v p e * t ^ e) := by
      rw [Finset.sum_comm]
      have hterm_ge2 : ∀ e ∈ Finset.range (E + 1), ∀ r ∈ Finset.Icc 1 E, 2 ≤ e + r →
          alphaCoeff u v p (e + r) * alphaCoeff u v p e / (p : ℝ) ^ (e + r) ≤
            t * (alphaCoeff u v p (e + r) * t ^ (e + r)) * (alphaCoeff u v p e * t ^ e) := fun e _ r hr _ => by
        rw [div_eq_mul_one_div]
        calc alphaCoeff u v p (e + r) * alphaCoeff u v p e * (1 / (p : ℝ) ^ (e + r))
            ≤ alphaCoeff u v p (e + r) * alphaCoeff u v p e * (t * t ^ (e + r) * t ^ e) :=
              mul_le_mul_of_nonneg_left (hpow_ge r e (Finset.mem_Icc.mp hr).1)
                (mul_nonneg (alphaCoeff_nonneg hu hv p _) (alphaCoeff_nonneg hu hv p _))
          _ = t * (alphaCoeff u v p (e + r) * t ^ (e + r)) * (alphaCoeff u v p e * t ^ e) := by ring
      have he0_split : ∑ r ∈ Finset.Icc 1 E, alphaCoeff u v p (0 + r) * alphaCoeff u v p 0 / (p : ℝ) ^ (0 + r) ≤
          u p / (p : ℝ) + t * (alphaCoeff u v p 0 * t ^ 0) *
            ∑ s ∈ Finset.Ico 2 (2 * E + 1), alphaCoeff u v p s * t ^ s := by
        cases E with
        | zero => simp; exact div_nonneg (hu p) hp_pos.le
        | succ E' =>
          have hIcc : Finset.Icc 1 (E' + 1) = insert 1 (Finset.Icc 2 (E' + 1)) := by
            ext r; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          rw [hIcc, Finset.sum_insert (by simp)]
          simp only [zero_add, alphaCoeff_one, alphaCoeff_zero, mul_one, pow_one, pow_zero]
          refine add_le_add le_rfl ?_
          have hmaps : ∀ r ∈ Finset.Icc 2 (E' + 1), r ∈ Finset.Ico 2 (2 * (E' + 1) + 1) := fun r hr =>
            Finset.mem_Ico.mpr ⟨(Finset.mem_Icc.mp hr).1, by have := (Finset.mem_Icc.mp hr).2; omega⟩
          calc ∑ r ∈ Finset.Icc 2 (E' + 1), alphaCoeff u v p r / (p : ℝ) ^ r
              ≤ ∑ r ∈ Finset.Icc 2 (E' + 1), t * (alphaCoeff u v p r * t ^ r) := by
                refine Finset.sum_le_sum fun r hr => ?_
                have h := hterm_ge2 0 (Finset.mem_range.mpr (Nat.succ_pos _)) r
                  (Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hr).1; omega, (Finset.mem_Icc.mp hr).2⟩)
                  (by have := (Finset.mem_Icc.mp hr).1; omega)
                simpa [alphaCoeff_zero] using h
            _ = t * ∑ r ∈ Finset.Icc 2 (E' + 1), alphaCoeff u v p r * t ^ r := (Finset.mul_sum _ _ _).symm
            _ ≤ t * ∑ s ∈ Finset.Ico 2 (2 * (E' + 1) + 1), alphaCoeff u v p s * t ^ s :=
                mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg hmaps
                  fun _ _ _ => mul_nonneg (alphaCoeff_nonneg hu hv p _) (by positivity)) ht_pos.le
      have he_pos : ∀ e ∈ Finset.Ico 1 (E + 1),
          ∑ r ∈ Finset.Icc 1 E, alphaCoeff u v p (e + r) * alphaCoeff u v p e / (p : ℝ) ^ (e + r) ≤
            t * (alphaCoeff u v p e * t ^ e) *
              ∑ s ∈ Finset.Ico 2 (2 * E + 1), alphaCoeff u v p s * t ^ s := fun e he => by
        have he1 : 1 ≤ e := (Finset.mem_Ico.mp he).1
        have heE : e ≤ E := Nat.lt_succ_iff.mp (Finset.mem_Ico.mp he).2
        have hmaps : ∀ r ∈ Finset.Icc 1 E, e + r ∈ Finset.Ico 2 (2 * E + 1) := fun r hr =>
          Finset.mem_Ico.mpr ⟨by have := (Finset.mem_Icc.mp hr).1; omega, by have := (Finset.mem_Icc.mp hr).2; omega⟩
        have hinj : Set.InjOn (fun r => e + r) (Finset.Icc 1 E : Set ℕ) := fun _ _ _ _ h => Nat.add_left_cancel h
        calc ∑ r ∈ Finset.Icc 1 E, alphaCoeff u v p (e + r) * alphaCoeff u v p e / (p : ℝ) ^ (e + r)
            ≤ ∑ r ∈ Finset.Icc 1 E, t * (alphaCoeff u v p (e + r) * t ^ (e + r)) * (alphaCoeff u v p e * t ^ e) :=
              Finset.sum_le_sum fun r hr => hterm_ge2 e (Finset.mem_range.mpr (by omega)) r hr
                (by have := (Finset.mem_Icc.mp hr).1; omega)
          _ = t * (alphaCoeff u v p e * t ^ e) * ∑ r ∈ Finset.Icc 1 E, alphaCoeff u v p (e + r) * t ^ (e + r) := by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun r _ => by ring
          _ = t * (alphaCoeff u v p e * t ^ e) * ∑ s ∈ (Finset.Icc 1 E).image (fun r => e + r), alphaCoeff u v p s * t ^ s := by
              rw [Finset.sum_image (f := fun s => alphaCoeff u v p s * t ^ s) (fun x hx y hy h => hinj hx hy h)]
          _ ≤ t * (alphaCoeff u v p e * t ^ e) * ∑ s ∈ Finset.Ico 2 (2 * E + 1), alphaCoeff u v p s * t ^ s :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hmaps)
                fun _ _ _ => mul_nonneg (alphaCoeff_nonneg hu hv p _) (by positivity))
                (mul_nonneg ht_pos.le (mul_nonneg (alphaCoeff_nonneg hu hv p e) (by positivity)))
      have hrc : Finset.range (E + 1) = insert 0 (Finset.Ico 1 (E + 1)) := by
        ext e; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
      rw [hrc, Finset.sum_insert (by simp)]
      have hsum_pos := Finset.sum_le_sum he_pos
      have hcomb : (t * (alphaCoeff u v p 0 * t ^ 0) * ∑ s ∈ Finset.Ico 2 (2 * E + 1), alphaCoeff u v p s * t ^ s) +
          ∑ e ∈ Finset.Ico 1 (E + 1), t * (alphaCoeff u v p e * t ^ e) *
            ∑ s ∈ Finset.Ico 2 (2 * E + 1), alphaCoeff u v p s * t ^ s =
          t * (∑ s ∈ Finset.Ico 2 (2 * E + 1), alphaCoeff u v p s * t ^ s) *
            ∑ e ∈ insert 0 (Finset.Ico 1 (E + 1)), alphaCoeff u v p e * t ^ e := by
        rw [Finset.sum_insert (by simp), ← Finset.sum_mul, ← Finset.mul_sum]; ring
      linarith
    have htail_2E : ∑ s ∈ Finset.Ico 2 (2 * E + 1), alphaCoeff u v p s * t ^ s ≤
        2 * (12 * k + 1) ^ 2 / (p : ℝ) := by
      have hfull := sum_alphaCoeff_mul_pow_le_exp hu hv p (2 * E) ht_pos.le
      have hsub : ∑ s ∈ Finset.Ico 2 (2 * E + 1), alphaCoeff u v p s * t ^ s ≤
          Real.exp (u p * t + v p * t ^ 2) - 1 - u p * t := by
        cases E with
        | zero => simp; linarith [Real.add_one_le_exp (u p * t + v p * t ^ 2), mul_nonneg (hv p) (sq_nonneg t)]
        | succ E' =>
          have hrc : Finset.range (2 * (E' + 1) + 1) = insert 0 (insert 1 (Finset.Ico 2 (2 * (E' + 1) + 1))) := by
            ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
          rw [hrc, Finset.sum_insert (by simp), Finset.sum_insert (by simp)] at hfull
          simp only [alphaCoeff_zero, pow_zero, mul_one, alphaCoeff_one, pow_one] at hfull
          linarith
      have hexp := exp_sub_one_sub_le_two_sq (add_nonneg (mul_nonneg (hu p) ht_pos.le) (mul_nonneg (hv p) (sq_nonneg t))) hx_le1
      have hsq : (u p * t + v p * t ^ 2) ^ 2 ≤ (12 * k + 3 / 10) ^ 2 * t ^ 2 := by
        have := pow_le_pow_left₀ (add_nonneg (mul_nonneg (hu p) ht_pos.le) (mul_nonneg (hv p) (sq_nonneg t))) hx_le_lin 2
        rwa [mul_pow] at this
      have hquad : 2 * (12 * k + 3 / 10) ^ 2 + 6 * k ≤ 2 * (12 * k + 1) ^ 2 := by nlinarith
      calc _ ≤ 2 * (u p * t + v p * t ^ 2) ^ 2 + v p * t ^ 2 := by linarith
        _ ≤ 2 * ((12 * k + 3 / 10) ^ 2 * t ^ 2) + (6 * k) * t ^ 2 :=
            add_le_add (mul_le_mul_of_nonneg_left hsq (by norm_num)) (mul_le_mul_of_nonneg_right hv_le (sq_nonneg t))
        _ = (2 * (12 * k + 3 / 10) ^ 2 + 6 * k) * t ^ 2 := by ring
        _ ≤ (2 * (12 * k + 1) ^ 2) * t ^ 2 := mul_le_mul_of_nonneg_right hquad (sq_nonneg t)
        _ = 2 * (12 * k + 1) ^ 2 / (p : ℝ) := by rw [htsq]; ring
    have he_bd : ∑ e ∈ Finset.range (E + 1), alphaCoeff u v p e * t ^ e ≤ 3 :=
      (sum_alphaCoeff_mul_pow_le_exp hu hv p E ht_pos.le).trans
        ((Real.exp_le_exp.mpr hx_le1).trans (by linarith [Real.exp_one_lt_d9]))
    have hp32 : t / (p : ℝ) = 1 / (p : ℝ) ^ (3 / 2 : ℝ) := by
      dsimp only [t]; rw [div_div, Real.sqrt_eq_rpow]
      have : (p : ℝ) ^ (1 / 2 : ℝ) * (p : ℝ) = (p : ℝ) ^ (3 / 2 : ℝ) := by
        conv_lhs => arg 2; rw [← Real.rpow_one (p : ℝ)]
        rw [← Real.rpow_add hp_pos]; norm_num
      rw [this]
    have hprod_le : t * (∑ s ∈ Finset.Ico 2 (2 * E + 1), alphaCoeff u v p s * t ^ s) *
        (∑ e ∈ Finset.range (E + 1), alphaCoeff u v p e * t ^ e) ≤
        6 * (12 * k + 1) ^ 2 / (p : ℝ) ^ (3 / 2 : ℝ) := by
      have hnn1 : 0 ≤ ∑ s ∈ Finset.Ico 2 (2 * E + 1), alphaCoeff u v p s * t ^ s :=
        Finset.sum_nonneg fun _ _ => mul_nonneg (alphaCoeff_nonneg hu hv p _) (by positivity)
      have hnn2 : 0 ≤ ∑ e ∈ Finset.range (E + 1), alphaCoeff u v p e * t ^ e :=
        Finset.sum_nonneg fun _ _ => mul_nonneg (alphaCoeff_nonneg hu hv p _) (by positivity)
      calc _ ≤ t * (2 * (12 * k + 1) ^ 2 / (p : ℝ)) * 3 :=
            mul_le_mul (mul_le_mul_of_nonneg_left htail_2E ht_pos.le) he_bd hnn2 (by positivity)
        _ = 6 * (12 * k + 1) ^ 2 * (t / (p : ℝ)) := by ring
        _ = 6 * (12 * k + 1) ^ 2 / (p : ℝ) ^ (3 / 2 : ℝ) := by rw [hp32]; ring
    have hup : u p / (p : ℝ) ≤ 12 * k / (p : ℝ) := div_le_div_of_nonneg_right hu_le hp_pos.le
    linarith


end

/-! ## Concrete Non-Vacuity Witness -/

/-- Non-vacuity witness: `holTiltCutoff 1 = 1600 ≥ 400` and `20 * (1 + 1) ≤ holTiltRadius 1`. -/
example : 400 ≤ holTiltCutoff 1 ∧ 20 * ((1 : ℝ) + 1) ≤ (holTiltRadius 1 : ℝ) :=
  ⟨holTiltCutoff_ge_400 1, holTiltRadius_ge⟩

end MultiscaleBulk.B2Collapse
