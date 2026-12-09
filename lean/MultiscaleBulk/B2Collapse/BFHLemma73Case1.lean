/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import MicroWindow.LargeLambda.ScaleAndVariance
import MicroWindow.SeamC.BFHLemma71
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Paper B2-5 `B25B2Collapse` — Discrete RH Markov Bridge & BFH Lemma 7.3 Case 1 (`BFHLemma73Case1`)

100% pure-Mathlib (`Bucket B = 0`) foundation for BFH [246] Lemma 7.3 under `RiemannHypothesis`:
1. `disc_bfm_moments_div_L4`: packages `bfh_lemma24_disc_moment`, `bfh_lemma24_sq_disc_moment`,
   and `markov_disc_Icc` into the exact `X_max = T / (L_T T)^4` hypothesis format of
   `markov_prime_block_le` / `markov_primeSq_block_le` (reused by both Case 1 and Case 2).
2. `bfh73Bmid C_*`, `bfh73Amid k C_*`, `bfh73A0 k C_*`: explicit constants for Case 1
   (`bfh73A0 k C_* * L_2 T ≤ V ≤ bfh73Bmid C_* * δ * L_T T`).
3. `bfh_lemma73_case1_disc`: under `RiemannHypothesis`, for any `k > 0` and `C_* ≥ 1`, uniformly
   for `T ≥ T_1(k, C_*)`, `1 / L_T T ≤ δ ≤ 1 / 2`, and
   `bfh73A0 k C_* * L_2 T ≤ V ≤ bfh73Bmid C_* * δ * L_T T`:
   `P_disc T {t | V < W_delta δ t} ≤ 2 * C_M * exp (-(2 * k + 2) * V)`.
4. `intervalIntegrable_exp_two_k_mul_antitone`: helper integrability lemma for the Case 1/2
   layer-cake tail integral.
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

/-! ## 1. Reusable Discrete RH Markov & BFM Moment Bridge (`X_max = T / (L_T T)^4`) -/

/-- Auxiliary: `X ≤ T / (L_T T)^4` implies `X * (log (X * T))² ≤ T` for `T ≥ exp 4`, `1 ≤ X`. -/
lemma bfm_len_of_le_div_L4 {T : ℝ} {X : ℕ}
    (hT : Real.exp 4 ≤ T) (hX1 : 1 ≤ X) (hX : (X : ℝ) ≤ T / (L_T T) ^ 4) :
    (X : ℝ) * (Real.log ((X : ℝ) * T)) ^ 2 ≤ T := by
  have hT_pos : 0 < T := lt_of_lt_of_le (Real.exp_pos 4) hT
  have hLT4 : 4 ≤ L_T T := by
    unfold L_T; rw [← Real.log_exp 4]; exact Real.log_le_log (Real.exp_pos 4) hT
  have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast hX1
  have hX_le_T : (X : ℝ) ≤ T := hX.trans (div_le_self hT_pos.le (one_le_pow₀ (by linarith)))
  have hlogXT : Real.log ((X : ℝ) * T) ≤ 2 * L_T T := by
    rw [Real.log_mul hX_pos.ne' hT_pos.ne']
    have hlogX : Real.log (X : ℝ) ≤ L_T T := Real.log_le_log hX_pos hX_le_T
    unfold L_T at *; linarith
  have hlogXT_nn : 0 ≤ Real.log ((X : ℝ) * T) :=
    Real.log_nonneg (by nlinarith [show (1 : ℝ) ≤ (X : ℝ) by exact_mod_cast hX1,
      show (1 : ℝ) ≤ T by linarith [Real.add_one_le_exp (4 : ℝ)]])
  have hsq : (Real.log ((X : ℝ) * T)) ^ 2 ≤ 4 * (L_T T) ^ 2 := by
    have := pow_le_pow_left₀ hlogXT_nn hlogXT 2; linarith
  calc (X : ℝ) * (Real.log ((X : ℝ) * T)) ^ 2
      ≤ (T / (L_T T) ^ 4) * (4 * (L_T T) ^ 2) := mul_le_mul hX hsq (sq_nonneg _) (by positivity)
    _ = T * (4 / (L_T T) ^ 2) := by field_simp [(by linarith : L_T T ≠ 0)]
    _ ≤ T * 1 := mul_le_mul_of_nonneg_left ((div_le_one (by positivity)).mpr (by nlinarith)) hT_pos.le
    _ = T := mul_one T

/-- Set intersection reduction for `P_disc`. -/
lemma P_disc_inter_Icc_eq (T : ℝ) (E : Set ℝ) :
    P_disc T {t ∈ Set.Icc T (2 * T) | t ∈ E} = P_disc T E := by
  unfold P_disc; congr 1
  refine Finset.sum_congr ?_ (fun _ _ => rfl)
  ext ρ; simp only [Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Set.mem_Icc]
  exact ⟨fun ⟨hρ, ⟨_, hE⟩⟩ => ⟨hρ, hE⟩, fun ⟨hρ, hE⟩ => ⟨hρ, ⟨⟨hρ.2.1.le, hρ.2.2⟩, hE⟩⟩⟩

/-- Discrete Markov inequality restricted to `[T, 2T]` for functions nonnegative on `[T, 2T]`. -/
lemma markov_disc_Icc {T a : ℝ} {f : ℝ → ℝ} (ha : 0 < a) (hf_nn : ∀ t ∈ Set.Icc T (2 * T), 0 ≤ f t) :
    P_disc T {t ∈ Set.Icc T (2 * T) | a < f t} ≤ E_disc T f / a := by
  have hsub : {t ∈ Set.Icc T (2 * T) | a < f t} ⊆ {t | a < max (f t) 0} :=
    fun t ht => lt_of_lt_of_le ht.2 (le_max_left _ _)
  have hm := (P_disc_mono T hsub).trans (markov_disc T (f := fun t => max (f t) 0)
    (fun _ => le_max_right _ _) ha (fun _ ht => ht.le))
  have heq : E_disc T (fun t => max (f t) 0) = E_disc T f := by
    unfold E_disc; congr 1
    refine Finset.sum_congr rfl fun ρ hρ => ?_
    have hρ' := (Set.Finite.mem_toFinset (Zeta23.zerosIn_finite T (2 * T))).mp hρ
    dsimp only; rw [max_eq_left (hf_nn ρ.im ⟨hρ'.2.1.le, hρ'.2.2⟩)]
  rwa [heq] at hm

/-- Packaged discrete RH prime and prime-square moment hypotheses at `X_max = T / (L_T T)^4`. -/
theorem disc_bfm_moments_div_L4 :
    ∃ C_M T_M : ℝ, 1 ≤ C_M ∧ Real.exp 4 ≤ T_M ∧
      (RiemannHypothesis → ∀ {T : ℝ}, T_M ≤ T →
        (∀ {S : Finset ℕ}, (∀ p ∈ S, Nat.Prime p) → ∀ {B q : ℕ}, 1 ≤ B →
          (∀ p ∈ S, p ≤ B) → ∀ coeff : ℕ → ℂ, 1 ≤ q → ((B ^ q : ℕ) : ℝ) ≤ T / (L_T T) ^ 4 →
          E_disc T (fun t => ‖∑ p ∈ S, coeff p * (p : ℂ) ^ (-(((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I))‖ ^ (2 * q)) ≤
            C_M * (Nat.factorial q : ℝ) * (∑ p ∈ S, ‖coeff p‖ ^ 2 / (p : ℝ)) ^ q) ∧
        (∀ {S : Finset ℕ}, (∀ p ∈ S, Nat.Prime p) → ∀ {B q : ℕ}, 1 ≤ B →
          (∀ p ∈ S, p ≤ B) → ∀ coeff : ℕ → ℂ, 1 ≤ q → ((B ^ (2 * q) : ℕ) : ℝ) ≤ T / (L_T T) ^ 4 →
          E_disc T (fun t => ‖∑ p ∈ S, coeff p * ((p ^ 2 : ℕ) : ℂ) ^ (-(((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I))‖ ^ (2 * q)) ≤
            C_M * (Nat.factorial q : ℝ) * (∑ p ∈ S, ‖coeff p‖ ^ 2 / ((p : ℝ) ^ 2)) ^ q)) := by
  obtain ⟨C_d1, T_d1, hCd1, _, hdisc1⟩ := bfh_lemma24_disc_moment
  obtain ⟨C_d2, T_d2, hCd2, _, hdisc2⟩ := bfh_lemma24_sq_disc_moment
  set C_M : ℝ := max 1 (max C_d1 C_d2)
  set T_M : ℝ := max (Real.exp 4) (max T_d1 T_d2)
  refine ⟨C_M, T_M, le_max_left _ _, le_max_left _ _, fun hRH {T} hT => ⟨?_, ?_⟩⟩
  · intro S hS B q hB hSB coeff hq hBq
    have hTe4 : Real.exp 4 ≤ T := (le_max_left _ _).trans hT
    have hTd1 : T_d1 ≤ T := ((le_max_left _ _).trans (le_max_right _ _)).trans hT
    by_cases hB2 : 2 ≤ B
    · have hX2 : 2 ≤ B ^ q := hB2.trans (Nat.le_self_pow (by omega) B)
      have h1 := hdisc1 hRH hS hB hSB coeff hTd1 hX2 (bfm_len_of_le_div_L4 hTe4 (one_le_pow₀ hB) hBq)
      exact h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        ((le_max_left C_d1 C_d2).trans (le_max_right 1 _)) (Nat.cast_nonneg _))
        (pow_nonneg (Finset.sum_nonneg fun _ _ => by positivity) q))
    · have hemp : S = ∅ := by
        ext p; simp only [Finset.notMem_empty, iff_false]; intro hp
        have := (hS p hp).two_le; have := hSB p hp; omega
      subst hemp
      have h0 : E_disc T (fun t => ‖∑ p ∈ (∅ : Finset ℕ), coeff p * (p : ℂ) ^ (-(((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I))‖ ^ (2 * q)) = 0 := by
        unfold E_disc; simp [zero_pow (by omega : 2 * q ≠ 0)]
      rw [h0]; positivity
  · intro S hS B q hB hSB coeff hq hBq
    have hTe4 : Real.exp 4 ≤ T := (le_max_left _ _).trans hT
    have hTd2 : T_d2 ≤ T := ((le_max_right _ _).trans (le_max_right _ _)).trans hT
    by_cases hB2 : 2 ≤ B
    · have hX2 : 2 ≤ B ^ (2 * q) := hB2.trans (Nat.le_self_pow (by omega) B)
      have h1 := hdisc2 hRH hS hB hSB coeff hTd2 hX2 (bfm_len_of_le_div_L4 hTe4 (one_le_pow₀ hB) hBq)
      exact h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        ((le_max_right C_d1 C_d2).trans (le_max_right 1 _)) (Nat.cast_nonneg _))
        (pow_nonneg (Finset.sum_nonneg fun _ _ => by positivity) q))
    · have hemp : S = ∅ := by
        ext p; simp only [Finset.notMem_empty, iff_false]; intro hp
        have := (hS p hp).two_le; have := hSB p hp; omega
      subst hemp
      have h0 : E_disc T (fun t => ‖∑ p ∈ (∅ : Finset ℕ), coeff p * ((p ^ 2 : ℕ) : ℂ) ^ (-(((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I))‖ ^ (2 * q)) = 0 := by
        unfold E_disc; simp [zero_pow (by omega : 2 * q ≠ 0)]
      rw [h0]; positivity

private lemma case1_ratio_eq {a b c : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) :
    (b / (2 * a)) * (2 * c) / (b / 4) ^ 2 = 16 * c / (a * b) := by
  field_simp [ha, hb]; ring

private lemma case1_exp_cancel {a b c : ℝ} (ha : a ≠ 0) :
    b / (3 * a) * (3 * a * c) = c * b := by
  field_simp [ha]

private lemma bfh73_case1_event_cover {T δ V A_mid x C_U : ℝ}
    (hRH : RiemannHypothesis)
    (hT200 : Real.exp (Real.exp (Real.exp 200)) ≤ T)
    (hT_pos : 0 < T) (hLT_pos : 0 < L_T T)
    (hδ_lb : 1 / L_T T ≤ δ) (hδ_pos : 0 < δ) (hδ_ub : δ ≤ 1 / 2)
    (hV_pos : 0 < V) (hV_big : 4 * (C_U + 602) ≤ V)
    (hAmid_ge4 : 4 ≤ A_mid)
    (hlogx : Real.log x = (A_mid / V) * L_T T)
    (hx2 : 2 ≤ x) (hx_le_T : x ≤ T)
    (hlam_ge4 : 4 ≤ δ * Real.log x)
    (hZ_20 : Z_lam (δ * Real.log x) ≤ 1 / 20) (hZ1 : Z_lam (δ * Real.log x) ≤ 1)
    (hU : ∀ {t x δ : ℝ}, RiemannHypothesis → 12 ≤ t → 2 ≤ x → x ≤ t → 1 / t ≤ δ → δ ≤ 3 / 2 →
      W_delta δ t ≤ (P_x x δ (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I) +
        Q_sq_x x δ (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)).re +
        (Real.log (t / (2 * Real.pi)) / Real.log x + 6) * Z_lam (δ * Real.log x) + C_U) :
    {t ∈ Set.Icc T (2 * T) | V < W_delta δ t} ⊆
      {t ∈ Set.Icc T (2 * T) | V / 4 < ‖P_x x δ (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖} ∪
      {t ∈ Set.Icc T (2 * T) | V / 4 < ‖∑ p ∈ primeIoc (100 : ℝ) (Real.sqrt x),
        c_primeSq x δ p * ((p ^ 2 : ℕ) : ℂ) ^ (-(((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I))‖} := by
  intro t ⟨ht, hWgt⟩
  have ht12 : 12 ≤ t := by
    have h100 : (100 : ℝ) ≤ T := by
      have h1 : (201 : ℝ) ≤ Real.exp 200 := by linarith [Real.add_one_le_exp (200 : ℝ)]
      have h2 : (202 : ℝ) ≤ Real.exp (Real.exp 200) := by linarith [Real.add_one_le_exp (Real.exp 200)]
      linarith [hT200, Real.add_one_le_exp (Real.exp (Real.exp 200))]
    linarith [ht.1]
  have hδ_1t : 1 / t ≤ δ := by
    have hLT_le : L_T T ≤ T := (Real.log_le_sub_one_of_pos hT_pos).trans (by linarith)
    exact ((one_div_le_one_div_of_le hT_pos ht.1).trans (one_div_le_one_div_of_le hLT_pos hLT_le)).trans hδ_lb
  have hbase := hU hRH ht12 hx2 (hx_le_T.trans ht.1) hδ_1t (by linarith)
  have hlogt_le : Real.log (t / (2 * Real.pi)) ≤ L_T T := by
    unfold L_T; refine Real.log_le_log (div_pos (by linarith) (by positivity)) ?_
    rw [div_le_iff₀ (by positivity)]; nlinarith [Real.pi_gt_three, ht.2, hT_pos]
  have hratio : Real.log (t / (2 * Real.pi)) / Real.log x ≤ V / A_mid := by
    rw [hlogx]
    calc Real.log (t / (2 * Real.pi)) / ((A_mid / V) * L_T T)
        ≤ L_T T / ((A_mid / V) * L_T T) := div_le_div_of_nonneg_right hlogt_le (by positivity)
      _ = V / A_mid := by field_simp [hLT_pos.ne', (show 0 < A_mid by linarith only [hAmid_ge4]).ne', hV_pos.ne']
  have herr_Z : (Real.log (t / (2 * Real.pi)) / Real.log x + 6) * Z_lam (δ * Real.log x) ≤ V / 20 + 1 := by
    have hZ_nn : 0 ≤ Z_lam (δ * Real.log x) := Z_lam_nonneg (by linarith)
    have hVA : V / A_mid ≤ V := div_le_self hV_pos.le (by linarith)
    have h1 := mul_le_mul (by linarith : Real.log (t / (2 * Real.pi)) / Real.log x + 6 ≤ V + 6) hZ_20 hZ_nn (by positivity)
    linarith
  set s : ℂ := ((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I
  set Q_gt_t : ℂ := ∑ p ∈ primeIoc (100 : ℝ) (Real.sqrt x), c_primeSq x δ p * ((p ^ 2 : ℕ) : ℂ) ^ (-s)
  have hQ_split : Q_sq_x x δ s =
      (∑ p ∈ primeSet (min (100 : ℝ) (Real.sqrt x)),
        c_primeSq x δ p * ((p ^ 2 : ℕ) : ℂ) ^ (-s)) + Q_gt_t := by
    unfold Q_sq_x Q_gt_t
    have hfl : ⌊min (100 : ℝ) (Real.sqrt x)⌋₊ = min 100 ⌊Real.sqrt x⌋₊ := by
      rcases le_total (100 : ℝ) (Real.sqrt x) with h | h
      · rw [min_eq_left h, Nat.floor_ofNat, min_eq_left (Nat.le_floor (by norm_cast))]
      · rw [min_eq_right h, min_eq_right (Nat.floor_le_of_le (by norm_cast))]
    have hpart : primeSet (Real.sqrt x) = primeSet (min (100 : ℝ) (Real.sqrt x)) ∪ primeIoc 100 (Real.sqrt x) := by
      ext p; simp only [primeSet, primeIoc, Finset.mem_union, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
      rw [hfl, Nat.floor_ofNat]
      constructor
      · rintro ⟨⟨h2, hle⟩, hpr⟩; by_cases h100 : p ≤ 100
        · exact Or.inl ⟨⟨h2, le_min h100 hle⟩, hpr⟩
        · exact Or.inr ⟨⟨by omega, hle⟩, hpr⟩
      · rintro (⟨⟨h2, hle⟩, hpr⟩ | ⟨⟨_, hle⟩, hpr⟩)
        · exact ⟨⟨h2, hle.trans (min_le_right _ _)⟩, hpr⟩
        · exact ⟨⟨hpr.two_le, hle⟩, hpr⟩
    have hdisj : Disjoint (primeSet (min (100 : ℝ) (Real.sqrt x))) (primeIoc 100 (Real.sqrt x)) :=
      Finset.disjoint_left.mpr fun p h1 h2 => by
        have a := (Finset.mem_Icc.mp (Finset.mem_filter.mp h1).1).2
        have b := (Finset.mem_Ioc.mp (Finset.mem_filter.mp h2).1).1
        rw [hfl] at a; rw [Nat.floor_ofNat] at b; have := a.trans (min_le_left _ _); omega
    rw [hpart, Finset.sum_union hdisj]
  have hQsm : (∑ p ∈ primeSet (min (100 : ℝ) (Real.sqrt x)),
      c_primeSq x δ p * ((p ^ 2 : ℕ) : ℂ) ^ (-s)).re ≤ 600 := by
    have h1 := (Complex.re_le_norm _).trans (norm_Q_sq_small_le (M := 100) hx2 hδ_pos hZ1 t)
    exact h1.trans (by norm_num)
  have hsum_gt : V / 2 < ‖P_x x δ s‖ + ‖Q_gt_t‖ := by
    rw [Complex.add_re, hQ_split, Complex.add_re] at hbase
    have hP_re := Complex.re_le_norm (P_x x δ s)
    have hQ_re := Complex.re_le_norm Q_gt_t
    linarith only [hbase, herr_Z, hQsm, hV_big, hP_re, hQ_re, hWgt, hV_pos]
  by_cases hP : V / 4 < ‖P_x x δ s‖
  · exact Or.inl ⟨ht, hP⟩
  · exact Or.inr ⟨ht, by linarith only [hsum_gt, hP]⟩

/-! ## 2. BFH Lemma 7.3 Case 1 Constants & Discrete Tail Bound -/

/-- Split constant `B_mid(C_*) = exp (6 C_* + 10)` separating BFH Lemma 7.3 Case 1 and Case 2
(ensuring `J ≥ 3 C_* + 9` and `log x ≥ 2` across all `V ≤ C_* L_T T` in Case 2). -/
def bfh73Bmid (C_star : ℝ) : ℝ := Real.exp (6 * C_star + 10)

/-- Exponent scale `A_mid(C_*) = 4 * B_mid(C_*)` in Case 1 (`x = T^{A_mid / V}`). -/
def bfh73Amid (C_star : ℝ) : ℝ := 4 * bfh73Bmid C_star

/-- Lower cutoff `A₀(k, C_*)` so both `GeneralKBulk` and Case 1 (`e^{-(2k+2)V}`) hold cleanly. -/
def bfh73A0 (k C_star : ℝ) : ℝ :=
  max (max (60 * (k + 1)) (1 / k))
    (max (16 * Real.exp (3 * bfh73Amid C_star * (2 * k + 2))) (6 * bfh73Amid C_star))

lemma bfh73Bmid_pos (C_star : ℝ) : 0 < bfh73Bmid C_star := Real.exp_pos _

lemma bfh73Amid_ge4 {C_star : ℝ} (hCs : 0 ≤ C_star) : 4 ≤ bfh73Amid C_star := by
  unfold bfh73Amid bfh73Bmid
  have h1 : (1 : ℝ) ≤ Real.exp (6 * C_star + 10) := by linarith [Real.add_one_le_exp (6 * C_star + 10)]
  linarith

lemma bfh73A0_ge_60 {k C_star : ℝ} : 60 * (k + 1) ≤ bfh73A0 k C_star :=
  (le_max_left _ _).trans (le_max_left _ _)

lemma bfh73A0_ge_inv {k C_star : ℝ} : 1 / k ≤ bfh73A0 k C_star :=
  (le_max_right _ _).trans (le_max_left _ _)

/-- **BFH Lemma 7.3 Case 1 (Discrete RH Tail for `A₀(k, C_*) L_2 T ≤ V ≤ B_mid(C_*) δ L_T T`):**
Under `RiemannHypothesis`, for every `k > 0` and `C_* ≥ 1`, there exist `C_1 > 0` and
`T_1 ≥ exp (exp (exp 200))` such that uniformly for all `T ≥ T_1`, `1 / L_T T ≤ δ ≤ 1 / 2`,
and `bfh73A0 k C_* * L_2 T ≤ V ≤ bfh73Bmid C_* * δ * L_T T`:
`P_disc T {t | V < W_delta δ t} ≤ C_1 * Real.exp (-(2 * k + 2) * V)`. -/
theorem bfh_lemma73_case1_disc {k C_star : ℝ} (hk : 0 < k) (hCs : 1 ≤ C_star) :
    ∃ C_1 T_1 : ℝ, 0 < C_1 ∧ Real.exp (Real.exp (Real.exp 200)) ≤ T_1 ∧
      (RiemannHypothesis → ∀ {T δ V : ℝ}, T_1 ≤ T →
        1 / L_T T ≤ δ → δ ≤ 1 / 2 →
        bfh73A0 k C_star * L_2 T ≤ V → V ≤ bfh73Bmid C_star * δ * L_T T →
        P_disc T {t | V < W_delta δ t} ≤ C_1 * Real.exp (-(2 * k + 2) * V)) := by
  obtain ⟨C_U, hC_U, hU⟩ := W_delta_le_prime_sq_uniform
  obtain ⟨C_M, T_M, hCM, hTM, hMom⟩ := disc_bfm_moments_div_L4
  set T_1 : ℝ := max (max T_M (Real.exp (Real.exp (Real.exp 200))))
    (Real.exp (Real.exp (4 * (C_U + 602) + 10)))
  refine ⟨2 * C_M, T_1, by positivity, (le_max_right _ _).trans (le_max_left _ _),
    fun hRH {T δ V} hT hδ_lb hδ_ub hV_lo hV_hi => ?_⟩
  have hTM_T : T_M ≤ T := ((le_max_left _ _).trans (le_max_left _ _)).trans hT
  have hT200 : Real.exp (Real.exp (Real.exp 200)) ≤ T := ((le_max_right _ _).trans (le_max_left _ _)).trans hT
  have hTCU : Real.exp (Real.exp (4 * (C_U + 602) + 10)) ≤ T := (le_max_right _ _).trans hT
  obtain ⟨hT_pos, hLT_pos, hL2_pos, _, hL2_huge, _, hL2_31, _, _, _, _, _⟩ := large_lambda_tower_L3 hT200
  obtain ⟨hMomP, hMomSq⟩ := hMom hRH hTM_T
  have hL2_CU : 4 * (C_U + 602) + 10 ≤ L_2 T := by
    have h1 : Real.exp (4 * (C_U + 602) + 10) ≤ Real.log T := by
      rw [← Real.log_exp (Real.exp _)]; exact Real.log_le_log (Real.exp_pos _) hTCU
    unfold L_2; rw [← Real.log_exp (4 * (C_U + 602) + 10)]; exact Real.log_le_log (Real.exp_pos _) h1
  have hδ_pos : 0 < δ := lt_of_lt_of_le (one_div_pos.mpr hLT_pos) hδ_lb
  have hA₀_ge1 : 1 ≤ bfh73A0 k C_star := by linarith [bfh73A0_ge_60 (k := k) (C_star := C_star)]
  have hA₀_6A : 6 * bfh73Amid C_star ≤ bfh73A0 k C_star := (le_max_right _ _).trans (le_max_right _ _)
  have hA₀_exp : 16 * Real.exp (3 * bfh73Amid C_star * (2 * k + 2)) ≤ bfh73A0 k C_star :=
    (le_max_left _ _).trans (le_max_right _ _)
  have hV_pos : 0 < V := by nlinarith [hA₀_ge1, hL2_huge, hV_lo]
  have hAmid_ge4 : 4 ≤ bfh73Amid C_star := bfh73Amid_ge4 (by linarith)
  have hAmid_pos : 0 < bfh73Amid C_star := by linarith
  set x : ℝ := T ^ (bfh73Amid C_star / V)
  have hlogx : Real.log x = (bfh73Amid C_star / V) * L_T T := by unfold x L_T; exact Real.log_rpow hT_pos _
  have hlogx_ge8 : 8 ≤ Real.log x := by
    rw [hlogx]
    have hV_half : V ≤ (1 / 2 : ℝ) * bfh73Bmid C_star * L_T T := by
      nlinarith [bfh73Bmid_pos C_star, hLT_pos, hδ_ub, hV_hi]
    have hdiv : 8 ≤ bfh73Amid C_star * L_T T / V := by
      rw [le_div_iff₀ hV_pos]; unfold bfh73Amid; linarith
    linarith [show bfh73Amid C_star / V * L_T T = bfh73Amid C_star * L_T T / V by ring]
  have hxe6 : Real.exp 6 ≤ x := by
    have hx_pos : 0 < x := Real.rpow_pos_of_pos hT_pos _
    rw [← Real.exp_log hx_pos]; exact Real.exp_le_exp.mpr (by linarith)
  have hx2 : 2 ≤ x := by
    have : (2 : ℝ) ≤ Real.exp 6 := by linarith [Real.add_one_le_exp (6 : ℝ)]
    linarith
  have hx_le_T : x ≤ T := by
    have h1 : bfh73Amid C_star / V ≤ 1 := (div_le_one hV_pos).mpr (by nlinarith [hA₀_6A, hL2_huge, hV_lo])
    calc x = T ^ (bfh73Amid C_star / V) := rfl
      _ ≤ T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith [hT200, Real.add_one_le_exp (Real.exp (Real.exp 200)), Real.exp_pos (Real.exp 200)]) h1
      _ = T := Real.rpow_one T
  have hlam_ge4 : 4 ≤ δ * Real.log x := by
    rw [hlogx]
    have h1 : 4 * V ≤ bfh73Amid C_star * δ * L_T T := by unfold bfh73Amid; linarith
    rw [show δ * (bfh73Amid C_star / V * L_T T) = (bfh73Amid C_star * δ * L_T T) / V by ring, le_div_iff₀ hV_pos]
    exact h1
  have hZ_20 : Z_lam (δ * Real.log x) ≤ 1 / 20 := by
    have h1 := Z_lam_le_two_exp_neg (by linarith : 1 ≤ δ * Real.log x)
    have h2 : Real.exp (-(δ * Real.log x)) ≤ Real.exp (-4) := Real.exp_le_exp.mpr (by linarith)
    have h40 : (40 : ℝ) ≤ Real.exp 4 := by
      have h3 : (2.7 : ℝ) ^ 4 ≤ (Real.exp 1) ^ 4 :=
        pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) 4
      rw [← Real.exp_nat_mul] at h3; norm_num at h3; linarith
    have he4 : Real.exp (-4) ≤ 1 / 40 := by
      rw [Real.exp_neg, one_div, inv_le_inv₀ (Real.exp_pos 4) (by norm_num)]; exact h40
    linarith
  have hZ1 : Z_lam (δ * Real.log x) ≤ 1 := by linarith
  -- Pointwise set inclusion `{t ∈ [T, 2T] | V < W_δ} ⊆ {‖P_x‖ > V/4} ∪ {‖Q_gt‖ > V/4}`
  set Q_gt : ℝ → ℂ := fun t => ∑ p ∈ primeIoc (100 : ℝ) (Real.sqrt x),
    c_primeSq x δ p * ((p ^ 2 : ℕ) : ℂ) ^ (-(((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I))
  have hV_big : 4 * (C_U + 602) ≤ V := by nlinarith only [hL2_CU, hA₀_ge1, hV_lo, hL2_huge]
  have hsub : {t ∈ Set.Icc T (2 * T) | V < W_delta δ t} ⊆
      {t ∈ Set.Icc T (2 * T) | V / 4 < ‖P_x x δ (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖} ∪
      {t ∈ Set.Icc T (2 * T) | V / 4 < ‖Q_gt t‖} :=
    bfh73_case1_event_cover hRH hT200 hT_pos hLT_pos hδ_lb hδ_pos hδ_ub hV_pos hV_big
      hAmid_ge4 hlogx hx2 hx_le_T hlam_ge4 hZ_20 hZ1 hU
  -- Apply `markov_prime_block_le` & `markov_primeSq_block_le` at `q = ⌊V / (2 * A_mid)⌋₊`
  set q : ℕ := ⌊V / (2 * bfh73Amid C_star)⌋₊
  have hV_ge_6A : 6 * bfh73Amid C_star ≤ V := by nlinarith only [hA₀_6A, hL2_huge, hV_lo, hAmid_pos]
  have hq_ge1 : 1 ≤ q := Nat.le_floor (by rw [le_div_iff₀ (by positivity)]; push_cast; linarith)
  have hq_ge : V / (3 * bfh73Amid C_star) ≤ (q : ℝ) := by
    have h1 : V / (2 * bfh73Amid C_star) - 1 ≤ (q : ℝ) := by linarith [Nat.lt_floor_add_one (V / (2 * bfh73Amid C_star))]
    have h2 : 1 ≤ V / (6 * bfh73Amid C_star) := (one_le_div (by positivity)).mpr hV_ge_6A
    have h3 : V / (2 * bfh73Amid C_star) - V / (6 * bfh73Amid C_star) = V / (3 * bfh73Amid C_star) := by
      field_simp [hAmid_pos.ne']; ring
    linarith
  have hq_le : (q : ℝ) ≤ V / (2 * bfh73Amid C_star) := Nat.floor_le (by positivity)
  have hxq_le : x ^ q ≤ T / (L_T T) ^ 4 := by
    have hx_pos : 0 < x := Real.rpow_pos_of_pos hT_pos _
    have hpow_le : x ^ q ≤ T ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_natCast]
      dsimp only [x]
      rw [← Real.rpow_mul hT_pos.le]
      refine Real.rpow_le_rpow_of_exponent_le (by linarith [hT200, Real.add_one_le_exp (Real.exp (Real.exp 200)), Real.exp_pos (Real.exp 200)]) ?_
      have := mul_le_mul_of_nonneg_left hq_le (div_nonneg hAmid_pos.le hV_pos.le)
      have hsimp : bfh73Amid C_star / V * (V / (2 * bfh73Amid C_star)) = 1 / 2 := by field_simp [hAmid_pos.ne', hV_pos.ne']
      linarith
    have hT_half : T ^ (1 / 2 : ℝ) ≤ T / (L_T T) ^ 4 := by
      rw [le_div_iff₀ (pow_pos hLT_pos 4)]
      have hlog : Real.log (T ^ (1 / 2 : ℝ) * (L_T T) ^ 4) ≤ Real.log T := by
        rw [Real.log_mul (Real.rpow_pos_of_pos hT_pos _).ne' (pow_pos hLT_pos 4).ne',
          Real.log_rpow hT_pos, Real.log_pow]
        change (1 / 2 : ℝ) * L_T T + 4 * L_2 T ≤ L_T T
        have h2 : (L_2 T) ^ 2 ≤ (L_2 T) ^ 31 := pow_le_pow_right₀ (by linarith only [hL2_huge] : (1 : ℝ) ≤ L_2 T) (by norm_num : 2 ≤ 31)
        nlinarith only [hL2_huge, h2, hL2_31]
      have h2 := Real.exp_le_exp.mpr hlog
      rwa [Real.exp_log (mul_pos (Real.rpow_pos_of_pos hT_pos _) (pow_pos hLT_pos 4)), Real.exp_log hT_pos] at h2
    exact hpow_le.trans hT_half
  have hmP := markov_prime_block_le (T := T) (C_M := C_M) (lam := V / 4) (coeff := c_prime x δ)
    (X_max := T / (L_T T) ^ 4) (by linarith) (by positivity) hq_ge1 (primeSet_prime x)
    (fun h => P_disc_mono T h) (by unfold P_disc; simp)
    (fun f a ha hnn _ => markov_disc_Icc ha hnn) hMomP
    (fun {B} _ hB => by
      rcases hB with ⟨p, hp, rfl⟩
      have hp_le : (p : ℝ) ≤ x := le_trans (by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2)
        (Nat.floor_le (by linarith only [hx2]))
      calc ((p ^ q : ℕ) : ℝ) = (p : ℝ) ^ q := by push_cast; rfl
        _ ≤ x ^ q := pow_le_pow_left₀ (Nat.cast_nonneg _) hp_le q
        _ ≤ T / (L_T T) ^ 4 := hxq_le)
  have hmQ := markov_primeSq_block_le (T := T) (C_M := C_M) (lam := V / 4) (coeff := c_primeSq x δ)
    (X_max := T / (L_T T) ^ 4) (by linarith only [hCM]) (by positivity) hq_ge1 (primeIoc_prime 100 (Real.sqrt x))
    (fun h => P_disc_mono T h) (by unfold P_disc; simp)
    (fun f a ha hnn _ => markov_disc_Icc ha hnn) hMomSq
    (fun {B} _ hB => by
      rcases hB with ⟨p, hp, rfl⟩
      have hp_le : (p : ℝ) ≤ Real.sqrt x := le_trans (by exact_mod_cast (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).2)
        (Nat.floor_le (Real.sqrt_nonneg _))
      calc ((p ^ (2 * q) : ℕ) : ℝ) = ((p : ℝ) ^ 2) ^ q := by push_cast; rw [pow_mul]
        _ ≤ x ^ q := pow_le_pow_left₀ (sq_nonneg _) ((Real.le_sqrt (Nat.cast_nonneg _) (by linarith only [hx2])).mp hp_le) q
        _ ≤ T / (L_T T) ^ 4 := hxq_le)
  have hvarP : ∑ p ∈ primeSet x, ‖c_prime x δ p‖ ^ 2 / (p : ℝ) ≤ 2 * L_2 T := by
    have hbase := bfh_lemma23_general_variance hxe6 le_rfl hδ_pos hδ_ub
    have hlogx_pos : 0 < Real.log x := by linarith only [hlogx_ge8]
    have hmin : Real.log (min (Real.log x) (1 / δ)) ≤ L_2 T := by
      unfold L_2
      refine Real.log_le_log (lt_min hlogx_pos (one_div_pos.mpr hδ_pos)) ?_
      exact (min_le_left _ _).trans (Real.log_le_log (by linarith only [hx2]) hx_le_T)
    have hZ_nn : 0 ≤ Z_lam (δ * Real.log x) := Z_lam_nonneg (mul_pos hδ_pos hlogx_pos)
    have hsq : (10 + 2 * Z_lam (δ * Real.log x)) ^ 2 ≤ 12 ^ 2 :=
      pow_le_pow_left₀ (by linarith only [hZ_nn]) (by linarith only [hZ1]) 2
    linarith only [hbase, hmin, hsq, hL2_huge]
  have hvarQ : ∑ p ∈ primeIoc (100 : ℝ) (Real.sqrt x), ‖c_primeSq x δ p‖ ^ 2 / ((p : ℝ) ^ 2) ≤ 2 * L_2 T := by
    have hv := variance_Q_sq_gt_le (M := 100) (by norm_num) hx2 hδ_pos hZ1
    have h36 : (36 : ℝ) / ((100 : ℕ) : ℝ) ≤ 2 * L_2 T := by
      have : (36 : ℝ) / ((100 : ℕ) : ℝ) ≤ 1 := by norm_num
      linarith only [this, hL2_huge]
    exact hv.trans h36
  have hA0_pos : 0 < bfh73A0 k C_star := by linarith only [hA₀_ge1]
  have hbase_le : ∀ s : ℝ, 0 ≤ s → s ≤ 2 * L_2 T →
      ((q : ℝ) * s / (V / 4) ^ 2) ^ q ≤ Real.exp (-(2 * k + 2) * V) := fun s hs0 hs => by
    have h1 : (q : ℝ) * s / (V / 4) ^ 2 ≤ Real.exp (-(3 * bfh73Amid C_star * (2 * k + 2))) := by
      have hqs : (q : ℝ) * s ≤ (V / (2 * bfh73Amid C_star)) * (2 * L_2 T) := mul_le_mul hq_le hs hs0 (by positivity)
      have hrew : (V / (2 * bfh73Amid C_star)) * (2 * L_2 T) / (V / 4) ^ 2 = 16 * L_2 T / (bfh73Amid C_star * V) :=
        case1_ratio_eq hAmid_pos.ne' hV_pos.ne'
      have hdiv : 16 * L_2 T / (bfh73Amid C_star * V) ≤ 16 / bfh73A0 k C_star := by
        rw [div_le_div_iff₀ (mul_pos hAmid_pos hV_pos) hA0_pos]
        have h1' : bfh73A0 k C_star * L_2 T ≤ bfh73Amid C_star * V := by nlinarith only [hAmid_ge4, hV_lo, hV_pos]
        linarith only [h1']
      have hexp_inv : 16 / bfh73A0 k C_star ≤ Real.exp (-(3 * bfh73Amid C_star * (2 * k + 2))) := by
        rw [Real.exp_neg, div_le_iff₀ hA0_pos, mul_comm, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _)]
        exact hA₀_exp
      calc (q : ℝ) * s / (V / 4) ^ 2 ≤ (V / (2 * bfh73Amid C_star)) * (2 * L_2 T) / (V / 4) ^ 2 :=
            div_le_div_of_nonneg_right hqs (sq_nonneg _)
        _ = 16 * L_2 T / (bfh73Amid C_star * V) := hrew
        _ ≤ 16 / bfh73A0 k C_star := hdiv
        _ ≤ Real.exp (-(3 * bfh73Amid C_star * (2 * k + 2))) := hexp_inv
    calc ((q : ℝ) * s / (V / 4) ^ 2) ^ q
        ≤ (Real.exp (-(3 * bfh73Amid C_star * (2 * k + 2)))) ^ q := pow_le_pow_left₀ (by positivity) h1 q
      _ = Real.exp ((q : ℝ) * (-(3 * bfh73Amid C_star * (2 * k + 2)))) := (Real.exp_nat_mul _ q).symm
      _ ≤ Real.exp (-(2 * k + 2) * V) := Real.exp_le_exp.mpr (by
          have hmul := mul_le_mul_of_nonneg_right hq_ge (show 0 ≤ 3 * bfh73Amid C_star * (2 * k + 2) by positivity)
          have hsimp : V / (3 * bfh73Amid C_star) * (3 * bfh73Amid C_star * (2 * k + 2)) = (2 * k + 2) * V :=
            case1_exp_cancel hAmid_pos.ne'
          linarith only [hmul, hsimp])
  rw [← P_disc_inter_Icc_eq T {t | V < W_delta δ t}]
  simp only [Set.mem_ofPred_eq]
  have hU_bd := (P_disc_mono T hsub).trans (P_disc_union_le T _ _)
  have hCM_nn : 0 ≤ C_M := by linarith only [hCM]
  have hP_fin : P_disc T {t ∈ Set.Icc T (2 * T) | V / 4 < ‖P_x x δ (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖} ≤
      C_M * Real.exp (-(2 * k + 2) * V) :=
    hmP.trans (mul_le_mul_of_nonneg_left (hbase_le _ (Finset.sum_nonneg fun _ _ => by positivity) hvarP) hCM_nn)
  have hQ_fin : P_disc T {t ∈ Set.Icc T (2 * T) | V / 4 < ‖Q_gt t‖} ≤
      C_M * Real.exp (-(2 * k + 2) * V) :=
    hmQ.trans (mul_le_mul_of_nonneg_left (hbase_le _ (Finset.sum_nonneg fun _ _ => by positivity) hvarQ) hCM_nn)
  linarith only [hU_bd, hP_fin, hQ_fin]

/-- Interval integrability of `V ↦ (2 * k) * exp (2 * k * V) * f V` for antitone nonnegative `f`. -/
lemma intervalIntegrable_exp_two_k_mul_antitone {k : ℝ} (hk : 0 < k) {f : ℝ → ℝ}
    (hf_anti : Antitone f) (hf_nn : ∀ V, 0 ≤ f V) (a b : ℝ) :
    IntervalIntegrable (fun V => (2 * k) * Real.exp (2 * k * V) * f V) volume a b := by
  have hmeas : Measurable (fun V => (2 * k) * Real.exp (2 * k * V) * f V) :=
    (measurable_const.mul (Real.continuous_exp.measurable.comp (measurable_const.mul measurable_id))).mul hf_anti.measurable
  have hbd : ∀ c d : ℝ, c ≤ d → IntervalIntegrable (fun V => (2 * k) * Real.exp (2 * k * V) * f V) volume c d := fun c d hcd => by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hcd]
    refine (integrableOn_const (C := (2 * k) * Real.exp (2 * k * d) * f c) (hs := measure_Icc_lt_top.ne)).mono'
      hmeas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with V hV
    rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (hf_nn V))]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hV.2 (by positivity))) (by positivity))
      (hf_anti hV.1) (hf_nn V) (by positivity)
  rcases le_total a b with hab | hba
  · exact hbd a b hab
  · exact (hbd b a hba).symm

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Non-vacuity witness: `bfh_lemma73_case1_disc` instantiates cleanly at `k = 1, C_* = 10`. -/
example : ∃ C_1 T_1 : ℝ, 0 < C_1 ∧ Real.exp (Real.exp (Real.exp 200)) ≤ T_1 := by
  obtain ⟨C_1, T_1, hC, hT, _⟩ := bfh_lemma73_case1_disc (k := 1) (C_star := 10) one_pos (by norm_num)
  exact ⟨C_1, T_1, hC, hT⟩

end MultiscaleBulk.B2Collapse
