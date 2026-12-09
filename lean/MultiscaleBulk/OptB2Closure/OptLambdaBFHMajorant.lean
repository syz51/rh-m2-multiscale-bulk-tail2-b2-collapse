/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import MultiscaleBulk.OptB2Closure.ShiftDominationAndDefs
import MicroWindow.SeamC.BFHLemma71Helpers

/-!
# Paper B2-5 v2.0.0 — Subset Probability & Optimal-`λ_*` BFH Majorant (`OptLambdaBFHMajorant`)

100% pure-Mathlib (`Bucket B = 0`, zero `sorry`, standard axioms only) core bridge connecting
`HasPolyShiftDom` (`B_2`, `B_2^{(r)}`, `B_{2q}`) to `BFH` Lemma 2.1 (`W_delta_le_prime_sq_uniform`):

1. `P_disc_sub`: subset-restricted discrete zero probability on `(T, 2T]` (`≤ P_disc T`), with
   general-`k` discrete layer-cake inequality `M_hor_subset_div_Ncount_le_layer_cake`.
2. `W_delta_opt_lambda_majorant`: for any `S` satisfying `HasPolyShiftDom T S α_H A_H D_H`
   (`α_H ∈ (1, 2]`, `θ_H = (α_H - 1) / α_H`), shifts `W_delta (alpha0 T)` to `δ₁ = (1 + b_*) α₀`
   at optimal `b_* = (α_H A_H β)^{-1 / α_H}`, halving `(1 / β) log (1 / β)` to
   `(θ_H / β) log (1 / β) + C_opt / β + C_U + 1`.
(Deterministic Littlewood ceilings `W_delta_ceiling_poly` and `W_delta_ceiling_B2` live in `OptLambdaCeiling`.)
-/

set_option autoImplicit false

open scoped BigOperators Classical
open Complex Real Finset MeasureTheory Set Filter
open HardGapBarrier1
open MultiscaleBulk.Bulk
open MicroWindow.SeamC
  (W_delta W_delta_eq_neg_log P_disc E_disc Z_lam Z_lam_nonneg P_x Q_sq_x c_prime c_primeSq
   primeSet primeSet_prime b_delta abs_b_delta_prime_add_one_le
   W_delta_le_prime_sq_uniform sum_inv_sqrt_Icc_le sum_inv_Icc_le_one_add_log)

namespace MultiscaleBulk.OptB2Closure

noncomputable section

/-! ## 1. Subset-Restricted Discrete Zero Probability & General-`k` Layer Cake -/

/-- Subset-restricted discrete probability over zeros of `riemannZeta` in `(T, 2T]`:
`P_disc_sub T S E = (∑_{ρ ∈ (T, 2T] ∩ S, ρ.im ∈ E} m_ρ) / N(T, 2T)`. -/
def P_disc_sub (T : ℝ) (S : Set ℂ) (E : Set ℝ) : ℝ :=
  (∑ ρ ∈ (zerosFinset T).filter (fun ρ => ρ ∈ S ∧ ρ.im ∈ E),
    (Zeta23.zeroMult ρ : ℝ)) / (Zeta23.Ncount T (2 * T) : ℝ)

lemma P_disc_sub_nonneg (T : ℝ) (S : Set ℂ) (E : Set ℝ) : 0 ≤ P_disc_sub T S E := by
  unfold P_disc_sub
  exact div_nonneg (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _) (Nat.cast_nonneg _)

lemma P_disc_sub_empty (T : ℝ) (S : Set ℂ) : P_disc_sub T S ∅ = 0 := by
  unfold P_disc_sub; simp

lemma P_disc_sub_le_P_disc (T : ℝ) (S : Set ℂ) (E : Set ℝ) :
    P_disc_sub T S E ≤ P_disc T E := by
  unfold P_disc_sub P_disc zerosFinset
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun ρ hρ => ?_) (fun _ _ _ => Nat.cast_nonneg _)
  obtain ⟨hZ, _, hE⟩ := Finset.mem_filter.mp hρ
  exact Finset.mem_filter.mpr ⟨hZ, hE⟩

lemma P_disc_sub_mono (T : ℝ) (S : Set ℂ) {E₁ E₂ : Set ℝ} (hsub : E₁ ⊆ E₂) :
    P_disc_sub T S E₁ ≤ P_disc_sub T S E₂ := by
  unfold P_disc_sub
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun ρ hρ => ?_) (fun _ _ _ => Nat.cast_nonneg _)
  obtain ⟨hZ, hS, hE⟩ := Finset.mem_filter.mp hρ
  exact Finset.mem_filter.mpr ⟨hZ, hS, hsub hE⟩

lemma P_disc_sub_union_le (T : ℝ) (S : Set ℂ) (E₁ E₂ : Set ℝ) :
    P_disc_sub T S (E₁ ∪ E₂) ≤ P_disc_sub T S E₁ + P_disc_sub T S E₂ := by
  unfold P_disc_sub
  rw [← add_div]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun ρ _ => ?_
  have hnn : (0 : ℝ) ≤ (Zeta23.zeroMult ρ : ℝ) := Nat.cast_nonneg _
  by_cases hS : ρ ∈ S <;> by_cases h1 : ρ.im ∈ E₁ <;> by_cases h2 : ρ.im ∈ E₂ <;>
    simp [hS, h1, h2, hnn]

lemma P_disc_sub_biUnion_le {ι : Type*} (s : Finset ι) (T : ℝ) (S : Set ℂ) (E : ι → Set ℝ) :
    P_disc_sub T S (⋃ i ∈ s, E i) ≤ ∑ i ∈ s, P_disc_sub T S (E i) := by
  induction s using Finset.induction_on with
  | empty => simp [P_disc_sub_empty]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    have heq : (⋃ i ∈ insert a s, E i) = E a ∪ ⋃ i ∈ s, E i := by ext x; simp
    rw [heq]
    exact (P_disc_sub_union_le T S _ _).trans (add_le_add le_rfl ih)

/-- Key pointwise reduction: if every zero `ρ ∈ (T, 2T] ∩ S` with `ρ.im ∈ E₁` satisfies
`ρ.im ∈ E₂`, then `P_disc_sub T S E₁ ≤ P_disc T E₂`. -/
lemma P_disc_sub_le_of_pointwise {T : ℝ} {S : Set ℂ} {E₁ E₂ : Set ℝ}
    (himp : ∀ ρ ∈ zerosFinset T, ρ ∈ S → ρ.im ∈ E₁ → ρ.im ∈ E₂) :
    P_disc_sub T S E₁ ≤ P_disc T E₂ := by
  unfold P_disc_sub P_disc zerosFinset
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun ρ hρ => ?_) (fun _ _ _ => Nat.cast_nonneg _)
  obtain ⟨hZ, hS, hE1⟩ := Finset.mem_filter.mp hρ
  exact Finset.mem_filter.mpr ⟨hZ, himp ρ hZ hS hE1⟩

private lemma exp_two_k_max_eq_add_intervalIntegral {k A V_star w : ℝ} (_hk : 0 < k)
    (hAV : A ≤ V_star) (hw : w ≤ V_star) :
    Real.exp (2 * k * max A w) =
      Real.exp (2 * k * A) +
        ∫ V in A..V_star, if V < w then (2 * k) * Real.exp (2 * k * V) else 0 := by
  by_cases hAw : w ≤ A
  · rw [max_eq_left hAw]
    have hzero : ∫ V in A..V_star, (if V < w then (2 * k) * Real.exp (2 * k * V) else 0) = 0 := by
      rw [intervalIntegral.integral_of_le hAV]
      refine setIntegral_eq_zero_of_forall_eq_zero fun V hV => ?_
      have : ¬(V < w) := by linarith [hV.1]
      simp [this]
    linarith
  · push Not at hAw
    rw [max_eq_right hAw.le]
    have hcont : Continuous (fun V : ℝ => (2 * k) * Real.exp (2 * k * V)) :=
      continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))
    have hsplit : ∫ V in A..V_star, (if V < w then (2 * k) * Real.exp (2 * k * V) else 0) =
        (∫ V in Set.Ioc A w, if V < w then (2 * k) * Real.exp (2 * k * V) else 0) +
        (∫ V in Set.Ioc w V_star, if V < w then (2 * k) * Real.exp (2 * k * V) else 0) := by
      rw [intervalIntegral.integral_of_le hAV, ← Set.Ioc_union_Ioc_eq_Ioc hAw.le hw]
      refine setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc ?_ ?_
      · have hae : (fun V : ℝ => if V < w then (2 * k) * Real.exp (2 * k * V) else 0) =ᵐ[volume.restrict (Set.Ioc A w)]
            (fun V : ℝ => (2 * k) * Real.exp (2 * k * V)) := by
          rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
          exact ae_restrict_of_forall_mem measurableSet_Ioo fun V hV => by simp [hV.2]
        exact Integrable.congr hcont.integrableOn_Ioc hae.symm
      · exact integrableOn_zero.congr_fun
          (fun V hV => by simp [not_lt.mpr hV.1.le]) measurableSet_Ioc
    have hleft : ∫ V in Set.Ioc A w, (if V < w then (2 * k) * Real.exp (2 * k * V) else 0) =
        Real.exp (2 * k * w) - Real.exp (2 * k * A) := by
      have hae : (fun V : ℝ => if V < w then (2 * k) * Real.exp (2 * k * V) else 0) =ᵐ[volume.restrict (Set.Ioc A w)]
          (fun V : ℝ => (2 * k) * Real.exp (2 * k * V)) := by
        rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
        exact ae_restrict_of_forall_mem measurableSet_Ioo fun V hV => by simp [hV.2]
      rw [integral_congr_ae hae, ← intervalIntegral.integral_of_le hAw.le]
      have hderiv : ∀ V ∈ Set.uIcc A w,
          HasDerivAt (fun x : ℝ => Real.exp (2 * k * x)) ((2 * k) * Real.exp (2 * k * V)) V := fun V _ => by
        have h1 : HasDerivAt (fun x : ℝ => 2 * k * x) (2 * k) V := by
          simpa using (hasDerivAt_id V).const_mul (2 * k)
        simpa [mul_comm] using h1.exp
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable _ _)
    have hright : ∫ V in Set.Ioc w V_star, (if V < w then (2 * k) * Real.exp (2 * k * V) else 0) = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero fun V hV => by simp [not_lt.mpr hV.1.le]
    rw [hsplit, hleft, hright]; ring

/-- **General-`k` Subset Discrete Layer-Cake Inequality:**
Under `RiemannHypothesis`, for any `k > 0`, `δ > 0`, `A ≤ V_star`, `0 < N(T, 2T)`, and any subset
`S ⊆ ℂ` whose zeros in `(T, 2T]` obey `W_delta δ ρ.im ≤ V_star`:
`M_hor_subset k T δ S / N(T, 2T) ≤ exp(2 k A) + ∫_A^{V_*} (2 k) exp(2 k V) P_disc_sub T S {V < W_δ} dV`. -/
theorem M_hor_subset_div_Ncount_le_layer_cake {k T δ A V_star : ℝ} {S : Set ℂ}
    (hRH : RiemannHypothesis) (hk : 0 < k) (hδ : 0 < δ) (hAV : A ≤ V_star)
    (hN : 0 < Zeta23.Ncount T (2 * T))
    (hceil : ∀ ρ ∈ zerosFinset T, ρ ∈ S → W_delta δ ρ.im ≤ V_star) :
    M_hor_subset k T δ S / (Zeta23.Ncount T (2 * T) : ℝ) ≤
      Real.exp (2 * k * A) +
        ∫ V in A..V_star, (2 * k) * Real.exp (2 * k * V) *
          P_disc_sub T S {t : ℝ | V < W_delta δ t} := by
  set Z := zerosFinset T
  set ZS := Z.filter (fun ρ => ρ ∈ S)
  have hN_pos : (0 : ℝ) < (Zeta23.Ncount T (2 * T) : ℝ) := Nat.cast_pos.mpr hN
  have hN_eq : (Zeta23.Ncount T (2 * T) : ℝ) = ∑ ρ ∈ Z, (Zeta23.zeroMult ρ : ℝ) := by
    rw [Zeta23.Ncount, finsum_mem_eq_finite_toFinset_sum _ (Zeta23.zerosIn_finite T (2 * T))]
    push_cast; rfl
  have hcont : Continuous (fun V : ℝ => (2 * k) * Real.exp (2 * k * V)) :=
    continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))
  have hζ_ne : ∀ ρ ∈ Z, riemannZeta (((1 / 2 + δ : ℝ) : ℂ) + (ρ.im : ℂ) * Complex.I) ≠ 0 := by
    intro ρ _ h0
    by_cases hre1 : 1 / 2 + δ < 1
    · have hnt : Zeta23.IsNontrivialZero (((1 / 2 + δ : ℝ) : ℂ) + (ρ.im : ℂ) * Complex.I) :=
        ⟨h0, by simp; linarith, by simp; linarith⟩
      have hre := riemannHypothesis_imp_nontrivialZero_re_half hRH _ hnt
      simp at hre; linarith
    · exact absurd h0 (riemannZeta_ne_zero_of_one_le_re (by simp; linarith))
  have hterm_int : ∀ ρ ∈ ZS,
      IntegrableOn (fun V : ℝ => ((Zeta23.zeroMult ρ : ℝ) / (Zeta23.Ncount T (2 * T) : ℝ)) *
        (if V < W_delta δ ρ.im then (2 * k) * Real.exp (2 * k * V) else 0)) (Set.Ioc A V_star) volume := fun ρ _ => by
    refine Integrable.const_mul ?_ _
    have hmeas : Measurable (fun V : ℝ => if V < W_delta δ ρ.im then (2 * k) * Real.exp (2 * k * V) else 0) :=
      Measurable.ite measurableSet_Iio hcont.measurable measurable_const
    refine hcont.integrableOn_Ioc.mono' hmeas.aestronglyMeasurable ?_
    exact Filter.Eventually.of_forall fun V => by
      split_ifs
      · rw [Real.norm_of_nonneg (by positivity)]
      · simp [show (0 : ℝ) ≤ (2 * k) * Real.exp (2 * k * V) by positivity]
  have hterm_le : ∀ ρ ∈ ZS,
      ((Zeta23.zeroMult ρ : ℝ) / (Zeta23.Ncount T (2 * T) : ℝ)) *
        ‖riemannZeta (((1 / 2 + δ : ℝ) : ℂ) + (ρ.im : ℂ) * Complex.I)‖ ^ (-(2 * k)) ≤
      ((Zeta23.zeroMult ρ : ℝ) / (Zeta23.Ncount T (2 * T) : ℝ)) * Real.exp (2 * k * A) +
      ∫ V in Set.Ioc A V_star, ((Zeta23.zeroMult ρ : ℝ) / (Zeta23.Ncount T (2 * T) : ℝ)) *
        (if V < W_delta δ ρ.im then (2 * k) * Real.exp (2 * k * V) else 0) := fun ρ hρ => by
    obtain ⟨hZ, hS⟩ := Finset.mem_filter.mp hρ
    have hζ_pos : 0 < ‖riemannZeta (((1 / 2 + δ : ℝ) : ℂ) + (ρ.im : ℂ) * Complex.I)‖ :=
      norm_pos_iff.mpr (hζ_ne ρ hZ)
    have hexp_eq : ‖riemannZeta (((1 / 2 + δ : ℝ) : ℂ) + (ρ.im : ℂ) * Complex.I)‖ ^ (-(2 * k)) =
        Real.exp (2 * k * W_delta δ ρ.im) := by
      rw [W_delta_eq_neg_log, Real.rpow_def_of_pos hζ_pos]; congr 1; ring
    have hle_max : Real.exp (2 * k * W_delta δ ρ.im) ≤ Real.exp (2 * k * max A (W_delta δ ρ.im)) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity))
    rw [hexp_eq, integral_const_mul, ← mul_add, ← intervalIntegral.integral_of_le hAV,
      ← exp_two_k_max_eq_add_intervalIntegral hk hAV (hceil ρ hZ hS)]
    exact mul_le_mul_of_nonneg_left hle_max (by positivity)
  have hsum_le := Finset.sum_le_sum hterm_le
  rw [Finset.sum_add_distrib, ← Finset.sum_mul] at hsum_le
  have hlhs : ∑ ρ ∈ ZS, ((Zeta23.zeroMult ρ : ℝ) / (Zeta23.Ncount T (2 * T) : ℝ)) *
      ‖riemannZeta (((1 / 2 + δ : ℝ) : ℂ) + (ρ.im : ℂ) * Complex.I)‖ ^ (-(2 * k)) =
      M_hor_subset k T δ S / (Zeta23.Ncount T (2 * T) : ℝ) := by
    unfold M_hor_subset; rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun ρ _ => by ring
  have hwt_le : (∑ ρ ∈ ZS, (Zeta23.zeroMult ρ : ℝ) / (Zeta23.Ncount T (2 * T) : ℝ)) ≤ 1 := by
    rw [← Finset.sum_div, div_le_one hN_pos, hN_eq]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => Nat.cast_nonneg _
  have hsum_int : ∑ ρ ∈ ZS, ∫ V in Set.Ioc A V_star,
      ((Zeta23.zeroMult ρ : ℝ) / (Zeta23.Ncount T (2 * T) : ℝ)) *
        (if V < W_delta δ ρ.im then (2 * k) * Real.exp (2 * k * V) else 0) =
      ∫ V in Set.Ioc A V_star, ∑ ρ ∈ ZS,
        ((Zeta23.zeroMult ρ : ℝ) / (Zeta23.Ncount T (2 * T) : ℝ)) *
          (if V < W_delta δ ρ.im then (2 * k) * Real.exp (2 * k * V) else 0) := by
    have hind : ∀ (s : Finset ℂ) (f : ℂ → ℝ → ℝ),
        (∀ ρ ∈ s, MeasureTheory.Integrable (f ρ) (MeasureTheory.volume.restrict (Set.Ioc A V_star))) →
        MeasureTheory.Integrable (fun V => ∑ ρ ∈ s, f ρ V) (MeasureTheory.volume.restrict (Set.Ioc A V_star)) ∧
          ∑ ρ ∈ s, ∫ V in Set.Ioc A V_star, f ρ V = ∫ V in Set.Ioc A V_star, ∑ ρ ∈ s, f ρ V := by
      intro s f
      induction s using Finset.induction_on with
      | empty => intro _; exact ⟨MeasureTheory.integrable_zero _ _ _, by simp⟩
      | @insert a s ha ih =>
        intro h
        have ha_int := h a (Finset.mem_insert_self a s)
        have ⟨hs_int, hs_eq⟩ := ih fun ρ hρ => h ρ (Finset.mem_insert_of_mem hρ)
        have heq_fn : (fun V => ∑ ρ ∈ insert a s, f ρ V) = fun V => f a V + ∑ ρ ∈ s, f ρ V := by
          funext V; exact Finset.sum_insert ha
        rw [heq_fn, Finset.sum_insert ha, MeasureTheory.integral_add ha_int hs_int, hs_eq]
        exact ⟨ha_int.add hs_int, rfl⟩
    exact (hind ZS _ hterm_int).2
  have hinner_eq : ∀ V : ℝ,
      ∑ ρ ∈ ZS, ((Zeta23.zeroMult ρ : ℝ) / (Zeta23.Ncount T (2 * T) : ℝ)) *
        (if V < W_delta δ ρ.im then (2 * k) * Real.exp (2 * k * V) else 0) =
      (2 * k) * Real.exp (2 * k * V) * P_disc_sub T S {t : ℝ | V < W_delta δ t} := fun V => by
    unfold P_disc_sub
    have hfilt : (zerosFinset T).filter (fun ρ => ρ ∈ S ∧ ρ.im ∈ {t : ℝ | V < W_delta δ t}) =
        ZS.filter (fun ρ => V < W_delta δ ρ.im) := by
      ext ρ; simp [ZS, Z, and_assoc]
    rw [hfilt]
    conv_rhs => rw [Finset.sum_filter, mul_div_assoc', Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun ρ _ => ?_
    split_ifs <;> ring
  rw [hlhs, hsum_int] at hsum_le
  simp_rw [hinner_eq] at hsum_le
  rw [← intervalIntegral.integral_of_le hAV] at hsum_le
  have hA_le : (∑ ρ ∈ ZS, (Zeta23.zeroMult ρ : ℝ) / (Zeta23.Ncount T (2 * T) : ℝ)) * Real.exp (2 * k * A) ≤
      Real.exp (2 * k * A) := by
    nlinarith [Real.exp_pos (2 * k * A)]
  linarith

/-! ## 2. Optimal-`λ_*` Shift Majorant under `HasPolyShiftDom` -/

private lemma Z_lam_le_log_inv_add_one {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam ≤ 1) :
    Z_lam lam ≤ Real.log (1 / lam) + 1 := by
  unfold Z_lam
  have hexp_ge : 1 + lam ≤ Real.exp lam := by linarith [Real.add_one_le_exp lam]
  have hexp_pos : 0 < Real.exp lam := Real.exp_pos lam
  have hden_pos : 0 < 1 - Real.exp (-lam) := by
    rw [Real.exp_neg, sub_pos, inv_lt_one_iff₀]; exact Or.inr (by linarith)
  have hinv_le : 1 / (1 - Real.exp (-lam)) ≤ (1 + lam) / lam := by
    rw [div_le_div_iff₀ hden_pos hlam0, Real.exp_neg]
    have h1 : 1 - (Real.exp lam)⁻¹ = (Real.exp lam - 1) / Real.exp lam := by
      field_simp [hexp_pos.ne']
    rw [h1, mul_div_assoc', le_div_iff₀ hexp_pos]
    have h2 : lam * Real.exp lam ≤ (1 + lam) * (Real.exp lam - 1) := by nlinarith
    linarith
  calc Real.log (1 / (1 - Real.exp (-lam)))
      ≤ Real.log ((1 + lam) / lam) := Real.log_le_log (by positivity) hinv_le
    _ = Real.log (1 + lam) + Real.log (1 / lam) := by
        rw [Real.log_div (by positivity) hlam0.ne', one_div, Real.log_inv]; ring
    _ ≤ 1 + Real.log (1 / lam) := by
        have hlog1 : Real.log (1 + lam) ≤ lam := by linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + lam)]
        linarith
    _ = Real.log (1 / lam) + 1 := by ring

private lemma Z_lam_antitone {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) : Z_lam b ≤ Z_lam a := by
  unfold Z_lam
  have h1 : Real.exp (-b) ≤ Real.exp (-a) := Real.exp_le_exp.mpr (by linarith)
  have h2 : 0 < 1 - Real.exp (-a) := by
    rw [sub_pos, Real.exp_neg, inv_lt_one_iff₀]; exact Or.inr (by linarith [Real.add_one_le_exp a])
  have h2b : 0 < 1 - Real.exp (-b) := by linarith
  exact Real.log_le_log (div_pos one_pos h2b) (one_div_le_one_div_of_le h2 (by linarith))

private lemma D_log_sub_pi_le_const {D_H b : ℝ} (hD : 0 ≤ D_H) (hb : 0 ≤ b) :
    D_H * Real.log (1 + b) - Real.pi * b ≤
      D_H * (Real.pi + |Real.log (Real.pi / (D_H + 1))|) := by
  set c : ℝ := Real.pi / (D_H + 1)
  have hc_pos : 0 < c := div_pos Real.pi_pos (by linarith)
  have h1b_pos : 0 < 1 + b := by linarith
  have hlog_u := Real.log_le_sub_one_of_pos (mul_pos hc_pos h1b_pos)
  rw [Real.log_mul hc_pos.ne' h1b_pos.ne'] at hlog_u
  have hlog1b : Real.log (1 + b) ≤ c * b + (Real.pi + |Real.log c|) := by
    have hc_le : c ≤ Real.pi := div_le_self Real.pi_pos.le (by linarith)
    linarith [neg_abs_le (Real.log c)]
  have hmul := mul_le_mul_of_nonneg_left hlog1b hD
  have hDc : D_H * c ≤ Real.pi := by
    dsimp only [c]; rw [mul_div_assoc', div_le_iff₀ (by linarith)]; nlinarith [Real.pi_pos]
  nlinarith

/-- Optimal shift parameter `b_*(β; α_H, A_H) = (α_H * A_H * β)^{-1 / α_H}`. -/
def optBStar (α_H A_H β : ℝ) : ℝ :=
  (α_H * A_H * β) ^ (-(1 / α_H))

/-- Explicit constant `C_opt(α_H, A_H, D_H)` for the optimal-`λ_*` `BFH` shift majorant. -/
def C_opt_shift (α_H A_H D_H : ℝ) : ℝ :=
  |Real.log (α_H * A_H)| / α_H + 1 / α_H + 12 + 7 * (|Real.log (α_H * A_H)| / α_H + 3) +
    D_H * (Real.pi + |Real.log (Real.pi / (D_H + 1))|)

/-- **Optimal-`λ_*` BFH Pointwise Shift Majorant (Unified `B_2`, `B_2^{(r)}`, `B_{2q}`):**
Under `RiemannHypothesis` and `HasPolyShiftDom T S α_H A_H D_H` (`1 < α_H ≤ 2`, `0 < A_H`,
`0 ≤ D_H`), for `T ≥ 1000`, `2 ≤ x ≤ T`, `β = log x / L_T T` with
`β ≤ min (1 / (α_H * A_H)) (1 / (2π * (α_H * A_H)^{-1/α_H})^(1/θ_H))` and
`(1 + optBStar α_H A_H β) * alpha0 T ≤ 3 / 2`:
for every `ρ₀ ∈ S` with `T ≤ ρ₀.im ≤ 2 * T`, letting `δ₁ = (1 + optBStar α_H A_H β) * alpha0 T`:
`W_delta (alpha0 T) ρ₀.im ≤ (P_x x δ₁ + Q_sq_x x δ₁).re + (θ_H / β) * log(1 / β) + C_opt / β + C_U + 1`. -/
theorem W_delta_opt_lambda_majorant :
    ∃ C_U : ℝ, 0 < C_U ∧
      ∀ {T x α_H A_H D_H : ℝ} {S : Set ℂ},
        RiemannHypothesis → 1000 ≤ T → 2 ≤ x → x ≤ T →
        1 < α_H → α_H ≤ 2 → 0 < A_H → 0 ≤ D_H →
        HasPolyShiftDom T S α_H A_H D_H →
        let β : ℝ := Real.log x / L_T T
        let θ_H : ℝ := (α_H - 1) / α_H
        let b_star : ℝ := optBStar α_H A_H β
        let δ₁ : ℝ := (1 + b_star) * alpha0 T
        α_H * A_H * β ≤ 1 →
        2 * Real.pi * b_star * β ≤ 1 →
        (1 + b_star) * alpha0 T ≤ 3 / 2 →
        ∀ {ρ₀ : ℂ}, ρ₀ ∈ S → T ≤ ρ₀.im → ρ₀.im ≤ 2 * T →
          W_delta (alpha0 T) ρ₀.im ≤
            (P_x x δ₁ (((1 / 2 : ℝ) : ℂ) + (ρ₀.im : ℂ) * Complex.I) +
             Q_sq_x x δ₁ (((1 / 2 : ℝ) : ℂ) + (ρ₀.im : ℂ) * Complex.I)).re +
              (θ_H / β) * Real.log (1 / β) + C_opt_shift α_H A_H D_H / β + C_U + 1 := by
  obtain ⟨C_U, hCU_pos, hWU⟩ := W_delta_le_prime_sq_uniform
  refine ⟨C_U, hCU_pos, ?_⟩
  intro T x α_H A_H D_H S hRH hT hx2 hxT hα1 hα2 hA hD hdom
    β θ_H b_star δ₁ hβ_le1 hlam_le1 hδ1_le ρ₀ hS hγ_lo hγ_hi
  have hT_pi : 2 * Real.pi < T := by linarith [Real.pi_lt_four]
  have hLT_pos : 0 < L_T T := L_T_pos hT_pi
  have hα0_pos : 0 < alpha0 T := alpha0_pos hT_pi
  have hlogx_ge : (1 / 2 : ℝ) ≤ Real.log x := by
    linarith [Real.log_le_log (by norm_num) hx2, Real.log_two_gt_d9]
  have hlogx_pos : 0 < Real.log x := by linarith
  have hβ_pos : 0 < β := div_pos hlogx_pos hLT_pos
  have hβ_le_one_ish : β ≤ 2 := by
    have h1 : Real.log x ≤ Real.log T := Real.log_le_log (by linarith) hxT
    have h2 : Real.log T ≤ 2 * L_T T := by linarith [half_log_le_L_T (by linarith : (100 : ℝ) ≤ T)]
    exact (div_le_iff₀ hLT_pos).mpr (by linarith)
  have hα_pos : 0 < α_H := by linarith
  have hθ_pos : 0 < θ_H := div_pos (by linarith) hα_pos
  have hθ_le : θ_H ≤ 1 / 2 := by
    dsimp only [θ_H]; rw [div_le_iff₀ hα_pos]; linarith
  have hb_ge1 : 1 ≤ b_star := by
    dsimp only [b_star, optBStar]
    rw [Real.rpow_neg (by positivity), one_le_inv₀ (Real.rpow_pos_of_pos (by positivity) _)]
    exact Real.rpow_le_one (by positivity) hβ_le1 (by positivity)
  have hb_pos : 0 < b_star := by linarith
  have hδ1_pos : 0 < δ₁ := mul_pos (by linarith) hα0_pos
  -- Step 1: Shift `W_delta (alpha0 T) ρ₀.im` to `δ₁` via `W_delta_shift_le_H_shift` + `hdom`
  have hsh1 := W_delta_shift_le_H_shift hRH hT hb_pos hδ1_le hγ_lo
  have hsh2 := hdom hb_ge1 hδ1_le hS hγ_lo
  have hγ_pos : 0 < ρ₀.im := by linarith only [hT, hγ_lo]
  have hstirling : 13 * (b_star * alpha0 T) / ρ₀.im ^ 2 ≤ 1 := by
    have hba : b_star * alpha0 T ≤ 3 / 2 := by nlinarith only [hδ1_le, hα0_pos]
    rw [div_le_one (by positivity)]; nlinarith only [hba, hT, hγ_lo]
  -- Step 2: Apply `W_delta_le_prime_sq_uniform` at `δ₁`
  have hδ1_lb : 1 / ρ₀.im ≤ δ₁ := by
    have h1 : 1 / ρ₀.im ≤ alpha0 T := by
      have hLT_le : L_T T ≤ T := by
        have h1' : L_T T ≤ Real.log T := L_T_le_log (by linarith)
        have h2' : Real.log T ≤ T := by linarith [Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < T)]
        linarith
      rw [div_le_iff₀ (by linarith : 0 < ρ₀.im)]
      have h2 : alpha0 T * T ≥ 2 * Real.pi := by
        unfold alpha0; rw [div_mul_eq_mul_div, ge_iff_le, le_div_iff₀ hLT_pos]; nlinarith [Real.pi_pos]
      nlinarith [Real.pi_gt_three]
    exact h1.trans (by nlinarith)
  have hbfh := hWU hRH (by linarith) hx2 (hxT.trans hγ_lo) hδ1_lb hδ1_le
  -- Step 3: Bound `Z_lam (δ₁ * log x)` using `λ_* = 2π b_* β ≤ δ₁ * log x`
  have hlam_eq : δ₁ * Real.log x = (1 + b_star) * (2 * Real.pi * β) := by
    dsimp only [δ₁, β]; unfold alpha0; field_simp [hLT_pos.ne']
  have hlam_star_pos : 0 < 2 * Real.pi * b_star * β := by positivity
  have hlam_star_le : 2 * Real.pi * b_star * β ≤ δ₁ * Real.log x := by
    rw [hlam_eq]; nlinarith [Real.pi_pos]
  have hZ_le : Z_lam (δ₁ * Real.log x) ≤
      θ_H * Real.log (1 / β) + |Real.log (α_H * A_H)| / α_H + 1 := by
    have h1 := (Z_lam_antitone hlam_star_pos hlam_star_le).trans (Z_lam_le_log_inv_add_one hlam_star_pos hlam_le1)
    have hlog_calc : Real.log (1 / (2 * Real.pi * b_star * β)) =
        θ_H * Real.log (1 / β) + Real.log (α_H * A_H) / α_H - Real.log (2 * Real.pi) := by
      have hprod : b_star * β = (α_H * A_H) ^ (-(1 / α_H)) * β ^ θ_H := by
        dsimp only [b_star, optBStar, θ_H]
        rw [Real.mul_rpow (by positivity) hβ_pos.le, mul_assoc]
        congr 1
        rw [← Real.rpow_add_one hβ_pos.ne']; congr 1; field_simp [hα_pos.ne']; ring
      rw [one_div, Real.log_inv, show 2 * Real.pi * b_star * β = (2 * Real.pi) * (b_star * β) by ring,
        hprod, Real.log_mul (show (2 * Real.pi : ℝ) ≠ 0 by positivity) (by positivity),
        Real.log_mul (show ((α_H * A_H) ^ (-(1 / α_H)) : ℝ) ≠ 0 by positivity) (by positivity),
        Real.log_rpow (by positivity), Real.log_rpow hβ_pos,
        Real.log_div one_ne_zero hβ_pos.ne', Real.log_one, zero_sub]
      ring
    have h2pi_gt1 : 0 ≤ Real.log (2 * Real.pi) := Real.log_nonneg (by linarith [Real.pi_gt_three])
    have habs : Real.log (α_H * A_H) / α_H ≤ |Real.log (α_H * A_H)| / α_H :=
      div_le_div_of_nonneg_right (le_abs_self _) hα_pos.le
    linarith
  -- Step 4: Bound `(log(ρ₀.im / (2π)) / log x + 6) * Z_lam`
  have hZ_nn : 0 ≤ Z_lam (δ₁ * Real.log x) := Z_lam_nonneg (mul_pos hδ1_pos hlogx_pos)
  have hlog_inv_β_le : Real.log (1 / β) ≤ 1 / β := by
    linarith [Real.log_le_sub_one_of_pos (one_div_pos.mpr hβ_pos)]
  have hcoef_le7 : Real.log (ρ₀.im / (2 * Real.pi)) / Real.log x + 6 ≤ 1 / β + 7 := by
    have h1 : Real.log (ρ₀.im / (2 * Real.pi)) ≤ L_T T + Real.log 2 := by
      have hle : ρ₀.im / (2 * Real.pi) ≤ 2 * (T / (2 * Real.pi)) := by
        have := div_le_div_of_nonneg_right hγ_hi (by positivity : (0 : ℝ) ≤ 2 * Real.pi)
        linarith only [this, show 2 * T / (2 * Real.pi) = 2 * (T / (2 * Real.pi)) by ring]
      calc Real.log (ρ₀.im / (2 * Real.pi))
          ≤ Real.log (2 * (T / (2 * Real.pi))) := Real.log_le_log (by positivity) hle
        _ = Real.log 2 + L_T T := by rw [Real.log_mul (by norm_num) (by positivity)]; rfl
        _ = L_T T + Real.log 2 := by ring
    have h2 : Real.log (ρ₀.im / (2 * Real.pi)) / Real.log x ≤ 1 / β + Real.log 2 / Real.log x := by
      have hdiv := div_le_div_of_nonneg_right h1 hlogx_pos.le
      have hinv : L_T T / Real.log x = 1 / β := by dsimp only [β]; field_simp [hlogx_pos.ne', hLT_pos.ne']
      linarith only [hdiv, hinv, add_div (L_T T) (Real.log 2) (Real.log x)]
    have h3 : Real.log 2 / Real.log x ≤ 1 :=
      (div_le_one hlogx_pos).mpr (Real.log_le_log (by norm_num) hx2)
    linarith only [h2, h3]
  -- Step 5: Combine `A_H b_*^{α_H} = 1 / (α_H β)`, `D_H log(1 + b_*) - π b_* ≤ const`, and `(1/β + 7) Z_lam`
  have hA_eq : A_H * b_star ^ α_H = 1 / (α_H * β) := by
    dsimp only [b_star, optBStar]
    rw [← Real.rpow_mul (by positivity),
      show -(1 / α_H) * α_H = -1 by field_simp [hα_pos.ne'],
      Real.rpow_neg_one]
    field_simp [hα_pos.ne', hA.ne', hβ_pos.ne']
  have hD_le := D_log_sub_pi_le_const hD hb_pos.le
  have hβ_lt_half : β ≤ 1 / 2 := by
    have h6b : 6 * b_star * β ≤ 2 * Real.pi * b_star * β := by
      have h1 : 6 * b_star ≤ 2 * Real.pi * b_star := by nlinarith only [Real.pi_gt_three, hb_pos]
      exact mul_le_mul_of_nonneg_right h1 hβ_pos.le
    have h6 : 6 * β ≤ 6 * b_star * β := by nlinarith only [hb_ge1, hβ_pos]
    linarith only [h6, h6b, hlam_le1]
  have h1_le_invβ : (1 : ℝ) ≤ 1 / β := (one_le_div hβ_pos).mpr (by linarith only [hβ_lt_half])
  have h7Z : 7 * Z_lam (δ₁ * Real.log x) ≤
      (7 * (|Real.log (α_H * A_H)| / α_H + 3)) / β := by
    have hlog_nn : 0 ≤ Real.log (1 / β) := Real.log_nonneg h1_le_invβ
    have hθ_log : θ_H * Real.log (1 / β) ≤ 1 / β := by nlinarith only [hθ_le, hlog_inv_β_le, hlog_nn]
    have hconst_nn : 0 ≤ |Real.log (α_H * A_H)| / α_H + 1 := by positivity
    have h1 : 7 * Z_lam (δ₁ * Real.log x) ≤ 7 * (1 / β + (|Real.log (α_H * A_H)| / α_H + 1)) := by
      nlinarith only [hZ_le, hθ_log]
    have h2 : |Real.log (α_H * A_H)| / α_H + 1 ≤ (|Real.log (α_H * A_H)| / α_H + 1) / β := by
      have := mul_le_mul_of_nonneg_left h1_le_invβ hconst_nn
      simpa [div_eq_mul_inv] using this
    rw [show (7 * (|Real.log (α_H * A_H)| / α_H + 3)) / β =
      7 * (1 / β + (|Real.log (α_H * A_H)| / α_H + 2) / β) by ring]
    have h3 : (|Real.log (α_H * A_H)| / α_H + 1) / β ≤ (|Real.log (α_H * A_H)| / α_H + 2) / β :=
      div_le_div_of_nonneg_right (by linarith) hβ_pos.le
    linarith only [h1, h2, h3]
  have hmain_Z : (Real.log (ρ₀.im / (2 * Real.pi)) / Real.log x + 6) * Z_lam (δ₁ * Real.log x) ≤
      (θ_H / β) * Real.log (1 / β) +
      (|Real.log (α_H * A_H)| / α_H + 1 + 7 * (|Real.log (α_H * A_H)| / α_H + 3)) / β := by
    have h1 := mul_le_mul_of_nonneg_right hcoef_le7 hZ_nn
    have h2 : (1 / β) * Z_lam (δ₁ * Real.log x) ≤
        (θ_H / β) * Real.log (1 / β) + (|Real.log (α_H * A_H)| / α_H + 1) / β := by
      have hm := mul_le_mul_of_nonneg_left hZ_le (by positivity : (0 : ℝ) ≤ 1 / β)
      linarith [show (1 / β) * (θ_H * Real.log (1 / β) + |Real.log (α_H * A_H)| / α_H + 1) =
        (θ_H / β) * Real.log (1 / β) + (|Real.log (α_H * A_H)| / α_H + 1) / β by ring]
    linarith [show (1 / β + 7) * Z_lam (δ₁ * Real.log x) = (1 / β) * Z_lam (δ₁ * Real.log x) + 7 * Z_lam (δ₁ * Real.log x) by ring,
      add_div (|Real.log (α_H * A_H)| / α_H + 1) (7 * (|Real.log (α_H * A_H)| / α_H + 3)) β]
  have hD_div : D_H * (Real.pi + |Real.log (Real.pi / (D_H + 1))|) ≤
      (D_H * (Real.pi + |Real.log (Real.pi / (D_H + 1))|)) / β := by
    have hnn : 0 ≤ D_H * (Real.pi + |Real.log (Real.pi / (D_H + 1))|) := by positivity
    simpa [div_eq_mul_inv] using mul_le_mul_of_nonneg_left h1_le_invβ hnn
  have hCopt_eq : C_opt_shift α_H A_H D_H / β =
      (|Real.log (α_H * A_H)| / α_H + 1 + 7 * (|Real.log (α_H * A_H)| / α_H + 3)) / β +
      1 / (α_H * β) +
      (D_H * (Real.pi + |Real.log (Real.pi / (D_H + 1))|)) / β +
      11 / β := by
    unfold C_opt_shift; field_simp [hα_pos.ne', hβ_pos.ne']; ring
  have h11_nn : 0 ≤ 11 / β := by positivity
  linarith


/-! ## 3. Concrete Non-Vacuity Witness -/

/-- Concrete non-vacuity witness for `OptLambdaBFHMajorant`:
at `α_H = 2, A_H = 1, β = 1/8`, `optBStar 2 1 (1/8) = 2` and `W_delta_opt_lambda_majorant` yields `C_U > 0`. -/
example :
    optBStar 2 1 (1 / 8) = 2 ∧ ∃ C_U : ℝ, 0 < C_U := by
  refine ⟨?_, ?_⟩
  · unfold optBStar
    have h1 : (2 : ℝ) * 1 * (1 / 8) = (2 : ℝ) ^ (-(2 : ℝ)) := by norm_num
    rw [h1, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  · obtain ⟨C_U, hCU, _⟩ := W_delta_opt_lambda_majorant
    exact ⟨C_U, hCU⟩

end

end MultiscaleBulk.OptB2Closure
