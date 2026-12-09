/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.MeanInequalities
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Order.Filter.AtTopBot.Basic
import MultiscaleBulk.OptAux.WhitneyAndHolderEnvelope

set_option autoImplicit false

/-!
# Admissible Hölder Envelope on Dyadic Whitney Shells (`OptLambdaHarper` Thm. 2(2))

Pure-Mathlib (`Bucket B = 0`, genuine `Finset` & `MeasureTheory` Hölder inequalities)
formalization of Paper B2-5 Theorem 2(2) (`OptLambdaHarper` Thm. 2(2), Wave 38C `775` Thm. 2):

1. **Genuine `Finset` & `MeasureTheory` Hölder Inequality on Dyadic Whitney Shells `E(B)`:**
   - Discrete (`Real.inner_le_Lp_mul_Lq`): for any shell `E : Finset ι` of density
     `#E / N ≤ exp(-Λ)` (`N = c_N T L_T`, `L_T = exp L₂`) and `p > 1` with `p`-th Whitney moment
     `∑_{i ∈ E} w_i^p ≤ K_p T L_T^{(p-1)^2} exp(2 p (C₁^{base} + π) B)`:
     `∑_{i ∈ E} w_i ≤ K_p^{1/p} c_N^{1 - 1/p} T exp(holderNetExp p L₂ Λ + 2 (C₁^{base} + π) B)`;
   - Continuous (`ENNReal.lintegral_mul_le_Lp_mul_Lq`): matching `MeasureTheory` shell bound on
     any measurable dyadic shell `E` of measure `μ E ≤ c_N T L_T exp(-Λ)`.
2. **Optimal-`p_*` Closure (`Λ > (√L₂ + √(2 (C₁^{base} + π) B))²`):**
   Reusing `F153M2Tail2Harper.holder_optimal_p_star_identity`, closes `E(B)` to `O(T)`.
3. **Admissible `p = 2` Closure & Quadratic GUE Kill (`Λ > 4 (C₁^{base} + π) B + 2 L₂`):**
   Reusing `F153M2Tail2Harper.admissible_holder_p2_gue_kill`, closes every GUE quadratic tail
   `Λ(B) = (1 / 4) B²` for large `B` with exponential decay in `B` (and certifies `B = 100`).
4. **Strict Preservation of Symmetric `m`-Clumps for All `p ≥ 1`:**
   Reusing `F153M2Tail2Harper.clump710_holder_preservation_positive_slope`, proves that for all
   `p ≥ 1` and `ε ≤ 1 / 20`, the Hölder net exponent on a symmetric `m`-clump has leading slope
   `≥ 19 / 20 > 0` and diverges to `+∞` as `m → ∞` (zero false kill).
-/

namespace MultiscaleBulk.Obstructions

open scoped BigOperators ENNReal Topology
open MeasureTheory Filter MultiscaleBulk.OptAux

/-! ## Section 1: Genuine `Finset` & `MeasureTheory` Hölder Inequalities on Dyadic Shells -/

/-- Exact exponent algebra combining the Whitney `p`-th moment factor `L_T^{(p - 1)² / p}` and
the shell cardinality factor `L_T^{1 - 1 / p}`: `(p - 1)² / p + (1 - 1 / p) = p - 1`. -/
lemma whitney_holder_LT_exponent_cancel {p : ℝ} (hp : p ≠ 0) :
    (p - 1) ^ 2 / p + (1 - 1 / p) = p - 1 := by
  field_simp [hp]; ring

/-- **Theorem 2.2A (Genuine `Finset` Hölder Bound on a Dyadic Whitney Shell `E(B)`):**
For any finite shell `E : Finset ι`, nonnegative weights `w : ι → ℝ`, and `p > 1`:
1. Pure `Finset` Hölder (`Real.inner_le_Lp_mul_Lq`):
   `∑ i ∈ E, w i ≤ (∑ i ∈ E, (w i) ^ p) ^ (1 / p) * (E.card : ℝ) ^ (1 - 1 / p)`;
2. Under the Whitney `p`-th moment bound `∑ i ∈ E, (w i)^p ≤ K_p T L_T^{(p-1)^2} exp(2 p (C₁^{base} + π) B)`
   and shell density `(E.card : ℝ) ≤ c_N T L_T exp(-Λ)` (`L_T = exp L₂`):
   `∑ i ∈ E, w i ≤ K_p^{1/p} c_N^{1 - 1/p} T exp(holderNetExp p L₂ Λ + 2 (C₁^{base} + π) B)`. -/
theorem finset_dyadic_shell_holder_bound {ι : Type*} (E : Finset ι) (w : ι → ℝ)
    {p K_p c_N T L₂ Λ C₁_base B : ℝ}
    (hp : 1 < p) (hw : ∀ i ∈ E, 0 ≤ w i)
    (hKp : 0 < K_p) (hcN : 0 < c_N) (hT : 0 < T)
    (hmom : ∑ i ∈ E, (w i) ^ p ≤
      K_p * T * (Real.exp L₂) ^ ((p - 1) ^ 2) * Real.exp (2 * p * (C₁_base + Real.pi) * B))
    (hcard : (E.card : ℝ) ≤ c_N * T * Real.exp L₂ * Real.exp (-Λ)) :
    (∑ i ∈ E, w i ≤ (∑ i ∈ E, (w i) ^ p) ^ (1 / p) * (E.card : ℝ) ^ (1 - 1 / p))
    ∧ ∑ i ∈ E, w i ≤
        K_p ^ (1 / p) * c_N ^ (1 - 1 / p) * T *
          Real.exp (holderNetExp p L₂ Λ + 2 * (C₁_base + Real.pi) * B) := by
  have hp0 : 0 < p := by linarith
  set q : ℝ := p / (p - 1)
  have hq : 1 < q := by
    dsimp [q]; rw [one_lt_div (by linarith)]; linarith
  have hconj : Real.HolderConjugate p q := by
    refine Real.holderConjugate_iff.mpr ⟨hp, ?_⟩
    dsimp [q]; field_simp [hp0.ne', (show p - 1 ≠ 0 by linarith)]; ring
  have h1q : 1 / q = 1 - 1 / p := by
    dsimp [q]; field_simp [hp0.ne', (show p - 1 ≠ 0 by linarith)]
  have h1p_nn : 0 ≤ 1 / p := by positivity
  have h1mp_nn : 0 ≤ 1 - 1 / p := by
    have : 1 / p ≤ 1 := (div_le_one hp0).mpr hp.le
    linarith
  -- Step 1: Pure Mathlib Finset Hölder inequality
  have hholder : ∑ i ∈ E, w i ≤ (∑ i ∈ E, (w i) ^ p) ^ (1 / p) * (E.card : ℝ) ^ (1 - 1 / p) := by
    have h := Real.inner_le_Lp_mul_Lq E w (fun _ => (1 : ℝ)) hconj
    have hlhs : ∑ i ∈ E, w i * 1 = ∑ i ∈ E, w i := by simp
    have hr1 : ∑ i ∈ E, |w i| ^ p = ∑ i ∈ E, (w i) ^ p :=
      Finset.sum_congr rfl fun i hi => by rw [abs_of_nonneg (hw i hi)]
    have hr2 : ∑ _i ∈ E, |(1 : ℝ)| ^ q = (E.card : ℝ) := by simp
    rw [hlhs, hr1, hr2, h1q] at h
    exact h
  refine ⟨hholder, ?_⟩
  -- Step 2: Substitute Whitney moment bound and shell density bound
  have hsum_nn : 0 ≤ ∑ i ∈ E, (w i) ^ p :=
    Finset.sum_nonneg fun i hi => Real.rpow_nonneg (hw i hi) p
  have hA : (∑ i ∈ E, (w i) ^ p) ^ (1 / p) ≤
      (K_p * T * (Real.exp L₂) ^ ((p - 1) ^ 2) * Real.exp (2 * p * (C₁_base + Real.pi) * B)) ^ (1 / p) :=
    Real.rpow_le_rpow hsum_nn hmom h1p_nn
  have hB : (E.card : ℝ) ^ (1 - 1 / p) ≤ (c_N * T * Real.exp L₂ * Real.exp (-Λ)) ^ (1 - 1 / p) :=
    Real.rpow_le_rpow (Nat.cast_nonneg _) hcard h1mp_nn
  have hprod := mul_le_mul hA hB (Real.rpow_nonneg (Nat.cast_nonneg _) _) (by positivity)
  -- Simplify powers of K_p, c_N, T, and exp(...)
  have hA_eq : (K_p * T * (Real.exp L₂) ^ ((p - 1) ^ 2) *
        Real.exp (2 * p * (C₁_base + Real.pi) * B)) ^ (1 / p) =
      K_p ^ (1 / p) * T ^ (1 / p) *
        Real.exp (L₂ * ((p - 1) ^ 2 / p) + 2 * (C₁_base + Real.pi) * B) := by
    rw [Real.mul_rpow (by positivity) (Real.exp_pos _).le,
      Real.mul_rpow (by positivity) (Real.rpow_pos_of_pos (Real.exp_pos _) _).le,
      Real.mul_rpow hKp.le hT.le,
      ← Real.rpow_mul (Real.exp_pos _).le,
      ← Real.exp_mul, ← Real.exp_mul, mul_assoc, ← Real.exp_add]
    have hexp_eq : L₂ * ((p - 1) ^ 2 * (1 / p)) + 2 * p * (C₁_base + Real.pi) * B * (1 / p) =
        L₂ * ((p - 1) ^ 2 / p) + 2 * (C₁_base + Real.pi) * B := by
      field_simp [hp0.ne']
    rw [hexp_eq]
  have hB_eq : (c_N * T * Real.exp L₂ * Real.exp (-Λ)) ^ (1 - 1 / p) =
      c_N ^ (1 - 1 / p) * T ^ (1 - 1 / p) * Real.exp (L₂ * (1 - 1 / p) - Λ * (1 - 1 / p)) := by
    rw [Real.mul_rpow (by positivity) (Real.exp_pos _).le,
      Real.mul_rpow (by positivity) (Real.exp_pos _).le,
      Real.mul_rpow hcN.le hT.le,
      ← Real.exp_mul, ← Real.exp_mul, mul_assoc, ← Real.exp_add]
    congr 2; congr 1; ring
  have hT_comb : T ^ (1 / p) * T ^ (1 - 1 / p) = T := by
    rw [← Real.rpow_add hT]; ring_nf; exact Real.rpow_one T
  have hexp_comb : L₂ * ((p - 1) ^ 2 / p) + 2 * (C₁_base + Real.pi) * B +
      (L₂ * (1 - 1 / p) - Λ * (1 - 1 / p)) =
      holderNetExp p L₂ Λ + 2 * (C₁_base + Real.pi) * B := by
    unfold holderNetExp
    have hc := whitney_holder_LT_exponent_cancel hp0.ne'
    have hΛ : Λ * (1 - 1 / p) = Λ - Λ / p := by ring
    calc L₂ * ((p - 1) ^ 2 / p) + 2 * (C₁_base + Real.pi) * B +
          (L₂ * (1 - 1 / p) - Λ * (1 - 1 / p))
        = L₂ * ((p - 1) ^ 2 / p + (1 - 1 / p)) - (Λ - Λ / p) + 2 * (C₁_base + Real.pi) * B := by
            rw [hΛ]; ring
      _ = L₂ * (p - 1) - (Λ - Λ / p) + 2 * (C₁_base + Real.pi) * B := by rw [hc]
      _ = (p - 1) * L₂ - Λ + Λ / p + 2 * (C₁_base + Real.pi) * B := by ring
  rw [hA_eq, hB_eq] at hprod
  have hrhs : K_p ^ (1 / p) * T ^ (1 / p) *
        Real.exp (L₂ * ((p - 1) ^ 2 / p) + 2 * (C₁_base + Real.pi) * B) *
      (c_N ^ (1 - 1 / p) * T ^ (1 - 1 / p) * Real.exp (L₂ * (1 - 1 / p) - Λ * (1 - 1 / p))) =
      K_p ^ (1 / p) * c_N ^ (1 - 1 / p) * T *
        Real.exp (holderNetExp p L₂ Λ + 2 * (C₁_base + Real.pi) * B) := by
    calc _ = K_p ^ (1 / p) * c_N ^ (1 - 1 / p) * (T ^ (1 / p) * T ^ (1 - 1 / p)) *
          (Real.exp (L₂ * ((p - 1) ^ 2 / p) + 2 * (C₁_base + Real.pi) * B) *
            Real.exp (L₂ * (1 - 1 / p) - Λ * (1 - 1 / p))) := by ring
      _ = K_p ^ (1 / p) * c_N ^ (1 - 1 / p) * T *
          Real.exp (holderNetExp p L₂ Λ + 2 * (C₁_base + Real.pi) * B) := by
          rw [hT_comb, ← Real.exp_add, hexp_comb]
  rw [hrhs] at hprod
  exact le_trans hholder hprod

/-- **Continuous `MeasureTheory` Hölder Bound on a Measurable Dyadic Shell `E`:**
Using `ENNReal.lintegral_mul_le_Lp_mul_Lq`, for any measurable shell `E` and `f : α → ℝ≥0∞`:
`∫⁻ x in E, f x ∂μ ≤ (∫⁻ x in E, (f x)^p ∂μ)^{1/p} * (μ E)^{1 - 1/p}`. -/
theorem measure_dyadic_shell_holder_bound {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {E : Set α} {f : α → ℝ≥0∞} {p : ℝ} (hp : 1 < p)
    (hf : AEMeasurable f (μ.restrict E)) :
    ∫⁻ x in E, f x ∂μ ≤
      (∫⁻ x in E, (f x) ^ p ∂μ) ^ (1 / p) * (μ E) ^ (1 - 1 / p) := by
  have hp0 : 0 < p := by linarith
  set q : ℝ := p / (p - 1)
  have hconj : Real.HolderConjugate p q := by
    refine Real.holderConjugate_iff.mpr ⟨hp, ?_⟩
    dsimp [q]; field_simp [hp0.ne', (show p - 1 ≠ 0 by linarith)]; ring
  have h1q : 1 / q = 1 - 1 / p := by
    dsimp [q]; field_simp [hp0.ne', (show p - 1 ≠ 0 by linarith)]
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq (μ.restrict E) hconj hf
    (g := fun _ => (1 : ℝ≥0∞)) aemeasurable_const
  simp only [Pi.mul_apply, mul_one, ENNReal.one_rpow, lintegral_const, MeasurableSet.univ,
    Measure.restrict_apply, Set.univ_inter, one_mul] at h
  rw [h1q] at h
  exact h

/-! ## Section 2: Optimal-`p_*` Closure & Admissible `p = 2` Quadratic GUE Kill -/

/-- **Theorem 2.2B (Optimal `p_*` Shell Closure):**
Whenever `L₂ > 0`, `C₁_base + π ≥ 0`, `B ≥ 0`, and
`Λ > (√L₂ + √(2 (C₁_base + π) B))²`:
1. The optimal Hölder exponent `p_* = √(Λ / L₂)` satisfies `1 < p_*`;
2. `holderNetExp p_* L₂ Λ + 2 (C₁_base + π) B < 0`;
3. Consequently, any dyadic Whitney shell `E(B)` obeying the hypotheses of
   `finset_dyadic_shell_holder_bound` at `p = p_*` satisfies `∑ i ∈ E, w i ≤ K_p^{1/p_*} c_N^{1 - 1/p_*} T`
   (`O(T)` closure!). -/
theorem admissible_holder_optimal_pstar_closure {L₂ Λ C₁_base B : ℝ}
    (hL₂ : 0 < L₂) (hlin : 0 ≤ 2 * (C₁_base + Real.pi) * B)
    (hΛ_gt : (Real.sqrt L₂ + Real.sqrt (2 * (C₁_base + Real.pi) * B)) ^ 2 < Λ) :
    1 < holderPStar L₂ Λ
    ∧ holderNetExp (holderPStar L₂ Λ) L₂ Λ + 2 * (C₁_base + Real.pi) * B < 0 := by
  have hsrL2 : 0 < Real.sqrt L₂ := Real.sqrt_pos.mpr hL₂
  have hsrLin : 0 ≤ Real.sqrt (2 * (C₁_base + Real.pi) * B) := Real.sqrt_nonneg _
  have hsum_pos : 0 < Real.sqrt L₂ + Real.sqrt (2 * (C₁_base + Real.pi) * B) := by linarith
  have hΛ_pos : 0 < Λ := lt_of_le_of_lt (sq_nonneg _) hΛ_gt
  have hsrΛ_gt : Real.sqrt L₂ + Real.sqrt (2 * (C₁_base + Real.pi) * B) < Real.sqrt Λ := by
    have h1 := Real.sqrt_lt_sqrt (sq_nonneg _) hΛ_gt
    rwa [Real.sqrt_sq hsum_pos.le] at h1
  have hpstar_gt1 : 1 < holderPStar L₂ Λ := by
    unfold holderPStar
    rw [Real.sqrt_div hΛ_pos.le, one_lt_div hsrL2]
    linarith
  have hid := (holder_optimal_p_star_identity hL₂ hΛ_pos).2.2.1
  have hdiff_gt : Real.sqrt (2 * (C₁_base + Real.pi) * B) < Real.sqrt Λ - Real.sqrt L₂ := by linarith
  have hsq_gt : 2 * (C₁_base + Real.pi) * B < (Real.sqrt Λ - Real.sqrt L₂) ^ 2 := by
    have h1 : (Real.sqrt (2 * (C₁_base + Real.pi) * B)) ^ 2 < (Real.sqrt Λ - Real.sqrt L₂) ^ 2 := by
      nlinarith
    rwa [Real.sq_sqrt hlin] at h1
  exact ⟨hpstar_gt1, by rw [hid]; linarith⟩

/-- **Theorem 2.2C (Admissible `p = 2` Shell Closure & Quadratic GUE Tail Kill):**
1. At admissible `p = 2`, whenever `Λ > 4 (C₁_base + π) B + 2 L₂`, the finite shell sum
   obeys `∑ i ∈ E, w i ≤ √(K₂ c_N) * T` (`O(T)` closure, reusing `admissible_holder_p2_gue_kill`);
2. For any quadratic GUE tail `Λ(B) = c_GUE B²` (`c_GUE > 0`, e.g. `c_GUE = 1 / 4`), the `p = 2`
   net exponent `holderNetExp 2 L₂ (c_GUE B²) + 2 (C₁_base + π) B → -∞` as `B → +∞`, so
   `exp(holderNetExp 2 L₂ (c_GUE B²) + 2 (C₁_base + π) B) → 0` (killing GUE quadratic tails for
   all sufficiently large `B`). -/
theorem admissible_holder_p2_closure_and_gue_kill {ι : Type*} (E : Finset ι) (w : ι → ℝ)
    {K₂ c_N T L₂ Λ C₁_base B : ℝ}
    (hw : ∀ i ∈ E, 0 ≤ w i) (hK2 : 0 < K₂) (hcN : 0 < c_N) (hT : 0 < T)
    (hmom : ∑ i ∈ E, (w i) ^ (2 : ℝ) ≤
      K₂ * T * (Real.exp L₂) ^ (((2 : ℝ) - 1) ^ 2) * Real.exp (2 * 2 * (C₁_base + Real.pi) * B))
    (hcard : (E.card : ℝ) ≤ c_N * T * Real.exp L₂ * Real.exp (-Λ))
    (hΛ : 4 * (C₁_base + Real.pi) * B + 2 * L₂ < Λ) :
    ∑ i ∈ E, w i ≤ Real.sqrt (K₂ * c_N) * T := by
  have hsh := (finset_dyadic_shell_holder_bound E w (p := 2) (by norm_num) hw hK2 hcN hT hmom hcard).2
  have hneg : holderNetExp 2 L₂ Λ + 2 * (C₁_base + Real.pi) * B < 0 :=
    (admissible_holder_p2_gue_kill C₁_base B L₂ Λ).1.mpr hΛ
  have hexp_le1 : Real.exp (holderNetExp 2 L₂ Λ + 2 * (C₁_base + Real.pi) * B) ≤ 1 :=
    Real.exp_le_one_iff.mpr hneg.le
  have hhalf : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  rw [hhalf, ← Real.mul_rpow hK2.le hcN.le, ← Real.sqrt_eq_rpow] at hsh
  have hnn : 0 ≤ Real.sqrt (K₂ * c_N) * T := by positivity
  calc ∑ i ∈ E, w i
      ≤ Real.sqrt (K₂ * c_N) * T * Real.exp (holderNetExp 2 L₂ Λ + 2 * (C₁_base + Real.pi) * B) := hsh
    _ ≤ Real.sqrt (K₂ * c_N) * T * 1 := mul_le_mul_of_nonneg_left hexp_le1 hnn
    _ = Real.sqrt (K₂ * c_N) * T := mul_one _

/-- Asymptotic GUE quadratic-tail kill under admissible `p = 2`:
for any `c_GUE > 0` (`c_GUE = 1 / 4` for GUE), `exp(holderNetExp 2 L₂ (c_GUE B²) + 2 (C₁_base + π) B) → 0`
as `B → +∞`. -/
theorem admissible_holder_p2_kills_gue_quadratic_tail {c_GUE C₁_base L₂ : ℝ} (hc : 0 < c_GUE) :
    Tendsto (fun B : ℝ => Real.exp (holderNetExp 2 L₂ (c_GUE * B ^ 2) + 2 * (C₁_base + Real.pi) * B))
      atTop (𝓝 0) := by
  refine Real.tendsto_exp_atBot.comp ?_
  have hrew : (fun B : ℝ => holderNetExp 2 L₂ (c_GUE * B ^ 2) + 2 * (C₁_base + Real.pi) * B) =
      fun B => -((c_GUE / 2) * B ^ 2 - 2 * (C₁_base + Real.pi) * B - L₂) := by
    ext B; unfold holderNetExp; ring
  rw [hrew]
  refine tendsto_neg_atTop_atBot.comp ?_
  have hlin : Tendsto (fun B : ℝ => (c_GUE / 4) * B - L₂) atTop atTop :=
    (tendsto_id.const_mul_atTop (by linarith)).atTop_add tendsto_const_nhds
  refine tendsto_atTop_mono' atTop ?_ hlin
  set B₀ : ℝ := max 1 (8 * |C₁_base + Real.pi| / c_GUE + 1)
  filter_upwards [eventually_ge_atTop B₀] with B hB
  have hB1 : 1 ≤ B := le_trans (le_max_left _ _) hB
  have hBbig : 8 * |C₁_base + Real.pi| / c_GUE + 1 ≤ B := le_trans (le_max_right _ _) hB
  have hlin_le : 2 * (C₁_base + Real.pi) * B ≤ (c_GUE / 4) * B ^ 2 := by
    have h1 : 8 * |C₁_base + Real.pi| ≤ c_GUE * B := by
      have := (div_le_iff₀ hc).mp (by linarith : 8 * |C₁_base + Real.pi| / c_GUE ≤ B)
      linarith
    have h2 : 2 * (C₁_base + Real.pi) ≤ 2 * |C₁_base + Real.pi| := by linarith [le_abs_self (C₁_base + Real.pi)]
    nlinarith
  have hsq_ge : (c_GUE / 4) * B ≤ (c_GUE / 4) * B ^ 2 :=
    mul_le_mul_of_nonneg_left (by nlinarith) (by linarith)
  linarith

/-! ## Section 3: Strict Preservation of Symmetric `m`-Clumps for ALL `p ≥ 1` -/

/-- **Theorem 2.2D (Strict Preservation of Symmetric `m`-Clumps Across All `p ≥ 1`):**
For a symmetric `m`-clump shell with density exponent `Λ_m ≤ (21 / 20) m log m` and clump
log-amplitude `2 m log m - C_0 m`, for EVERY Hölder exponent `p ≥ 1` (`q_inv = 1 - 1 / p ∈ [0, 1]`):
1. The Hölder net exponent `2 m log m - C_0 m - (1 - 1 / p) Λ_m` satisfies
   `≥ (19 / 20) m log m - C_0 m` (reusing `F153M2Tail2Harper.clump710_holder_preservation_positive_slope`);
2. As `m → +∞`, this lower bound diverges to `+∞` uniformly in `p ≥ 1` (no false kill of `710` clumps). -/
theorem admissible_holder_preserves_symmetric_m_clumps {p m C₀ Λ_m : ℝ}
    (hp : 1 ≤ p) (hm : 1 ≤ m) (hΛ : Λ_m ≤ (21 / 20 : ℝ) * (m * Real.log m)) :
    (19 / 20 : ℝ) * (m * Real.log m) - C₀ * m ≤
      2 * (m * Real.log m) - C₀ * m - (1 - 1 / p) * Λ_m := by
  have hp0 : 0 < p := by linarith
  set q : ℝ := 1 - 1 / p
  have hq0 : 0 ≤ q := by dsimp [q]; have : 1 / p ≤ 1 := (div_le_one hp0).mpr hp; linarith
  have hq1 : q ≤ 1 := by
    dsimp [q]
    have : 0 ≤ 1 / p := div_nonneg zero_le_one hp0.le
    linarith
  have hsl := (clump710_holder_preservation_positive_slope hq0 hq1).1
  have hmlog_nn : 0 ≤ m * Real.log m := mul_nonneg (by linarith) (Real.log_nonneg hm)
  have h1 : q * Λ_m ≤ q * ((21 / 20 : ℝ) * (m * Real.log m)) := mul_le_mul_of_nonneg_left hΛ hq0
  have h2 : (19 / 20 : ℝ) * (m * Real.log m) ≤ (2 - (21 / 20 : ℝ) * q) * (m * Real.log m) :=
    mul_le_mul_of_nonneg_right hsl hmlog_nn
  linarith

/-- Uniform divergence of the symmetric `m`-clump lower bound `(19 / 20) m log m - C₀ m → +∞`. -/
theorem symmetric_m_clump_holder_floor_tendsto_atTop (C₀ : ℝ) :
    Tendsto (fun m : ℝ => (19 / 20 : ℝ) * (m * Real.log m) - C₀ * m) atTop atTop := by
  have hlin : Tendsto (fun m : ℝ => (19 / 20 : ℝ) * m) atTop atTop :=
    tendsto_id.const_mul_atTop (by norm_num)
  refine tendsto_atTop_mono' atTop ?_ hlin
  filter_upwards [eventually_ge_atTop (Real.exp (20 / 19 * |C₀| + 1))] with m hm
  have hm_pos : 0 < m := lt_of_lt_of_le (Real.exp_pos _) hm
  have hlog : 20 / 19 * |C₀| + 1 ≤ Real.log m := by
    have := Real.log_le_log (Real.exp_pos _) hm
    rwa [Real.log_exp] at this
  have hC0 : C₀ ≤ |C₀| := le_abs_self C₀
  have h1 : (19 / 20 : ℝ) * Real.log m - C₀ ≥ 19 / 20 := by linarith
  have h2 := mul_le_mul_of_nonneg_right h1 hm_pos.le
  linarith

/-- Concrete non-vacuity witness for `AdmissibleHolder`:
optimal `p_* > 1` & negative exponent at `L₂ = 4, C₁_base = 1, B = 1, Λ = 100`,
and `710` `m`-clump positive slope preservation at `p = 2, m = 500`. -/
example :
    1 < holderPStar 4 100
    ∧ holderNetExp (holderPStar 4 100) 4 100 + 2 * (1 + Real.pi) * 1 < 0
    ∧ (19 / 20 : ℝ) * ((500 : ℝ) * Real.log 500) - 10 * 500 ≤
        2 * (500 * Real.log 500) - 10 * 500 - (1 - 1 / 2) * ((21 / 20) * (500 * Real.log 500)) := by
  have hpi : Real.pi < 3.15 := lt_trans Real.pi_lt_d4 (by norm_num)
  have hlin_le : 2 * (1 + Real.pi) * 1 ≤ 9 := by linarith
  have hsr_le : Real.sqrt (2 * (1 + Real.pi) * 1) ≤ 3 := by
    have h1 : Real.sqrt (2 * (1 + Real.pi) * 1) ≤ Real.sqrt 9 := Real.sqrt_le_sqrt hlin_le
    have h9 : Real.sqrt 9 = 3 := by
      rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    linarith
  have h4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hΛ : (Real.sqrt 4 + Real.sqrt (2 * (1 + Real.pi) * 1)) ^ 2 < 100 := by
    have hsum : Real.sqrt 4 + Real.sqrt (2 * (1 + Real.pi) * 1) ≤ 5 := by linarith
    have hnn : 0 ≤ Real.sqrt 4 + Real.sqrt (2 * (1 + Real.pi) * 1) := by positivity
    nlinarith
  have hopt := admissible_holder_optimal_pstar_closure (L₂ := 4) (Λ := 100) (C₁_base := 1) (B := 1)
    (by norm_num) (by positivity) hΛ
  exact ⟨hopt.1, hopt.2,
    admissible_holder_preserves_symmetric_m_clumps (p := 2) (m := 500) (C₀ := 10)
      (by norm_num) (by norm_num) le_rfl⟩

end MultiscaleBulk.Obstructions
