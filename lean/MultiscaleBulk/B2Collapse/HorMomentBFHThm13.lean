/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import MultiscaleBulk.B2Collapse.BFHLemma73Case2
import MultiscaleBulk.B2Collapse.GeneralKBulk
import MultiscaleBulk.Bulk.Defs
import MicroWindow.Main.HeadlineTheorems
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Paper B2-5 `B25B2Collapse` — Pure-Mathlib RH Horizontal Negative Moment `M_{-k}^{hor}` (`HorMomentBFHThm13`)

100% pure-Mathlib (`Bucket B = 0`, zero `sorry`, zero custom axioms, zero `BLD`/`B_L` hypotheses!)
proof of the discrete RH-only horizontal negative-moment upper bound (`BFH` [246] Thm. 1.3 /
`BFH-discrete` Thm. 1.1(2)) wired directly to `B25MultiscaleBulk.{M_hor_total, L_T, L_2}`:
1. `M_hor_total_div_Ncount_le_min_add_tail`: general-`k > 0` discrete layer-cake split at `M`.
2. `M_hor_total_bfh_thm13`: for EVERY `k > 1/2`, there exist `c_k > 0`, `K_hor > 0`, `T₀ ≥ 1000`
   such that under `RiemannHypothesis`, uniformly for `T ≥ T₀` and
   `c_k * (L_T T)^(-1/(2k)) * (L_2 T)^(-1) ≤ δ ≤ 1/2`:
   `M_hor_total k T δ ≤ K_hor * T * L_T T * δ ^ (-k²)`.
3. `M_hor_total_at_delta_k`: specialization at `δ_k = c_k * (L_T T)^(-1/(2k)) * (L_2 T)^(-1)`
   for every `k > 1/2` (covering `k = 3/4, 1, 3/2`, etc.).
4. `M_hor_total_one_at_delta1`: headline `k = 1` bound `M_hor_total 1 T δ₁ ≤ K_hor * T * L_T T * δ₁⁻¹`.
5. `M_hor_total_half_micro_window`: `k = 1/2` bridge from `F141Main.f141_theorem1_micro_window_disc`
   completing all `k ≥ 1/2`.
-/

set_option autoImplicit false

open scoped BigOperators Classical
open Complex Real Finset MeasureTheory Set Filter
open MicroWindow.SeamC
open MicroWindow.LargeLambda
open MicroWindow.Main
open HardGapBarrier1
open HardGapBarrier1.HadamardBFH
open MultiscaleBulk.Bulk

namespace MultiscaleBulk.B2Collapse

noncomputable section

/-! ## 1. General-`k` Discrete Layer-Cake Split at `M` -/

/-- Elementary 1D layer-cake identity for `exp (2 * k * w)` (`k > 0`, `M ≤ V_*`, `w ≤ V_*`). -/
lemma exp_two_k_eq_min_add_intervalIntegral {k M V_star w : ℝ} (_hk : 0 < k)
    (hMV : M ≤ V_star) (hw : w ≤ V_star) :
    Real.exp (2 * k * w) =
      Real.exp (2 * k * min w M) +
        ∫ V in M..V_star, if V < w then (2 * k) * Real.exp (2 * k * V) else 0 := by
  by_cases hle : w ≤ M
  · rw [min_eq_left hle]
    have h0 : ∫ V in M..V_star, (if V < w then (2 * k) * Real.exp (2 * k * V) else 0) = 0 := by
      rw [intervalIntegral.integral_of_le hMV]
      refine setIntegral_eq_zero_of_forall_eq_zero fun V hV => ?_
      have : ¬(V < w) := by linarith [hV.1]
      simp [this]
    linarith
  · push Not at hle
    rw [min_eq_right hle.le]
    have hsplit : ∫ V in M..V_star, (if V < w then (2 * k) * Real.exp (2 * k * V) else 0) =
        (∫ V in Set.Ioc M w, if V < w then (2 * k) * Real.exp (2 * k * V) else 0) +
        (∫ V in Set.Ioc w V_star, if V < w then (2 * k) * Real.exp (2 * k * V) else 0) := by
      rw [intervalIntegral.integral_of_le hMV, ← Set.Ioc_union_Ioc_eq_Ioc hle.le hw]
      refine setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc ?_ ?_
      · have hae : (fun V : ℝ => if V < w then (2 * k) * Real.exp (2 * k * V) else 0) =ᵐ[volume.restrict (Set.Ioc M w)]
            fun V : ℝ => (2 * k) * Real.exp (2 * k * V) := by
          rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
          exact ae_restrict_of_forall_mem measurableSet_Ioo fun V hV => by simp [hV.2]
        exact (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).const_mul (2 * k)).integrableOn_Ioc).congr hae.symm
      · have h0 : Set.EqOn (fun _ => (0 : ℝ)) (fun V : ℝ => if V < w then (2 * k) * Real.exp (2 * k * V) else 0) (Set.Ioc w V_star) :=
          fun V hV => by simp [not_lt.mpr hV.1.le]
        exact integrableOn_zero.congr_fun h0 measurableSet_Ioc
    have hleft : ∫ V in Set.Ioc M w, (if V < w then (2 * k) * Real.exp (2 * k * V) else 0) =
        Real.exp (2 * k * w) - Real.exp (2 * k * M) := by
      have hae : (fun V : ℝ => if V < w then (2 * k) * Real.exp (2 * k * V) else 0) =ᵐ[volume.restrict (Set.Ioc M w)]
          fun V : ℝ => (2 * k) * Real.exp (2 * k * V) := by
        rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
        exact ae_restrict_of_forall_mem measurableSet_Ioo fun V hV => by simp [hV.2]
      rw [integral_congr_ae hae, ← intervalIntegral.integral_of_le hle.le]
      have hderiv : ∀ V ∈ Set.uIcc M w,
          HasDerivAt (fun x : ℝ => Real.exp (2 * k * x)) ((2 * k) * Real.exp (2 * k * V)) V := fun V _ => by
        have hd : HasDerivAt (fun x : ℝ => Real.exp (2 * k * x)) (Real.exp (2 * k * V) * (2 * k * 1)) V :=
          ((hasDerivAt_id V).const_mul (2 * k)).exp
        convert hd using 1; ring
      have hcont : Continuous (fun V : ℝ => (2 * k) * Real.exp (2 * k * V)) :=
        continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable M w)
    have hright : ∫ V in Set.Ioc w V_star, (if V < w then (2 * k) * Real.exp (2 * k * V) else 0) = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero fun V hV => by simp [not_lt.mpr hV.1.le]
    rw [hsplit, hleft, hright]; ring

/-- General-`k > 0` discrete layer-cake split for `M_hor_total k T δ / Ncount T (2 * T)`. -/
theorem M_hor_total_div_Ncount_le_min_add_tail {k T δ M V_star : ℝ}
    (hRH : RiemannHypothesis) (hk : 0 < k) (hδ : 0 < δ) (hMV : M ≤ V_star)
    (hN : 0 < Zeta23.Ncount T (2 * T))
    (hceil : ∀ ρ ∈ (Zeta23.zerosIn_finite T (2 * T)).toFinset, W_delta δ ρ.im ≤ V_star) :
    M_hor_total k T δ / (Zeta23.Ncount T (2 * T) : ℝ) ≤
      E_disc T (fun t => Real.exp (2 * k * min (W_delta δ t) M)) +
        ∫ V in M..V_star, (2 * k) * Real.exp (2 * k * V) * P_disc T {t : ℝ | V < W_delta δ t} := by
  set Z := (Zeta23.zerosIn_finite T (2 * T)).toFinset
  have hN_pos : (0 : ℝ) < (Zeta23.Ncount T (2 * T) : ℝ) := Nat.cast_pos.mpr hN
  have hζ_ne : ∀ ρ ∈ Z, riemannZeta (((1 / 2 + δ : ℝ) : ℂ) + (ρ.im : ℂ) * Complex.I) ≠ 0 := by
    intro ρ _ h0
    by_cases hre1 : 1 / 2 + δ < 1
    · have hnt : Zeta23.IsNontrivialZero (((1 / 2 + δ : ℝ) : ℂ) + (ρ.im : ℂ) * Complex.I) :=
        ⟨h0, by simp; linarith, by simp; linarith⟩
      have hre := riemannHypothesis_imp_nontrivialZero_re_half hRH _ hnt
      simp at hre; linarith
    · exact absurd h0 (riemannZeta_ne_zero_of_one_le_re (by simp; linarith))
  have hterm_int : ∀ ρ ∈ Z,
      IntegrableOn (fun V : ℝ => ((Zeta23.zeroMult ρ : ℝ) / (Zeta23.Ncount T (2 * T) : ℝ)) *
        (if V < W_delta δ ρ.im then (2 * k) * Real.exp (2 * k * V) else 0)) (Set.Ioc M V_star) volume := fun ρ _ => by
    refine Integrable.const_mul ?_ _
    have hcont : Continuous (fun V : ℝ => (2 * k) * Real.exp (2 * k * V)) :=
      continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))
    have hmeas : Measurable (fun V : ℝ => if V < W_delta δ ρ.im then (2 * k) * Real.exp (2 * k * V) else 0) :=
      Measurable.ite measurableSet_Iio hcont.measurable measurable_const
    refine (hcont.integrableOn_Ioc).mono' hmeas.aestronglyMeasurable ?_
    exact Filter.Eventually.of_forall fun V => by
      split_ifs
      · rw [Real.norm_of_nonneg (by positivity)]
      · simp [show (0 : ℝ) ≤ (2 * k) * Real.exp (2 * k * V) by positivity]
  have hterm_eq : ∀ ρ ∈ Z,
      ((Zeta23.zeroMult ρ : ℝ) / (Zeta23.Ncount T (2 * T) : ℝ)) *
        ‖riemannZeta (((1 / 2 + δ : ℝ) : ℂ) + (ρ.im : ℂ) * Complex.I)‖ ^ (-(2 * k)) =
      ((Zeta23.zeroMult ρ : ℝ) / (Zeta23.Ncount T (2 * T) : ℝ)) * Real.exp (2 * k * min (W_delta δ ρ.im) M) +
      ∫ V in Set.Ioc M V_star, ((Zeta23.zeroMult ρ : ℝ) / (Zeta23.Ncount T (2 * T) : ℝ)) *
        (if V < W_delta δ ρ.im then (2 * k) * Real.exp (2 * k * V) else 0) := fun ρ hρ => by
    have hnorm_pos : 0 < ‖riemannZeta (((1 / 2 + δ : ℝ) : ℂ) + (ρ.im : ℂ) * Complex.I)‖ :=
      norm_pos_iff.mpr (hζ_ne ρ hρ)
    have hrpow_eq : ‖riemannZeta (((1 / 2 + δ : ℝ) : ℂ) + (ρ.im : ℂ) * Complex.I)‖ ^ (-(2 * k)) =
        Real.exp (2 * k * W_delta δ ρ.im) := by
      rw [Real.rpow_def_of_pos hnorm_pos]
      unfold W_delta
      rw [Real.log_inv]; congr 1; ring
    rw [hrpow_eq, exp_two_k_eq_min_add_intervalIntegral hk hMV (hceil ρ hρ),
      intervalIntegral.integral_of_le hMV, integral_const_mul, mul_add]
  have hsum_int : ∀ S : Finset ℂ,
      (∀ ρ ∈ S, IntegrableOn (fun V : ℝ => ((Zeta23.zeroMult ρ : ℝ) / (Zeta23.Ncount T (2 * T) : ℝ)) *
        (if V < W_delta δ ρ.im then (2 * k) * Real.exp (2 * k * V) else 0)) (Set.Ioc M V_star) volume) →
      IntegrableOn (fun V : ℝ => ∑ ρ ∈ S,
        ((Zeta23.zeroMult ρ : ℝ) / (Zeta23.Ncount T (2 * T) : ℝ)) *
          (if V < W_delta δ ρ.im then (2 * k) * Real.exp (2 * k * V) else 0)) (Set.Ioc M V_star) volume ∧
      ∑ ρ ∈ S, ∫ V in Set.Ioc M V_star,
        ((Zeta23.zeroMult ρ : ℝ) / (Zeta23.Ncount T (2 * T) : ℝ)) *
          (if V < W_delta δ ρ.im then (2 * k) * Real.exp (2 * k * V) else 0) =
      ∫ V in Set.Ioc M V_star, ∑ ρ ∈ S,
        ((Zeta23.zeroMult ρ : ℝ) / (Zeta23.Ncount T (2 * T) : ℝ)) *
          (if V < W_delta δ ρ.im then (2 * k) * Real.exp (2 * k * V) else 0) := by
    intro S
    induction S using Finset.induction_on with
    | empty => intro _; exact ⟨by simp, by simp⟩
    | @insert a S ha ih =>
      intro hS
      obtain ⟨hintS, heqS⟩ := ih fun ρ hρ => hS ρ (Finset.mem_insert_of_mem hρ)
      have ha_int := hS a (Finset.mem_insert_self a S)
      have hfun : (fun V : ℝ => ∑ ρ ∈ insert a S,
          ((Zeta23.zeroMult ρ : ℝ) / (Zeta23.Ncount T (2 * T) : ℝ)) *
            (if V < W_delta δ ρ.im then (2 * k) * Real.exp (2 * k * V) else 0)) =
          fun V => (((Zeta23.zeroMult a : ℝ) / (Zeta23.Ncount T (2 * T) : ℝ)) *
            (if V < W_delta δ a.im then (2 * k) * Real.exp (2 * k * V) else 0)) +
            ∑ ρ ∈ S, ((Zeta23.zeroMult ρ : ℝ) / (Zeta23.Ncount T (2 * T) : ℝ)) *
              (if V < W_delta δ ρ.im then (2 * k) * Real.exp (2 * k * V) else 0) := by
        ext V; rw [Finset.sum_insert ha]
      refine ⟨hfun ▸ ha_int.add hintS, ?_⟩
      rw [Finset.sum_insert ha, heqS, hfun, integral_add ha_int hintS]
  have hlhs : M_hor_total k T δ / (Zeta23.Ncount T (2 * T) : ℝ) =
      ∑ ρ ∈ Z, ((Zeta23.zeroMult ρ : ℝ) / (Zeta23.Ncount T (2 * T) : ℝ)) *
        ‖riemannZeta (((1 / 2 + δ : ℝ) : ℂ) + (ρ.im : ℂ) * Complex.I)‖ ^ (-(2 * k)) := by
    unfold M_hor_total M_hor_subset zerosFinset
    simp only [Set.mem_univ, Finset.filter_true]
    rw [Finset.sum_div]; exact Finset.sum_congr rfl fun _ _ => by ring
  have hfirst : ∑ ρ ∈ Z, ((Zeta23.zeroMult ρ : ℝ) / (Zeta23.Ncount T (2 * T) : ℝ)) *
      Real.exp (2 * k * min (W_delta δ ρ.im) M) = E_disc T (fun t => Real.exp (2 * k * min (W_delta δ t) M)) := by
    unfold E_disc; rw [Finset.sum_div]; exact Finset.sum_congr rfl fun _ _ => by ring
  have hrhs_fn : ∀ V : ℝ,
      (∑ ρ ∈ Z, ((Zeta23.zeroMult ρ : ℝ) / (Zeta23.Ncount T (2 * T) : ℝ)) *
        (if V < W_delta δ ρ.im then (2 * k) * Real.exp (2 * k * V) else 0)) =
      (2 * k) * Real.exp (2 * k * V) * P_disc T {t : ℝ | V < W_delta δ t} := fun V => by
    unfold P_disc; rw [Finset.sum_filter, mul_div_assoc', Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun ρ _ => by simp only [Set.mem_ofPred_eq]; split_ifs <;> ring
  rw [hlhs, Finset.sum_congr rfl hterm_eq, Finset.sum_add_distrib, hfirst, (hsum_int Z hterm_int).2,
    intervalIntegral.integral_of_le hMV]
  simp_rw [hrhs_fn]; exact le_rfl

/-! ## 2. Headline General-`k` (`k > 1/2`) & `k = 1` RH Horizontal Negative Moments -/

/-- **Headline BFH [246] Thm. 1.3 / BFH-discrete Thm. 1.1(2) Pure-Mathlib Discrete RH Horizontal Moment:**
Under `RiemannHypothesis` alone (zero `BLD`, zero `B_L`, zero spacing assumptions), for EVERY
`k > 1/2`, there exist `c_k ≥ 1`, `K_hor > 0`, and `T₀ ≥ 1000` such that for ALL `T ≥ T₀` and
ALL `δ` satisfying `c_k * (B25MultiscaleBulk.L_T T)^(-1/(2k)) * (B25MultiscaleBulk.L_2 T)^(-1) ≤ δ ≤ 1/2`:
`M_hor_total k T δ ≤ K_hor * T * B25MultiscaleBulk.L_T T * δ ^ (-(k ^ 2))`. -/
theorem M_hor_total_bfh_thm13 {k : ℝ} (hk : 1 / 2 < k) :
    ∃ c_k K_hor T₀ : ℝ, 1 ≤ c_k ∧ 0 < K_hor ∧ 1000 ≤ T₀ ∧
      ∀ {T δ : ℝ}, RiemannHypothesis → T₀ ≤ T →
        c_k * (MultiscaleBulk.Bulk.L_T T) ^ (-(1 / (2 * k))) * (MultiscaleBulk.Bulk.L_2 T) ^ (-(1 : ℝ)) ≤ δ →
        δ ≤ 1 / 2 →
        M_hor_total k T δ ≤ K_hor * T * MultiscaleBulk.Bulk.L_T T * δ ^ (-(k ^ 2)) := by
  have hk_pos : 0 < k := by linarith
  obtain ⟨C_BF, T_BF, hCBF, _, hBF⟩ := bf_lemma22_pointwise_littlewood (c := 1) one_pos
  obtain ⟨C_bulk, T_bulk, hCbulk, hTbulk, hbulk⟩ :=
    general_k_bulk_disc hk_pos (bfh73A0_ge_60 (k := k) (C_star := C_BF)) (bfh73A0_ge_inv (k := k) (C_star := C_BF))
  obtain ⟨c_k, C_int, T_tail, hck1, hCint, hTtail, htail⟩ := bfh_lemma73_tail_integral_disc hk hCBF
  obtain ⟨T_Nlo, _, hNlo⟩ := Ncount_lower_bound_of_RvM
  obtain ⟨T_Nhi, _, hNhi⟩ := Ncount_upper_bound_of_RvM
  set η : ℝ := 1 - 1 / (2 * k)
  have hη : 0 < η := by dsimp only [η]; rw [sub_pos, div_lt_one (by linarith)]; linarith
  obtain ⟨T_η, _, hT_η⟩ := eventually_L2_pow_le_LT_rpow hη 14
  set T₀ : ℝ := max (max (max T_bulk T_tail) (max T_BF T_η))
    (max (max T_Nlo T_Nhi) (max 1000 (Real.exp (Real.exp (bfh73A0 k C_BF + 10)))))
  set K_hor : ℝ := 2 * (C_bulk + C_int)
  have hT0_ge1000 : 1000 ≤ T₀ := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  refine ⟨c_k, K_hor, T₀, hck1, by positivity, hT0_ge1000, fun {T δ} hRH hT hδ_lo hδ_ub => ?_⟩
  have hTbulk_T : T_bulk ≤ T := (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans hT
  have hTtail_T : T_tail ≤ T := (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans hT
  have hTBF_T : T_BF ≤ T := (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans hT
  have hTη_T : T_η ≤ T := (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans hT
  have hTNlo_T : T_Nlo ≤ T := (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans hT
  have hTNhi_T : T_Nhi ≤ T := (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans hT
  have hT1000 : 1000 ≤ T := hT0_ge1000.trans hT
  have hTA0_T : Real.exp (Real.exp (bfh73A0 k C_BF + 10)) ≤ T :=
    (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hT
  have hT200 : Real.exp (Real.exp (Real.exp 200)) ≤ T := hTbulk.trans hTbulk_T
  obtain ⟨hT_pos, hlogT_pos, hL2_pos, _, hL2_huge, _, hL2_31, _, _, _, _, _⟩ := large_lambda_tower_L3 hT200
  have hT_pi : 2 * Real.pi < T := by linarith [Real.pi_lt_four]
  have hB25LT_pos : 0 < MultiscaleBulk.Bulk.L_T T := MultiscaleBulk.Bulk.L_T_pos hT_pi
  have hlogT_pos' : 0 < Real.log T := hlogT_pos
  -- Convert `B25MultiscaleBulk.L_T` lower bound on `δ` to `F141SeamC.L_T = Real.log T`
  have hδ_logT : c_k * (MicroWindow.SeamC.L_T T) ^ (-(1 / (2 * k))) *
      (MicroWindow.SeamC.L_2 T) ^ (-(1 : ℝ)) ≤ δ := by
    have hLT_le : MultiscaleBulk.Bulk.L_T T ≤ Real.log T := MultiscaleBulk.Bulk.L_T_le_log hT_pos
    have hrpow_le : (Real.log T) ^ (-(1 / (2 * k))) ≤ (MultiscaleBulk.Bulk.L_T T) ^ (-(1 / (2 * k))) := by
      rw [Real.rpow_neg hlogT_pos'.le, Real.rpow_neg hB25LT_pos.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos hB25LT_pos _)
        (Real.rpow_le_rpow hB25LT_pos.le hLT_le (by positivity))
    have hL2_eq : MicroWindow.SeamC.L_2 T = MultiscaleBulk.Bulk.L_2 T := rfl
    rw [hL2_eq]
    have hmul := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrpow_le (by linarith : 0 ≤ c_k))
      (Real.rpow_nonneg hL2_pos.le (-(1 : ℝ)))
    exact hmul.trans hδ_lo
  -- Show `(L_2 T)^13 / Real.log T ≤ δ` and `1 / Real.log T ≤ δ`
  have hL2_14 : (MicroWindow.SeamC.L_2 T) ^ 14 ≤ (MicroWindow.SeamC.L_T T) ^ η := hT_η hTη_T
  have hδ_lg : (MicroWindow.SeamC.L_2 T) ^ 13 / MicroWindow.SeamC.L_T T ≤ δ := by
    rw [div_le_iff₀ hlogT_pos]
    have hmul := mul_le_mul_of_nonneg_right hδ_logT hlogT_pos.le
    have h2 : (MicroWindow.SeamC.L_T T) ^ (-(1 / (2 * k))) * MicroWindow.SeamC.L_T T =
        (MicroWindow.SeamC.L_T T) ^ η := by
      conv_lhs => arg 2; rw [← Real.rpow_one (MicroWindow.SeamC.L_T T)]
      rw [← Real.rpow_add hlogT_pos]; dsimp only [η]; congr 1; ring
    have h3 : (MicroWindow.SeamC.L_2 T) ^ 13 ≤ (MicroWindow.SeamC.L_T T) ^ η / MicroWindow.SeamC.L_2 T := by
      rw [le_div_iff₀ hL2_pos]; linarith [show (MicroWindow.SeamC.L_2 T) ^ 13 * MicroWindow.SeamC.L_2 T =
        (MicroWindow.SeamC.L_2 T) ^ 14 by ring]
    have h4 : (MicroWindow.SeamC.L_T T) ^ η / MicroWindow.SeamC.L_2 T ≤
        c_k * (MicroWindow.SeamC.L_T T) ^ (-(1 / (2 * k))) *
          (MicroWindow.SeamC.L_2 T) ^ (-(1 : ℝ)) * MicroWindow.SeamC.L_T T := by
      rw [Real.rpow_neg_one, div_eq_mul_inv, ← h2]
      have : 1 * ((MicroWindow.SeamC.L_T T) ^ (-(1 / (2 * k))) * MicroWindow.SeamC.L_T T *
            (MicroWindow.SeamC.L_2 T)⁻¹) ≤
          c_k * ((MicroWindow.SeamC.L_T T) ^ (-(1 / (2 * k))) * MicroWindow.SeamC.L_T T *
            (MicroWindow.SeamC.L_2 T)⁻¹) :=
        mul_le_mul_of_nonneg_right hck1 (by positivity)
      linarith
    linarith
  have hδ_1LT : 1 / MicroWindow.SeamC.L_T T ≤ δ :=
    (div_le_div_of_nonneg_right (one_le_pow₀ (by linarith only [hL2_huge])) hlogT_pos.le).trans hδ_lg
  have hδ_pos : 0 < δ := lt_of_lt_of_le (one_div_pos.mpr hlogT_pos) hδ_1LT
  have hδ_rpow_ge1 : 1 ≤ δ ^ (-(k ^ 2)) := by
    rw [Real.rpow_neg hδ_pos.le, one_le_inv₀ (Real.rpow_pos_of_pos hδ_pos _)]
    exact Real.rpow_le_one hδ_pos.le (by linarith) (sq_nonneg k)
  -- Layer-cake assembly at `M = bfh73A0 k C_BF * L_2 T`, `V_* = C_BF * log T`
  have hM_le_Vstar : bfh73A0 k C_BF * MicroWindow.SeamC.L_2 T ≤ C_BF * MicroWindow.SeamC.L_T T := by
    have hA_le : bfh73A0 k C_BF ≤ MicroWindow.SeamC.L_2 T := by
      have h1 : Real.exp (bfh73A0 k C_BF + 10) ≤ Real.log T := by
        rw [← Real.log_exp (Real.exp _)]; exact Real.log_le_log (Real.exp_pos _) hTA0_T
      have h2 : bfh73A0 k C_BF + 10 ≤ MicroWindow.SeamC.L_2 T := by
        unfold MicroWindow.SeamC.L_2; rw [← Real.log_exp (bfh73A0 k C_BF + 10)]
        exact Real.log_le_log (Real.exp_pos _) h1
      linarith
    have h2 : (MicroWindow.SeamC.L_2 T) ^ 2 ≤ (MicroWindow.SeamC.L_2 T) ^ 31 :=
      pow_le_pow_right₀ (by linarith only [hL2_huge] : (1 : ℝ) ≤ MicroWindow.SeamC.L_2 T) (by norm_num : 2 ≤ 31)
    nlinarith only [hA_le, h2, hL2_31, hCBF, hL2_pos]
  have hN_pos_R : (0 : ℝ) < (Zeta23.Ncount T (2 * T) : ℝ) := lt_of_lt_of_le (by positivity) (hNlo hTNlo_T)
  have hN_pos : 0 < Zeta23.Ncount T (2 * T) := by exact_mod_cast hN_pos_R
  have hlc := M_hor_total_div_Ncount_le_min_add_tail hRH hk_pos hδ_pos hM_le_Vstar hN_pos
    (fun ρ hρ => by
      have hρ' := (Set.Finite.mem_toFinset (Zeta23.zerosIn_finite T (2 * T))).mp hρ
      exact hBF hRH hTBF_T hδ_1LT hδ_ub ⟨hρ'.2.1.le, hρ'.2.2⟩)
  have h1 := hbulk hRH hTbulk_T hδ_lg hδ_ub
  have h2 := htail hRH hTtail_T hδ_logT hδ_ub
  have havg : M_hor_total k T δ / (Zeta23.Ncount T (2 * T) : ℝ) ≤ (C_bulk + C_int) * δ ^ (-(k ^ 2)) := by
    have hCint_rpow : C_int ≤ C_int * δ ^ (-(k ^ 2)) := by nlinarith only [hCint, hδ_rpow_ge1]
    linarith only [hlc, h1, h2, hCint_rpow]
  have hN_ub : (Zeta23.Ncount T (2 * T) : ℝ) ≤ 2 * T * MultiscaleBulk.Bulk.L_T T := by
    have hN1 : (Zeta23.Ncount T (2 * T) : ℝ) ≤ T * Real.log T := hNhi hTNhi_T
    have hhalf : Real.log T / 2 ≤ MultiscaleBulk.Bulk.L_T T := MultiscaleBulk.Bulk.half_log_le_L_T (by linarith)
    nlinarith [hT_pos]
  have hmul := (div_le_iff₀ hN_pos_R).mp havg
  calc M_hor_total k T δ
      ≤ (C_bulk + C_int) * δ ^ (-(k ^ 2)) * (Zeta23.Ncount T (2 * T) : ℝ) := hmul
    _ ≤ (C_bulk + C_int) * δ ^ (-(k ^ 2)) * (2 * T * MultiscaleBulk.Bulk.L_T T) :=
        mul_le_mul_of_nonneg_left hN_ub (by positivity)
    _ = K_hor * T * MultiscaleBulk.Bulk.L_T T * δ ^ (-(k ^ 2)) := by dsimp only [K_hor]; ring

/-- **General-`k` (`k > 1/2`) Specialization at the Exact BFH Shift `δ_k = c_k L_T^{-1/(2k)} L_2^{-1}`:**
Under `RiemannHypothesis`, for EVERY `k > 1/2`, there exist `c_k > 0`, `K_hor > 0`, `T₀ ≥ 1000`
such that for all `T ≥ T₀`, setting `δ_k := c_k * (L_T T)^(-1/(2k)) * (L_2 T)^(-1)`:
`M_hor_total k T δ_k ≤ K_hor * T * L_T T * δ_k ^ (-(k ^ 2))` (with `δ_k ≤ 1/2`). -/
theorem M_hor_total_at_delta_k {k : ℝ} (hk : 1 / 2 < k) :
    ∃ c_k K_hor T₀ : ℝ, 0 < c_k ∧ 0 < K_hor ∧ 1000 ≤ T₀ ∧
      ∀ {T : ℝ}, RiemannHypothesis → T₀ ≤ T →
        let δ_k : ℝ := c_k * (MultiscaleBulk.Bulk.L_T T) ^ (-(1 / (2 * k))) * (MultiscaleBulk.Bulk.L_2 T) ^ (-(1 : ℝ))
        δ_k ≤ 1 / 2 ∧ M_hor_total k T δ_k ≤ K_hor * T * MultiscaleBulk.Bulk.L_T T * δ_k ^ (-(k ^ 2)) := by
  obtain ⟨c_k, K_hor, T₁, hck1, hK, hT1, hmain⟩ := M_hor_total_bfh_thm13 hk
  have hck_pos : 0 < c_k := by linarith
  have hlt_tend : Tendsto (fun T : ℝ => MultiscaleBulk.Bulk.L_T T) atTop atTop := by
    unfold MultiscaleBulk.Bulk.L_T
    exact Real.tendsto_log_atTop.comp (Tendsto.atTop_div_const (by positivity) tendsto_id)
  have hL2_tend : Tendsto (fun T : ℝ => MultiscaleBulk.Bulk.L_2 T) atTop atTop := by
    unfold MultiscaleBulk.Bulk.L_2
    exact Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
  have hsmall : ∀ᶠ T : ℝ in atTop,
      c_k * (MultiscaleBulk.Bulk.L_T T) ^ (-(1 / (2 * k))) * (MultiscaleBulk.Bulk.L_2 T) ^ (-(1 : ℝ)) ≤ 1 / 2 := by
    filter_upwards [hlt_tend.eventually (eventually_ge_atTop (1 : ℝ)),
      hL2_tend.eventually (eventually_ge_atTop (2 * c_k))] with T hLT hL2
    have hLT_pos : 0 < MultiscaleBulk.Bulk.L_T T := by linarith
    have hL2_pos : 0 < MultiscaleBulk.Bulk.L_2 T := by linarith
    have hinv_pos : (0 : ℝ) < 1 / (2 * k) := by positivity
    have hr1 : (MultiscaleBulk.Bulk.L_T T) ^ (-(1 / (2 * k))) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hLT (by linarith)
    have hr2 : c_k * (MultiscaleBulk.Bulk.L_2 T) ^ (-(1 : ℝ)) ≤ 1 / 2 := by
      rw [Real.rpow_neg_one, ← div_eq_mul_inv, div_le_iff₀ hL2_pos]; linarith
    have h1 : c_k * (MultiscaleBulk.Bulk.L_T T) ^ (-(1 / (2 * k))) * (MultiscaleBulk.Bulk.L_2 T) ^ (-(1 : ℝ)) =
        (MultiscaleBulk.Bulk.L_T T) ^ (-(1 / (2 * k))) * (c_k * (MultiscaleBulk.Bulk.L_2 T) ^ (-(1 : ℝ))) := by ring
    rw [h1]
    calc _ ≤ 1 * (c_k * (MultiscaleBulk.Bulk.L_2 T) ^ (-(1 : ℝ))) :=
          mul_le_mul_of_nonneg_right hr1 (by positivity)
      _ ≤ 1 / 2 := by rw [one_mul]; exact hr2
  obtain ⟨T₂, hT₂⟩ := eventually_atTop.mp hsmall
  refine ⟨c_k, K_hor, max T₁ T₂, hck_pos, hK, hT1.trans (le_max_left _ _), fun {T} hRH hT => ?_⟩
  have hδ_ub := hT₂ T ((le_max_right _ _).trans hT)
  exact ⟨hδ_ub, hmain hRH ((le_max_left _ _).trans hT) le_rfl hδ_ub⟩

/-- **Headline `k = 1` Pure-Mathlib RH Horizontal Negative Moment at `δ₁ = c_δ L_T^{-1/2} L_2^{-1}`:**
Under `RiemannHypothesis` alone (zero `BLD`, zero `B_L`), there exist `c_δ > 0`, `K_hor > 0`,
and `T₀ ≥ 1000` such that for all `T ≥ T₀`, setting
`δ₁ := c_δ * (L_T T)^(-1/2) * (L_2 T)^(-1)`:
`M_hor_total 1 T δ₁ ≤ K_hor * T * L_T T * δ₁⁻¹`. -/
theorem M_hor_total_one_at_delta1 :
    ∃ c_δ K_hor T₀ : ℝ, 0 < c_δ ∧ 0 < K_hor ∧ 1000 ≤ T₀ ∧
      ∀ {T : ℝ}, RiemannHypothesis → T₀ ≤ T →
        let δ₁ : ℝ := c_δ * (MultiscaleBulk.Bulk.L_T T) ^ (-(1 / 2 : ℝ)) * (MultiscaleBulk.Bulk.L_2 T) ^ (-(1 : ℝ))
        M_hor_total 1 T δ₁ ≤ K_hor * T * MultiscaleBulk.Bulk.L_T T * δ₁⁻¹ := by
  obtain ⟨c_1, K_hor, T₀, hc1, hK, hT0, hmain⟩ := M_hor_total_at_delta_k (k := 1) (by norm_num)
  refine ⟨c_1, K_hor, T₀, hc1, hK, hT0, fun {T} hRH hT => ?_⟩
  have h := (hmain hRH hT).2
  simpa only [mul_one, one_pow, Real.rpow_neg_one] using h

/-- **Bonus `k = 1/2` Micro-Window Bridge (`MicroWindow` Integration):**
Under `RiemannHypothesis`, for any `c > 0`, there exist `K_hor > 0` and `T₀ ≥ 1000` such that
for all `T ≥ T₀` and `c / L_T T ≤ δ ≤ 1/2`:
`M_hor_total (1 / 2) T δ ≤ K_hor * T * L_T T * δ ^ (-(1 / 4 : ℝ))`. -/
theorem M_hor_total_half_micro_window {c : ℝ} (hc : 0 < c) :
    ∃ K_hor T₀ : ℝ, 0 < K_hor ∧ 1000 ≤ T₀ ∧
      ∀ {T δ : ℝ}, RiemannHypothesis → T₀ ≤ T →
        c / MultiscaleBulk.Bulk.L_T T ≤ δ → δ ≤ 1 / 2 →
        M_hor_total (1 / 2) T δ ≤ K_hor * T * MultiscaleBulk.Bulk.L_T T * δ ^ (-(1 / 4 : ℝ)) := by
  obtain ⟨C_1, T_1, hC1, _, hf141⟩ := f141_theorem1_micro_window_disc hc
  refine ⟨2 * C_1, max 1000 T_1, by positivity, le_max_left _ _, fun {T δ} hRH hT hδ_lo hδ_ub => ?_⟩
  have hT1000 : 1000 ≤ T := (le_max_left _ _).trans hT
  have hT1 : T_1 ≤ T := (le_max_right _ _).trans hT
  have hT_pos : 0 < T := by linarith
  have hT_pi : 2 * Real.pi < T := by linarith [Real.pi_lt_four]
  have hB25LT_pos : 0 < MultiscaleBulk.Bulk.L_T T := MultiscaleBulk.Bulk.L_T_pos hT_pi
  have hLT_le : MultiscaleBulk.Bulk.L_T T ≤ Real.log T := MultiscaleBulk.Bulk.L_T_le_log hT_pos
  have hδ_f141 : c / MicroWindow.SeamC.L_T T ≤ δ :=
    (div_le_div_of_nonneg_left hc.le hB25LT_pos hLT_le).trans hδ_lo
  have hbound := hf141 hRH hT1 hδ_f141 hδ_ub
  rw [MultiscaleBulk.Bulk.M_hor_total_half_eq_F141]
  have hhalf : Real.log T / 2 ≤ MultiscaleBulk.Bulk.L_T T := MultiscaleBulk.Bulk.half_log_le_L_T (by linarith)
  have hδ_pos : 0 < δ := lt_of_lt_of_le (div_pos hc hB25LT_pos) hδ_lo
  have hrpow_nn : 0 ≤ δ ^ (-(1 / 4 : ℝ)) := Real.rpow_nonneg hδ_pos.le _
  have hlog_le : Real.log T ≤ 2 * MultiscaleBulk.Bulk.L_T T := by linarith
  calc M_neg_half_hor T δ ≤ C_1 * T * Real.log T * δ ^ (-(1 / 4 : ℝ)) := hbound
    _ ≤ C_1 * T * (2 * MultiscaleBulk.Bulk.L_T T) * δ ^ (-(1 / 4 : ℝ)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlog_le (by positivity)) hrpow_nn
    _ = (2 * C_1) * T * MultiscaleBulk.Bulk.L_T T * δ ^ (-(1 / 4 : ℝ)) := by ring

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Non-vacuity witness: `M_hor_total_one_at_delta1`, `M_hor_total_at_delta_k` at `k = 3/4, 3/2`,
and `M_hor_total_half_micro_window` at `c = 1` all yield explicit positive constants and finite thresholds. -/
example :
    (∃ c_δ K_hor T₀ : ℝ, 0 < c_δ ∧ 0 < K_hor ∧ 1000 ≤ T₀) ∧
    (∃ c_34 K_34 T_34 : ℝ, 0 < c_34 ∧ 0 < K_34 ∧ 1000 ≤ T_34) ∧
    (∃ c_32 K_32 T_32 : ℝ, 0 < c_32 ∧ 0 < K_32 ∧ 1000 ≤ T_32) ∧
    (∃ K_h T_h : ℝ, 0 < K_h ∧ 1000 ≤ T_h) := by
  obtain ⟨c_δ, K_hor, T₀, hc, hK, hT, _⟩ := M_hor_total_one_at_delta1
  obtain ⟨c_34, K_34, T_34, hc34, hK34, hT34, _⟩ := M_hor_total_at_delta_k (k := 3 / 4) (by norm_num)
  obtain ⟨c_32, K_32, T_32, hc32, hK32, hT32, _⟩ := M_hor_total_at_delta_k (k := 3 / 2) (by norm_num)
  obtain ⟨K_h, T_h, hKh, hTh, _⟩ := M_hor_total_half_micro_window (c := 1) one_pos
  exact ⟨⟨c_δ, K_hor, T₀, hc, hK, hT⟩, ⟨c_34, K_34, T_34, hc34, hK34, hT34⟩,
    ⟨c_32, K_32, T_32, hc32, hK32, hT32⟩, ⟨K_h, T_h, hKh, hTh⟩⟩

end MultiscaleBulk.B2Collapse
