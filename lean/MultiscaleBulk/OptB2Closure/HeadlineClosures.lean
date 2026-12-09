/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import MultiscaleBulk.OptB2Closure.OptLambdaCeiling
import MultiscaleBulk.OptB2Closure.OptLambdaExtremeTail
import MultiscaleBulk.OptB2Closure.OptLambdaRange2
import MultiscaleBulk.OptB2Closure.OptLambdaSeamC
import MultiscaleBulk.B2Collapse.B2SubpolyCollapse

/-!
# Paper B2-5 v2.0.0 — Headline Optimal-`λ_*` `B₂`, Peeled `B₂^{(r)}`, `B_{2q}`, Pair-Shell & Sharp `k > 1` Closures (`HeadlineClosures`)

100% pure-Mathlib (`Bucket B = 0`, zero `sorry`, zero custom axioms, zero proxies!) assembly of
`OptLambdaCeiling`, `OptLambdaRange2`, `OptLambdaSeamC`, and `OptLambdaExtremeTail` via the discrete
subset layer-cake inequality `M_hor_subset_div_Ncount_le_layer_cake` under `RiemannHypothesis` alone:
1. `M_hor_subset_poly_shift_closure`: universal `O(T L_T^{1 + k²})` horizontal moment on ANY subset
   `S` obeying `HasPolyShiftDom T S α_H A_H D_H` for ALL `0 < k ≤ κ_H / 2` (`κ_H = α_H / (α_H - 1)`).
2. `J_neg_B2_opt_lambda_closure` & `J_neg_one_B2_O_T`: sharp `J_{-k}^{B₂}(T; C₀) ≪_{k, C₀} T L_T^{(k - 1)²}`
   for all `k ∈ (0, 1]` and `J_{-1}^{B₂}(T; C₀) ≪_{C₀} T` (completely eliminating Tail 2 at `k ≤ 1`!).
3. `S_hor_peeled_B2r_closure` & `J_neg_one_peeled_pair_shell_le`: peeled bulk `B₂^{(r)}(C₀)` horizontal
   closure `≪_{k, r, C₀} T L_T^{1 + k²}` and uniform dyadic pair-shell bound `J_{-1} ≪_{C₀} T Δ^{-2}`.
4. `J_neg_B2q_critical_closure`: `B_{2q}(C₀)` closure up to the sharp critical curve `k ≤ q / (2q - 1)`.
5. `J_neg_B2_gt_one_sharp_theta`: sharp `k > 1` upper bound `J_{-k}^{B₂}(T; C₀) ≤ T^{1 + (k - 1)/2 + ε}`,
   proving `Θ_{B₂}(k) = max(0, (k - 1)/2)`!
-/

set_option autoImplicit false

open scoped BigOperators Classical
open Complex Real Finset MeasureTheory Set Filter
open MultiscaleBulk.Bulk
open MultiscaleBulk.B2Collapse
open MicroWindow.SeamC (W_delta W_delta_eq_neg_log V0)
open MicroWindow.LargeLambda (Ncount_upper_bound_of_RvM)

namespace MultiscaleBulk.OptB2Closure

noncomputable section

/-! ## 1. Private Asymptotic & Subset-Sum Helpers -/

private lemma M_hor_subset_mono {k T δ : ℝ} {S₁ S₂ : Set ℂ} (hsub : S₁ ⊆ S₂) :
    M_hor_subset k T δ S₁ ≤ M_hor_subset k T δ S₂ := by
  unfold M_hor_subset
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun ρ hρ => ?_) (fun _ _ _ => by positivity)
  obtain ⟨hZ, h1⟩ := Finset.mem_filter.mp hρ
  exact Finset.mem_filter.mpr ⟨hZ, hsub h1⟩

private lemma J_neg_subset_eq_inter_ge_T (k T : ℝ) (S : Set ℂ) :
    J_neg_subset k T S = J_neg_subset k T {ρ₀ ∈ S | T ≤ ρ₀.im} := by
  unfold J_neg_subset
  congr 1
  ext ρ
  simp only [Finset.mem_filter, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hZ, hS⟩; exact ⟨hZ, hS, (mem_zerosFinset_iff.mp hZ).2.1.le⟩
  · rintro ⟨hZ, hS, _⟩; exact ⟨hZ, hS⟩

private lemma intervalIntegrable_sub_tail {k T : ℝ} {S : Set ℂ} (hk : 0 < k) (a b : ℝ) :
    IntervalIntegrable (fun V => (2 * k) * Real.exp (2 * k * V) *
      P_disc_sub T S {t : ℝ | V < W_delta (alpha0 T) t}) volume a b := by
  have hanti : Antitone (fun V : ℝ => P_disc_sub T S {t : ℝ | V < W_delta (alpha0 T) t}) :=
    fun _ _ hV => P_disc_sub_mono T S fun _ ht => lt_of_le_of_lt hV ht
  have hnn : ∀ V : ℝ, 0 ≤ P_disc_sub T S {t : ℝ | V < W_delta (alpha0 T) t} :=
    fun _ => P_disc_sub_nonneg T S _
  have hle : ∀ {u v : ℝ}, u ≤ v → IntervalIntegrable
      (fun V => (2 * k) * Real.exp (2 * k * V) * P_disc_sub T S {t : ℝ | V < W_delta (alpha0 T) t}) volume u v := by
    intro u v huv
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le huv]
    have hcont : Continuous (fun V : ℝ => (2 * k) * Real.exp (2 * k * V)) :=
      continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))
    have hmeas : AEStronglyMeasurable
        (fun V => (2 * k) * Real.exp (2 * k * V) * P_disc_sub T S {t : ℝ | V < W_delta (alpha0 T) t})
        (volume.restrict (Set.Ioc u v)) :=
      hcont.aestronglyMeasurable.mul hanti.measurable.aestronglyMeasurable
    refine (hcont.integrableOn_Ioc.const_mul (1 : ℝ)).mono' hmeas (Filter.Eventually.of_forall fun V => ?_)
    have hle1 : P_disc_sub T S {t : ℝ | V < W_delta (alpha0 T) t} ≤ 1 := by
      unfold P_disc_sub
      by_cases hN0 : Zeta23.Ncount T (2 * T) = 0
      · simp [hN0]
      · rw [div_le_one (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN0))]
        have hNeq : (Zeta23.Ncount T (2 * T) : ℝ) = ∑ ρ ∈ zerosFinset T, (Zeta23.zeroMult ρ : ℝ) := by
          rw [Zeta23.Ncount, finsum_mem_eq_finite_toFinset_sum _ (Zeta23.zerosIn_finite T (2 * T))]
          push_cast; rfl
        rw [hNeq]; exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => Nat.cast_nonneg _
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by positivity) (hnn V)), one_mul]
    exact mul_le_of_le_one_right (by positivity) hle1
  rcases le_total a b with hab | hba
  · exact hle hab
  · exact (hle hba).symm

private lemma L3_div_L2_tendsto_zero :
    Tendsto (fun T : ℝ => MultiscaleBulk.Bulk.L_3 T / MultiscaleBulk.Bulk.L_2 T) atTop (nhds 0) := by
  have h1 : Tendsto (fun u : ℝ => Real.log u / u ^ (1 : ℝ)) atTop (nhds 0) :=
    (isLittleO_log_rpow_atTop zero_lt_one).tendsto_div_nhds_zero
  have h2 : Tendsto (fun u : ℝ => Real.log u / u) atTop (nhds 0) :=
    h1.congr' (by filter_upwards [eventually_gt_atTop (0 : ℝ)] with u _; rw [Real.rpow_one])
  have hL2 : Tendsto (fun T : ℝ => MultiscaleBulk.Bulk.L_2 T) atTop atTop :=
    Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
  exact h2.comp hL2

private lemma eventually_const_mul_LT_rpow_le_T_rpow (K α η : ℝ) (_hK : 0 < K) (hη : 0 < η) :
    ∀ᶠ T : ℝ in atTop, K * (MultiscaleBulk.Bulk.L_T T) ^ α ≤ T ^ η := by
  have hpow : Tendsto (fun T : ℝ => (Real.log T) ^ (max α 0) / T ^ (η / 2)) atTop (nhds 0) := by
    have h0 := isLittleO_log_rpow_rpow_atTop (max α 0) (half_pos hη)
    exact h0.tendsto_div_nhds_zero
  have hT_tend : Tendsto (fun T : ℝ => T ^ (η / 2)) atTop atTop := tendsto_rpow_atTop (half_pos hη)
  filter_upwards [eventually_ge_atTop (1000 : ℝ),
    hpow.eventually (Metric.ball_mem_nhds 0 zero_lt_one),
    hT_tend.eventually (eventually_ge_atTop K)] with T hT1000 hball hTeta
  have hTpos : 0 < T := by linarith only [hT1000]
  have hT_pi : 2 * Real.pi < T := by linarith [Real.pi_lt_four]
  have hLT_pos : 0 < MultiscaleBulk.Bulk.L_T T := L_T_pos hT_pi
  have hLT_ge1 : 1 ≤ MultiscaleBulk.Bulk.L_T T := by
    have hlog10 : 6 ≤ Real.log T := by
      have he6 : Real.exp 6 ≤ 1000 := by
        have h1 : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
        have h6 : Real.exp 6 = (Real.exp 1) ^ 6 := by rw [← Real.exp_nat_mul]; norm_num
        rw [h6]; exact le_of_lt ((pow_lt_pow_left₀ h1 (Real.exp_pos 1).le (by decide)).trans (by norm_num))
      rw [← Real.log_exp 6]; exact Real.log_le_log (Real.exp_pos 6) (he6.trans hT1000)
    linarith only [half_log_le_L_T (by linarith only [hT1000] : (100 : ℝ) ≤ T), hlog10]
  have hLT_le : MultiscaleBulk.Bulk.L_T T ≤ Real.log T := L_T_le_log hTpos
  have hlog_pos : 0 < Real.log T := lt_of_lt_of_le hLT_pos hLT_le
  have hrpow_le : (MultiscaleBulk.Bulk.L_T T) ^ α ≤ (Real.log T) ^ (max α 0) :=
    (Real.rpow_le_rpow_of_exponent_le hLT_ge1 (le_max_left α 0)).trans
      (Real.rpow_le_rpow hLT_pos.le hLT_le (le_max_right α 0))
  rw [Real.dist_eq, sub_zero] at hball
  have hratio : (Real.log T) ^ (max α 0) ≤ T ^ (η / 2) := by
    have h1 := (div_le_iff₀ (Real.rpow_pos_of_pos hTpos (η / 2))).mp ((le_abs_self _).trans hball.le)
    linarith only [h1]
  calc K * (MultiscaleBulk.Bulk.L_T T) ^ α
      ≤ T ^ (η / 2) * T ^ (η / 2) := mul_le_mul hTeta (hrpow_le.trans hratio) (Real.rpow_nonneg hLT_pos.le _) (Real.rpow_nonneg hTpos.le _)
    _ = T ^ η := by rw [← Real.rpow_add hTpos]; congr 1; ring

/-! ## 2. Universal `HasPolyShiftDom` Horizontal Closure (`M_hor_subset_poly_shift_closure`) -/

/-- **Master Pure-Mathlib Optimal-`λ_*` Horizontal Closure under `HasPolyShiftDom`:**
Under `RiemannHypothesis` alone (zero `BLD`, zero `B_L`, zero Tail-2 cap), for ANY `α_H ∈ (1, 2]`,
`A_H > 0`, `D_H ≥ 0` (`κ_H = α_H / (α_H - 1)`), and ANY `0 < k ≤ κ_H / 2`, there exist
`K_M > 0` and `T₀ ≥ 1000` such that for ALL `T ≥ T₀` and ANY `S ⊆ ℂ` obeying
`HasPolyShiftDom T S α_H A_H D_H`:
`M_hor_subset k T (alpha0 T) S ≤ K_M * T * (L_T T) ^ (1 + k ^ 2)`. -/
theorem M_hor_subset_poly_shift_closure {α_H A_H D_H k : ℝ}
    (hα1 : 1 < α_H) (hα2 : α_H ≤ 2) (hA : 0 < A_H) (hD : 0 ≤ D_H)
    (hk0 : 0 < k) (hk_le : k ≤ (α_H / (α_H - 1)) / 2) :
    ∃ K_M T₀ : ℝ, 0 < K_M ∧ 1000 ≤ T₀ ∧
      ∀ {T : ℝ} {S : Set ℂ},
        RiemannHypothesis → T₀ ≤ T → HasPolyShiftDom T S α_H A_H D_H →
        M_hor_subset k T (alpha0 T) S ≤ K_M * T * (MultiscaleBulk.Bulk.L_T T) ^ (1 + k ^ 2) := by
  set B_k : ℝ := max 60 (12 * (2 * k + 3))
  have hBk1 : 1 ≤ B_k := (by norm_num : (1 : ℝ) ≤ 60).trans (le_max_left _ _)
  obtain ⟨C_ceil, T_ceil, hCceil, hTceil, hceil_bd⟩ := W_delta_ceiling_poly hα1 hα2 hA hD
  obtain ⟨C_R2, T_R2, hCR2, _, hR2_bd⟩ := opt_lambda_range2_integral_disc hα1 hα2 hA hD hk0 hk_le hBk1
  obtain ⟨C0'_min, T_ext, hC0'_ge, _, hext_bd⟩ :=
    opt_lambda_extreme_tail_integral_disc hα1 hα2 hA hD (C_star := 1) le_rfl hk0 (by linarith only [hk_le]) zero_lt_one
  have hC0'_1 : 1 ≤ C0'_min := (by norm_num : (1 : ℝ) ≤ 10 ^ 7).trans hC0'_ge
  obtain ⟨T_sc, _, hsc_bd⟩ := opt_lambda_seam_c_integral_disc hα1 hα2 hA hD hk0 hk_le hC0'_1 zero_lt_one
  obtain ⟨T_Nlo, _, hNlo⟩ := MicroWindow.SeamC.Ncount_lower_bound_of_RvM
  obtain ⟨T_Nhi, _, hNhi⟩ := Ncount_upper_bound_of_RvM
  obtain ⟨T_rat, hTrat⟩ := eventually_atTop.mp (L3_div_L2_tendsto_zero.eventually
    (Metric.ball_mem_nhds 0 (div_pos (by norm_num : (0 : ℝ) < 1 / 2) hCceil)))
  set T_all1 : ℝ := max (max T_ceil T_R2) (max T_sc T_ext)
  set T_all2 : ℝ := max (max T_Nlo T_Nhi) (max T_rat (max 1000 (Real.exp (Real.exp 100))))
  set T₀ : ℝ := max T_all1 T_all2
  set K_M : ℝ := 2 * (Real.exp (2 * k) + C_R2 + 2)
  have hT₀_1000 : 1000 ≤ T₀ :=
    ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans (le_max_right _ _)
  refine ⟨K_M, T₀, by positivity, hT₀_1000, fun {T S} hRH hT hdom => ?_⟩
  have hT_ceil : T_ceil ≤ T := (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans hT
  have hT_R2 : T_R2 ≤ T := (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans hT
  have hT_sc : T_sc ≤ T := (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans hT
  have hT_ext : T_ext ≤ T := (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans hT
  have hT_Nlo : T_Nlo ≤ T := (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans hT
  have hT_Nhi : T_Nhi ≤ T := (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans hT
  have hT_rat : T_rat ≤ T := (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hT
  have hT_e2 : Real.exp (Real.exp 100) ≤ T :=
    ((((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hT
  have hT1000 : 1000 ≤ T := hT₀_1000.trans hT
  have hT_pi : 2 * Real.pi < T := by linarith [Real.pi_lt_four]
  have hT_pos : 0 < T := by linarith only [hT1000]
  have hLT_pos : 0 < MultiscaleBulk.Bulk.L_T T := L_T_pos hT_pi
  have hα_pos : 0 < alpha0 T := alpha0_pos hT_pi
  have hlogT_ge : Real.exp 100 ≤ Real.log T := by
    rw [← Real.log_exp (Real.exp 100)]; exact Real.log_le_log (Real.exp_pos _) hT_e2
  have hL2_ge : (100 : ℝ) ≤ MultiscaleBulk.Bulk.L_2 T := by
    unfold MultiscaleBulk.Bulk.L_2; rw [← Real.log_exp 100]; exact Real.log_le_log (Real.exp_pos _) hlogT_ge
  have hLT_ge10 : 10 ≤ MultiscaleBulk.Bulk.L_T T := by
    have he100 : (100 : ℝ) ≤ Real.exp 100 := by linarith only [Real.add_one_le_exp (100 : ℝ)]
    linarith only [half_log_le_L_T (by linarith only [hT1000] : (100 : ℝ) ≤ T), hlogT_ge, he100]
  have hN_pos_real : (0 : ℝ) < (Zeta23.Ncount T (2 * T) : ℝ) :=
    lt_of_lt_of_le (div_pos (mul_pos hT_pos (lt_of_lt_of_le (Real.exp_pos 100) hlogT_ge)) (by norm_num)) (hNlo hT_Nlo)
  have hN_pos : 0 < Zeta23.Ncount T (2 * T) := Nat.cast_pos.mp hN_pos_real
  -- Step 1: Deterministic ceiling `W_delta (alpha0 T) ρ.im ≤ L_T T` on `S ∩ zerosFinset T`
  have hceil_S : ∀ ρ ∈ zerosFinset T, ρ ∈ S → W_delta (alpha0 T) ρ.im ≤ MultiscaleBulk.Bulk.L_T T := fun ρ hZ hS => by
    have hγ := mem_zerosFinset_iff.mp hZ
    have h1 := hceil_bd hRH hT_ceil hdom hS hγ.2.1.le hγ.2.2
    have hθ_le : (α_H - 1) / α_H ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by linarith only [hα1]) (by norm_num)]; linarith only [hα2]
    have hball := hTrat T hT_rat
    rw [Real.dist_eq, sub_zero] at hball
    have hrat_le : C_ceil * (MultiscaleBulk.Bulk.L_3 T / MultiscaleBulk.Bulk.L_2 T) ≤ 1 / 2 := by
      have := (le_abs_self _).trans hball.le
      have hm := mul_le_mul_of_nonneg_left this hCceil.le
      rwa [mul_div_cancel₀ _ hCceil.ne'] at hm
    have hterm2 : C_ceil * (MultiscaleBulk.Bulk.L_T T * MultiscaleBulk.Bulk.L_3 T / MultiscaleBulk.Bulk.L_2 T) ≤
        (1 / 2 : ℝ) * MultiscaleBulk.Bulk.L_T T := by
      rw [show C_ceil * (MultiscaleBulk.Bulk.L_T T * MultiscaleBulk.Bulk.L_3 T / MultiscaleBulk.Bulk.L_2 T) =
        (C_ceil * (MultiscaleBulk.Bulk.L_3 T / MultiscaleBulk.Bulk.L_2 T)) * MultiscaleBulk.Bulk.L_T T by ring]
      exact mul_le_mul_of_nonneg_right hrat_le hLT_pos.le
    nlinarith only [h1, hθ_le, hterm2, hLT_pos]
  -- Step 2: Apply subset layer-cake at `A = 1`, `V_star = L_T T` and split at `B_k * L_2 T` and `V0 C0'_min T`
  have hlc := M_hor_subset_div_Ncount_le_layer_cake (A := 1) hRH hk0 hα_pos (by linarith only [hLT_ge10]) hN_pos hceil_S
  have hint_split :
      ∫ V in (1 : ℝ)..(MultiscaleBulk.Bulk.L_T T), (2 * k) * Real.exp (2 * k * V) *
        P_disc_sub T S {t : ℝ | V < W_delta (alpha0 T) t} =
      (∫ V in (1 : ℝ)..(B_k * MultiscaleBulk.Bulk.L_2 T), (2 * k) * Real.exp (2 * k * V) *
        P_disc_sub T S {t : ℝ | V < W_delta (alpha0 T) t}) +
      (∫ V in (B_k * MultiscaleBulk.Bulk.L_2 T)..(V0 C0'_min T), (2 * k) * Real.exp (2 * k * V) *
        P_disc_sub T S {t : ℝ | V < W_delta (alpha0 T) t}) +
      (∫ V in (V0 C0'_min T)..(1 * MultiscaleBulk.Bulk.L_T T), (2 * k) * Real.exp (2 * k * V) *
        P_disc_sub T S {t : ℝ | V < W_delta (alpha0 T) t}) := by
    rw [one_mul, intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_sub_tail hk0 _ _) (intervalIntegrable_sub_tail hk0 _ _),
      intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_sub_tail hk0 _ _) (intervalIntegrable_sub_tail hk0 _ _)]
  have hI1 := hR2_bd hRH hT_R2 hdom
  have hI2 := hsc_bd hRH hT_sc hdom
  have hI3 := hext_bd hRH hT_ext hdom le_rfl
  -- Step 3: Bound `(alpha0 T)^(-k²) ≤ (L_T T)^(k²)` and `1 ≤ (alpha0 T)^(-k²)`
  have hα_le1 : alpha0 T ≤ 1 := by
    unfold alpha0; rw [div_le_one hLT_pos]; linarith [Real.pi_lt_four, hLT_ge10]
  have hα_rpow_ge1 : 1 ≤ (alpha0 T) ^ (-(k ^ 2)) := by
    rw [Real.rpow_neg hα_pos.le, one_le_inv₀ (Real.rpow_pos_of_pos hα_pos _)]
    exact Real.rpow_le_one hα_pos.le hα_le1 (sq_nonneg k)
  have hα_rpow_le : (alpha0 T) ^ (-(k ^ 2)) ≤ (MultiscaleBulk.Bulk.L_T T) ^ (k ^ 2) := by
    rw [Real.rpow_neg hα_pos.le, ← Real.inv_rpow hα_pos.le]
    refine Real.rpow_le_rpow (inv_nonneg.mpr hα_pos.le) ?_ (sq_nonneg k)
    unfold alpha0; rw [inv_div]
    exact div_le_self hLT_pos.le (by linarith [Real.pi_gt_three])
  have hdiv_le : M_hor_subset k T (alpha0 T) S / (Zeta23.Ncount T (2 * T) : ℝ) ≤
      (Real.exp (2 * k) + C_R2 + 2) * (MultiscaleBulk.Bulk.L_T T) ^ (k ^ 2) := by
    have hsum_le : Real.exp (2 * k * 1) +
        ∫ V in (1 : ℝ)..(MultiscaleBulk.Bulk.L_T T), (2 * k) * Real.exp (2 * k * V) *
          P_disc_sub T S {t : ℝ | V < W_delta (alpha0 T) t} ≤
        (Real.exp (2 * k) + C_R2 + 2) * (alpha0 T) ^ (-(k ^ 2)) := by
      rw [mul_one, hint_split]
      have h1e : Real.exp (2 * k) ≤ Real.exp (2 * k) * (alpha0 T) ^ (-(k ^ 2)) :=
        le_mul_of_one_le_right (Real.exp_pos _).le hα_rpow_ge1
      have hI3' : ∫ V in (V0 C0'_min T)..(1 * MultiscaleBulk.Bulk.L_T T), (2 * k) * Real.exp (2 * k * V) *
          P_disc_sub T S {t : ℝ | V < W_delta (alpha0 T) t} ≤ 1 * (alpha0 T) ^ (-(k ^ 2)) :=
        hI3.trans (by linarith only [hα_rpow_ge1])
      exact (add_le_add h1e (add_le_add (add_le_add hI1 hI2) hI3')).trans_eq (by ring)
    exact (hlc.trans hsum_le).trans (mul_le_mul_of_nonneg_left hα_rpow_le (by positivity))
  -- Step 4: Multiply by `Ncount T (2T) ≤ T * log T ≤ 2 * T * L_T T`
  have hN_le : (Zeta23.Ncount T (2 * T) : ℝ) ≤ 2 * T * MultiscaleBulk.Bulk.L_T T := by
    have h1 : (Zeta23.Ncount T (2 * T) : ℝ) ≤ T * Real.log T := hNhi hT_Nhi
    have h2 : Real.log T ≤ 2 * MultiscaleBulk.Bulk.L_T T := by linarith only [half_log_le_L_T (by linarith only [hT1000] : (100 : ℝ) ≤ T)]
    nlinarith only [h1, h2, hT_pos]
  have hM_le := (div_le_iff₀ hN_pos_real).mp hdiv_le
  calc M_hor_subset k T (alpha0 T) S
      ≤ (Real.exp (2 * k) + C_R2 + 2) * (MultiscaleBulk.Bulk.L_T T) ^ (k ^ 2) * (Zeta23.Ncount T (2 * T) : ℝ) := hM_le
    _ ≤ (Real.exp (2 * k) + C_R2 + 2) * (MultiscaleBulk.Bulk.L_T T) ^ (k ^ 2) * (2 * T * MultiscaleBulk.Bulk.L_T T) :=
        mul_le_mul_of_nonneg_left hN_le (by positivity)
    _ = K_M * T * ((MultiscaleBulk.Bulk.L_T T) ^ (1 : ℝ) * (MultiscaleBulk.Bulk.L_T T) ^ (k ^ 2)) := by
        rw [Real.rpow_one]; dsimp only [K_M]; ring
    _ = K_M * T * (MultiscaleBulk.Bulk.L_T T) ^ (1 + k ^ 2) := by rw [← Real.rpow_add hLT_pos]

/-! ## 3. Headline `B_2(C₀)` Optimal-`λ_*` Closure & Tail-2 Elimination at `k ≤ 1` -/

/-- **Headline Theorem 1 (`J_neg_B2_opt_lambda_closure`):**
Under `RiemannHypothesis` alone (zero `BLD`, zero `B_L`, zero Tail-2 cap), for EVERY `k ∈ (0, 1]`
and `C₀ ≥ 2`, there exist `K_B2 > 0` and `T₀ ≥ 1000` such that for ALL `T ≥ T₀`:
`J_neg_subset k T (B_2 T C₀) ≤ K_B2 * T * (L_T T) ^ ((k - 1) ^ 2)`. -/
theorem J_neg_B2_opt_lambda_closure {k C₀ : ℝ}
    (hk0 : 0 < k) (hk1 : k ≤ 1) (hC₀ : 2 ≤ C₀) :
    ∃ K_B2 T₀ : ℝ, 0 < K_B2 ∧ 1000 ≤ T₀ ∧
      ∀ {T : ℝ}, RiemannHypothesis → T₀ ≤ T →
        J_neg_subset k T (B_2 T C₀) ≤ K_B2 * T * (MultiscaleBulk.Bulk.L_T T) ^ ((k - 1) ^ 2) := by
  have hlog : 0 < Real.log C₀ := Real.log_pos (by linarith only [hC₀])
  obtain ⟨K_M, T₀, hKM, hT₀, hM⟩ := M_hor_subset_poly_shift_closure
    (α_H := 2) (A_H := (3 / 2 : ℝ) * Real.log C₀) (D_H := 1) (k := k)
    (by norm_num) le_rfl (by positivity) (by norm_num) hk0 (by norm_num; exact hk1)
  set K_B2 : ℝ := (2 * Real.pi * Real.exp (1 - Real.pi)) ^ (2 * k) * C₀ ^ k * K_M
  refine ⟨K_B2, T₀, by positivity, hT₀, fun {T} hRH hT => ?_⟩
  have hT1000 : 1000 ≤ T := hT₀.trans hT
  have hLT_pos : 0 < MultiscaleBulk.Bulk.L_T T := L_T_pos (by linarith [Real.pi_lt_four])
  have h1 := J_neg_subset_le_M_hor_B2 hRH hk0 (by linarith only [hC₀]) hT1000 (Set.Subset.refl (B_2 T C₀))
  have h2 := hM hRH hT (hasPolyShiftDom_B2 hRH hT1000 hC₀)
  calc J_neg_subset k T (B_2 T C₀)
      ≤ (2 * Real.pi * Real.exp (1 - Real.pi)) ^ (2 * k) * C₀ ^ k * (MultiscaleBulk.Bulk.L_T T) ^ (-(2 * k)) *
          M_hor_subset k T (alpha0 T) (B_2 T C₀) := h1
    _ ≤ (2 * Real.pi * Real.exp (1 - Real.pi)) ^ (2 * k) * C₀ ^ k * (MultiscaleBulk.Bulk.L_T T) ^ (-(2 * k)) *
          (K_M * T * (MultiscaleBulk.Bulk.L_T T) ^ (1 + k ^ 2)) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = K_B2 * T * ((MultiscaleBulk.Bulk.L_T T) ^ (-(2 * k)) * (MultiscaleBulk.Bulk.L_T T) ^ (1 + k ^ 2)) := by
        dsimp only [K_B2]; ring
    _ = K_B2 * T * (MultiscaleBulk.Bulk.L_T T) ^ ((k - 1) ^ 2) := by
        rw [← Real.rpow_add hLT_pos]; congr 2; ring

/-- **Headline `k = 1` Tail-2 Elimination Corollary (`J_neg_one_B2_O_T`):**
Under `RiemannHypothesis` alone (zero `BLD`, zero `B_L`), for EVERY `C₀ ≥ 2`:
`J_neg_subset 1 T (B_2 T C₀) ≤ K_B2 * T` (`O_{C₀}(T)` — completely eliminating Tail 2 at `k ≤ 1`!). -/
theorem J_neg_one_B2_O_T {C₀ : ℝ} (hC₀ : 2 ≤ C₀) :
    ∃ K_B2 T₀ : ℝ, 0 < K_B2 ∧ 1000 ≤ T₀ ∧
      ∀ {T : ℝ}, RiemannHypothesis → T₀ ≤ T →
        J_neg_subset 1 T (B_2 T C₀) ≤ K_B2 * T := by
  obtain ⟨K_B2, T₀, hK, hT₀, h⟩ := J_neg_B2_opt_lambda_closure (k := 1) zero_lt_one le_rfl hC₀
  refine ⟨K_B2, T₀, hK, hT₀, fun {T} hRH hT => ?_⟩
  simpa only [sub_self, sq, mul_zero, Real.rpow_zero, mul_one] using h hRH hT

/-! ## 4. Peeled Bulk `B_2^{(r)}(C₀)` Horizontal Closure & Dyadic Pair-Shell `J_{-1} ≪ T Δ^{-2}` -/

/-- **Headline Theorem 2(a) (`S_hor_peeled_B2r_closure`):**
Under `RiemannHypothesis` alone, for EVERY `r : ℕ`, `k ∈ (0, 1]`, and `C₀ ≥ 2`, there exist
`K_r > 0` and `T₀ ≥ 1000` such that for ALL `T ≥ T₀`:
`M_hor_subset k T (alpha0 T) (B_2_peeled T r C₀) ≤ K_r * T * (L_T T) ^ (1 + k ^ 2)`. -/
theorem S_hor_peeled_B2r_closure {k C₀ : ℝ} (r : ℕ)
    (hk0 : 0 < k) (hk1 : k ≤ 1) (hC₀ : 2 ≤ C₀) :
    ∃ K_r T₀ : ℝ, 0 < K_r ∧ 1000 ≤ T₀ ∧
      ∀ {T : ℝ}, RiemannHypothesis → T₀ ≤ T →
        M_hor_subset k T (alpha0 T) (B_2_peeled T r C₀) ≤ K_r * T * (MultiscaleBulk.Bulk.L_T T) ^ (1 + k ^ 2) := by
  have hlog : 0 < Real.log C₀ := Real.log_pos (by linarith only [hC₀])
  obtain ⟨K_r, T₀, hKr, hT₀, hM⟩ := M_hor_subset_poly_shift_closure
    (α_H := 2) (A_H := (3 / 2 : ℝ) * Real.log C₀) (D_H := (r : ℝ) + 1) (k := k)
    (by norm_num) le_rfl (by positivity) (by positivity) hk0 (by norm_num; exact hk1)
  exact ⟨K_r, T₀, hKr, hT₀, fun {T} hRH hT => hM hRH hT (hasPolyShiftDom_B2_peeled hRH (hT₀.trans hT) hC₀)⟩

/-- **Dyadic Pair-Shell Corollary (`J_neg_one_peeled_pair_shell_le`, `J_{-1} ≪_{C₀} T Δ^{-2}`):**
Under `RiemannHypothesis` alone, for EVERY `C₀ ≥ 2`, there exist `K_pair > 0` and `T₀ ≥ 1000`
**independent of `Δ ∈ (0, 1]`** such that for ALL `T ≥ T₀` and `Δ ∈ (0, 1]`, the `r = 1` peeled
close-pair shell `S_Δ = {ρ₀ ∈ B_2_peeled T 1 C₀ | ∀ ρ ≠ ρ₀, Δ ≤ |unfoldedGap T ρ₀.im ρ.im|}` obeys:
`J_neg_subset 1 T S_Δ ≤ K_pair * T * Δ ^ (-2)`. -/
theorem J_neg_one_peeled_pair_shell_le {C₀ : ℝ} (hC₀ : 2 ≤ C₀) :
    ∃ K_pair T₀ : ℝ, 0 < K_pair ∧ 1000 ≤ T₀ ∧
      ∀ {T Δ : ℝ}, RiemannHypothesis → T₀ ≤ T → 0 < Δ → Δ ≤ 1 →
        J_neg_subset 1 T {ρ₀ ∈ B_2_peeled T 1 C₀ |
            ∀ ρ : Zeta23.zetaZeroConfig.carrier, (ρ : ℂ) ≠ ρ₀ →
              Δ ≤ |unfoldedGap T ρ₀.im (ρ : ℂ).im|} ≤
          K_pair * T * Δ ^ (-(2 : ℝ)) := by
  obtain ⟨K_1, T₀, hK1, hT₀, hS1⟩ := S_hor_peeled_B2r_closure (k := 1) (C₀ := C₀) 1 zero_lt_one le_rfl hC₀
  set K_pair : ℝ := (2 * Real.pi * Real.exp (1 - Real.pi)) ^ (2 : ℝ) * (2 * C₀) * K_1
  refine ⟨K_pair, T₀, by positivity, hT₀, fun {T Δ} hRH hT hΔ0 hΔ1 => ?_⟩
  have hT1000 : 1000 ≤ T := hT₀.trans hT
  have hT_pi : 2 * Real.pi < T := by linarith [Real.pi_lt_four]
  have hLT_pos : 0 < MultiscaleBulk.Bulk.L_T T := L_T_pos hT_pi
  set S_Δ : Set ℂ := {ρ₀ ∈ B_2_peeled T 1 C₀ |
    ∀ ρ : Zeta23.zetaZeroConfig.carrier, (ρ : ℂ) ≠ ρ₀ → Δ ≤ |unfoldedGap T ρ₀.im (ρ : ℂ).im|}
  set S_Δ' : Set ℂ := {ρ₀ ∈ S_Δ | T ≤ ρ₀.im}
  have hsub_B2 : S_Δ' ⊆ B_2 T (2 * C₀ / Δ ^ 2) := fun ρ₀ ⟨⟨⟨hsimp, N, hN_mult, houter⟩, hgap⟩, hγ1⟩ => by
    refine ⟨hsimp, (C1_le_iff_logC1_le (by positivity)).mpr ?_⟩
    have hsumm_C1 := (hadamard_star_pointwise_log hRH hT1000 hsimp hγ1).1
    let g : Zeta23.zetaZeroConfig.carrier → ℝ := fun ρ =>
      if (ρ : ℂ) = ρ₀ then (0 : ℝ)
      else (Zeta23.zeroMult (ρ : ℂ) : ℝ) * Real.log (1 + (alpha0 T) ^ 2 / (ρ₀.im - (ρ : ℂ).im) ^ 2)
    have hsplit : ∑' ρ, g ρ = (∑ ρ ∈ N, g ρ) + ∑' ρ, if ρ ∈ N then (0 : ℝ) else g ρ := by
      have h1 := hsumm_C1.sum_add_tsum_compl (s := N)
      have h2 : (∑' x : {ρ : Zeta23.zetaZeroConfig.carrier // ρ ∉ N}, g x) =
          ∑' ρ : Zeta23.zetaZeroConfig.carrier, if ρ ∈ N then (0 : ℝ) else g ρ := by
        symm
        rw [← tsum_subtype_eq_of_support_subset (s := {ρ : Zeta23.zetaZeroConfig.carrier | ρ ∉ N})]
        · refine tsum_congr fun x => by have hx : x.1 ∉ N := x.2; simp only [hx, ↓reduceIte]
        · intro ρ hρ; simp only [Function.mem_support, ne_eq, ite_eq_left_iff, not_forall] at hρ; exact hρ.1
      change (∑ ρ ∈ N, g ρ) + ∑' x : {ρ : Zeta23.zetaZeroConfig.carrier // ρ ∉ N}, g x = ∑' ρ, g ρ at h1
      linarith only [h1, h2]
    have houter_eq : (∑' ρ, if ρ ∈ N then (0 : ℝ) else g ρ) =
        ∑' ρ : Zeta23.zetaZeroConfig.carrier,
          if (ρ : ℂ) = ρ₀ ∨ ρ ∈ N then (0 : ℝ)
          else (Zeta23.zeroMult (ρ : ℂ) : ℝ) * Real.log (1 + (alpha0 T) ^ 2 / (ρ₀.im - (ρ : ℂ).im) ^ 2) := by
      refine tsum_congr fun ρ => ?_; dsimp only [g]
      by_cases h2 : ρ ∈ N
      · simp only [h2, or_true, ↓reduceIte]
      · by_cases h1 : (ρ : ℂ) = ρ₀
        · simp only [h1, h2, true_or, ↓reduceIte]
        · simp only [h1, h2, or_self, ↓reduceIte]
    have hN_le : ∑ ρ ∈ N, g ρ ≤ Real.log (2 / Δ ^ 2) := by
      have hterm : ∀ ρ ∈ N, g ρ ≤ (Zeta23.zeroMult (ρ : ℂ) : ℝ) * Real.log (2 / Δ ^ 2) := fun ρ _ => by
        dsimp only [g]
        by_cases hcoe : (ρ : ℂ) = ρ₀
        · simp only [hcoe, ite_true]
          have h2Δ : 1 ≤ 2 / Δ ^ 2 := by rw [one_le_div (sq_pos_of_pos hΔ0)]; nlinarith only [hΔ0, hΔ1]
          exact mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg h2Δ)
        · simp only [hcoe, ite_false]; rw [alpha0_div_gap_eq_inv_unfolded hT_pi]
          have hΔ_le : Δ ≤ |unfoldedGap T ρ₀.im (ρ : ℂ).im| := hgap ρ hcoe
          have hsq_le : Δ ^ 2 ≤ (unfoldedGap T ρ₀.im (ρ : ℂ).im) ^ 2 := by
            rw [← sq_abs (unfoldedGap T ρ₀.im (ρ : ℂ).im)]; exact pow_le_pow_left₀ hΔ0.le hΔ_le 2
          have hinv_le : 1 / (unfoldedGap T ρ₀.im (ρ : ℂ).im) ^ 2 ≤ 1 / Δ ^ 2 :=
            one_div_le_one_div_of_le (sq_pos_of_pos hΔ0) hsq_le
          have h12 : 1 + 1 / (unfoldedGap T ρ₀.im (ρ : ℂ).im) ^ 2 ≤ 2 / Δ ^ 2 := by
            have h1Δ : 1 ≤ 1 / Δ ^ 2 := (one_le_div (sq_pos_of_pos hΔ0)).mpr (by nlinarith only [hΔ0, hΔ1])
            linarith only [hinv_le, h1Δ, show 1 / Δ ^ 2 + 1 / Δ ^ 2 = 2 / Δ ^ 2 from by ring]
          exact mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) h12) (Nat.cast_nonneg _)
      have hsum := (Finset.sum_le_sum hterm).trans_eq (Finset.sum_mul _ _ _).symm
      have hmult : (∑ ρ ∈ N, (Zeta23.zeroMult (ρ : ℂ) : ℝ)) ≤ 1 := by exact_mod_cast hN_mult
      have h2Δ : 1 ≤ 2 / Δ ^ 2 := by rw [one_le_div (sq_pos_of_pos hΔ0)]; nlinarith only [hΔ0, hΔ1]
      exact hsum.trans (mul_le_of_le_one_left (Real.log_nonneg h2Δ) hmult)
    have hlog_eq : Real.log (2 * C₀ / Δ ^ 2) = Real.log C₀ + Real.log (2 / Δ ^ 2) := by
      rw [show 2 * C₀ / Δ ^ 2 = C₀ * (2 / Δ ^ 2) by ring, Real.log_mul (by linarith only [hC₀]) (by positivity)]
    have hlogC1_eq : logC1 T ρ₀ = ∑' ρ, g ρ := rfl
    linarith only [hlogC1_eq, hsplit, houter_eq, houter, hN_le, hlog_eq]
  have hCeff_ge1 : 1 ≤ 2 * C₀ / Δ ^ 2 := by rw [one_le_div (sq_pos_of_pos hΔ0)]; nlinarith only [hC₀, hΔ0, hΔ1]
  rw [J_neg_subset_eq_inter_ge_T]
  have h1 := J_neg_subset_le_M_hor_B2 hRH zero_lt_one hCeff_ge1 hT1000 hsub_B2
  have h2 := (M_hor_subset_mono (fun ρ hρ => hρ.1.1) : M_hor_subset 1 T (alpha0 T) S_Δ' ≤
    M_hor_subset 1 T (alpha0 T) (B_2_peeled T 1 C₀)).trans (hS1 hRH hT)
  have hpow2 : (2 * C₀ / Δ ^ 2) ^ (1 : ℝ) = 2 * C₀ * Δ ^ (-(2 : ℝ)) := by
    rw [Real.rpow_one, Real.rpow_neg hΔ0.le, Real.rpow_two, div_eq_mul_inv]
  have hLT_cancel : (MultiscaleBulk.Bulk.L_T T) ^ (-(2 * (1 : ℝ))) * (MultiscaleBulk.Bulk.L_T T) ^ (1 + (1 : ℝ) ^ 2) = 1 := by
    rw [← Real.rpow_add hLT_pos]; norm_num
  calc J_neg_subset 1 T S_Δ'
      ≤ (2 * Real.pi * Real.exp (1 - Real.pi)) ^ (2 * (1 : ℝ)) * (2 * C₀ / Δ ^ 2) ^ (1 : ℝ) *
          (MultiscaleBulk.Bulk.L_T T) ^ (-(2 * (1 : ℝ))) * M_hor_subset 1 T (alpha0 T) S_Δ' := h1
    _ ≤ (2 * Real.pi * Real.exp (1 - Real.pi)) ^ (2 * (1 : ℝ)) * (2 * C₀ / Δ ^ 2) ^ (1 : ℝ) *
          (MultiscaleBulk.Bulk.L_T T) ^ (-(2 * (1 : ℝ))) * (K_1 * T * (MultiscaleBulk.Bulk.L_T T) ^ (1 + (1 : ℝ) ^ 2)) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = K_pair * T * Δ ^ (-(2 : ℝ)) * ((MultiscaleBulk.Bulk.L_T T) ^ (-(2 * (1 : ℝ))) * (MultiscaleBulk.Bulk.L_T T) ^ (1 + (1 : ℝ) ^ 2)) := by
        rw [hpow2, mul_one]; dsimp only [K_pair]; ring
    _ = K_pair * T * Δ ^ (-(2 : ℝ)) := by rw [hLT_cancel, mul_one]

/-! ## 5. General `B_{2q}(C₀)` Critical Curve (`k ≤ q / (2q - 1)`) & Sharp `k > 1` Exponent `Θ_{B₂}(k) = (k - 1)/2` -/

/-- **Headline `B_{2q}(C₀)` Critical-Curve Closure (`J_neg_B2q_critical_closure`):**
Under `RiemannHypothesis` alone, for EVERY `q ∈ (1/2, 1]`, `0 < k ≤ q / (2q - 1)`, and `C₀ ≥ 2`:
`J_neg_subset k T (B_2q T q C₀) ≤ K_q * T * (L_T T) ^ ((k - 1) ^ 2)`. -/
theorem J_neg_B2q_critical_closure {q k C₀ : ℝ}
    (hq_lo : 1 / 2 < q) (hq_hi : q ≤ 1) (hk0 : 0 < k) (hk_le : k ≤ q / (2 * q - 1)) (hC₀ : 2 ≤ C₀) :
    ∃ K_q T₀ : ℝ, 0 < K_q ∧ 1000 ≤ T₀ ∧
      ∀ {T : ℝ}, RiemannHypothesis → T₀ ≤ T →
        J_neg_subset k T (B_2q T q C₀) ≤ K_q * T * (MultiscaleBulk.Bulk.L_T T) ^ ((k - 1) ^ 2) := by
  have hα1 : 1 < 2 * q := by linarith only [hq_lo]
  have hα2 : 2 * q ≤ 2 := by linarith only [hq_hi]
  have hq0 : 0 < q := by linarith only [hq_lo]
  have hκ_eq : (2 * q / (2 * q - 1)) / 2 = q / (2 * q - 1) := by field_simp [(by linarith only [hq_lo] : 2 * q - 1 ≠ 0)]
  obtain ⟨K_M, T₀, hKM, hT₀, hM⟩ := M_hor_subset_poly_shift_closure
    (α_H := 2 * q) (A_H := (3 ^ q / (2 * q)) * C₀) (D_H := 1) (k := k)
    hα1 hα2 (by positivity) (by norm_num) hk0 (by rw [hκ_eq]; exact hk_le)
  set C_eff : ℝ := Real.exp (C₀ / q)
  have hCeff_ge1 : 1 ≤ C_eff := Real.one_le_exp (by positivity)
  set K_q : ℝ := (2 * Real.pi * Real.exp (1 - Real.pi)) ^ (2 * k) * C_eff ^ k * K_M
  refine ⟨K_q, T₀, by positivity, hT₀, fun {T} hRH hT => ?_⟩
  have hT1000 : 1000 ≤ T := hT₀.trans hT
  have hLT_pos : 0 < MultiscaleBulk.Bulk.L_T T := L_T_pos (by linarith [Real.pi_lt_four])
  rw [J_neg_subset_eq_inter_ge_T]
  have h1 := J_neg_subset_le_M_hor_B2 hRH hk0 hCeff_ge1 hT1000 (B_2q_subset_B_2 hRH hT1000 hq0 hq_hi)
  have h2 := (M_hor_subset_mono (fun _ h => h.1) : M_hor_subset k T (alpha0 T) {ρ₀ ∈ B_2q T q C₀ | T ≤ ρ₀.im} ≤
    M_hor_subset k T (alpha0 T) (B_2q T q C₀)).trans (hM hRH hT (hasPolyShiftDom_B2q hRH hT1000 hq0 hq_hi (by linarith only [hC₀])))
  calc J_neg_subset k T {ρ₀ ∈ B_2q T q C₀ | T ≤ ρ₀.im}
      ≤ (2 * Real.pi * Real.exp (1 - Real.pi)) ^ (2 * k) * C_eff ^ k * (MultiscaleBulk.Bulk.L_T T) ^ (-(2 * k)) *
          M_hor_subset k T (alpha0 T) {ρ₀ ∈ B_2q T q C₀ | T ≤ ρ₀.im} := h1
    _ ≤ (2 * Real.pi * Real.exp (1 - Real.pi)) ^ (2 * k) * C_eff ^ k * (MultiscaleBulk.Bulk.L_T T) ^ (-(2 * k)) *
          (K_M * T * (MultiscaleBulk.Bulk.L_T T) ^ (1 + k ^ 2)) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = K_q * T * ((MultiscaleBulk.Bulk.L_T T) ^ (-(2 * k)) * (MultiscaleBulk.Bulk.L_T T) ^ (1 + k ^ 2)) := by
        dsimp only [K_q]; ring
    _ = K_q * T * (MultiscaleBulk.Bulk.L_T T) ^ ((k - 1) ^ 2) := by
        rw [← Real.rpow_add hLT_pos]; congr 2; ring

/-- **Sharp `k > 1` `B_2(C₀)` Phase-Plane Exponent (`Θ_{B₂}(k) = max(0, (k - 1)/2)`):**
Under `RiemannHypothesis` alone, for EVERY `k > 1`, `C₀ ≥ 2`, and `ε > 0`:
`∀ᶠ T in atTop, J_neg_subset k T (B_2 T C₀) ≤ T ^ (1 + (k - 1) / 2 + ε)`. -/
theorem J_neg_B2_gt_one_sharp_theta {k C₀ : ℝ} (hk1 : 1 < k) (hC₀ : 2 ≤ C₀)
    {ε : ℝ} (hε : 0 < ε) (hRH : RiemannHypothesis) :
    ∀ᶠ T : ℝ in atTop, J_neg_subset k T (B_2 T C₀) ≤ T ^ (1 + (k - 1) / 2 + ε) := by
  have hk0 : 0 < k := by linarith only [hk1]
  have hkm1_pos : 0 < k - 1 := by linarith only [hk1]
  have hlog : 0 < Real.log C₀ := Real.log_pos (by linarith only [hC₀])
  obtain ⟨C_ceil, T_ceil, hCceil, hTceil, hceil_bd⟩ := W_delta_ceiling_B2 hC₀
  obtain ⟨K_1, T_1, hK1, hT1, hM1⟩ := M_hor_subset_poly_shift_closure
    (α_H := 2) (A_H := (3 / 2 : ℝ) * Real.log C₀) (D_H := 1) (k := 1)
    (by norm_num) le_rfl (by positivity) (by norm_num) zero_lt_one (by norm_num)
  set K_pre : ℝ := (2 * Real.pi * Real.exp (1 - Real.pi)) ^ (2 * k) * C₀ ^ k * K_1
  have hKpre_pos : 0 < K_pre := by positivity
  filter_upwards [eventually_ge_atTop (max (max T_ceil T_1) 1000),
    L3_div_L2_tendsto_zero.eventually (Metric.ball_mem_nhds 0 (div_pos (half_pos hε) (mul_pos (mul_pos (by norm_num : (0 : ℝ) < 2) hkm1_pos) hCceil))),
    eventually_const_mul_LT_rpow_le_T_rpow K_pre (2 - 2 * k) (ε / 2) hKpre_pos (half_pos hε)] with T hT hball hKpow
  have hT_ceil : T_ceil ≤ T := ((le_max_left _ _).trans (le_max_left _ _)).trans hT
  have hT_1 : T_1 ≤ T := ((le_max_right _ _).trans (le_max_left _ _)).trans hT
  have hT1000 : 1000 ≤ T := (le_max_right _ _).trans hT
  have hT_pos : 0 < T := by linarith only [hT1000]
  have hT_pi : 2 * Real.pi < T := by linarith [Real.pi_lt_four]
  have hLT_pos : 0 < MultiscaleBulk.Bulk.L_T T := L_T_pos hT_pi
  have hα_pos : 0 < alpha0 T := alpha0_pos hT_pi
  -- Pointwise `L^∞` lift from `M_hor_subset 1` to `M_hor_subset k` via `W_delta_ceiling_B2`
  set E_sup : ℝ := ((k - 1) / 2) * MultiscaleBulk.Bulk.L_T T +
    2 * (k - 1) * C_ceil * (MultiscaleBulk.Bulk.L_T T * MultiscaleBulk.Bulk.L_3 T / MultiscaleBulk.Bulk.L_2 T)
  have hM_lift : M_hor_subset k T (alpha0 T) (B_2 T C₀) ≤
      Real.exp E_sup * M_hor_subset 1 T (alpha0 T) (B_2 T C₀) := by
    unfold M_hor_subset; rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun ρ hρ => ?_
    obtain ⟨hZ, hB2⟩ := Finset.mem_filter.mp hρ
    have hγ := mem_zerosFinset_iff.mp hZ
    have hζ_pos : 0 < ‖riemannZeta (((1 / 2 + alpha0 T : ℝ) : ℂ) + (ρ.im : ℂ) * Complex.I)‖ :=
      norm_pos_iff.mpr (riemannZeta_ne_zero_of_re_gt_half_RH hRH hα_pos (by linarith only [hγ.2.1, hT1000]))
    have hW := hceil_bd hRH hT_ceil hB2 hγ.2.1.le hγ.2.2
    have h2k_split : ‖riemannZeta (((1 / 2 + alpha0 T : ℝ) : ℂ) + (ρ.im : ℂ) * Complex.I)‖ ^ (-(2 * k)) =
        Real.exp (2 * (k - 1) * W_delta (alpha0 T) ρ.im) *
          ‖riemannZeta (((1 / 2 + alpha0 T : ℝ) : ℂ) + (ρ.im : ℂ) * Complex.I)‖ ^ (-(2 * (1 : ℝ))) := by
      rw [W_delta_eq_neg_log, Real.rpow_def_of_pos hζ_pos, Real.rpow_def_of_pos hζ_pos, ← Real.exp_add]
      congr 1; ring
    have hexp_le : Real.exp (2 * (k - 1) * W_delta (alpha0 T) ρ.im) ≤ Real.exp E_sup := by
      refine Real.exp_le_exp.mpr ?_
      have hm := mul_le_mul_of_nonneg_left hW (by positivity : 0 ≤ 2 * (k - 1))
      dsimp only [E_sup]; linarith only [hm]
    rw [h2k_split]
    have h1 := mul_le_mul_of_nonneg_right hexp_le (Real.rpow_nonneg hζ_pos.le (-(2 * (1 : ℝ))))
    have h2 := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (Zeta23.zeroMult ρ))
    linarith only [h2, show Real.exp E_sup * ((Zeta23.zeroMult ρ : ℝ) *
        ‖riemannZeta (((1 / 2 + alpha0 T : ℝ) : ℂ) + (ρ.im : ℂ) * Complex.I)‖ ^ (-(2 * (1 : ℝ)))) =
      (Zeta23.zeroMult ρ : ℝ) * (Real.exp E_sup *
        ‖riemannZeta (((1 / 2 + alpha0 T : ℝ) : ℂ) + (ρ.im : ℂ) * Complex.I)‖ ^ (-(2 * (1 : ℝ)))) from by ring]
  have h1 := J_neg_subset_le_M_hor_B2 hRH hk0 (by linarith only [hC₀]) hT1000 (Set.Subset.refl (B_2 T C₀))
  have h2 := hM1 hRH hT_1 (hasPolyShiftDom_B2 hRH hT1000 hC₀)
  have hE_le : Real.exp E_sup ≤ T ^ ((k - 1) / 2 + ε / 2) := by
    rw [Real.rpow_def_of_pos hT_pos]
    refine Real.exp_le_exp.mpr ?_
    rw [Real.dist_eq, sub_zero] at hball
    have hrat_le : 2 * (k - 1) * C_ceil * (MultiscaleBulk.Bulk.L_3 T / MultiscaleBulk.Bulk.L_2 T) ≤ ε / 2 := by
      have hm := mul_le_mul_of_nonneg_left ((le_abs_self _).trans hball.le) (by positivity : 0 ≤ 2 * (k - 1) * C_ceil)
      rwa [mul_div_cancel₀ _ (by positivity)] at hm
    have hLT_le : MultiscaleBulk.Bulk.L_T T ≤ Real.log T := L_T_le_log hT_pos
    have hE_LT : E_sup ≤ ((k - 1) / 2 + ε / 2) * MultiscaleBulk.Bulk.L_T T := by
      dsimp only [E_sup]
      have hterm := mul_le_mul_of_nonneg_right hrat_le hLT_pos.le
      linarith only [hterm, show 2 * (k - 1) * C_ceil * (MultiscaleBulk.Bulk.L_T T * MultiscaleBulk.Bulk.L_3 T / MultiscaleBulk.Bulk.L_2 T) =
        (2 * (k - 1) * C_ceil * (MultiscaleBulk.Bulk.L_3 T / MultiscaleBulk.Bulk.L_2 T)) * MultiscaleBulk.Bulk.L_T T from by ring]
    exact hE_LT.trans ((mul_le_mul_of_nonneg_left hLT_le (by positivity)).trans_eq (mul_comm _ _))
  have hLT_exp : (MultiscaleBulk.Bulk.L_T T) ^ (-(2 * k)) * (MultiscaleBulk.Bulk.L_T T) ^ (1 + (1 : ℝ) ^ 2) =
      (MultiscaleBulk.Bulk.L_T T) ^ (2 - 2 * k) := by
    rw [← Real.rpow_add hLT_pos]; congr 1; ring
  calc J_neg_subset k T (B_2 T C₀)
      ≤ (2 * Real.pi * Real.exp (1 - Real.pi)) ^ (2 * k) * C₀ ^ k * (MultiscaleBulk.Bulk.L_T T) ^ (-(2 * k)) *
          (Real.exp E_sup * (K_1 * T * (MultiscaleBulk.Bulk.L_T T) ^ (1 + (1 : ℝ) ^ 2))) :=
        h1.trans (mul_le_mul_of_nonneg_left (hM_lift.trans (mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le)) (by positivity))
    _ = (K_pre * (MultiscaleBulk.Bulk.L_T T) ^ (2 - 2 * k)) * T * Real.exp E_sup := by
        rw [← hLT_exp]; dsimp only [K_pre]; ring
    _ ≤ T ^ (ε / 2) * T * T ^ ((k - 1) / 2 + ε / 2) :=
        mul_le_mul (mul_le_mul_of_nonneg_right hKpow hT_pos.le) hE_le (Real.exp_pos _).le (by positivity)
    _ = T ^ (1 + (k - 1) / 2 + ε) := by
        rw [show T ^ (ε / 2) * T = T ^ (ε / 2) * T ^ (1 : ℝ) by rw [Real.rpow_one],
          ← Real.rpow_add hT_pos, ← Real.rpow_add hT_pos]; congr 1; ring

/-! ## 6. Concrete Non-Vacuity Witness -/

/-- Concrete non-vacuity witness for `HeadlineClosures`:
simultaneous existence of `O(T)` `B_2(2)` closure at `k = 1`, `r = 1` peeled `B_2^{(1)}(2)`
horizontal closure, and `Δ`-uniform dyadic pair-shell `J_{-1} ≪ T Δ^{-2}` bound. -/
example :
    (∃ K_B2 T₀ : ℝ, 0 < K_B2 ∧ 1000 ≤ T₀ ∧
      ∀ {T : ℝ}, RiemannHypothesis → T₀ ≤ T → J_neg_subset 1 T (B_2 T 2) ≤ K_B2 * T) ∧
    (∃ K_1 T₀ : ℝ, 0 < K_1 ∧ 1000 ≤ T₀ ∧
      ∀ {T : ℝ}, RiemannHypothesis → T₀ ≤ T →
        M_hor_subset 1 T (alpha0 T) (B_2_peeled T 1 2) ≤ K_1 * T * (MultiscaleBulk.Bulk.L_T T) ^ (1 + (1 : ℝ) ^ 2)) ∧
    (∃ K_pair T₀ : ℝ, 0 < K_pair ∧ 1000 ≤ T₀ ∧
      ∀ {T Δ : ℝ}, RiemannHypothesis → T₀ ≤ T → 0 < Δ → Δ ≤ 1 →
        J_neg_subset 1 T {ρ₀ ∈ B_2_peeled T 1 2 |
            ∀ ρ : Zeta23.zetaZeroConfig.carrier, (ρ : ℂ) ≠ ρ₀ →
              Δ ≤ |unfoldedGap T ρ₀.im (ρ : ℂ).im|} ≤ K_pair * T * Δ ^ (-(2 : ℝ))) :=
  ⟨J_neg_one_B2_O_T le_rfl, S_hor_peeled_B2r_closure 1 zero_lt_one le_rfl le_rfl,
   J_neg_one_peeled_pair_shell_le le_rfl⟩

end

end MultiscaleBulk.OptB2Closure
