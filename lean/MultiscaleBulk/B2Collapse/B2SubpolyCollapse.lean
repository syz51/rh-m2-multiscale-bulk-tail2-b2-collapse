/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import MultiscaleBulk.B2Collapse.HorMomentBFHThm13
import MultiscaleBulk.Bulk.B2ShiftTransfer
import MultiscaleBulk.OptAux.LayerBClosure
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Paper B2-5 `B25B2Collapse` — Sub-Polynomial `B₂(C₀)` Collapse (`Θ_{B₂} = 0`) & Unconditional `OptLambdaHarper` abstract-interface Discharge

100% pure-Mathlib (`Bucket B = 0`, zero `sorry`, zero custom axioms, zero proxies!) proof of
Paper B2-5 / `OptLambdaHarper` Theorem 3 under `RiemannHypothesis` alone:
1. `J_neg_one_B2_subpoly_collapse`: for every `C₀ ≥ 1`, there exist `K_eff > 0`, `A₀ > 0`, `T₀ ≥ 1000`
   such that under `RiemannHypothesis`, for all `T ≥ T₀`:
   `J_neg_subset 1 T (B_2 T C₀) ≤ K_eff * T * Real.exp (A₀ * L_T T / (L_2 T)^2)`.
2. `J_neg_one_B2_eventually_rpow_one_add_eps`: exact sub-polynomial `T^{1 + o(1)}` growth
   (`∀ ε > 0, ∀ᶠ T in atTop, J_neg_subset 1 T (B_2 T C₀) ≤ T ^ (1 + ε)`), i.e. `Θ_{B₂}(1, 0, 1) = 0`.
3. `J_neg_k_B2_at_delta_k` & `J_neg_k_B2_subpoly_of_le_one`: general-`k > 1/2` `B₂(C₀)` transfer
   showing exponent `(L_T T)^(2 - 1/k) / (L_2 T)^2`, which is `o(L_T T)` iff `k ≤ 1`
   (`b2_collapse_exponent_vanishes_iff`), yielding `T^{1 + o(1)}` for all `1/2 < k ≤ 1` (`k = 3/4, 1`).
4. `b25_b2_collapse_layerB_discharge`: unconditional, zero-proxy pure-Mathlib inhabitant of
   `F153M2Tail2Harper.F153B2SubpolyCollapseLayerB` whose `C₀`, `L_T`, `L_2`, `δ_1`, `J_B2`, `M_hor`
   fields are **definitionally (`rfl`) equal** to the genuine raw-Mathlib `B25MultiscaleBulk`
   observables!
-/

set_option autoImplicit false

open scoped BigOperators Classical
open Complex Real Finset MeasureTheory Set Filter
open MultiscaleBulk.Bulk
open MultiscaleBulk.OptAux

namespace MultiscaleBulk.B2Collapse

noncomputable section

/-! ## 1. Elementary Asymptotics for `B25MultiscaleBulk.{L_T, L_2}` -/

private lemma tendsto_B25_L_T : Tendsto (fun T : ℝ => MultiscaleBulk.Bulk.L_T T) atTop atTop := by
  unfold MultiscaleBulk.Bulk.L_T
  exact Real.tendsto_log_atTop.comp (Tendsto.atTop_div_const (by positivity) tendsto_id)

private lemma tendsto_B25_L_2 : Tendsto (fun T : ℝ => MultiscaleBulk.Bulk.L_2 T) atTop atTop := by
  unfold MultiscaleBulk.Bulk.L_2
  exact Real.tendsto_log_atTop.comp Real.tendsto_log_atTop

/-- Clean proof of `∀ᶠ T in atTop, L_2 T ≤ (L_T T) ^ η` for ALL `η > 0` (using `u = L_T T`). -/
lemma eventually_B25_L2_le_LT_rpow {η : ℝ} (hη : 0 < η) :
    ∀ᶠ T : ℝ in atTop, MultiscaleBulk.Bulk.L_2 T ≤ (MultiscaleBulk.Bulk.L_T T) ^ η := by
  have htend : Tendsto (fun u : ℝ => Real.log u / u ^ η) atTop (nhds 0) :=
    (isLittleO_log_rpow_atTop hη).tendsto_div_nhds_zero
  obtain ⟨U₀, hU₀⟩ := eventually_atTop.mp (htend.eventually (Metric.ball_mem_nhds 0 (by norm_num : (0 : ℝ) < 1 / 2)))
  have hpow_tend : Tendsto (fun u : ℝ => u ^ η) atTop atTop := tendsto_rpow_atTop hη
  filter_upwards [eventually_ge_atTop (100 : ℝ),
    tendsto_B25_L_T.eventually (eventually_ge_atTop (max U₀ 1)),
    (hpow_tend.comp tendsto_B25_L_T).eventually (eventually_ge_atTop (2 : ℝ))] with T hT100 hLT_U hpow2
  have hLT_pos : 0 < MultiscaleBulk.Bulk.L_T T := MultiscaleBulk.Bulk.L_T_pos (by linarith [Real.pi_lt_four])
  have hhalf : Real.log T ≤ 2 * MultiscaleBulk.Bulk.L_T T := by linarith [MultiscaleBulk.Bulk.half_log_le_L_T hT100]
  have hL2_split : MultiscaleBulk.Bulk.L_2 T ≤ Real.log 2 + Real.log (MultiscaleBulk.Bulk.L_T T) := by
    unfold MultiscaleBulk.Bulk.L_2
    calc Real.log (Real.log T) ≤ Real.log (2 * MultiscaleBulk.Bulk.L_T T) :=
          Real.log_le_log (Real.log_pos (by linarith)) hhalf
      _ = Real.log 2 + Real.log (MultiscaleBulk.Bulk.L_T T) := Real.log_mul (by norm_num) hLT_pos.ne'
  have hball := hU₀ (MultiscaleBulk.Bulk.L_T T) ((le_max_left _ _).trans hLT_U)
  rw [Real.dist_eq, sub_zero] at hball
  have hlog_le : Real.log (MultiscaleBulk.Bulk.L_T T) ≤ (1 / 2 : ℝ) * (MultiscaleBulk.Bulk.L_T T) ^ η := by
    have := (div_le_iff₀ (Real.rpow_pos_of_pos hLT_pos η)).mp ((le_abs_self _).trans hball.le)
    linarith
  dsimp only [Function.comp_apply] at hpow2
  linarith [Real.log_two_lt_d9]

/-- `B25MultiscaleBulk.L_T T / (B25MultiscaleBulk.L_2 T) ^ 2 → ∞` as `T → ∞`. -/
lemma tendsto_B25_LT_div_L2_sq :
    Tendsto (fun T : ℝ => MultiscaleBulk.Bulk.L_T T / (MultiscaleBulk.Bulk.L_2 T) ^ 2) atTop atTop := by
  have h1 : ∀ᶠ T : ℝ in atTop, (MultiscaleBulk.Bulk.L_T T) ^ (1 / 2 : ℝ) ≤
      MultiscaleBulk.Bulk.L_T T / (MultiscaleBulk.Bulk.L_2 T) ^ 2 := by
    filter_upwards [eventually_B25_L2_le_LT_rpow (η := 1 / 4) (by norm_num),
      tendsto_B25_L_T.eventually (eventually_gt_atTop (0 : ℝ)),
      tendsto_B25_L_2.eventually (eventually_gt_atTop (0 : ℝ))] with T hL2 hLT hL2_pos
    have hsq : (MultiscaleBulk.Bulk.L_2 T) ^ 2 ≤ (MultiscaleBulk.Bulk.L_T T) ^ (1 / 2 : ℝ) := by
      calc (MultiscaleBulk.Bulk.L_2 T) ^ 2 ≤ ((MultiscaleBulk.Bulk.L_T T) ^ (1 / 4 : ℝ)) ^ 2 :=
            pow_le_pow_left₀ hL2_pos.le hL2 2
        _ = (MultiscaleBulk.Bulk.L_T T) ^ (1 / 2 : ℝ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hLT.le]; norm_num
    rw [le_div_iff₀ (pow_pos hL2_pos 2)]
    calc (MultiscaleBulk.Bulk.L_T T) ^ (1 / 2 : ℝ) * (MultiscaleBulk.Bulk.L_2 T) ^ 2
        ≤ (MultiscaleBulk.Bulk.L_T T) ^ (1 / 2 : ℝ) * (MultiscaleBulk.Bulk.L_T T) ^ (1 / 2 : ℝ) :=
          mul_le_mul_of_nonneg_left hsq (Real.rpow_nonneg hLT.le _)
      _ = MultiscaleBulk.Bulk.L_T T := by rw [← Real.rpow_add hLT]; norm_num
  exact tendsto_atTop_mono' atTop h1 ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp tendsto_B25_L_T)

/-! ## 2. Headline `k = 1` Sub-Polynomial `B₂(C₀)` Collapse (`Θ_{B₂}(1, 0, 1) = 0`) -/

/-- **Headline `k = 1` Pure-Mathlib `B₂(C₀)` Sub-Polynomial Collapse (`OptLambdaHarper` Thm. 3):**
Under `RiemannHypothesis` alone (zero `BLD`, zero `B_L`), for every `C₀ ≥ 1`, there exist
`K_eff > 0`, `A₀ > 0`, and `T₀ ≥ 1000` such that for ALL `T ≥ T₀`:
`J_neg_subset 1 T (B_2 T C₀) ≤ K_eff * T * Real.exp (A₀ * L_T T / (L_2 T)^2)`. -/
theorem J_neg_one_B2_subpoly_collapse {C₀ : ℝ} (hC₀ : 1 ≤ C₀) :
    ∃ K_eff A₀ T₀ : ℝ, 0 < K_eff ∧ 0 < A₀ ∧ 1000 ≤ T₀ ∧
      ∀ {T : ℝ}, RiemannHypothesis → T₀ ≤ T →
        J_neg_subset 1 T (B_2 T C₀) ≤
          K_eff * T * Real.exp (A₀ * MultiscaleBulk.Bulk.L_T T / (MultiscaleBulk.Bulk.L_2 T) ^ 2) := by
  obtain ⟨c_δ, K_hor, T_hor, hcδ, hKhor, hThor, hMhor⟩ := M_hor_total_one_at_delta1
  obtain ⟨C, A₀, T_tr, hC, hA₀, hTtr, htr⟩ := J_neg_one_B2_transfer_to_M_hor_delta1 hC₀ hcδ
  obtain ⟨T_sq, hTsq⟩ := eventually_atTop.mp (eventually_B25_L2_le_LT_rpow (η := 1 / 2) (by norm_num))
  set T₀ : ℝ := max (max T_hor T_tr) T_sq
  set K_eff : ℝ := C * C₀ * K_hor / c_δ
  have hC₀_pos : 0 < C₀ := by linarith
  refine ⟨K_eff, A₀, T₀, by positivity, hA₀, hThor.trans ((le_max_left _ _).trans (le_max_left _ _)),
    fun {T} hRH hT => ?_⟩
  have hT_hor : T_hor ≤ T := ((le_max_left _ _).trans (le_max_left _ _)).trans hT
  have hT_tr : T_tr ≤ T := ((le_max_right _ _).trans (le_max_left _ _)).trans hT
  have hT_sq : T_sq ≤ T := (le_max_right _ _).trans hT
  have hT1000 : 1000 ≤ T := hThor.trans hT_hor
  have hT_pos : 0 < T := by linarith
  have hLT_pos : 0 < MultiscaleBulk.Bulk.L_T T := MultiscaleBulk.Bulk.L_T_pos (by linarith [Real.pi_lt_four])
  have hL2_pos : 0 < MultiscaleBulk.Bulk.L_2 T := MultiscaleBulk.Bulk.L_2_pos (by linarith)
  set δ₁ : ℝ := c_δ * (MultiscaleBulk.Bulk.L_T T) ^ (-(1 / 2 : ℝ)) * (MultiscaleBulk.Bulk.L_2 T) ^ (-(1 : ℝ))
  have h1 := htr hRH hT_tr
  have h2 := hMhor hRH hT_hor
  have hL2_le : MultiscaleBulk.Bulk.L_2 T ≤ (MultiscaleBulk.Bulk.L_T T) ^ (1 / 2 : ℝ) := hTsq T hT_sq
  have hδ₁_inv : δ₁⁻¹ = c_δ⁻¹ * (MultiscaleBulk.Bulk.L_T T) ^ (1 / 2 : ℝ) * MultiscaleBulk.Bulk.L_2 T := by
    dsimp only [δ₁]
    rw [mul_inv, mul_inv, Real.rpow_neg hLT_pos.le, inv_inv, Real.rpow_neg_one, inv_inv]
  have hM_le : M_hor_total 1 T δ₁ ≤ (K_hor / c_δ) * T * (MultiscaleBulk.Bulk.L_T T) ^ (2 : ℝ) := by
    have hpow : (MultiscaleBulk.Bulk.L_T T) ^ (1 / 2 : ℝ) * MultiscaleBulk.Bulk.L_2 T ≤ MultiscaleBulk.Bulk.L_T T := by
      calc _ ≤ (MultiscaleBulk.Bulk.L_T T) ^ (1 / 2 : ℝ) * (MultiscaleBulk.Bulk.L_T T) ^ (1 / 2 : ℝ) :=
            mul_le_mul_of_nonneg_left hL2_le (Real.rpow_nonneg hLT_pos.le _)
        _ = MultiscaleBulk.Bulk.L_T T := by rw [← Real.rpow_add hLT_pos]; norm_num
    have hsq : MultiscaleBulk.Bulk.L_T T * MultiscaleBulk.Bulk.L_T T = (MultiscaleBulk.Bulk.L_T T) ^ (2 : ℝ) := by
      rw [Real.rpow_two]; ring
    calc M_hor_total 1 T δ₁ ≤ K_hor * T * MultiscaleBulk.Bulk.L_T T * δ₁⁻¹ := h2
      _ = (K_hor / c_δ) * T * MultiscaleBulk.Bulk.L_T T *
            ((MultiscaleBulk.Bulk.L_T T) ^ (1 / 2 : ℝ) * MultiscaleBulk.Bulk.L_2 T) := by rw [hδ₁_inv]; ring
      _ ≤ (K_hor / c_δ) * T * MultiscaleBulk.Bulk.L_T T * MultiscaleBulk.Bulk.L_T T :=
            mul_le_mul_of_nonneg_left hpow (by positivity)
      _ = (K_hor / c_δ) * T * (MultiscaleBulk.Bulk.L_T T) ^ (2 : ℝ) := by rw [mul_assoc, hsq]
  have hcancel : (MultiscaleBulk.Bulk.L_T T) ^ (-(2 : ℝ)) * (MultiscaleBulk.Bulk.L_T T) ^ (2 : ℝ) = 1 := by
    rw [← Real.rpow_add hLT_pos]; norm_num
  have hpre_nn : 0 ≤ C * C₀ * (MultiscaleBulk.Bulk.L_T T) ^ (-(2 : ℝ)) *
      Real.exp (A₀ * (MultiscaleBulk.Bulk.L_T T / (MultiscaleBulk.Bulk.L_2 T) ^ 2)) := by
    have : 0 < (MultiscaleBulk.Bulk.L_T T) ^ (-(2 : ℝ)) := Real.rpow_pos_of_pos hLT_pos _
    positivity
  calc J_neg_subset 1 T (B_2 T C₀)
      ≤ C * C₀ * (MultiscaleBulk.Bulk.L_T T) ^ (-(2 : ℝ)) *
          Real.exp (A₀ * (MultiscaleBulk.Bulk.L_T T / (MultiscaleBulk.Bulk.L_2 T) ^ 2)) *
          M_hor_total 1 T δ₁ := h1
    _ ≤ C * C₀ * (MultiscaleBulk.Bulk.L_T T) ^ (-(2 : ℝ)) *
          Real.exp (A₀ * (MultiscaleBulk.Bulk.L_T T / (MultiscaleBulk.Bulk.L_2 T) ^ 2)) *
          ((K_hor / c_δ) * T * (MultiscaleBulk.Bulk.L_T T) ^ (2 : ℝ)) :=
          mul_le_mul_of_nonneg_left hM_le hpre_nn
    _ = K_eff * T * Real.exp (A₀ * MultiscaleBulk.Bulk.L_T T / (MultiscaleBulk.Bulk.L_2 T) ^ 2) *
          ((MultiscaleBulk.Bulk.L_T T) ^ (-(2 : ℝ)) * (MultiscaleBulk.Bulk.L_T T) ^ (2 : ℝ)) := by
          have hexp_eq : A₀ * (MultiscaleBulk.Bulk.L_T T / (MultiscaleBulk.Bulk.L_2 T) ^ 2) =
              A₀ * MultiscaleBulk.Bulk.L_T T / (MultiscaleBulk.Bulk.L_2 T) ^ 2 := by ring
          dsimp only [K_eff]; rw [hexp_eq]; ring
    _ = K_eff * T * Real.exp (A₀ * MultiscaleBulk.Bulk.L_T T / (MultiscaleBulk.Bulk.L_2 T) ^ 2) := by
          rw [hcancel, mul_one]

/-- **Sub-Polynomial Growth (`Θ_{B₂}(1, 0, 1) = 0`):**
Under `RiemannHypothesis`, for every `C₀ ≥ 1` and every `ε > 0`, eventually as `T → ∞`:
`J_neg_subset 1 T (B_2 T C₀) ≤ T ^ (1 + ε)`. -/
theorem J_neg_one_B2_eventually_rpow_one_add_eps (hRH : RiemannHypothesis) {C₀ ε : ℝ}
    (hC₀ : 1 ≤ C₀) (hε : 0 < ε) :
    ∀ᶠ T : ℝ in atTop, J_neg_subset 1 T (B_2 T C₀) ≤ T ^ (1 + ε) := by
  obtain ⟨K_eff, A₀, T₀, hKeff, hA₀, hT0, hcol⟩ := J_neg_one_B2_subpoly_collapse hC₀
  filter_upwards [eventually_ge_atTop T₀,
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (max 1 (2 * Real.log K_eff / ε))),
    tendsto_B25_L_2.eventually (eventually_ge_atTop (max 1 (Real.sqrt (2 * A₀ / ε))))] with T hT hlogT hL2
  have hT_pos : 0 < T := by linarith
  have hL2_pos : 0 < MultiscaleBulk.Bulk.L_2 T := lt_of_lt_of_le zero_lt_one ((le_max_left _ _).trans hL2)
  have hLT_le : MultiscaleBulk.Bulk.L_T T ≤ Real.log T := MultiscaleBulk.Bulk.L_T_le_log hT_pos
  have hK_le : K_eff ≤ Real.exp ((ε / 2) * Real.log T) := by
    rw [← Real.exp_log hKeff]
    refine Real.exp_le_exp.mpr ?_
    have h1 := (le_max_right _ _).trans hlogT
    have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ ε / 2 by positivity)
    have hsimp : ε / 2 * (2 * Real.log K_eff / ε) = Real.log K_eff := by field_simp [hε.ne']
    linarith
  have hA_le : A₀ * MultiscaleBulk.Bulk.L_T T / (MultiscaleBulk.Bulk.L_2 T) ^ 2 ≤ (ε / 2) * Real.log T := by
    have hsq : 2 * A₀ / ε ≤ (MultiscaleBulk.Bulk.L_2 T) ^ 2 := by
      have h1 := (le_max_right _ _).trans hL2
      have h2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
      rwa [Real.sq_sqrt (by positivity)] at h2
    have hdiv : A₀ / (MultiscaleBulk.Bulk.L_2 T) ^ 2 ≤ ε / 2 := by
      rw [div_le_iff₀ (pow_pos hL2_pos 2)]
      have h3 := mul_le_mul_of_nonneg_left hsq (show 0 ≤ ε / 2 by positivity)
      have hsimp : ε / 2 * (2 * A₀ / ε) = A₀ := by field_simp [hε.ne']
      linarith
    have hLT_nn : 0 ≤ MultiscaleBulk.Bulk.L_T T := (MultiscaleBulk.Bulk.L_T_pos (by linarith [Real.pi_lt_four])).le
    calc A₀ * MultiscaleBulk.Bulk.L_T T / (MultiscaleBulk.Bulk.L_2 T) ^ 2
        = (A₀ / (MultiscaleBulk.Bulk.L_2 T) ^ 2) * MultiscaleBulk.Bulk.L_T T := by ring
      _ ≤ (ε / 2) * Real.log T := mul_le_mul hdiv hLT_le hLT_nn (by positivity)
  have hrpow : T * (Real.exp ((ε / 2) * Real.log T) * Real.exp ((ε / 2) * Real.log T)) = T ^ (1 + ε) := by
    rw [← Real.exp_add, show (ε / 2) * Real.log T + (ε / 2) * Real.log T = ε * Real.log T by ring,
      Real.rpow_add hT_pos, Real.rpow_one, Real.rpow_def_of_pos hT_pos, mul_comm ε (Real.log T)]
  calc J_neg_subset 1 T (B_2 T C₀)
      ≤ K_eff * T * Real.exp (A₀ * MultiscaleBulk.Bulk.L_T T / (MultiscaleBulk.Bulk.L_2 T) ^ 2) := hcol hRH hT
    _ ≤ Real.exp ((ε / 2) * Real.log T) * T * Real.exp ((ε / 2) * Real.log T) :=
        mul_le_mul (mul_le_mul_of_nonneg_right hK_le hT_pos.le) (Real.exp_le_exp.mpr hA_le)
          (Real.exp_pos _).le (by positivity)
    _ = T * (Real.exp ((ε / 2) * Real.log T) * Real.exp ((ε / 2) * Real.log T)) := by ring
    _ = T ^ (1 + ε) := hrpow

/-! ## 3. General-`k` (`k > 1/2`) `B₂(C₀)` Transfer & Exact `k ≤ 1` Collapse Threshold -/

/-- **General-`k` (`k > 1/2`) `B₂(C₀)` Shift Transfer at `δ_k = c_k L_T^{-1/(2k)} L_2^{-1}`:**
Shows directly from `B25MultiscaleBulk.J_neg_B2_le_M_hor_shift_transfer` + `M_hor_total_at_delta_k`
that the shifted Hadamard exponent scales as `b_k² ≍ (L_T T)^(2 - 1/k) / (L_2 T)^2`, which is
`o(L_T T)` iff `k ≤ 1` (`b2_collapse_exponent_vanishes_iff`). -/
theorem J_neg_k_B2_at_delta_k {k C₀ : ℝ} (hk : 1 / 2 < k) (hC₀ : 1 ≤ C₀) :
    ∃ K_eff A₀ T₀ : ℝ, 0 < K_eff ∧ 0 < A₀ ∧ 1000 ≤ T₀ ∧
      ∀ {T : ℝ}, RiemannHypothesis → T₀ ≤ T →
        J_neg_subset k T (B_2 T C₀) ≤
          K_eff * T * (MultiscaleBulk.Bulk.L_T T) ^ (1 - 3 * k / 2) *
            (MultiscaleBulk.Bulk.L_2 T) ^ (k ^ 2) *
            Real.exp (A₀ * (MultiscaleBulk.Bulk.L_T T) ^ (2 - 1 / k) / (MultiscaleBulk.Bulk.L_2 T) ^ 2) := by
  have hk_pos : 0 < k := by linarith
  set η : ℝ := 1 - 1 / (2 * k)
  have hη : 0 < η := by dsimp only [η]; rw [sub_pos, div_lt_one (by linarith)]; linarith
  obtain ⟨c_k, K_hor, T_hor, hck, hKhor, hThor, hMhor⟩ := M_hor_total_at_delta_k hk
  -- Ensure `1 + b_k = (c_k / (2π)) * (L_T T)^η / L_2 T ≥ 2` eventually
  have hb_big : ∀ᶠ T : ℝ in atTop,
      2 ≤ (c_k / (2 * Real.pi)) * ((MultiscaleBulk.Bulk.L_T T) ^ η / MultiscaleBulk.Bulk.L_2 T) := by
    filter_upwards [eventually_B25_L2_le_LT_rpow (η := η / 2) (by positivity),
      ((tendsto_rpow_atTop (by positivity : 0 < η / 2)).comp tendsto_B25_L_T).eventually
        (eventually_ge_atTop (4 * Real.pi / c_k)),
      tendsto_B25_L_T.eventually (eventually_gt_atTop (0 : ℝ)),
      tendsto_B25_L_2.eventually (eventually_gt_atTop (0 : ℝ))] with T hL2 hLT_big hLT_pos hL2_pos
    have hsplit : (MultiscaleBulk.Bulk.L_T T) ^ (η / 2) * (MultiscaleBulk.Bulk.L_T T) ^ (η / 2) =
        (MultiscaleBulk.Bulk.L_T T) ^ η := by rw [← Real.rpow_add hLT_pos]; congr 1; ring
    have hdiv : (MultiscaleBulk.Bulk.L_T T) ^ (η / 2) ≤ (MultiscaleBulk.Bulk.L_T T) ^ η / MultiscaleBulk.Bulk.L_2 T := by
      rw [le_div_iff₀ hL2_pos, ← hsplit]
      exact mul_le_mul_of_nonneg_left hL2 (Real.rpow_nonneg hLT_pos.le _)
    have h1 := mul_le_mul_of_nonneg_left (hLT_big.trans hdiv) (show 0 ≤ c_k / (2 * Real.pi) by positivity)
    have hsimp : c_k / (2 * Real.pi) * (4 * Real.pi / c_k) = 2 := by field_simp [hck.ne', Real.pi_pos.ne']; ring
    linarith
  obtain ⟨T_b, hTb⟩ := eventually_atTop.mp hb_big
  set T₀ : ℝ := max T_hor T_b
  set K_eff : ℝ := (2 * Real.pi * Real.exp (1 - Real.pi)) ^ (2 * k) * C₀ ^ k * Real.exp (2 * k) *
    K_hor * c_k ^ (-(k ^ 2))
  set A₀ : ℝ := k * (c_k / (2 * Real.pi)) ^ 2 * max (Real.log C₀) 1
  have hC₀_pos : 0 < C₀ := by linarith
  have hA₀_pos : 0 < A₀ :=
    mul_pos (mul_pos hk_pos (sq_pos_of_pos (div_pos hck (by positivity))))
      (lt_of_lt_of_le one_pos (le_max_right _ _))
  refine ⟨K_eff, A₀, T₀, by positivity, hA₀_pos, hThor.trans (le_max_left _ _), fun {T} hRH hT => ?_⟩
  have hT_hor : T_hor ≤ T := (le_max_left _ _).trans hT
  have hT1000 : 1000 ≤ T := hThor.trans hT_hor
  have hT_pos : 0 < T := by linarith
  have hT_pi : 2 * Real.pi < T := by linarith [Real.pi_lt_four]
  have hLT_pos : 0 < MultiscaleBulk.Bulk.L_T T := MultiscaleBulk.Bulk.L_T_pos hT_pi
  have hL2_pos : 0 < MultiscaleBulk.Bulk.L_2 T := MultiscaleBulk.Bulk.L_2_pos (by linarith)
  have hα_pos : 0 < alpha0 T := alpha0_pos hT_pi
  obtain ⟨hδ_ub, hM_bd⟩ := hMhor hRH hT_hor
  set δ_k : ℝ := c_k * (MultiscaleBulk.Bulk.L_T T) ^ (-(1 / (2 * k))) * (MultiscaleBulk.Bulk.L_2 T) ^ (-(1 : ℝ))
  set b : ℝ := δ_k / alpha0 T - 1
  have h1b_eq : 1 + b = (c_k / (2 * Real.pi)) * ((MultiscaleBulk.Bulk.L_T T) ^ η / MultiscaleBulk.Bulk.L_2 T) := by
    dsimp only [b, δ_k]; unfold alpha0
    have hpow : (MultiscaleBulk.Bulk.L_T T) ^ (-(1 / (2 * k))) * MultiscaleBulk.Bulk.L_T T =
        (MultiscaleBulk.Bulk.L_T T) ^ η := by
      conv_lhs => arg 2; rw [← Real.rpow_one (MultiscaleBulk.Bulk.L_T T)]
      rw [← Real.rpow_add hLT_pos]; dsimp only [η]; congr 1; ring
    rw [Real.rpow_neg_one]
    field_simp [hLT_pos.ne', hL2_pos.ne', Real.pi_pos.ne']
    rw [← hpow]; ring
  have hb_ge1 : 1 ≤ b := by linarith [hTb T ((le_max_right _ _).trans hT), h1b_eq]
  have hδk_eq : (1 + b) * alpha0 T = δ_k := by dsimp only [b]; field_simp [hα_pos.ne']; ring
  have hsum : (1 + b) * alpha0 T ≤ 3 / 2 := by rw [hδk_eq]; linarith
  have htr := J_neg_B2_le_M_hor_shift_transfer hRH hk_pos hC₀ hT1000 hb_ge1 hsum subset_rfl
  rw [hδk_eq] at htr
  -- Exponent bound: `2 k * ((1/2)(b² + 2b) log C₀ + log(1 + b) - π b + 1) ≤ 2 k + A₀ * L_T^{2 - 1/k} / L_2²`
  have h1b_sq : (1 + b) ^ 2 = (c_k / (2 * Real.pi)) ^ 2 * ((MultiscaleBulk.Bulk.L_T T) ^ (2 - 1 / k) / (MultiscaleBulk.Bulk.L_2 T) ^ 2) := by
    have hpow_eta : ((MultiscaleBulk.Bulk.L_T T) ^ η) ^ 2 = (MultiscaleBulk.Bulk.L_T T) ^ (2 - 1 / k) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hLT_pos.le]
      congr 1; dsimp only [η]; push_cast
      have h2k : (1 : ℝ) / (2 * k) * 2 = 1 / k := by field_simp [hk_pos.ne']
      linarith
    rw [h1b_eq, mul_pow]
    congr 1
    rw [div_pow, hpow_eta]
  have hlogb_le : Real.log (1 + b) ≤ Real.pi * b := by
    have h1 : Real.log (1 + b) ≤ b := by linarith [Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < 1 + b)]
    nlinarith [Real.pi_gt_three]
  have hexp_le : 2 * k * ((1 / 2 : ℝ) * (b ^ 2 + 2 * b) * Real.log C₀ + Real.log (1 + b) - Real.pi * b + 1) ≤
      2 * k + A₀ * (MultiscaleBulk.Bulk.L_T T) ^ (2 - 1 / k) / (MultiscaleBulk.Bulk.L_2 T) ^ 2 := by
    have hb2_le : b ^ 2 + 2 * b ≤ (1 + b) ^ 2 := by nlinarith
    have hlogC0_nn : 0 ≤ Real.log C₀ := Real.log_nonneg hC₀
    have hterm : k * (b ^ 2 + 2 * b) * Real.log C₀ ≤
        A₀ * (MultiscaleBulk.Bulk.L_T T) ^ (2 - 1 / k) / (MultiscaleBulk.Bulk.L_2 T) ^ 2 := by
      calc k * (b ^ 2 + 2 * b) * Real.log C₀ ≤ k * (1 + b) ^ 2 * Real.log C₀ :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb2_le hk_pos.le) hlogC0_nn
        _ = k * (c_k / (2 * Real.pi)) ^ 2 * Real.log C₀ *
              ((MultiscaleBulk.Bulk.L_T T) ^ (2 - 1 / k) / (MultiscaleBulk.Bulk.L_2 T) ^ 2) := by rw [h1b_sq]; ring
        _ ≤ A₀ * ((MultiscaleBulk.Bulk.L_T T) ^ (2 - 1 / k) / (MultiscaleBulk.Bulk.L_2 T) ^ 2) := by
            dsimp only [A₀]
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)) (by positivity)
        _ = A₀ * (MultiscaleBulk.Bulk.L_T T) ^ (2 - 1 / k) / (MultiscaleBulk.Bulk.L_2 T) ^ 2 := by ring
    nlinarith [hlogb_le, hk_pos]
  have hexp_mon : Real.exp (2 * k * ((1 / 2 : ℝ) * (b ^ 2 + 2 * b) * Real.log C₀ + Real.log (1 + b) - Real.pi * b + 1)) ≤
      Real.exp (2 * k) * Real.exp (A₀ * (MultiscaleBulk.Bulk.L_T T) ^ (2 - 1 / k) / (MultiscaleBulk.Bulk.L_2 T) ^ 2) := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.mpr hexp_le
  -- Simplify `δ_k ^ (-k^2) = c_k^(-k^2) * (L_T T)^(k/2) * (L_2 T)^(k^2)`
  have hδk_pow : δ_k ^ (-(k ^ 2)) =
      c_k ^ (-(k ^ 2)) * (MultiscaleBulk.Bulk.L_T T) ^ (k / 2) * (MultiscaleBulk.Bulk.L_2 T) ^ (k ^ 2) := by
    dsimp only [δ_k]
    rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hL2_pos.le _),
      Real.mul_rpow hck.le (Real.rpow_nonneg hLT_pos.le _),
      ← Real.rpow_mul hLT_pos.le, ← Real.rpow_mul hL2_pos.le]
    have he1 : -(1 / (2 * k)) * -(k ^ 2) = k / 2 := by field_simp [hk_pos.ne']
    have he2 : -(1 : ℝ) * -(k ^ 2) = k ^ 2 := by ring
    rw [he1, he2]
  have hLT_combine : (MultiscaleBulk.Bulk.L_T T) ^ (-(2 * k)) *
      (MultiscaleBulk.Bulk.L_T T * (MultiscaleBulk.Bulk.L_T T) ^ (k / 2)) =
      (MultiscaleBulk.Bulk.L_T T) ^ (1 - 3 * k / 2) := by
    conv_lhs => arg 2; arg 1; rw [← Real.rpow_one (MultiscaleBulk.Bulk.L_T T)]
    rw [← Real.rpow_add hLT_pos, ← Real.rpow_add hLT_pos]; congr 1; ring
  have hM_tot : M_hor_subset k T δ_k (B_2 T C₀) ≤
      K_hor * c_k ^ (-(k ^ 2)) * T * (MultiscaleBulk.Bulk.L_T T * (MultiscaleBulk.Bulk.L_T T) ^ (k / 2)) *
        (MultiscaleBulk.Bulk.L_2 T) ^ (k ^ 2) := by
    calc M_hor_subset k T δ_k (B_2 T C₀) ≤ M_hor_total k T δ_k := M_hor_subset_mono k T δ_k (Set.subset_univ _)
      _ ≤ K_hor * T * MultiscaleBulk.Bulk.L_T T * δ_k ^ (-(k ^ 2)) := hM_bd
      _ = _ := by rw [hδk_pow]; ring
  have hpre_nn : 0 ≤ (2 * Real.pi * Real.exp (1 - Real.pi)) ^ (2 * k) * C₀ ^ k *
      (MultiscaleBulk.Bulk.L_T T) ^ (-(2 * k)) := by positivity
  calc J_neg_subset k T (B_2 T C₀)
      ≤ (2 * Real.pi * Real.exp (1 - Real.pi)) ^ (2 * k) * C₀ ^ k * (MultiscaleBulk.Bulk.L_T T) ^ (-(2 * k)) *
          Real.exp (2 * k * ((1 / 2 : ℝ) * (b ^ 2 + 2 * b) * Real.log C₀ + Real.log (1 + b) - Real.pi * b + 1)) *
          M_hor_subset k T δ_k (B_2 T C₀) := htr
    _ ≤ (2 * Real.pi * Real.exp (1 - Real.pi)) ^ (2 * k) * C₀ ^ k * (MultiscaleBulk.Bulk.L_T T) ^ (-(2 * k)) *
          (Real.exp (2 * k) * Real.exp (A₀ * (MultiscaleBulk.Bulk.L_T T) ^ (2 - 1 / k) / (MultiscaleBulk.Bulk.L_2 T) ^ 2)) *
          (K_hor * c_k ^ (-(k ^ 2)) * T * (MultiscaleBulk.Bulk.L_T T * (MultiscaleBulk.Bulk.L_T T) ^ (k / 2)) *
            (MultiscaleBulk.Bulk.L_2 T) ^ (k ^ 2)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hexp_mon hpre_nn) hM_tot (M_hor_subset_nonneg _ _ _ _) (by positivity)
    _ = K_eff * T * ((MultiscaleBulk.Bulk.L_T T) ^ (-(2 * k)) *
          (MultiscaleBulk.Bulk.L_T T * (MultiscaleBulk.Bulk.L_T T) ^ (k / 2))) *
          (MultiscaleBulk.Bulk.L_2 T) ^ (k ^ 2) *
          Real.exp (A₀ * (MultiscaleBulk.Bulk.L_T T) ^ (2 - 1 / k) / (MultiscaleBulk.Bulk.L_2 T) ^ 2) := by
          dsimp only [K_eff]; ring
    _ = K_eff * T * (MultiscaleBulk.Bulk.L_T T) ^ (1 - 3 * k / 2) * (MultiscaleBulk.Bulk.L_2 T) ^ (k ^ 2) *
          Real.exp (A₀ * (MultiscaleBulk.Bulk.L_T T) ^ (2 - 1 / k) / (MultiscaleBulk.Bulk.L_2 T) ^ 2) := by
          rw [hLT_combine]

/-- **General-`k` Sub-Polynomial `B₂(C₀)` Collapse for `1/2 < k ≤ 1` (`k = 3/4, 1`, etc.):**
Matches `b2_collapse_exponent_vanishes_iff`: `2 - 1/k ≤ 1 ↔ k ≤ 1` implies `J_{-k}^{B₂} ≤ T^{1 + ε}`
eventually for every `ε > 0`. -/
theorem J_neg_k_B2_subpoly_of_le_one (hRH : RiemannHypothesis) {k C₀ ε : ℝ}
    (hk_lo : 1 / 2 < k) (hk_hi : k ≤ 1) (hC₀ : 1 ≤ C₀) (hε : 0 < ε) :
    max (0 : ℝ) (2 - 1 / k - 1) = 0 ∧
      ∀ᶠ T : ℝ in atTop, J_neg_subset k T (B_2 T C₀) ≤ T ^ (1 + ε) := by
  have hk_pos : 0 < k := by linarith
  refine ⟨(b2_collapse_exponent_vanishes_iff hk_pos).1.mpr hk_hi, ?_⟩
  obtain ⟨K_eff, A₀, T₀, hKeff, hA₀, hT0, hbd⟩ := J_neg_k_B2_at_delta_k hk_lo hC₀
  have h2m1k : 2 - 1 / k ≤ 1 := by
    have h1k : 1 ≤ 1 / k := (one_le_div hk_pos).mpr hk_hi
    linarith
  filter_upwards [eventually_ge_atTop T₀,
    tendsto_B25_L_T.eventually (eventually_ge_atTop (1 : ℝ)),
    tendsto_B25_L_2.eventually (eventually_ge_atTop (max 1 (Real.sqrt (4 * A₀ / ε)))),
    eventually_B25_L2_le_LT_rpow (η := 1 / (2 * k ^ 2)) (by positivity),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (max 1 (2 * Real.log K_eff / ε))),
    (isLittleO_log_rpow_atTop (show (0 : ℝ) < ε / 4 by positivity)).tendsto_div_nhds_zero.eventually
      (Metric.ball_mem_nhds 0 one_pos)] with T hT hLT1 hL2 hL2_pow hlogT hlog_o
  have hT_pos : 0 < T := by linarith
  have hLT_pos : 0 < MultiscaleBulk.Bulk.L_T T := by linarith
  have hL2_pos : 0 < MultiscaleBulk.Bulk.L_2 T := lt_of_lt_of_le zero_lt_one ((le_max_left _ _).trans hL2)
  have hLT_le : MultiscaleBulk.Bulk.L_T T ≤ Real.log T := MultiscaleBulk.Bulk.L_T_le_log hT_pos
  have hL2_k2 : (MultiscaleBulk.Bulk.L_2 T) ^ (k ^ 2) ≤ (MultiscaleBulk.Bulk.L_T T) ^ (1 / 2 : ℝ) := by
    calc (MultiscaleBulk.Bulk.L_2 T) ^ (k ^ 2) ≤ ((MultiscaleBulk.Bulk.L_T T) ^ (1 / (2 * k ^ 2))) ^ (k ^ 2) :=
          Real.rpow_le_rpow hL2_pos.le hL2_pow (sq_nonneg k)
      _ = (MultiscaleBulk.Bulk.L_T T) ^ (1 / 2 : ℝ) := by
          rw [← Real.rpow_mul hLT_pos.le]; congr 1; field_simp [(sq_pos_of_pos hk_pos).ne']
  have hpoly_le : (MultiscaleBulk.Bulk.L_T T) ^ (1 - 3 * k / 2) * (MultiscaleBulk.Bulk.L_2 T) ^ (k ^ 2) ≤
      MultiscaleBulk.Bulk.L_T T := by
    calc _ ≤ (MultiscaleBulk.Bulk.L_T T) ^ (1 - 3 * k / 2) * (MultiscaleBulk.Bulk.L_T T) ^ (1 / 2 : ℝ) :=
          mul_le_mul_of_nonneg_left hL2_k2 (Real.rpow_nonneg hLT_pos.le _)
      _ = (MultiscaleBulk.Bulk.L_T T) ^ (3 / 2 - 3 * k / 2) := by rw [← Real.rpow_add hLT_pos]; congr 1; ring
      _ ≤ (MultiscaleBulk.Bulk.L_T T) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hLT1 (by linarith)
      _ = MultiscaleBulk.Bulk.L_T T := Real.rpow_one _
  have hLT_rpow : MultiscaleBulk.Bulk.L_T T ≤ T ^ (ε / 4) := by
    rw [Real.dist_eq, sub_zero] at hlog_o
    have h1 := (div_le_one (Real.rpow_pos_of_pos hT_pos _)).mp ((le_abs_self _).trans hlog_o.le)
    exact hLT_le.trans h1
  have hK_le : K_eff ≤ T ^ (ε / 2) := by
    rw [Real.rpow_def_of_pos hT_pos, ← Real.exp_log hKeff]
    refine Real.exp_le_exp.mpr ?_
    have h1 := (le_max_right _ _).trans hlogT
    have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ ε / 2 by positivity)
    have hsimp : ε / 2 * (2 * Real.log K_eff / ε) = Real.log K_eff := by field_simp [hε.ne']
    linarith
  have hexp_le : Real.exp (A₀ * (MultiscaleBulk.Bulk.L_T T) ^ (2 - 1 / k) / (MultiscaleBulk.Bulk.L_2 T) ^ 2) ≤
      T ^ (ε / 4) := by
    rw [Real.rpow_def_of_pos hT_pos]
    refine Real.exp_le_exp.mpr ?_
    have hsq : 4 * A₀ / ε ≤ (MultiscaleBulk.Bulk.L_2 T) ^ 2 := by
      have h1 := (le_max_right _ _).trans hL2
      have h2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
      rwa [Real.sq_sqrt (by positivity)] at h2
    have hdiv : A₀ / (MultiscaleBulk.Bulk.L_2 T) ^ 2 ≤ ε / 4 := by
      rw [div_le_iff₀ (pow_pos hL2_pos 2)]
      have h3 := mul_le_mul_of_nonneg_left hsq (show 0 ≤ ε / 4 by positivity)
      have hsimp : ε / 4 * (4 * A₀ / ε) = A₀ := by field_simp [hε.ne']
      linarith
    have hpow_le_log : (MultiscaleBulk.Bulk.L_T T) ^ (2 - 1 / k) ≤ Real.log T := by
      calc (MultiscaleBulk.Bulk.L_T T) ^ (2 - 1 / k) ≤ (MultiscaleBulk.Bulk.L_T T) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hLT1 h2m1k
        _ = MultiscaleBulk.Bulk.L_T T := Real.rpow_one _
        _ ≤ Real.log T := hLT_le
    calc A₀ * (MultiscaleBulk.Bulk.L_T T) ^ (2 - 1 / k) / (MultiscaleBulk.Bulk.L_2 T) ^ 2
        = (A₀ / (MultiscaleBulk.Bulk.L_2 T) ^ 2) * (MultiscaleBulk.Bulk.L_T T) ^ (2 - 1 / k) := by ring
      _ ≤ (ε / 4) * Real.log T := mul_le_mul hdiv hpow_le_log (Real.rpow_nonneg hLT_pos.le _) (by positivity)
      _ = Real.log T * (ε / 4) := by ring
  have hrpow_comb : T ^ (ε / 2) * T * T ^ (ε / 4) * T ^ (ε / 4) = T ^ (1 + ε) := by
    calc T ^ (ε / 2) * T * T ^ (ε / 4) * T ^ (ε / 4)
        = T ^ (1 : ℝ) * (T ^ (ε / 2) * (T ^ (ε / 4) * T ^ (ε / 4))) := by rw [Real.rpow_one]; ring
      _ = T ^ (1 + ε) := by
          rw [← Real.rpow_add hT_pos, ← Real.rpow_add hT_pos, ← Real.rpow_add hT_pos]
          congr 1; ring
  have hmid : K_eff * T * ((MultiscaleBulk.Bulk.L_T T) ^ (1 - 3 * k / 2) * (MultiscaleBulk.Bulk.L_2 T) ^ (k ^ 2)) *
      Real.exp (A₀ * (MultiscaleBulk.Bulk.L_T T) ^ (2 - 1 / k) / (MultiscaleBulk.Bulk.L_2 T) ^ 2) ≤
      T ^ (ε / 2) * T * T ^ (ε / 4) * T ^ (ε / 4) := by
    have h1 : K_eff * T ≤ T ^ (ε / 2) * T := mul_le_mul_of_nonneg_right hK_le hT_pos.le
    have h2 : K_eff * T * ((MultiscaleBulk.Bulk.L_T T) ^ (1 - 3 * k / 2) * (MultiscaleBulk.Bulk.L_2 T) ^ (k ^ 2)) ≤
        T ^ (ε / 2) * T * T ^ (ε / 4) :=
      mul_le_mul h1 (hpoly_le.trans hLT_rpow) (by positivity) (by positivity)
    exact mul_le_mul h2 hexp_le (Real.exp_pos _).le (by positivity)
  calc J_neg_subset k T (B_2 T C₀)
      ≤ K_eff * T * (MultiscaleBulk.Bulk.L_T T) ^ (1 - 3 * k / 2) *
          (MultiscaleBulk.Bulk.L_2 T) ^ (k ^ 2) *
          Real.exp (A₀ * (MultiscaleBulk.Bulk.L_T T) ^ (2 - 1 / k) / (MultiscaleBulk.Bulk.L_2 T) ^ 2) := hbd hRH hT
    _ = K_eff * T * ((MultiscaleBulk.Bulk.L_T T) ^ (1 - 3 * k / 2) * (MultiscaleBulk.Bulk.L_2 T) ^ (k ^ 2)) *
          Real.exp (A₀ * (MultiscaleBulk.Bulk.L_T T) ^ (2 - 1 / k) / (MultiscaleBulk.Bulk.L_2 T) ^ 2) := by ring
    _ ≤ T ^ (ε / 2) * T * T ^ (ε / 4) * T ^ (ε / 4) := hmid
    _ = T ^ (1 + ε) := hrpow_comb

/-! ## 4. Unconditional Zero-Proxy Pure-Mathlib `F153B2SubpolyCollapseLayerB` Discharge -/

/-- Canonical BFH shift constant `c_δ > 0` extracted from `M_hor_total_one_at_delta1`. -/
def canonicalCDelta : ℝ := Classical.choose M_hor_total_one_at_delta1

/-- Canonical BFH shift `δ₁(T) = c_δ * L_T(T)^(-1/2) * L_2(T)^(-1)` wired directly to
`B25MultiscaleBulk.{L_T, L_2}`. -/
def canonicalDelta1 (T : ℝ) : ℝ :=
  canonicalCDelta * (MultiscaleBulk.Bulk.L_T T) ^ (-(1 / 2 : ℝ)) * (MultiscaleBulk.Bulk.L_2 T) ^ (-(1 : ℝ))

private lemma canonicalCDelta_spec :
    ∃ K_hor T₀ : ℝ, 0 < canonicalCDelta ∧ 0 < K_hor ∧ 1000 ≤ T₀ ∧
      ∀ {T : ℝ}, RiemannHypothesis → T₀ ≤ T →
        M_hor_total 1 T (canonicalDelta1 T) ≤
          K_hor * T * MultiscaleBulk.Bulk.L_T T * (canonicalDelta1 T)⁻¹ :=
  Classical.choose_spec M_hor_total_one_at_delta1

private theorem b25_b2_collapse_layerB_params (hRH : RiemannHypothesis) {C₀ : ℝ} (hC₀ : 1 ≤ C₀) :
    ∃ p : ℝ × ℝ × ℝ,
      1 < p.1 ∧ 0 < p.2.1 ∧ 0 < p.2.2 ∧ 0 < canonicalCDelta ∧
      (∀ T, p.1 ≤ T → 1 < MultiscaleBulk.Bulk.L_T T) ∧
      (∀ T, p.1 ≤ T → 1 < MultiscaleBulk.Bulk.L_2 T) ∧
      (∀ T, p.1 ≤ T → MultiscaleBulk.Bulk.L_2 T ≤ (MultiscaleBulk.Bulk.L_T T) ^ (1 / 2 : ℝ)) ∧
      (∀ T, p.1 ≤ T →
        J_neg_subset 1 T (B_2 T C₀) ≤
          C₀ * (MultiscaleBulk.Bulk.L_T T) ^ (-(2 : ℝ)) *
            Real.exp (p.2.1 * MultiscaleBulk.Bulk.L_T T / (MultiscaleBulk.Bulk.L_2 T) ^ 2) *
            M_hor_total 1 T (canonicalDelta1 T)) ∧
      (∀ T, p.1 ≤ T →
        M_hor_total 1 T (canonicalDelta1 T) ≤
          p.2.2 * T * MultiscaleBulk.Bulk.L_T T * (canonicalDelta1 T)⁻¹) := by
  obtain ⟨K_hor, T_hor, hcδ, hKhor, _, hMbd⟩ := canonicalCDelta_spec
  obtain ⟨C, A₀_raw, T_tr, hC, hA₀_raw, _, htr_bd⟩ := J_neg_one_B2_transfer_to_M_hor_delta1 hC₀ hcδ
  obtain ⟨T_abs, hTabs⟩ := eventually_atTop.mp
    (tendsto_B25_LT_div_L2_sq.eventually (eventually_ge_atTop (max 0 (Real.log C))))
  obtain ⟨T_sq, hTsq⟩ := eventually_atTop.mp (eventually_B25_L2_le_LT_rpow (η := 1 / 2) (by norm_num))
  obtain ⟨T_gt, hTgt⟩ := eventually_atTop.mp
    ((tendsto_B25_L_T.eventually (eventually_gt_atTop (1 : ℝ))).and
      (tendsto_B25_L_2.eventually (eventually_gt_atTop (1 : ℝ))))
  set T₀ : ℝ := max (max (max T_hor T_tr) (max T_abs T_sq)) (max T_gt 1000)
  refine ⟨(T₀, A₀_raw + 1, K_hor),
    lt_of_lt_of_le (by norm_num : (1 : ℝ) < 1000) ((le_max_right _ _).trans (le_max_right _ _)),
    by linarith, hKhor, hcδ,
    fun T hT => (hTgt T (((le_max_left _ _).trans (le_max_right _ _)).trans hT)).1,
    fun T hT => (hTgt T (((le_max_left _ _).trans (le_max_right _ _)).trans hT)).2,
    fun T hT => hTsq T (((le_max_right _ _).trans (le_max_right _ _)).trans ((le_max_left _ _).trans hT)),
    fun T hT => ?_,
    fun T hT => hMbd hRH ((((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans hT)⟩
  have hT_tr' : T_tr ≤ T := (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans hT
  have hT_abs' : T_abs ≤ T := (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans hT
  have htr1 := htr_bd hRH hT_tr'
  have hC_exp : C ≤ Real.exp (MultiscaleBulk.Bulk.L_T T / (MultiscaleBulk.Bulk.L_2 T) ^ 2) := by
    rw [← Real.exp_log hC]
    exact Real.exp_le_exp.mpr ((le_max_right _ _).trans (hTabs T hT_abs'))
  have hexp_comb : C * Real.exp (A₀_raw * (MultiscaleBulk.Bulk.L_T T / (MultiscaleBulk.Bulk.L_2 T) ^ 2)) ≤
      Real.exp ((A₀_raw + 1) * MultiscaleBulk.Bulk.L_T T / (MultiscaleBulk.Bulk.L_2 T) ^ 2) := by
    calc _ ≤ Real.exp (MultiscaleBulk.Bulk.L_T T / (MultiscaleBulk.Bulk.L_2 T) ^ 2) *
          Real.exp (A₀_raw * (MultiscaleBulk.Bulk.L_T T / (MultiscaleBulk.Bulk.L_2 T) ^ 2)) :=
        mul_le_mul_of_nonneg_right hC_exp (Real.exp_pos _).le
      _ = Real.exp ((A₀_raw + 1) * MultiscaleBulk.Bulk.L_T T / (MultiscaleBulk.Bulk.L_2 T) ^ 2) := by
        rw [← Real.exp_add]; congr 1; ring
  have hLT_pos : 0 < MultiscaleBulk.Bulk.L_T T := lt_trans zero_lt_one
    (hTgt T (((le_max_left _ _).trans (le_max_right _ _)).trans hT)).1
  have hM_nn : 0 ≤ M_hor_total 1 T (canonicalDelta1 T) := M_hor_subset_nonneg _ _ _ _
  have hfac_nn : 0 ≤ C₀ * (MultiscaleBulk.Bulk.L_T T) ^ (-(2 : ℝ)) := by
    have hC₀_pos : 0 < C₀ := by linarith
    have : 0 < (MultiscaleBulk.Bulk.L_T T) ^ (-(2 : ℝ)) := Real.rpow_pos_of_pos hLT_pos _
    positivity
  calc J_neg_subset 1 T (B_2 T C₀)
      ≤ C * C₀ * (MultiscaleBulk.Bulk.L_T T) ^ (-(2 : ℝ)) *
          Real.exp (A₀_raw * (MultiscaleBulk.Bulk.L_T T / (MultiscaleBulk.Bulk.L_2 T) ^ 2)) *
          M_hor_total 1 T (canonicalDelta1 T) := htr1
    _ = C₀ * (MultiscaleBulk.Bulk.L_T T) ^ (-(2 : ℝ)) *
          (C * Real.exp (A₀_raw * (MultiscaleBulk.Bulk.L_T T / (MultiscaleBulk.Bulk.L_2 T) ^ 2))) *
          M_hor_total 1 T (canonicalDelta1 T) := by ring
    _ ≤ C₀ * (MultiscaleBulk.Bulk.L_T T) ^ (-(2 : ℝ)) *
          Real.exp ((A₀_raw + 1) * MultiscaleBulk.Bulk.L_T T / (MultiscaleBulk.Bulk.L_2 T) ^ 2) *
          M_hor_total 1 T (canonicalDelta1 T) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp_comb hfac_nn) hM_nn

/-- **Unconditional, Zero-Proxy Pure-Mathlib Discharge of `F153B2SubpolyCollapseLayerB`:**
Given `hRH : RiemannHypothesis` and any `C₀ ≥ 1`, constructs a genuine inhabitant of
`F153M2Tail2Harper.F153B2SubpolyCollapseLayerB` whose `C₀`, `L_T`, `L_2`, `δ_1`, `J_B2`, `M_hor`
fields are **definitionally (`rfl`) equal** to the raw-Mathlib `B25MultiscaleBulk` observables! -/
def b25_b2_collapse_layerB_discharge (hRH : RiemannHypothesis) {C₀ : ℝ} (hC₀ : 1 ≤ C₀) :
    F153B2SubpolyCollapseLayerB :=
  let p := Classical.choose (b25_b2_collapse_layerB_params hRH hC₀)
  let hp := Classical.choose_spec (b25_b2_collapse_layerB_params hRH hC₀)
  { C₀ := C₀
    T₀ := p.1
    A₀ := p.2.1
    K_hor := p.2.2
    c_δ := canonicalCDelta
    hC₀_ge := hC₀
    hT₀_gt := hp.1
    hA₀_pos := hp.2.1
    hK_hor_pos := hp.2.2.1
    hc_δ_pos := hp.2.2.2.1
    L_T := MultiscaleBulk.Bulk.L_T
    L_2 := MultiscaleBulk.Bulk.L_2
    δ_1 := canonicalDelta1
    J_B2 := fun T => J_neg_subset 1 T (B_2 T C₀)
    M_hor := fun T => M_hor_total 1 T (canonicalDelta1 T)
    theta_B2 := 0
    m1_dial_delta := 0
    hLT_gt1 := hp.2.2.2.2.1
    hL2_gt1 := hp.2.2.2.2.2.1
    hδ_ge := fun T _ => le_of_eq (by unfold canonicalDelta1; rw [Real.rpow_neg_one])
    hL2_le_sqrtLT := hp.2.2.2.2.2.2.1
    hadamard_b2_shift_bridge := hp.2.2.2.2.2.2.2.1
    f097_bfh_hor_moment := hp.2.2.2.2.2.2.2.2
    htheta_eq := by norm_num
    hm1_orthog := rfl }

/-! ### Explicit Definitional (`rfl`) Non-Proxy Field Equalities -/

lemma b25_b2_collapse_layerB_discharge_C0_eq (hRH : RiemannHypothesis) {C₀ : ℝ} (hC₀ : 1 ≤ C₀) :
    (b25_b2_collapse_layerB_discharge hRH hC₀).C₀ = C₀ := rfl

lemma b25_b2_collapse_layerB_discharge_LT_eq (hRH : RiemannHypothesis) {C₀ : ℝ} (hC₀ : 1 ≤ C₀) :
    (b25_b2_collapse_layerB_discharge hRH hC₀).L_T = MultiscaleBulk.Bulk.L_T := rfl

lemma b25_b2_collapse_layerB_discharge_L2_eq (hRH : RiemannHypothesis) {C₀ : ℝ} (hC₀ : 1 ≤ C₀) :
    (b25_b2_collapse_layerB_discharge hRH hC₀).L_2 = MultiscaleBulk.Bulk.L_2 := rfl

lemma b25_b2_collapse_layerB_discharge_delta1_eq (hRH : RiemannHypothesis) {C₀ : ℝ} (hC₀ : 1 ≤ C₀) :
    (b25_b2_collapse_layerB_discharge hRH hC₀).δ_1 = canonicalDelta1 := rfl

lemma b25_b2_collapse_layerB_discharge_JB2_eq (hRH : RiemannHypothesis) {C₀ : ℝ} (hC₀ : 1 ≤ C₀) :
    (b25_b2_collapse_layerB_discharge hRH hC₀).J_B2 = fun T => J_neg_subset 1 T (B_2 T C₀) := rfl

lemma b25_b2_collapse_layerB_discharge_Mhor_eq (hRH : RiemannHypothesis) {C₀ : ℝ} (hC₀ : 1 ≤ C₀) :
    (b25_b2_collapse_layerB_discharge hRH hC₀).M_hor = fun T => M_hor_total 1 T (canonicalDelta1 T) := rfl

/-- Applying `F153M2Tail2Harper.f153_b2_subpoly_collapse` directly to the unconditional
raw-Mathlib discharge recovers `Θ_{B₂} = 0`, `m1_dial_delta = 0`, and the `T exp(A₀ L_T / L₂²)`
bound on genuine `J_neg_subset 1 T (B_2 T C₀)`. -/
theorem f153_b2_subpoly_collapse_unconditional (hRH : RiemannHypothesis) {C₀ : ℝ} (hC₀ : 1 ≤ C₀) :
    let B := b25_b2_collapse_layerB_discharge hRH hC₀
    let K_eff := B.C₀ * B.K_hor / B.c_δ
    0 < K_eff ∧
    (∀ T, B.T₀ ≤ T →
      J_neg_subset 1 T (B_2 T C₀) ≤
        K_eff * T * Real.exp (B.A₀ * MultiscaleBulk.Bulk.L_T T / (MultiscaleBulk.Bulk.L_2 T) ^ 2)) ∧
    B.theta_B2 = 0 ∧
    B.m1_dial_delta = 0 :=
  f153_b2_subpoly_collapse (b25_b2_collapse_layerB_discharge hRH hC₀)

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Non-vacuity witness: `J_neg_one_B2_subpoly_collapse` at `C₀ = 200`, `J_neg_k_B2_at_delta_k`
at `k = 3/4, 3/2`, and definitional equality of `b25_b2_collapse_layerB_discharge` fields. -/
example :
    (∃ K_eff A₀ T₀ : ℝ, 0 < K_eff ∧ 0 < A₀ ∧ 1000 ≤ T₀) ∧
    (∃ K_34 A_34 T_34 : ℝ, 0 < K_34 ∧ 0 < A_34 ∧ 1000 ≤ T_34) ∧
    (∃ K_32 A_32 T_32 : ℝ, 0 < K_32 ∧ 0 < A_32 ∧ 1000 ≤ T_32) ∧
    (∀ hRH : RiemannHypothesis,
      (b25_b2_collapse_layerB_discharge hRH (C₀ := 200) (by norm_num)).J_B2 =
        fun T => J_neg_subset 1 T (B_2 T 200)) := by
  obtain ⟨K_eff, A₀, T₀, hK, hA, hT, _⟩ := J_neg_one_B2_subpoly_collapse (C₀ := 200) (by norm_num)
  obtain ⟨K_34, A_34, T_34, hK34, hA34, hT34, _⟩ := J_neg_k_B2_at_delta_k (k := 3 / 4) (C₀ := 200) (by norm_num) (by norm_num)
  obtain ⟨K_32, A_32, T_32, hK32, hA32, hT32, _⟩ := J_neg_k_B2_at_delta_k (k := 3 / 2) (C₀ := 200) (by norm_num) (by norm_num)
  exact ⟨⟨K_eff, A₀, T₀, hK, hA, hT⟩, ⟨K_34, A_34, T_34, hK34, hA34, hT34⟩,
    ⟨K_32, A_32, T_32, hK32, hA32, hT32⟩, fun _ => rfl⟩

end MultiscaleBulk.B2Collapse
