/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import MultiscaleBulk.OptB2Closure.OptLambdaRange2Pointwise

/-!
# Paper B2-5 v2.0.0 — General-`k` Zero-Floor Range-2 Integral (`OptLambdaRange2`)

100% pure-Mathlib (`Bucket B = 0`, zero `sorry`, standard axioms only) Range-2 integral bound on
`[1, B_k * L_2 T]` for ALL `0 < k ≤ κ_H / 2` (`κ_H = α_H / (α_H - 1) ≥ 2`) under `HasPolyShiftDom`:

- `opt_lambda_range2_integral_disc`:
  `∫ V in (1 : ℝ)..(B_k * L_2 T), (2 * k) * exp (2 * k * V) * P_disc_sub T S {t | V < W_delta (alpha0 T) t} ≤ C_R2 * (alpha0 T) ^ (-(k ^ 2))`.

Combines `opt_range2_set_partition`, `bfh_max_S1_tail_disc`, `opt_range2_G_ell_j_prob_le`,
`opt_range2_bad_inc_prob_le`, `opt_lambda_seam_b_prop34_disc`, `gaussian_shifted_k_interval_integral_le`,
`gaussian_shifted_k_unweighted_integral_le`, and `prop34_double_sum_bound`.
-/

set_option autoImplicit false

open scoped BigOperators Classical
open Complex Real Finset MeasureTheory Set Filter
open MultiscaleBulk.Bulk
open HardGapBarrier1
open MicroWindow
open MicroWindow.SeamC
  (W_delta L_delta P_disc P_disc_mono beta0)
open MicroWindow.SeamAB
open MicroWindow.Main

namespace MultiscaleBulk.OptB2Closure

noncomputable section

/-! ## 1. Private Finset-Sum Set-Integral & Elementary Decay Helpers -/

private lemma integrableOn_finset_sum_Icc {ι : Type*} (s : Finset ι) {A B : ℝ}
    (f : ι → ℝ → ℝ) (hf : ∀ i ∈ s, IntegrableOn (f i) (Set.Icc A B) volume) :
    IntegrableOn (fun V => ∑ i ∈ s, f i V) (Set.Icc A B) volume := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    simp_rw [Finset.sum_insert ha]
    exact h1.add h2

private lemma setIntegral_finset_sum_Icc {ι : Type*} (s : Finset ι) {A B : ℝ}
    (f : ι → ℝ → ℝ) (hf : ∀ i ∈ s, IntegrableOn (f i) (Set.Icc A B) volume) :
    ∫ V in Set.Icc A B, (∑ i ∈ s, f i V) = ∑ i ∈ s, ∫ V in Set.Icc A B, f i V := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := integrableOn_finset_sum_Icc s f fun i hi => hf i (Finset.mem_insert_of_mem hi)
    simp_rw [Finset.sum_insert ha]
    rw [MeasureTheory.integral_add h1 h2, ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

private lemma exp_neg_kc_le_log_decay {k c : ℝ} (hk : 0 < k) (hc : max 100 (Real.exp (10 / k)) ≤ c) :
    4 * c * Real.exp (-2 * k * c) ≤ Real.exp (-c / (2 * Real.log c)) := by
  have hc100 : 100 ≤ c := (le_max_left _ _).trans hc
  have hc_exp : Real.exp (10 / k) ≤ c := (le_max_right _ _).trans hc
  have hc_pos : 0 < c := by linarith only [hc100]
  have hlogc_ge : 10 / k ≤ Real.log c := by
    rw [← Real.log_exp (10 / k)]; exact Real.log_le_log (Real.exp_pos _) hc_exp
  have hlogc_pos : 0 < Real.log c := lt_of_lt_of_le (by positivity) hlogc_ge
  have h1 : c / (2 * Real.log c) ≤ k * c := by
    rw [div_le_iff₀ (by positivity)]
    have hmul := mul_le_mul_of_nonneg_left hlogc_ge (show 0 ≤ k * c by positivity)
    have hrew : k * c * (10 / k) = 10 * c := by field_simp [hk.ne']
    linarith only [hmul, hrew, hc_pos]
  have h4c_le : 4 * c ≤ Real.exp (k * c) := by
    have hkc_nn : 0 ≤ k * c := by positivity
    have hs := Real.sum_le_exp_of_nonneg hkc_nn 3
    simp [Finset.sum_range_succ, Nat.factorial] at hs
    have hs2 := Real.sum_le_exp_of_nonneg (show 0 ≤ 10 / k by positivity) 3
    simp [Finset.sum_range_succ, Nat.factorial] at hs2
    have hc_k2 : 50 / k ^ 2 ≤ c := by
      have hsq : (10 / k) ^ 2 / 2 = 50 / k ^ 2 := by field_simp [hk.ne']; ring
      linarith only [hs2, hc_exp, hsq, show (0 : ℝ) ≤ 10 / k by positivity]
    have hkc2 : 4 * c ≤ (k * c) ^ 2 / 2 := by
      have hmul := mul_le_mul_of_nonneg_left hc_k2 (show 0 ≤ k ^ 2 * c / 2 by positivity)
      have hrew1 : k ^ 2 * c / 2 * (50 / k ^ 2) = 25 * c := by field_simp [hk.ne']; ring
      have hrew2 : k ^ 2 * c / 2 * c = (k * c) ^ 2 / 2 := by ring
      linarith only [hmul, hrew1, hrew2, hc_pos]
    linarith only [hs, hkc2, hkc_nn]
  calc 4 * c * Real.exp (-2 * k * c)
      ≤ Real.exp (k * c) * Real.exp (-2 * k * c) := mul_le_mul_of_nonneg_right h4c_le (Real.exp_pos _).le
    _ = Real.exp (-k * c) := by rw [← Real.exp_add]; congr 1; ring
    _ ≤ Real.exp (-c / (2 * Real.log c)) := Real.exp_le_exp.mpr (by rw [neg_div]; linarith only [h1])

private lemma exp_neg_2kc_le_log_decay {k W : ℝ} (hk : 0 < k) (hW : max 100 (Real.exp (10 / k)) ≤ W) :
    Real.exp (-2 * k * W) ≤ Real.exp (-W / (2 * Real.log W)) := by
  have h1 := exp_neg_kc_le_log_decay hk hW
  have hW100 : 100 ≤ W := (le_max_left _ _).trans hW
  have h4W : 1 ≤ 4 * W := by linarith only [hW100]
  exact (le_mul_of_one_le_left (Real.exp_pos _).le h4W).trans h1

private lemma beta_K_ge_half_theta {θ T : ℝ} (hθ : 0 < θ) (hL2 : 0 < MicroWindow.SeamC.L_2 T)
    (_hβ0 : beta0 T ≤ θ) : θ / 2 ≤ β_j (K_bfh θ T) T := by
  have hβ0_pos : 0 < beta0 T := beta0_pos hL2
  have hlogr : 0 < Real.log (101 / 100 : ℝ) := Real.log_pos (by norm_num)
  have hlt := Nat.lt_floor_add_one (Real.log (θ / beta0 T) / Real.log (101 / 100))
  set m : ℕ := ⌊Real.log (θ / beta0 T) / Real.log (101 / 100)⌋₊
  have hK_eq : K_bfh θ T - 1 = m := by unfold K_bfh; omega
  have hmul : Real.log (θ / beta0 T) < ((m : ℝ) + 1) * Real.log (101 / 100) := by
    have := (div_lt_iff₀ hlogr).mp hlt; linarith only [this]
  have hexp := Real.exp_lt_exp.mpr hmul
  rw [Real.exp_log (div_pos hθ hβ0_pos), show ((m : ℝ) + 1) * Real.log (101 / 100) =
      (((m + 1 : ℕ) : ℝ)) * Real.log (101 / 100) by push_cast; ring,
    Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 101 / 100), pow_succ] at hexp
  have hβK : β_j (K_bfh θ T) T = (101 / 100 : ℝ) ^ m * beta0 T := by unfold β_j; rw [hK_eq]
  have h1 := (div_lt_iff₀ hβ0_pos).mp hexp
  rw [hβK]; nlinarith only [h1, hβ0_pos, pow_pos (by norm_num : (0 : ℝ) < 101 / 100) m]

/-! ## 2. Headline General-`k` Zero-Floor Range-2 Integrated Bound -/

set_option maxHeartbeats 800000 in
/-- **General-`k` Zero-Floor Range-2 Integral under `HasPolyShiftDom`:**
Under `RiemannHypothesis`, for ANY `α_H ∈ (1, 2]`, `A_H > 0`, `D_H ≥ 0` (`κ_H = α_H / (α_H - 1)`),
ANY `0 < k ≤ κ_H / 2`, and ANY `B_k ≥ 1`, there exist `C_R2 > 0` and `T₀ ≥ exp(exp(exp(exp 3)))`
such that uniformly over `T ≥ T₀` and any `S` satisfying `HasPolyShiftDom T S α_H A_H D_H`:
`∫ V in (1 : ℝ)..(B_k * L_2 T), (2 * k) * exp (2 * k * V) * P_disc_sub T S {t | V < W_delta (alpha0 T) t} ≤`
`  C_R2 * (alpha0 T) ^ (-(k ^ 2))`. -/
theorem opt_lambda_range2_integral_disc {α_H A_H D_H k B_k : ℝ}
    (hα1 : 1 < α_H) (hα2 : α_H ≤ 2) (hA : 0 < A_H) (hD : 0 ≤ D_H)
    (hk0 : 0 < k) (hk_le : k ≤ (α_H / (α_H - 1)) / 2) (hBk : 1 ≤ B_k) :
    ∃ C_R2 T₀ : ℝ, 0 < C_R2 ∧ Real.exp (Real.exp (Real.exp (Real.exp 3))) ≤ T₀ ∧
      ∀ {T : ℝ} {S : Set ℂ},
        RiemannHypothesis → T₀ ≤ T → HasPolyShiftDom T S α_H A_H D_H →
        ∫ V in (1 : ℝ)..(B_k * MultiscaleBulk.Bulk.L_2 T),
          (2 * k) * Real.exp (2 * k * V) * P_disc_sub T S {t | V < W_delta (alpha0 T) t} ≤
            C_R2 * (alpha0 T) ^ (-(k ^ 2)) := by
  set c : ℝ := 2 * Real.pi
  have hc : 0 < c := by positivity
  set κ_H : ℝ := α_H / (α_H - 1)
  have hκ_ge2 : 2 ≤ κ_H := by dsimp only [κ_H]; rw [le_div_iff₀ (by linarith)]; linarith
  -- Step 1: Fix `C_0` from `bfh_max_S1_tail_disc` at `θ = 1/10`, `B_tail = max B_k (2 k B_k + 10)`
  set B_tail : ℝ := max B_k (2 * k * B_k + 10)
  have hBtail1 : 1 ≤ B_tail := hBk.trans (le_max_left _ _)
  obtain ⟨C_0_raw, T_S1, hC0_raw, hTS1_200, hS1_bd⟩ :=
    LargeLambda.bfh_max_S1_tail_disc (c := c) (θ := 1 / 10) (B := B_tail) hc (by norm_num) le_rfl hBtail1
  set C_0 : ℝ := max 1 C_0_raw
  have hC0_ge1 : 1 ≤ C_0 := le_max_left _ _
  -- Step 2: Obtain the three zero-floor probability engines for `(B_k, C_0)`
  obtain ⟨C_G, C'_G, θ_G, T_G, hCG, hC'G, hθG, hθG_le, hTG_e4, hG_bd⟩ :=
    opt_range2_G_ell_j_prob_le (c := c) (B := B_k) (C0 := C_0) hc hBk hC0_ge1
  obtain ⟨C_B, C'_B, θ_B, T_B, hCB, hC'B, hθB, hθB_le, hTB_e4, hB_bd⟩ :=
    opt_range2_bad_inc_prob_le (c := c) (B := B_k) (C0 := C_0) (k := k) hc hBk hC0_ge1 hk0
  obtain ⟨C_34, C'_34, θ_34, T_34, hC34, hC'34, hθ34, hθ34_le, hT34_e4, h34_bd⟩ :=
    opt_lambda_seam_b_prop34_disc hα1 hα2 hA hD hBk hC0_ge1
  -- Step 3: Lock ONE common `θ` ensuring `c_bfh ℓ T ≥ max 100 (exp (10 / k))`
  set K_k : ℝ := max 100 (Real.exp (10 / k))
  have hKk100 : 100 ≤ K_k := le_max_left _ _
  have hKk_pos : 0 < K_k := by linarith only [hKk100]
  set θ : ℝ := min (min θ_G θ_B) (min θ_34 (K_k ^ (-(90 : ℝ))))
  have hθ_pos : 0 < θ := lt_min (lt_min hθG hθB) (lt_min hθ34 (Real.rpow_pos_of_pos hKk_pos _))
  have hθ_G : θ ≤ θ_G := (min_le_left _ _).trans (min_le_left _ _)
  have hθ_B : θ ≤ θ_B := (min_le_left _ _).trans (min_le_right _ _)
  have hθ_34 : θ ≤ θ_34 := (min_le_right _ _).trans (min_le_left _ _)
  have hθ_Kk : θ ≤ K_k ^ (-(90 : ℝ)) := (min_le_right _ _).trans (min_le_right _ _)
  have hθ_10 : θ ≤ 1 / 10 := hθ_G.trans (hθG_le.trans (by norm_num))
  -- Step 4: Obtain double-sum convergence constants from `prop34_double_sum_bound`
  obtain ⟨M_G, hMG, hMG_bd⟩ := prop34_double_sum_bound hC'G
  obtain ⟨M_B, hMB, hMB_bd⟩ := prop34_double_sum_bound (C' := 4 * C'_B) (by positivity)
  obtain ⟨M_34, hM34, hM34_bd⟩ := prop34_double_sum_bound hC'34
  -- Fixed constant for the `G_K` term (depending ONLY on `θ, k, C_G, C'_G`)
  set cK_ub : ℝ := (θ / 2) ^ (-(1 / 90 : ℝ))
  set zK_ub : ℝ := Real.log (2 / θ)
  have hcK_ub_pos : 0 < cK_ub := Real.rpow_pos_of_pos (by positivity) _
  set M_K : ℝ := (2 * cK_ub + 1) * (4 * k * C_G * Real.exp (2 * k * cK_ub + C'_G * zK_ub ^ 2))
  have hMK_pos : 0 < M_K := by positivity
  -- Step 5: Assemble final constant `C_R2` and threshold `T₀`
  set C_R2 : ℝ := 1 + M_K + 4 * k * C_B * M_B + 4 * k * C_G * M_G + 4 * k * C_G * M_G + 4 * k * C_34 * M_34
  set L2_req : ℝ := max (1 / θ) (max (K_k ^ 3) (max 1000 (4 * |Real.log c| + 100)))
  set T₀ : ℝ := max (max (max T_S1 T_G) (max T_B T_34)) (max (Real.exp (Real.exp (Real.exp 200))) (Real.exp (Real.exp L2_req)))
  have hT₀_e4 : Real.exp (Real.exp (Real.exp (Real.exp 3))) ≤ T₀ :=
    hTG_e4.trans (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _))
  refine ⟨C_R2, T₀, by positivity, hT₀_e4, fun {T S} hRH hT hdom => ?_⟩
  have hT_S1 : T_S1 ≤ T := (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans hT
  have hT_G : T_G ≤ T := (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans hT
  have hT_B : T_B ≤ T := (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans hT
  have hT_34 : T_34 ≤ T := (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans hT
  have hT200 : Real.exp (Real.exp (Real.exp 200)) ≤ T := ((le_max_left _ _).trans (le_max_right _ _)).trans hT
  have hTL2 : Real.exp (Real.exp L2_req) ≤ T := ((le_max_right _ _).trans (le_max_right _ _)).trans hT
  have hT1000 : 1000 ≤ T := by
    have h1 : (1000 : ℝ) ≤ Real.exp (Real.exp (Real.exp 200)) := by
      have h200 : (200 : ℝ) ≤ Real.exp 200 := by linarith only [Real.add_one_le_exp (200 : ℝ)]
      have h2 := Real.add_one_le_exp (Real.exp 200)
      have h3 := Real.add_one_le_exp (Real.exp (Real.exp 200))
      have hsq := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 200) 3
      simp [Finset.sum_range_succ, Nat.factorial] at hsq; norm_num at hsq; linarith only [hsq, h2, h3]
    exact h1.trans hT200
  have hT_pi : 2 * Real.pi < T := by linarith [Real.pi_lt_four]
  have hT_pos : 0 < T := by linarith only [hT1000]
  have hL2_ge : L2_req ≤ MicroWindow.SeamC.L_2 T := by
    have h1 : Real.exp L2_req ≤ MicroWindow.SeamC.L_T T := by
      unfold MicroWindow.SeamC.L_T; rw [← Real.log_exp (Real.exp L2_req)]; exact Real.log_le_log (Real.exp_pos _) hTL2
    unfold MicroWindow.SeamC.L_2; rw [← Real.log_exp L2_req]; exact Real.log_le_log (Real.exp_pos _) h1
  have hL2_1000 : 1000 ≤ MicroWindow.SeamC.L_2 T :=
    ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hL2_ge
  have hL2_pos : 0 < MicroWindow.SeamC.L_2 T := by linarith only [hL2_1000]
  have hL2_eq : MultiscaleBulk.Bulk.L_2 T = MicroWindow.SeamC.L_2 T := rfl
  set δ : ℝ := alpha0 T
  have hδ_pos : 0 < δ := alpha0_pos hT_pi
  have hδ_bounds := alpha0_micro_window_bounds hT1000 (by rw [hL2_eq]; linarith only [hL2_1000])
  have hδ_lb : c / MicroWindow.SeamC.L_T T ≤ δ := hδ_bounds.1
  have hδ_ub : δ * MicroWindow.SeamC.L_T T ≤ (MicroWindow.SeamC.L_2 T) ^ (13 : ℕ) := hδ_bounds.2
  have hδ_half : δ ≤ 1 / 2 := by
    unfold δ alpha0; rw [div_le_div_iff₀ (L_T_pos hT_pi) (by norm_num)]
    have hLT_big : 100 ≤ L_T T := by
      have h1 : Real.exp (Real.exp 200) ≤ Real.log T := by
        rw [← Real.log_exp (Real.exp (Real.exp 200))]; exact Real.log_le_log (Real.exp_pos _) hT200
      have h2 : (200 : ℝ) ≤ Real.exp 200 := by linarith only [Real.add_one_le_exp (200 : ℝ)]
      have h3 : (200 : ℝ) ≤ Real.exp (Real.exp 200) := by linarith only [Real.add_one_le_exp (Real.exp 200), h2]
      linarith only [half_log_le_L_T (by linarith only [hT1000] : (100 : ℝ) ≤ T), h1, h3]
    linarith [Real.pi_lt_four]
  have hLδ_pos : 0 < L_delta δ := Real.log_pos ((one_lt_div hδ_pos).mpr (by linarith only [hδ_half]))
  have hδ_rpow_ge1 : 1 ≤ δ ^ (-(k ^ 2)) := by
    rw [Real.rpow_neg hδ_pos.le, one_le_inv₀ (Real.rpow_pos_of_pos hδ_pos _)]
    exact Real.rpow_le_one hδ_pos.le (by linarith only [hδ_half]) (sq_nonneg k)
  have hβ0_le_θ : beta0 T ≤ θ := by
    have h1 : 1 / θ ≤ MicroWindow.SeamC.L_2 T := (le_max_left _ _).trans hL2_ge
    unfold beta0
    rw [show -(30 : ℝ) = -((30 : ℕ) : ℝ) by norm_num, Real.rpow_neg hL2_pos.le, Real.rpow_natCast,
      inv_le_iff_one_le_mul₀ (pow_pos hL2_pos 30)]
    have h2 : 1 ≤ θ * MicroWindow.SeamC.L_2 T := by
      have := mul_le_mul_of_nonneg_left h1 hθ_pos.le
      rwa [mul_one_div_cancel hθ_pos.ne'] at this
    exact h2.trans (mul_le_mul_of_nonneg_left (le_self_pow₀ (by linarith only [hL2_1000]) (by decide)) hθ_pos.le)
  have hc_ge_Kk : ∀ {ℓ : ℕ}, 1 ≤ ℓ → ℓ ≤ K_bfh θ T → K_k ≤ c_bfh ℓ T := fun {ℓ} _ hℓK => by
    have hβ := (β_j_le_theta hθ_pos hL2_pos hβ0_le_θ hℓK).trans hθ_Kk
    unfold c_bfh
    calc K_k = (K_k ^ (-(90 : ℝ))) ^ (-(1 / 90 : ℝ)) := by rw [← Real.rpow_mul hKk_pos.le]; norm_num
      _ ≤ (β_j ℓ T) ^ (-(1 / 90 : ℝ)) := Real.rpow_le_rpow_of_nonpos (β_j_pos ℓ hL2_pos) hβ (by norm_num)
  have hK1 : 1 ≤ K_bfh θ T := by unfold K_bfh; omega
  have hord : (1 : ℝ) ≤ B_k * MultiscaleBulk.Bulk.L_2 T := by rw [hL2_eq]; nlinarith only [hBk, hL2_1000]
  rw [intervalIntegral.integral_of_le hord, ← MeasureTheory.integral_Icc_eq_integral_Ioc]
  -- Pointwise domination by 7 explicit integrable functions of `V`
  set K := K_bfh θ T
  let f1 : ℝ → ℝ := fun V => (2 * k) * Real.exp (2 * k * V) * Real.exp (-2 * (B_tail + 3) * MicroWindow.SeamC.L_2 T)
  let f2 : ℝ → ℝ := fun V => ∑ m ∈ Finset.range (⌊2 * c_bfh K T⌋₊ + 1),
    (2 * k) * Real.exp (2 * k * V) * (C_G * (L_delta δ) ^ (-(1 / 2 : ℝ)) *
      Real.exp (-((V - ((m : ℝ) - c_bfh K T)) ^ 2 / L_delta δ) + C'_G * (z_bfh K T) ^ 2))
  let f3 : ℝ → ℝ := fun V => ∑ ℓ ∈ Finset.Icc 2 K, ∑ _j ∈ Finset.Icc ℓ K,
    ∑ m ∈ Finset.range (⌊2 * c_bfh (ℓ - 1) T⌋₊ + 1),
      (2 * k) * Real.exp (2 * k * V) * (C_B * (L_delta δ) ^ (-(1 / 2 : ℝ)) *
        Real.exp (-((V - ((m : ℝ) - c_bfh (ℓ - 1) T)) ^ 2 / L_delta δ) - (20 * k + 20) * c_bfh ℓ T +
          C'_B * (z_bfh (ℓ - 1) T) ^ 2))
  let f4 : ℝ → ℝ := fun V => ∑ _j ∈ Finset.Icc 1 K, ∑ m ∈ Finset.range (⌊C_0 * MicroWindow.SeamC.L_2 T⌋₊ + 1),
    (2 * k) * Real.exp (2 * k * V) * (C_G * (L_delta δ) ^ (-(1 / 2 : ℝ)) *
      Real.exp (-((V - (-(c_bfh 1 T + 1 + (m : ℝ)))) ^ 2 / L_delta δ) + C'_G * (z_bfh 1 T) ^ 2))
  let f5 : ℝ → ℝ := fun V => ∑ ℓ ∈ Finset.Icc 2 K, ∑ _j ∈ Finset.Icc ℓ K,
    ∑ m ∈ Finset.range (⌊3 * c_bfh ℓ T⌋₊ + 1),
      (2 * k) * Real.exp (2 * k * V) * (C_G * (L_delta δ) ^ (-(1 / 2 : ℝ)) *
        Real.exp (-((V - (-(4 * c_bfh ℓ T - (m : ℝ)))) ^ 2 / L_delta δ) + C'_G * (z_bfh ℓ T) ^ 2))
  let M_b : ℕ → ℕ := fun ℓ => if ℓ = 1 then ⌊(B_k + C_0) * MicroWindow.SeamC.L_2 T⌋₊ + 1 else ⌊4 * c_bfh ℓ T⌋₊ + 1
  let f67 : ℝ → ℝ := fun V => ∑ ℓ ∈ Finset.Icc 1 K, ∑ _j ∈ Finset.Icc ℓ K, ∑ m ∈ Finset.range (M_b ℓ),
    (2 * k) * Real.exp (2 * k * V) * (C_34 * (L_delta δ) ^ (-(1 / 2 : ℝ)) *
      Real.exp (-((V - (c_bfh ℓ T + (m : ℝ))) ^ 2 / L_delta δ) - 2 * k * (c_bfh ℓ T + (m : ℝ)) -
        (c_bfh ℓ T + (m : ℝ)) / (2 * Real.log (c_bfh ℓ T + (m : ℝ))) + C'_34 * (z_bfh ℓ T) ^ 2))
  have hcont_g : ∀ A' W' E' : ℝ, IntegrableOn (fun V : ℝ =>
      (2 * k) * Real.exp (2 * k * V) * (A' * (L_delta δ) ^ (-(1 / 2 : ℝ)) *
        Real.exp (-((V - W') ^ 2 / L_delta δ) + E'))) (Set.Icc 1 (B_k * MultiscaleBulk.Bulk.L_2 T)) volume :=
    fun _ _ _ => ((continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))).mul
      (continuous_const.mul (Real.continuous_exp.comp
        ((((continuous_id.sub continuous_const).pow 2).div_const _).neg.add continuous_const)))).integrableOn_Icc
  have hcont_g3 : ∀ A' W' B' E' : ℝ, IntegrableOn (fun V : ℝ =>
      (2 * k) * Real.exp (2 * k * V) * (A' * (L_delta δ) ^ (-(1 / 2 : ℝ)) *
        Real.exp (-((V - W') ^ 2 / L_delta δ) - B' + E'))) (Set.Icc 1 (B_k * MultiscaleBulk.Bulk.L_2 T)) volume :=
    fun _ _ _ _ => ((continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))).mul
      (continuous_const.mul (Real.continuous_exp.comp
        (((((continuous_id.sub continuous_const).pow 2).div_const _).neg.sub continuous_const).add continuous_const)))).integrableOn_Icc
  have hcont_g4 : ∀ A' W' B' C'' E' : ℝ, IntegrableOn (fun V : ℝ =>
      (2 * k) * Real.exp (2 * k * V) * (A' * (L_delta δ) ^ (-(1 / 2 : ℝ)) *
        Real.exp (-((V - W') ^ 2 / L_delta δ) - B' - C'' + E'))) (Set.Icc 1 (B_k * MultiscaleBulk.Bulk.L_2 T)) volume :=
    fun _ _ _ _ _ => ((continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))).mul
      (continuous_const.mul (Real.continuous_exp.comp
        ((((((continuous_id.sub continuous_const).pow 2).div_const _).neg.sub continuous_const).sub continuous_const).add continuous_const)))).integrableOn_Icc
  have hf1_int : IntegrableOn f1 (Set.Icc 1 (B_k * MultiscaleBulk.Bulk.L_2 T)) volume :=
    ((continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))).mul continuous_const).integrableOn_Icc
  have hf2_int : IntegrableOn f2 (Set.Icc 1 (B_k * MultiscaleBulk.Bulk.L_2 T)) volume :=
    integrableOn_finset_sum_Icc _ _ fun _ _ => hcont_g _ _ _
  have hf3_int : IntegrableOn f3 (Set.Icc 1 (B_k * MultiscaleBulk.Bulk.L_2 T)) volume :=
    integrableOn_finset_sum_Icc _ _ fun _ _ => integrableOn_finset_sum_Icc _ _ fun _ _ =>
      integrableOn_finset_sum_Icc _ _ fun _ _ => hcont_g3 _ _ _ _
  have hf4_int : IntegrableOn f4 (Set.Icc 1 (B_k * MultiscaleBulk.Bulk.L_2 T)) volume :=
    integrableOn_finset_sum_Icc _ _ fun _ _ => integrableOn_finset_sum_Icc _ _ fun _ _ => hcont_g _ _ _
  have hf5_int : IntegrableOn f5 (Set.Icc 1 (B_k * MultiscaleBulk.Bulk.L_2 T)) volume :=
    integrableOn_finset_sum_Icc _ _ fun _ _ => integrableOn_finset_sum_Icc _ _ fun _ _ =>
      integrableOn_finset_sum_Icc _ _ fun _ _ => hcont_g _ _ _
  have hf67_int : IntegrableOn f67 (Set.Icc 1 (B_k * MultiscaleBulk.Bulk.L_2 T)) volume :=
    integrableOn_finset_sum_Icc _ _ fun _ _ => integrableOn_finset_sum_Icc _ _ fun _ _ =>
      integrableOn_finset_sum_Icc _ _ fun _ _ => hcont_g4 _ _ _ _ _
  have hlhs_int : IntegrableOn (fun V => (2 * k) * Real.exp (2 * k * V) * P_disc_sub T S {t | V < W_delta δ t})
      (Set.Icc 1 (B_k * MultiscaleBulk.Bulk.L_2 T)) volume := by
    have hanti : Antitone (fun V : ℝ => P_disc_sub T S {t | V < W_delta δ t}) := fun a b hab =>
      P_disc_sub_mono T S fun _ ht => lt_of_le_of_lt hab ht
    have hmeas : AEStronglyMeasurable (fun V : ℝ => (2 * k) * Real.exp (2 * k * V) * P_disc_sub T S {t | V < W_delta δ t})
        (volume.restrict (Set.Icc 1 (B_k * MultiscaleBulk.Bulk.L_2 T))) :=
      ((continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))).aestronglyMeasurable).mul
        hanti.measurable.aestronglyMeasurable
    have hbd : IntegrableOn (fun V : ℝ => (2 * k) * Real.exp (2 * k * V)) (Set.Icc 1 (B_k * MultiscaleBulk.Bulk.L_2 T)) volume :=
      (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))).integrableOn_Icc
    refine hbd.mono' hmeas (Filter.Eventually.of_forall fun V => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (P_disc_sub_nonneg T S _))]
    have hP1 : P_disc_sub T S {t | V < W_delta δ t} ≤ 1 := by
      refine (P_disc_sub_le_P_disc T S _).trans ?_
      unfold P_disc
      by_cases hN0 : Zeta23.Ncount T (2 * T) = 0
      · simp [hN0]
      · have hNp : (0 : ℝ) < (Zeta23.Ncount T (2 * T) : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN0)
        rw [div_le_one hNp]
        have hNeq : (Zeta23.Ncount T (2 * T) : ℝ) = ∑ ρ ∈ (Zeta23.zerosIn_finite T (2 * T)).toFinset, (Zeta23.zeroMult ρ : ℝ) := by
          rw [Zeta23.Ncount, finsum_mem_eq_finite_toFinset_sum _ (Zeta23.zerosIn_finite T (2 * T))]; push_cast; rfl
        rw [hNeq]; exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => Nat.cast_nonneg _
    exact mul_le_of_le_one_right (by positivity) hP1
  -- Pointwise domination on `V ∈ Set.Icc 1 (B_k * L_2 T)` via `opt_range2_pointwise_dom`
  have hpt : ∀ V ∈ Set.Icc (1 : ℝ) (B_k * MultiscaleBulk.Bulk.L_2 T),
      (2 * k) * Real.exp (2 * k * V) * P_disc_sub T S {t | V < W_delta δ t} ≤
        f1 V + f2 V + f3 V + f4 V + f5 V + f67 V := fun V hV => by
    have hV0 : 0 < V := by linarith only [hV.1]
    have hVB : V ≤ B_k * MicroWindow.SeamC.L_2 T := hV.2
    have hdom_pt := opt_range2_pointwise_dom (α_H := α_H)
      (B_tail := B_tail) (C_0 := C_0) (C_0_raw := C_0_raw) (θ := θ) (S := S)
      hRH hα1 hα2 hk0 hk_le hBk hC0_ge1 (le_max_right 1 C_0_raw) hθ_pos hθ_10
      hCG hCB hC34 hT200 hL2_1000 hLδ_pos hV0 hVB
      (fun h1 h2 => hKk100.trans (hc_ge_Kk h1 h2))
      (hS1_bd hRH hT_S1 hδ_lb hδ_ub hδ_half)
      (fun h1 h2 h3 h4 h5 => hG_bd hRH hθ_pos hθ_G hT_G hδ_lb hδ_ub hδ_half hV0 hVB h1 h2 h3 h4 h5)
      (fun h1 h2 h3 h4 h5 => hB_bd hRH hθ_pos hθ_B hT_B hδ_lb hδ_ub hδ_half hV0 hVB h1 h2 h3 h4 h5)
      (fun h1 h2 h3 h4 h5 => h34_bd hRH hθ_pos hθ_34 hT_34 hdom hV0 hVB h1 h2 h3 h4 (fun h => ⟨(h5 h).1, by linarith only [(h5 h).2]⟩))
    dsimp only at hdom_pt
    have hmul := mul_le_mul_of_nonneg_left hdom_pt (show 0 ≤ (2 * k) * Real.exp (2 * k * V) by positivity)
    refine hmul.trans_eq ?_
    dsimp only [f1, f2, f3, f4, f5, f67, M_b, K]
    simp only [mul_add, Finset.mul_sum]
  have hf12 : IntegrableOn (fun V => f1 V + f2 V) (Set.Icc 1 (B_k * MultiscaleBulk.Bulk.L_2 T)) volume := hf1_int.add hf2_int
  have hf123 : IntegrableOn (fun V => f1 V + f2 V + f3 V) (Set.Icc 1 (B_k * MultiscaleBulk.Bulk.L_2 T)) volume := hf12.add hf3_int
  have hf1234 : IntegrableOn (fun V => f1 V + f2 V + f3 V + f4 V) (Set.Icc 1 (B_k * MultiscaleBulk.Bulk.L_2 T)) volume := hf123.add hf4_int
  have hf12345 : IntegrableOn (fun V => f1 V + f2 V + f3 V + f4 V + f5 V) (Set.Icc 1 (B_k * MultiscaleBulk.Bulk.L_2 T)) volume := hf1234.add hf5_int
  have hf123456 : IntegrableOn (fun V => f1 V + f2 V + f3 V + f4 V + f5 V + f67 V) (Set.Icc 1 (B_k * MultiscaleBulk.Bulk.L_2 T)) volume := hf12345.add hf67_int
  have hmono_int := MeasureTheory.setIntegral_mono_on hlhs_int hf123456 measurableSet_Icc hpt
  rw [MeasureTheory.integral_add hf12345 hf67_int, MeasureTheory.integral_add hf1234 hf5_int,
    MeasureTheory.integral_add hf123 hf4_int, MeasureTheory.integral_add hf12 hf3_int,
    MeasureTheory.integral_add hf1_int hf2_int] at hmono_int
  -- Bound each of the 6 integrals!
  have hI1 : ∫ V in Set.Icc (1 : ℝ) (B_k * MultiscaleBulk.Bulk.L_2 T), f1 V ≤ 1 * δ ^ (-(k ^ 2)) := by
    dsimp only [f1]
    rw [MeasureTheory.integral_mul_const, MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hord]
    have hftc : ∫ V in (1 : ℝ)..(B_k * MultiscaleBulk.Bulk.L_2 T), (2 * k) * Real.exp (2 * k * V) =
        Real.exp (2 * k * (B_k * MultiscaleBulk.Bulk.L_2 T)) - Real.exp (2 * k * 1) := by
      have hd : ∀ x ∈ Set.uIcc (1 : ℝ) (B_k * MultiscaleBulk.Bulk.L_2 T),
          HasDerivAt (fun V : ℝ => Real.exp (2 * k * V)) ((2 * k) * Real.exp (2 * k * x)) x := fun x _ => by
        have h1 : HasDerivAt (fun V : ℝ => 2 * k * V) (2 * k) x := by simpa using (hasDerivAt_id x).const_mul (2 * k)
        exact ((Real.hasDerivAt_exp (2 * k * x)).comp x h1).congr_deriv (by ring)
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        ((continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))).intervalIntegrable _ _)
    rw [hftc]
    have h1 : (Real.exp (2 * k * (B_k * MicroWindow.SeamC.L_2 T)) - Real.exp (2 * k * 1)) *
        Real.exp (-2 * (B_tail + 3) * MicroWindow.SeamC.L_2 T) ≤ 1 := by
      have hsub : Real.exp (2 * k * (B_k * MicroWindow.SeamC.L_2 T)) - Real.exp (2 * k * 1) ≤
          Real.exp (2 * k * (B_k * MicroWindow.SeamC.L_2 T)) := by linarith only [Real.exp_pos (2 * k * 1)]
      calc _ ≤ Real.exp (2 * k * (B_k * MicroWindow.SeamC.L_2 T)) * Real.exp (-2 * (B_tail + 3) * MicroWindow.SeamC.L_2 T) :=
              mul_le_mul_of_nonneg_right hsub (Real.exp_pos _).le
        _ = Real.exp ((2 * k * B_k - 2 * (B_tail + 3)) * MicroWindow.SeamC.L_2 T) := by rw [← Real.exp_add]; congr 1; ring
        _ ≤ Real.exp 0 := Real.exp_le_exp.mpr (by
            have hBt : 2 * k * B_k + 10 ≤ B_tail := le_max_right _ _
            nlinarith only [hBt, hBtail1, hL2_pos])
        _ = 1 := Real.exp_zero
    exact h1.trans (by linarith only [hδ_rpow_ge1])
  have hI2 : ∫ V in Set.Icc (1 : ℝ) (B_k * MultiscaleBulk.Bulk.L_2 T), f2 V ≤ M_K * δ ^ (-(k ^ 2)) := by
    dsimp only [f2]
    rw [setIntegral_finset_sum_Icc _ _ fun _ _ => hcont_g _ _ _]
    have hβK_ge : θ / 2 ≤ β_j K T := beta_K_ge_half_theta hθ_pos hL2_pos hβ0_le_θ
    have hcK_le : c_bfh K T ≤ cK_ub := by
      unfold c_bfh; dsimp only [cK_ub]
      exact Real.rpow_le_rpow_of_nonpos (by positivity) hβK_ge (by norm_num)
    have hzK_le : z_bfh K T ≤ zK_ub := by
      unfold z_bfh; dsimp only [zK_ub]
      exact Real.log_le_log (one_div_pos.mpr (β_j_pos K hL2_pos)) (by
        rw [one_div, show 2 / θ = (θ / 2)⁻¹ by field_simp [hθ_pos.ne']]; exact inv_anti₀ (by positivity) hβK_ge)
    have hzK_nn : 0 ≤ z_bfh K T := Real.log_nonneg ((one_le_div (β_j_pos K hL2_pos)).mpr
      ((β_j_le_theta hθ_pos hL2_pos hβ0_le_θ le_rfl).trans (hθ_10.trans (by norm_num))))
    have hterm : ∀ m ∈ Finset.range (⌊2 * c_bfh K T⌋₊ + 1),
        ∫ V in Set.Icc (1 : ℝ) (B_k * MultiscaleBulk.Bulk.L_2 T),
          (2 * k) * Real.exp (2 * k * V) * (C_G * (L_delta δ) ^ (-(1 / 2 : ℝ)) *
            Real.exp (-((V - ((m : ℝ) - c_bfh K T)) ^ 2 / L_delta δ) + C'_G * (z_bfh K T) ^ 2)) ≤
          4 * k * C_G * Real.exp (2 * k * cK_ub + C'_G * zK_ub ^ 2) * δ ^ (-(k ^ 2)) := fun m hm => by
      have hm_le : (m : ℝ) ≤ 2 * c_bfh K T := (Nat.cast_le.mpr (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm))).trans (Nat.floor_le (by linarith only [hc_ge_Kk hK1 le_rfl, hKk100]))
      have hrew : ∀ V : ℝ, (2 * k) * Real.exp (2 * k * V) * (C_G * (L_delta δ) ^ (-(1 / 2 : ℝ)) *
            Real.exp (-((V - ((m : ℝ) - c_bfh K T)) ^ 2 / L_delta δ) + C'_G * (z_bfh K T) ^ 2)) =
          (C_G * Real.exp (C'_G * (z_bfh K T) ^ 2)) *
            ((2 * k) * Real.exp (2 * k * V) * ((L_delta δ) ^ (-(1 / 2 : ℝ)) * Real.exp (-((V - ((m : ℝ) - c_bfh K T)) ^ 2 / L_delta δ)))) := fun V => by
        rw [Real.exp_add]; ring
      simp_rw [hrew]; rw [MeasureTheory.integral_const_mul]
      have hg := gaussian_shifted_k_unweighted_integral_le (A := 1) (B := B_k * MultiscaleBulk.Bulk.L_2 T)
        (W := (m : ℝ) - c_bfh K T) hk0 hδ_pos hLδ_pos rfl
      refine (mul_le_mul_of_nonneg_left hg (by positivity)).trans ?_
      have hexp : Real.exp (C'_G * (z_bfh K T) ^ 2) * Real.exp (2 * k * ((m : ℝ) - c_bfh K T)) ≤
          Real.exp (2 * k * cK_ub + C'_G * zK_ub ^ 2) := by
        rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by
          have hzsq := pow_le_pow_left₀ hzK_nn hzK_le 2
          nlinarith only [hm_le, hcK_le, hzsq, hk0, hC'G])
      calc C_G * Real.exp (C'_G * (z_bfh K T) ^ 2) * (4 * k * Real.exp (2 * k * ((m : ℝ) - c_bfh K T)) * δ ^ (-(k ^ 2)))
          = 4 * k * C_G * (Real.exp (C'_G * (z_bfh K T) ^ 2) * Real.exp (2 * k * ((m : ℝ) - c_bfh K T))) * δ ^ (-(k ^ 2)) := by ring
        _ ≤ 4 * k * C_G * Real.exp (2 * k * cK_ub + C'_G * zK_ub ^ 2) * δ ^ (-(k ^ 2)) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp (by positivity)) (Real.rpow_nonneg hδ_pos.le _)
    refine (Finset.sum_le_sum hterm).trans ?_
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hcard : ((⌊2 * c_bfh K T⌋₊ + 1 : ℕ) : ℝ) ≤ 2 * cK_ub + 1 := by
      push_cast; linarith only [Nat.floor_le (by linarith only [hc_ge_Kk hK1 le_rfl, hKk100] : 0 ≤ 2 * c_bfh K T), hcK_le]
    dsimp only [M_K]
    exact (mul_le_mul_of_nonneg_right hcard (by positivity)).trans_eq (by ring)
  have hI3 : ∫ V in Set.Icc (1 : ℝ) (B_k * MultiscaleBulk.Bulk.L_2 T), f3 V ≤ (4 * k * C_B * M_B) * δ ^ (-(k ^ 2)) := by
    dsimp only [f3]
    rw [setIntegral_finset_sum_Icc _ _ fun _ _ => integrableOn_finset_sum_Icc _ _ fun _ _ => integrableOn_finset_sum_Icc _ _ fun _ _ => hcont_g3 _ _ _ _]
    have hinner : ∀ ℓ ∈ Finset.Icc 2 K,
        ∫ V in Set.Icc (1 : ℝ) (B_k * MultiscaleBulk.Bulk.L_2 T),
          (∑ _j ∈ Finset.Icc ℓ K, ∑ m ∈ Finset.range (⌊2 * c_bfh (ℓ - 1) T⌋₊ + 1),
            (2 * k) * Real.exp (2 * k * V) * (C_B * (L_delta δ) ^ (-(1 / 2 : ℝ)) *
              Real.exp (-((V - ((m : ℝ) - c_bfh (ℓ - 1) T)) ^ 2 / L_delta δ) - (20 * k + 20) * c_bfh ℓ T + C'_B * (z_bfh (ℓ - 1) T) ^ 2))) ≤
          (4 * k * C_B * δ ^ (-(k ^ 2))) * ∑ _j ∈ Finset.Icc ℓ K,
            Real.exp (-c_bfh ℓ T / (2 * Real.log (c_bfh ℓ T)) + 4 * C'_B * (z_bfh ℓ T) ^ 2) := fun ℓ hℓ => by
      have hℓ2 : 2 ≤ ℓ := (Finset.mem_Icc.mp hℓ).1
      have hℓK : ℓ ≤ K := (Finset.mem_Icc.mp hℓ).2
      rw [setIntegral_finset_sum_Icc _ _ fun _ _ => integrableOn_finset_sum_Icc _ _ fun _ _ => hcont_g3 _ _ _ _,
        Finset.mul_sum]
      refine Finset.sum_le_sum fun _ _ => ?_
      rw [setIntegral_finset_sum_Icc _ _ fun _ _ => hcont_g3 _ _ _ _]
      have hcℓ_Kk : K_k ≤ c_bfh ℓ T := hc_ge_Kk (by omega) hℓK
      have hcm_le_2c : c_bfh (ℓ - 1) T ≤ 2 * c_bfh ℓ T := by
        have hβ_succ : β_j ℓ T = (101 / 100 : ℝ) * β_j (ℓ - 1) T := by
          have := β_j_succ (j := ℓ - 1) (by omega) T; rwa [Nat.sub_add_cancel (by omega)] at this
        unfold c_bfh; rw [hβ_succ, Real.mul_rpow (by norm_num) (β_j_pos (ℓ - 1) hL2_pos).le]
        have h1 : (1 / 2 : ℝ) ≤ (101 / 100 : ℝ) ^ (-(1 / 90 : ℝ)) := by
          calc (1 / 2 : ℝ) ≤ (101 / 100 : ℝ) ^ (-(1 : ℝ)) := by rw [Real.rpow_neg_one]; norm_num
            _ ≤ (101 / 100 : ℝ) ^ (-(1 / 90 : ℝ)) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        nlinarith only [h1, Real.rpow_pos_of_pos (β_j_pos (ℓ - 1) hL2_pos) (-(1 / 90 : ℝ))]
      have hzm1_le : z_bfh (ℓ - 1) T ≤ 2 * z_bfh ℓ T := by
        have hβ_succ : β_j ℓ T = (101 / 100 : ℝ) * β_j (ℓ - 1) T := by
          have := β_j_succ (j := ℓ - 1) (by omega) T; rwa [Nat.sub_add_cancel (by omega)] at this
        have hz_eq : z_bfh (ℓ - 1) T = z_bfh ℓ T + Real.log (101 / 100) := by
          unfold z_bfh; rw [hβ_succ, one_div, one_div, Real.log_inv, Real.log_inv,
            Real.log_mul (by norm_num) (β_j_pos (ℓ - 1) hL2_pos).ne']; ring
        have hz1 : 1 ≤ z_bfh ℓ T := by
          unfold z_bfh; rw [one_div, Real.log_inv]
          have h1 := Real.log_le_log (β_j_pos ℓ hL2_pos) ((β_j_le_theta hθ_pos hL2_pos hβ0_le_θ hℓK).trans (hθ_G.trans hθG_le))
          rw [one_div, Real.log_inv] at h1
          have h2 : 1 ≤ Real.log 100 := by rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
          linarith only [h1, h2]
        have hlogr : Real.log (101 / 100 : ℝ) ≤ 1 := by linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 101 / 100)]
        linarith only [hz_eq, hz1, hlogr]
      have hzm1_nn : 0 ≤ z_bfh (ℓ - 1) T := Real.log_nonneg ((one_le_div (β_j_pos (ℓ - 1) hL2_pos)).mpr
        ((β_j_le_theta hθ_pos hL2_pos hβ0_le_θ (by omega)).trans (hθ_10.trans (by norm_num))))
      have hterm : ∀ m ∈ Finset.range (⌊2 * c_bfh (ℓ - 1) T⌋₊ + 1),
          ∫ V in Set.Icc (1 : ℝ) (B_k * MultiscaleBulk.Bulk.L_2 T),
            (2 * k) * Real.exp (2 * k * V) * (C_B * (L_delta δ) ^ (-(1 / 2 : ℝ)) *
              Real.exp (-((V - ((m : ℝ) - c_bfh (ℓ - 1) T)) ^ 2 / L_delta δ) - (20 * k + 20) * c_bfh ℓ T + C'_B * (z_bfh (ℓ - 1) T) ^ 2)) ≤
            (4 * k * C_B * δ ^ (-(k ^ 2))) * Real.exp (-20 * c_bfh ℓ T + 4 * C'_B * (z_bfh ℓ T) ^ 2) := fun m hm => by
        have hm_le : (m : ℝ) ≤ 2 * c_bfh (ℓ - 1) T := (Nat.cast_le.mpr (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm))).trans (Nat.floor_le (by linarith only [hc_ge_Kk (by omega : 1 ≤ ℓ - 1) (by omega), hKk100]))
        have hrew : ∀ V : ℝ, (2 * k) * Real.exp (2 * k * V) * (C_B * (L_delta δ) ^ (-(1 / 2 : ℝ)) *
              Real.exp (-((V - ((m : ℝ) - c_bfh (ℓ - 1) T)) ^ 2 / L_delta δ) - (20 * k + 20) * c_bfh ℓ T + C'_B * (z_bfh (ℓ - 1) T) ^ 2)) =
            (C_B * Real.exp (-(20 * k + 20) * c_bfh ℓ T + C'_B * (z_bfh (ℓ - 1) T) ^ 2)) *
              ((2 * k) * Real.exp (2 * k * V) * ((L_delta δ) ^ (-(1 / 2 : ℝ)) * Real.exp (-((V - ((m : ℝ) - c_bfh (ℓ - 1) T)) ^ 2 / L_delta δ)))) := fun V => by
          have he : -((V - ((m : ℝ) - c_bfh (ℓ - 1) T)) ^ 2 / L_delta δ) - (20 * k + 20) * c_bfh ℓ T + C'_B * (z_bfh (ℓ - 1) T) ^ 2 =
              -((V - ((m : ℝ) - c_bfh (ℓ - 1) T)) ^ 2 / L_delta δ) + (-(20 * k + 20) * c_bfh ℓ T + C'_B * (z_bfh (ℓ - 1) T) ^ 2) := by ring
          rw [he, Real.exp_add]; ring
        simp_rw [hrew]; rw [MeasureTheory.integral_const_mul]
        have hg := gaussian_shifted_k_unweighted_integral_le (A := 1) (B := B_k * MultiscaleBulk.Bulk.L_2 T)
          (W := (m : ℝ) - c_bfh (ℓ - 1) T) hk0 hδ_pos hLδ_pos rfl
        refine (mul_le_mul_of_nonneg_left hg (by positivity)).trans ?_
        have hexp : Real.exp (-(20 * k + 20) * c_bfh ℓ T + C'_B * (z_bfh (ℓ - 1) T) ^ 2) * Real.exp (2 * k * ((m : ℝ) - c_bfh (ℓ - 1) T)) ≤
            Real.exp (-20 * c_bfh ℓ T + 4 * C'_B * (z_bfh ℓ T) ^ 2) := by
          rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by
            have hzsq : (z_bfh (ℓ - 1) T) ^ 2 ≤ 4 * (z_bfh ℓ T) ^ 2 := by
              have := pow_le_pow_left₀ hzm1_nn hzm1_le 2; linarith only [this]
            nlinarith only [hm_le, hcm_le_2c, hzsq, hk0, hC'B, hcℓ_Kk, hKk100])
        calc C_B * Real.exp (-(20 * k + 20) * c_bfh ℓ T + C'_B * (z_bfh (ℓ - 1) T) ^ 2) *
              (4 * k * Real.exp (2 * k * ((m : ℝ) - c_bfh (ℓ - 1) T)) * δ ^ (-(k ^ 2)))
            = (4 * k * C_B * δ ^ (-(k ^ 2))) * (Real.exp (-(20 * k + 20) * c_bfh ℓ T + C'_B * (z_bfh (ℓ - 1) T) ^ 2) * Real.exp (2 * k * ((m : ℝ) - c_bfh (ℓ - 1) T))) := by ring
          _ ≤ (4 * k * C_B * δ ^ (-(k ^ 2))) * Real.exp (-20 * c_bfh ℓ T + 4 * C'_B * (z_bfh ℓ T) ^ 2) :=
              mul_le_mul_of_nonneg_left hexp (by positivity)
      refine (Finset.sum_le_sum hterm).trans ?_
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      have hcard_le : ((⌊2 * c_bfh (ℓ - 1) T⌋₊ + 1 : ℕ) : ℝ) * Real.exp (-20 * c_bfh ℓ T) ≤
          Real.exp (-c_bfh ℓ T / (2 * Real.log (c_bfh ℓ T))) := by
        have hc100 : 100 ≤ c_bfh ℓ T := hKk100.trans hcℓ_Kk
        have hfl : ((⌊2 * c_bfh (ℓ - 1) T⌋₊ + 1 : ℕ) : ℝ) ≤ 5 * c_bfh ℓ T := by
          push_cast; linarith only [Nat.floor_le (by linarith only [hc_ge_Kk (by omega : 1 ≤ ℓ - 1) (by omega), hKk100] : 0 ≤ 2 * c_bfh (ℓ - 1) T), hcm_le_2c, hc100]
        have h5c : 5 * c_bfh ℓ T ≤ Real.exp (19 * c_bfh ℓ T) := by linarith only [Real.add_one_le_exp (19 * c_bfh ℓ T), hc100]
        have hlog1 : 1 ≤ Real.log (c_bfh ℓ T) := by rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9, hc100])
        have hdiv : c_bfh ℓ T / (2 * Real.log (c_bfh ℓ T)) ≤ c_bfh ℓ T := by rw [div_le_iff₀ (by positivity)]; nlinarith only [hlog1, hc100]
        calc _ ≤ Real.exp (19 * c_bfh ℓ T) * Real.exp (-20 * c_bfh ℓ T) := mul_le_mul_of_nonneg_right (hfl.trans h5c) (Real.exp_pos _).le
          _ = Real.exp (-c_bfh ℓ T) := by rw [← Real.exp_add]; congr 1; ring
          _ ≤ Real.exp (-c_bfh ℓ T / (2 * Real.log (c_bfh ℓ T))) := Real.exp_le_exp.mpr (by rw [neg_div]; linarith only [hdiv])
      calc ((⌊2 * c_bfh (ℓ - 1) T⌋₊ + 1 : ℕ) : ℝ) * ((4 * k * C_B * δ ^ (-(k ^ 2))) * Real.exp (-20 * c_bfh ℓ T + 4 * C'_B * (z_bfh ℓ T) ^ 2))
          = (4 * k * C_B * δ ^ (-(k ^ 2))) * ((((⌊2 * c_bfh (ℓ - 1) T⌋₊ + 1 : ℕ) : ℝ) * Real.exp (-20 * c_bfh ℓ T)) * Real.exp (4 * C'_B * (z_bfh ℓ T) ^ 2)) := by rw [Real.exp_add]; ring
        _ ≤ (4 * k * C_B * δ ^ (-(k ^ 2))) * (Real.exp (-c_bfh ℓ T / (2 * Real.log (c_bfh ℓ T))) * Real.exp (4 * C'_B * (z_bfh ℓ T) ^ 2)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcard_le (Real.exp_pos _).le) (by positivity)
        _ = (4 * k * C_B * δ ^ (-(k ^ 2))) * Real.exp (-c_bfh ℓ T / (2 * Real.log (c_bfh ℓ T)) + 4 * C'_B * (z_bfh ℓ T) ^ 2) := by rw [← Real.exp_add]
    refine (Finset.sum_le_sum hinner).trans ?_
    rw [← Finset.mul_sum]
    have hsum_le : ∑ ℓ ∈ Finset.Icc 2 K, ∑ _j ∈ Finset.Icc ℓ K, Real.exp (-c_bfh ℓ T / (2 * Real.log (c_bfh ℓ T)) + 4 * C'_B * (z_bfh ℓ T) ^ 2) ≤ M_B := by
      have hbd := hMB_bd hθ_pos hθ_10 hβ0_le_θ hT200 (fun _ => 1)
      simp only [Finset.sum_range_one, Nat.cast_zero, add_zero] at hbd
      have hsub : Finset.Icc 2 K ⊆ Finset.Icc 1 (LargeLambda.K_bfh θ T) := fun x hx => by
        simp only [Finset.mem_Icc] at hx ⊢; exact ⟨by omega, hx.2⟩
      have heq : (∑ ℓ ∈ Finset.Icc 1 (LargeLambda.K_bfh θ T), ∑ _j ∈ Finset.Icc ℓ K,
            Real.exp (-c_bfh ℓ T / (2 * Real.log (c_bfh ℓ T)) + 4 * C'_B * (z_bfh ℓ T) ^ 2)) =
          ∑ ℓ ∈ Finset.Icc 1 (LargeLambda.K_bfh θ T), ∑ _j ∈ Finset.Icc ℓ (LargeLambda.K_bfh θ T),
            Real.exp (-LargeLambda.c_bfh ℓ T / (2 * Real.log (LargeLambda.c_bfh ℓ T)) + 4 * C'_B * (LargeLambda.z_bfh ℓ T) ^ 2) := by
        simp only [c_bfh_bridge, z_bfh_bridge]; rfl
      exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le).trans (heq.le.trans hbd)
    exact (mul_le_mul_of_nonneg_left hsum_le (by positivity)).trans_eq (by ring)
  have hI4 : ∫ V in Set.Icc (1 : ℝ) (B_k * MultiscaleBulk.Bulk.L_2 T), f4 V ≤ (4 * k * C_G * M_G) * δ ^ (-(k ^ 2)) := by
    dsimp only [f4]
    rw [setIntegral_finset_sum_Icc _ _ fun _ _ => integrableOn_finset_sum_Icc _ _ fun _ _ => hcont_g _ _ _]
    have h1 : ∑ _j ∈ Finset.Icc 1 K,
        ∫ V in Set.Icc (1 : ℝ) (B_k * MultiscaleBulk.Bulk.L_2 T),
          (∑ m ∈ Finset.range (⌊C_0 * MicroWindow.SeamC.L_2 T⌋₊ + 1),
            (2 * k) * Real.exp (2 * k * V) * (C_G * (L_delta δ) ^ (-(1 / 2 : ℝ)) *
              Real.exp (-((V - (-(c_bfh 1 T + 1 + (m : ℝ)))) ^ 2 / L_delta δ) + C'_G * (z_bfh 1 T) ^ 2))) ≤
        ∑ _j ∈ Finset.Icc 1 K, ∑ m ∈ Finset.range (⌊C_0 * MicroWindow.SeamC.L_2 T⌋₊ + 1),
          (4 * k * C_G * δ ^ (-(k ^ 2))) *
            Real.exp (-(c_bfh 1 T + (m : ℝ)) / (2 * Real.log (c_bfh 1 T + (m : ℝ))) + C'_G * (z_bfh 1 T) ^ 2) := by
      refine Finset.sum_le_sum fun _ _ => ?_
      rw [setIntegral_finset_sum_Icc _ _ fun _ _ => hcont_g _ _ _]
      refine Finset.sum_le_sum fun m _ => ?_
      have hrew : ∀ V : ℝ, (2 * k) * Real.exp (2 * k * V) * (C_G * (L_delta δ) ^ (-(1 / 2 : ℝ)) *
            Real.exp (-((V - (-(c_bfh 1 T + 1 + (m : ℝ)))) ^ 2 / L_delta δ) + C'_G * (z_bfh 1 T) ^ 2)) =
          (C_G * Real.exp (C'_G * (z_bfh 1 T) ^ 2)) *
            ((2 * k) * Real.exp (2 * k * V) * ((L_delta δ) ^ (-(1 / 2 : ℝ)) * Real.exp (-((V - (-(c_bfh 1 T + 1 + (m : ℝ)))) ^ 2 / L_delta δ)))) := fun V => by
        rw [Real.exp_add]; ring
      simp_rw [hrew]; rw [MeasureTheory.integral_const_mul]
      have hg := gaussian_shifted_k_unweighted_integral_le (A := 1) (B := B_k * MultiscaleBulk.Bulk.L_2 T)
        (W := -(c_bfh 1 T + 1 + (m : ℝ))) hk0 hδ_pos hLδ_pos rfl
      refine (mul_le_mul_of_nonneg_left hg (by positivity)).trans ?_
      have hW_ge : K_k ≤ c_bfh 1 T + (m : ℝ) := by linarith only [hc_ge_Kk le_rfl hK1, Nat.cast_nonneg (α := ℝ) m]
      have hexp : Real.exp (2 * k * -(c_bfh 1 T + 1 + (m : ℝ))) ≤
          Real.exp (-(c_bfh 1 T + (m : ℝ)) / (2 * Real.log (c_bfh 1 T + (m : ℝ)))) :=
        (Real.exp_le_exp.mpr (by linarith only [hk0])).trans (exp_neg_2kc_le_log_decay hk0 hW_ge)
      calc C_G * Real.exp (C'_G * (z_bfh 1 T) ^ 2) * (4 * k * Real.exp (2 * k * -(c_bfh 1 T + 1 + (m : ℝ))) * δ ^ (-(k ^ 2)))
          = (4 * k * C_G * δ ^ (-(k ^ 2))) * (Real.exp (2 * k * -(c_bfh 1 T + 1 + (m : ℝ))) * Real.exp (C'_G * (z_bfh 1 T) ^ 2)) := by ring
        _ ≤ (4 * k * C_G * δ ^ (-(k ^ 2))) * (Real.exp (-(c_bfh 1 T + (m : ℝ)) / (2 * Real.log (c_bfh 1 T + (m : ℝ)))) * Real.exp (C'_G * (z_bfh 1 T) ^ 2)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hexp (Real.exp_pos _).le) (by positivity)
        _ = (4 * k * C_G * δ ^ (-(k ^ 2))) * Real.exp (-(c_bfh 1 T + (m : ℝ)) / (2 * Real.log (c_bfh 1 T + (m : ℝ))) + C'_G * (z_bfh 1 T) ^ 2) := by rw [← Real.exp_add]
    refine h1.trans ?_
    simp_rw [← Finset.mul_sum]
    have hbd := hMG_bd hθ_pos hθ_10 hβ0_le_θ hT200 (fun _ => ⌊C_0 * MicroWindow.SeamC.L_2 T⌋₊ + 1)
    have h1mem : (1 : ℕ) ∈ Finset.Icc 1 (LargeLambda.K_bfh θ T) := Finset.mem_Icc.mpr ⟨le_rfl, hK1⟩
    have hsingle : (∑ _j ∈ Finset.Icc 1 K, ∑ m ∈ Finset.range (⌊C_0 * MicroWindow.SeamC.L_2 T⌋₊ + 1),
          Real.exp (-(c_bfh 1 T + (m : ℝ)) / (2 * Real.log (c_bfh 1 T + (m : ℝ))) + C'_G * (z_bfh 1 T) ^ 2)) ≤ M_G := by
      refine le_trans ?_ hbd
      have hterm_eq : ∑ _j ∈ Finset.Icc 1 K, ∑ m ∈ Finset.range (⌊C_0 * MicroWindow.SeamC.L_2 T⌋₊ + 1),
            Real.exp (-(c_bfh 1 T + (m : ℝ)) / (2 * Real.log (c_bfh 1 T + (m : ℝ))) + C'_G * (z_bfh 1 T) ^ 2) =
          ∑ _j ∈ Finset.Icc 1 (LargeLambda.K_bfh θ T), ∑ m ∈ Finset.range (⌊C_0 * MicroWindow.SeamC.L_2 T⌋₊ + 1),
            Real.exp (-(LargeLambda.c_bfh 1 T + (m : ℝ)) / (2 * Real.log (LargeLambda.c_bfh 1 T + (m : ℝ))) + C'_G * (LargeLambda.z_bfh 1 T) ^ 2) := by
        simp only [c_bfh_bridge, z_bfh_bridge]; rfl
      rw [hterm_eq]
      exact Finset.single_le_sum
        (f := fun ℓ => ∑ _j ∈ Finset.Icc ℓ (LargeLambda.K_bfh θ T),
          ∑ m ∈ Finset.range (⌊C_0 * MicroWindow.SeamC.L_2 T⌋₊ + 1),
            Real.exp (-(LargeLambda.c_bfh ℓ T + (m : ℝ)) / (2 * Real.log (LargeLambda.c_bfh ℓ T + (m : ℝ))) +
              C'_G * (LargeLambda.z_bfh ℓ T) ^ 2))
        (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le) h1mem
    exact (mul_le_mul_of_nonneg_left hsingle (by positivity)).trans_eq (by ring)
  have hI5 : ∫ V in Set.Icc (1 : ℝ) (B_k * MultiscaleBulk.Bulk.L_2 T), f5 V ≤ (4 * k * C_G * M_G) * δ ^ (-(k ^ 2)) := by
    dsimp only [f5]
    rw [setIntegral_finset_sum_Icc _ _ fun _ _ => integrableOn_finset_sum_Icc _ _ fun _ _ => integrableOn_finset_sum_Icc _ _ fun _ _ => hcont_g _ _ _]
    have hinner : ∀ ℓ ∈ Finset.Icc 2 K,
        ∫ V in Set.Icc (1 : ℝ) (B_k * MultiscaleBulk.Bulk.L_2 T),
          (∑ _j ∈ Finset.Icc ℓ K, ∑ m ∈ Finset.range (⌊3 * c_bfh ℓ T⌋₊ + 1),
            (2 * k) * Real.exp (2 * k * V) * (C_G * (L_delta δ) ^ (-(1 / 2 : ℝ)) *
              Real.exp (-((V - (-(4 * c_bfh ℓ T - (m : ℝ)))) ^ 2 / L_delta δ) + C'_G * (z_bfh ℓ T) ^ 2))) ≤
          (4 * k * C_G * δ ^ (-(k ^ 2))) * ∑ _j ∈ Finset.Icc ℓ K,
            Real.exp (-c_bfh ℓ T / (2 * Real.log (c_bfh ℓ T)) + C'_G * (z_bfh ℓ T) ^ 2) := fun ℓ hℓ => by
      have hℓ2 : 2 ≤ ℓ := (Finset.mem_Icc.mp hℓ).1
      have hℓK : ℓ ≤ K := (Finset.mem_Icc.mp hℓ).2
      rw [setIntegral_finset_sum_Icc _ _ fun _ _ => integrableOn_finset_sum_Icc _ _ fun _ _ => hcont_g _ _ _, Finset.mul_sum]
      refine Finset.sum_le_sum fun _ _ => ?_
      rw [setIntegral_finset_sum_Icc _ _ fun _ _ => hcont_g _ _ _]
      have hcℓ_Kk : K_k ≤ c_bfh ℓ T := hc_ge_Kk (by omega) hℓK
      have hterm : ∀ m ∈ Finset.range (⌊3 * c_bfh ℓ T⌋₊ + 1),
          ∫ V in Set.Icc (1 : ℝ) (B_k * MultiscaleBulk.Bulk.L_2 T),
            (2 * k) * Real.exp (2 * k * V) * (C_G * (L_delta δ) ^ (-(1 / 2 : ℝ)) *
              Real.exp (-((V - (-(4 * c_bfh ℓ T - (m : ℝ)))) ^ 2 / L_delta δ) + C'_G * (z_bfh ℓ T) ^ 2)) ≤
            (4 * k * C_G * δ ^ (-(k ^ 2))) * (Real.exp (-2 * k * c_bfh ℓ T) * Real.exp (C'_G * (z_bfh ℓ T) ^ 2)) := fun m hm => by
        have hm_le : (m : ℝ) ≤ 3 * c_bfh ℓ T := (Nat.cast_le.mpr (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm))).trans (Nat.floor_le (by linarith only [hcℓ_Kk, hKk100]))
        have hrew : ∀ V : ℝ, (2 * k) * Real.exp (2 * k * V) * (C_G * (L_delta δ) ^ (-(1 / 2 : ℝ)) *
              Real.exp (-((V - (-(4 * c_bfh ℓ T - (m : ℝ)))) ^ 2 / L_delta δ) + C'_G * (z_bfh ℓ T) ^ 2)) =
            (C_G * Real.exp (C'_G * (z_bfh ℓ T) ^ 2)) *
              ((2 * k) * Real.exp (2 * k * V) * ((L_delta δ) ^ (-(1 / 2 : ℝ)) * Real.exp (-((V - (-(4 * c_bfh ℓ T - (m : ℝ)))) ^ 2 / L_delta δ)))) := fun V => by
          rw [Real.exp_add]; ring
        simp_rw [hrew]; rw [MeasureTheory.integral_const_mul]
        have hg := gaussian_shifted_k_unweighted_integral_le (A := 1) (B := B_k * MultiscaleBulk.Bulk.L_2 T)
          (W := -(4 * c_bfh ℓ T - (m : ℝ))) hk0 hδ_pos hLδ_pos rfl
        refine (mul_le_mul_of_nonneg_left hg (by positivity)).trans ?_
        have hexp : Real.exp (2 * k * -(4 * c_bfh ℓ T - (m : ℝ))) ≤ Real.exp (-2 * k * c_bfh ℓ T) :=
          Real.exp_le_exp.mpr (by nlinarith only [hm_le, hk0])
        calc C_G * Real.exp (C'_G * (z_bfh ℓ T) ^ 2) * (4 * k * Real.exp (2 * k * -(4 * c_bfh ℓ T - (m : ℝ))) * δ ^ (-(k ^ 2)))
            = (4 * k * C_G * δ ^ (-(k ^ 2))) * (Real.exp (2 * k * -(4 * c_bfh ℓ T - (m : ℝ))) * Real.exp (C'_G * (z_bfh ℓ T) ^ 2)) := by ring
          _ ≤ (4 * k * C_G * δ ^ (-(k ^ 2))) * (Real.exp (-2 * k * c_bfh ℓ T) * Real.exp (C'_G * (z_bfh ℓ T) ^ 2)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hexp (Real.exp_pos _).le) (by positivity)
      refine (Finset.sum_le_sum hterm).trans ?_
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      have hcard : ((⌊3 * c_bfh ℓ T⌋₊ + 1 : ℕ) : ℝ) ≤ 4 * c_bfh ℓ T := by
        push_cast; linarith only [Nat.floor_le (by linarith only [hcℓ_Kk, hKk100] : 0 ≤ 3 * c_bfh ℓ T), hcℓ_Kk, hKk100]
      have hdec := exp_neg_kc_le_log_decay hk0 hcℓ_Kk
      calc ((⌊3 * c_bfh ℓ T⌋₊ + 1 : ℕ) : ℝ) * ((4 * k * C_G * δ ^ (-(k ^ 2))) * (Real.exp (-2 * k * c_bfh ℓ T) * Real.exp (C'_G * (z_bfh ℓ T) ^ 2)))
          = (4 * k * C_G * δ ^ (-(k ^ 2))) * ((((⌊3 * c_bfh ℓ T⌋₊ + 1 : ℕ) : ℝ) * Real.exp (-2 * k * c_bfh ℓ T)) * Real.exp (C'_G * (z_bfh ℓ T) ^ 2)) := by ring
        _ ≤ (4 * k * C_G * δ ^ (-(k ^ 2))) * ((4 * c_bfh ℓ T * Real.exp (-2 * k * c_bfh ℓ T)) * Real.exp (C'_G * (z_bfh ℓ T) ^ 2)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcard (Real.exp_pos _).le) (Real.exp_pos _).le) (by positivity)
        _ ≤ (4 * k * C_G * δ ^ (-(k ^ 2))) * (Real.exp (-c_bfh ℓ T / (2 * Real.log (c_bfh ℓ T))) * Real.exp (C'_G * (z_bfh ℓ T) ^ 2)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hdec (Real.exp_pos _).le) (by positivity)
        _ = (4 * k * C_G * δ ^ (-(k ^ 2))) * Real.exp (-c_bfh ℓ T / (2 * Real.log (c_bfh ℓ T)) + C'_G * (z_bfh ℓ T) ^ 2) := by rw [← Real.exp_add]
    refine (Finset.sum_le_sum hinner).trans ?_
    rw [← Finset.mul_sum]
    have hsum_le : ∑ ℓ ∈ Finset.Icc 2 K, ∑ _j ∈ Finset.Icc ℓ K, Real.exp (-c_bfh ℓ T / (2 * Real.log (c_bfh ℓ T)) + C'_G * (z_bfh ℓ T) ^ 2) ≤ M_G := by
      have hbd := hMG_bd hθ_pos hθ_10 hβ0_le_θ hT200 (fun _ => 1)
      simp only [Finset.sum_range_one, Nat.cast_zero, add_zero] at hbd
      have hsub : Finset.Icc 2 K ⊆ Finset.Icc 1 (LargeLambda.K_bfh θ T) := fun x hx => by
        simp only [Finset.mem_Icc] at hx ⊢; exact ⟨by omega, hx.2⟩
      have heq : (∑ ℓ ∈ Finset.Icc 1 (LargeLambda.K_bfh θ T), ∑ _j ∈ Finset.Icc ℓ K,
            Real.exp (-c_bfh ℓ T / (2 * Real.log (c_bfh ℓ T)) + C'_G * (z_bfh ℓ T) ^ 2)) =
          ∑ ℓ ∈ Finset.Icc 1 (LargeLambda.K_bfh θ T), ∑ _j ∈ Finset.Icc ℓ (LargeLambda.K_bfh θ T),
            Real.exp (-LargeLambda.c_bfh ℓ T / (2 * Real.log (LargeLambda.c_bfh ℓ T)) + C'_G * (LargeLambda.z_bfh ℓ T) ^ 2) := by
        simp only [c_bfh_bridge, z_bfh_bridge]; rfl
      exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le).trans (heq.le.trans hbd)
    exact (mul_le_mul_of_nonneg_left hsum_le (by positivity)).trans_eq (by ring)
  have hI67 : ∫ V in Set.Icc (1 : ℝ) (B_k * MultiscaleBulk.Bulk.L_2 T), f67 V ≤ (4 * k * C_34 * M_34) * δ ^ (-(k ^ 2)) := by
    dsimp only [f67]
    rw [setIntegral_finset_sum_Icc _ _ fun _ _ => integrableOn_finset_sum_Icc _ _ fun _ _ => integrableOn_finset_sum_Icc _ _ fun _ _ => hcont_g4 _ _ _ _ _]
    have hswap : ∀ ℓ ∈ Finset.Icc 1 K,
        ∫ V in Set.Icc (1 : ℝ) (B_k * MultiscaleBulk.Bulk.L_2 T),
          (∑ _j ∈ Finset.Icc ℓ K, ∑ m ∈ Finset.range (M_b ℓ), (2 * k) * Real.exp (2 * k * V) * (C_34 * (L_delta δ) ^ (-(1 / 2 : ℝ)) *
            Real.exp (-((V - (c_bfh ℓ T + (m : ℝ))) ^ 2 / L_delta δ) - 2 * k * (c_bfh ℓ T + (m : ℝ)) -
              (c_bfh ℓ T + (m : ℝ)) / (2 * Real.log (c_bfh ℓ T + (m : ℝ))) + C'_34 * (z_bfh ℓ T) ^ 2))) ≤
          (4 * k * C_34 * δ ^ (-(k ^ 2))) * ∑ _j ∈ Finset.Icc ℓ K, ∑ m ∈ Finset.range (M_b ℓ),
            Real.exp (-(c_bfh ℓ T + (m : ℝ)) / (2 * Real.log (c_bfh ℓ T + (m : ℝ))) + C'_34 * (z_bfh ℓ T) ^ 2) := fun ℓ _ => by
      rw [setIntegral_finset_sum_Icc _ _ fun _ _ => integrableOn_finset_sum_Icc _ _ fun _ _ => hcont_g4 _ _ _ _ _, Finset.mul_sum]
      refine Finset.sum_le_sum fun _ _ => ?_
      rw [setIntegral_finset_sum_Icc _ _ fun _ _ => hcont_g4 _ _ _ _ _, Finset.mul_sum]
      refine Finset.sum_le_sum fun m _ => ?_
      set W : ℝ := c_bfh ℓ T + (m : ℝ)
      have hrew : ∀ V : ℝ, (2 * k) * Real.exp (2 * k * V) * (C_34 * (L_delta δ) ^ (-(1 / 2 : ℝ)) *
            Real.exp (-((V - W) ^ 2 / L_delta δ) - 2 * k * W - W / (2 * Real.log W) + C'_34 * (z_bfh ℓ T) ^ 2)) =
          (C_34 * Real.exp (-W / (2 * Real.log W) + C'_34 * (z_bfh ℓ T) ^ 2)) *
            ((2 * k) * Real.exp (2 * k * V) * ((L_delta δ) ^ (-(1 / 2 : ℝ)) * Real.exp (-((V - W) ^ 2 / L_delta δ) - 2 * k * W))) := fun V => by
        have he : -((V - W) ^ 2 / L_delta δ) - 2 * k * W - W / (2 * Real.log W) + C'_34 * (z_bfh ℓ T) ^ 2 =
            (-((V - W) ^ 2 / L_delta δ) - 2 * k * W) + (-W / (2 * Real.log W) + C'_34 * (z_bfh ℓ T) ^ 2) := by ring
        rw [he, Real.exp_add]; ring
      simp_rw [hrew]; rw [MeasureTheory.integral_const_mul]
      exact (mul_le_mul_of_nonneg_left
        (gaussian_shifted_k_interval_integral_le (A := 1) (B := B_k * MultiscaleBulk.Bulk.L_2 T) (W := W) hk0 hδ_pos hLδ_pos rfl)
        (by positivity)).trans_eq (by ring)
    refine (Finset.sum_le_sum hswap).trans ?_
    rw [← Finset.mul_sum]
    have hbd := hM34_bd hθ_pos hθ_10 hβ0_le_θ hT200 M_b
    have heq : (∑ ℓ ∈ Finset.Icc 1 K, ∑ _j ∈ Finset.Icc ℓ K, ∑ m ∈ Finset.range (M_b ℓ),
          Real.exp (-(c_bfh ℓ T + (m : ℝ)) / (2 * Real.log (c_bfh ℓ T + (m : ℝ))) + C'_34 * (z_bfh ℓ T) ^ 2)) =
        ∑ ℓ ∈ Finset.Icc 1 (LargeLambda.K_bfh θ T), ∑ _j ∈ Finset.Icc ℓ (LargeLambda.K_bfh θ T), ∑ m ∈ Finset.range (M_b ℓ),
          Real.exp (-(LargeLambda.c_bfh ℓ T + (m : ℝ)) / (2 * Real.log (LargeLambda.c_bfh ℓ T + (m : ℝ))) + C'_34 * (LargeLambda.z_bfh ℓ T) ^ 2) := by
      simp only [c_bfh_bridge, z_bfh_bridge]; rfl
    rw [heq]
    exact (mul_le_mul_of_nonneg_left hbd (by positivity)).trans_eq (by ring)
  have hfinal := hmono_int.trans (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add hI1 hI2) hI3) hI4) hI5) hI67)
  dsimp only [C_R2]; linarith only [hfinal]

/-! ## 3. Concrete Non-Vacuity Witness -/

/-- Concrete non-vacuity witness for `OptLambdaRange2`:
instantiates `opt_lambda_range2_integral_disc` at `α_H = 2, A_H = 1, D_H = 1, k = 1, B_k = 60`. -/
example : ∃ C_R2 T₀ : ℝ, 0 < C_R2 ∧ Real.exp (Real.exp (Real.exp (Real.exp 3))) ≤ T₀ := by
  obtain ⟨C_R2, T₀, hC, hT, _⟩ := opt_lambda_range2_integral_disc (α_H := 2) (A_H := 1) (D_H := 1)
    (k := 1) (B_k := 60) one_lt_two le_rfl one_pos zero_le_one one_pos (by norm_num) (by norm_num)
  exact ⟨C_R2, T₀, hC, hT⟩

end

end MultiscaleBulk.OptB2Closure
