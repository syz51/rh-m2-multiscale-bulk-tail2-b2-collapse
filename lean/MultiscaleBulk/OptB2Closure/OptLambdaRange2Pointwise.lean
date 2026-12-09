/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import MultiscaleBulk.OptB2Closure.OptLambdaRange2BadInc

/-!
# Paper B2-5 v2.0.0 — General-`k` Range-2 Pointwise 6-Block Domination (`OptLambdaRange2Pointwise`)

100% pure-Mathlib (`Bucket B = 0`, zero `sorry`, standard axioms only) pointwise domination of
`P_disc_sub T S {t | V < W_delta δ t}` for `V ∈ (0, B_k * L_2 T]` by the six integrable Gaussian
blocks (`max|S_1|`, `G_K`, `G_{ℓ-1} ∩ A_ℓᶜ`, `bfhUpperEv 1`, `bfhUpperEv ℓ`, and Seam (b) `Prop. 3.4`),
keeping `OptLambdaRange2.lean` strictly modular (`<= 700` lines).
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
open MicroWindow.Main (S_ell_j_bridge)

namespace MultiscaleBulk.OptB2Closure

noncomputable section

private lemma K_bfh_le_mono_pt {θ₁ θ₂ T : ℝ} (hθ₁ : 0 < θ₁) (hθ : θ₁ ≤ θ₂) (hL2 : 0 < MicroWindow.SeamC.L_2 T) :
    K_bfh θ₁ T ≤ K_bfh θ₂ T := by
  unfold K_bfh
  have hlog : 0 < Real.log (101 / 100 : ℝ) := Real.log_pos (by norm_num)
  have hdiv : Real.log (θ₁ / beta0 T) / Real.log (101 / 100) ≤ Real.log (θ₂ / beta0 T) / Real.log (101 / 100) :=
    div_le_div_of_nonneg_right (Real.log_le_log (div_pos hθ₁ (beta0_pos hL2))
      (div_le_div_of_nonneg_right hθ (beta0_pos hL2).le)) hlog.le
  exact Nat.add_le_add_right (Nat.floor_mono hdiv) 1

/-- **Pointwise 6-Block Range-2 Domination (`opt_range2_pointwise_dom`):**
For any `V ∈ (0, B_k * L_2 T]` and `T ≥ max (exp(exp(exp 200))) ...`, dominates
`P_disc_sub T S {t | V < W_delta δ t}` by the sum of the 6 explicit Gaussian terms feeding
`opt_lambda_range2_integral_disc`. -/
lemma opt_range2_pointwise_dom {α_H k B_k B_tail C_0 C_0_raw θ C_G C'_G C_B C'_B C_34 C'_34 T δ V : ℝ}
    {S : Set ℂ}
    (hRH : RiemannHypothesis)
    (hα1 : 1 < α_H) (hα2 : α_H ≤ 2) (hk0 : 0 < k) (hk_le : k ≤ (α_H / (α_H - 1)) / 2)
    (hBk : 1 ≤ B_k) (hC0_ge1 : 1 ≤ C_0) (hC0_raw : C_0_raw ≤ C_0)
    (hθ_pos : 0 < θ) (hθ_10 : θ ≤ 1 / 10)
    (hCG : 0 < C_G) (hCB : 0 < C_B) (hC34 : 0 < C_34)
    (hT200 : Real.exp (Real.exp (Real.exp 200)) ≤ T) (hL2_1000 : 1000 ≤ MicroWindow.SeamC.L_2 T)
    (hLδ_pos : 0 < L_delta δ) (hV0 : 0 < V) (hVB : V ≤ B_k * MicroWindow.SeamC.L_2 T)
    (hc_100 : ∀ {ℓ : ℕ}, 1 ≤ ℓ → ℓ ≤ K_bfh θ T → 100 ≤ c_bfh ℓ T)
    (hS1 : P_disc T {t | ∃ m ∈ Finset.Icc 1 (LargeLambda.K_bfh (1 / 10) T),
        C_0_raw * MicroWindow.SeamC.L_2 T < |LargeLambda.S_ell_j 1 m T δ t|} ≤
      Real.exp (-2 * (B_tail + 3) * MicroWindow.SeamC.L_2 T))
    (hG : ∀ {ℓ j : ℕ} {u : ℝ}, 1 ≤ ℓ → ℓ ≤ j → j ≤ K_bfh θ T →
      (2 ≤ ℓ → L_ell' V ℓ T ≤ u ∧ u ≤ U_ell' V ℓ T) →
      (ℓ = 1 → |u| ≤ (B_k + C_0 + 2) * MicroWindow.SeamC.L_2 T) →
      P_disc T (G_ell_j V T δ ℓ j u) ≤
        C_G * (L_delta δ) ^ (-(1 / 2 : ℝ)) * Real.exp (-(u ^ 2 / L_delta δ) + C'_G * (z_bfh ℓ T) ^ 2))
    (hB : ∀ {ℓ j : ℕ} {u : ℝ}, 2 ≤ ℓ → ℓ ≤ j → j ≤ K_bfh θ T →
      (2 ≤ ℓ - 1 → L_ell' V (ℓ - 1) T ≤ u ∧ u ≤ U_ell' V (ℓ - 1) T) →
      (ℓ - 1 = 1 → |u| ≤ (B_k + C_0 + 2) * MicroWindow.SeamC.L_2 T) →
      P_disc T (G_ell_j V T δ (ℓ - 1) j u ∩ {t | 2 * c_bfh ℓ T < |S_ell_j ℓ j T δ t - S_ell_j (ℓ - 1) j T δ t|}) ≤
        C_B * (L_delta δ) ^ (-(1 / 2 : ℝ)) *
          Real.exp (-(u ^ 2 / L_delta δ) - (20 * k + 20) * c_bfh ℓ T + C'_B * (z_bfh (ℓ - 1) T) ^ 2))
    (h34 : ∀ {ℓ j : ℕ} {u : ℝ}, 1 ≤ ℓ → ℓ ≤ j → j ≤ K_bfh θ T →
      (2 ≤ ℓ → L_ell' V ℓ T ≤ u ∧ u ≤ L_ell V ℓ T) →
      (ℓ = 1 → -C_0 * MicroWindow.SeamC.L_2 T ≤ u ∧ u ≤ L_ell V 1 T) →
      P_disc_sub T S ({t | V < W_delta δ t} ∩ G_ell_j V T δ ℓ j u) ≤
        C_34 * (Real.sqrt (L_delta δ))⁻¹ *
          Real.exp (-(u ^ 2 / L_delta δ) - (α_H / (α_H - 1)) * (V - u) -
            (α_H / (α_H - 1)) * (V - u) / (2 * Real.log (V - u)) + C'_34 * (z_bfh ℓ T) ^ 2)) :
    let K := K_bfh θ T
    let M_b : ℕ → ℕ := fun ℓ => if ℓ = 1 then ⌊(B_k + C_0) * MicroWindow.SeamC.L_2 T⌋₊ + 1 else ⌊4 * c_bfh ℓ T⌋₊ + 1
    P_disc_sub T S {t | V < W_delta δ t} ≤
      Real.exp (-2 * (B_tail + 3) * MicroWindow.SeamC.L_2 T) +
      (∑ m ∈ Finset.range (⌊2 * c_bfh K T⌋₊ + 1),
        C_G * (L_delta δ) ^ (-(1 / 2 : ℝ)) *
          Real.exp (-((V - ((m : ℝ) - c_bfh K T)) ^ 2 / L_delta δ) + C'_G * (z_bfh K T) ^ 2)) +
      (∑ ℓ ∈ Finset.Icc 2 K, ∑ _j ∈ Finset.Icc ℓ K, ∑ m ∈ Finset.range (⌊2 * c_bfh (ℓ - 1) T⌋₊ + 1),
        C_B * (L_delta δ) ^ (-(1 / 2 : ℝ)) *
          Real.exp (-((V - ((m : ℝ) - c_bfh (ℓ - 1) T)) ^ 2 / L_delta δ) - (20 * k + 20) * c_bfh ℓ T +
            C'_B * (z_bfh (ℓ - 1) T) ^ 2)) +
      (∑ _j ∈ Finset.Icc 1 K, ∑ m ∈ Finset.range (⌊C_0 * MicroWindow.SeamC.L_2 T⌋₊ + 1),
        C_G * (L_delta δ) ^ (-(1 / 2 : ℝ)) *
          Real.exp (-((V - (-(c_bfh 1 T + 1 + (m : ℝ)))) ^ 2 / L_delta δ) + C'_G * (z_bfh 1 T) ^ 2)) +
      (∑ ℓ ∈ Finset.Icc 2 K, ∑ _j ∈ Finset.Icc ℓ K, ∑ m ∈ Finset.range (⌊3 * c_bfh ℓ T⌋₊ + 1),
        C_G * (L_delta δ) ^ (-(1 / 2 : ℝ)) *
          Real.exp (-((V - (-(4 * c_bfh ℓ T - (m : ℝ)))) ^ 2 / L_delta δ) + C'_G * (z_bfh ℓ T) ^ 2)) +
      (∑ ℓ ∈ Finset.Icc 1 K, ∑ _j ∈ Finset.Icc ℓ K, ∑ m ∈ Finset.range (M_b ℓ),
        C_34 * (L_delta δ) ^ (-(1 / 2 : ℝ)) *
          Real.exp (-((V - (c_bfh ℓ T + (m : ℝ))) ^ 2 / L_delta δ) - 2 * k * (c_bfh ℓ T + (m : ℝ)) -
            (c_bfh ℓ T + (m : ℝ)) / (2 * Real.log (c_bfh ℓ T + (m : ℝ))) + C'_34 * (z_bfh ℓ T) ^ 2)) := by
  intro K M_b
  have _ := hRH; have _ := hk0; have _ := hCB
  set κ_H : ℝ := α_H / (α_H - 1)
  have hκ_ge2 : 2 ≤ κ_H := by dsimp only [κ_H]; rw [le_div_iff₀ (by linarith only [hα1])]; linarith only [hα2]
  have hL2_pos : 0 < MicroWindow.SeamC.L_2 T := by linarith only [hL2_1000]
  have hK1 : 1 ≤ K := by dsimp only [K]; unfold K_bfh; omega
  have hpart := opt_range2_set_partition (B_k := B_k) (C_0 := C_0) (V := V) (T := T) (δ := δ) (θ := θ) hT200 hV0.le hVB
  have hPsub := P_disc_sub_mono T S hpart
  have hp1 : P_disc_sub T S {t | ∃ m ∈ Finset.Icc 1 K, C_0 * MicroWindow.SeamC.L_2 T < |S_ell_j 1 m T δ t|} ≤
      Real.exp (-2 * (B_tail + 3) * MicroWindow.SeamC.L_2 T) := by
    refine (P_disc_sub_le_P_disc T S _).trans ((P_disc_mono T fun t ht => ?_).trans hS1)
    obtain ⟨m, hm, hgt⟩ := ht
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
    have hmK : m ≤ LargeLambda.K_bfh (1 / 10) T := (Finset.mem_Icc.mp hm).2.trans (K_bfh_le_mono_pt hθ_pos hθ_10 hL2_pos)
    refine ⟨m, Finset.mem_Icc.mpr ⟨hm1, hmK⟩, ?_⟩
    rw [S_ell_j_bridge le_rfl hm1 hT200]
    exact (mul_le_mul_of_nonneg_right hC0_raw hL2_pos.le).trans_lt hgt
  have hp2 : P_disc_sub T S (⋃ m ∈ Finset.range (⌊2 * c_bfh K T⌋₊ + 1), G_ell_j V T δ K K (U_ell V K T - (m : ℝ))) ≤
      ∑ m ∈ Finset.range (⌊2 * c_bfh K T⌋₊ + 1), C_G * (L_delta δ) ^ (-(1 / 2 : ℝ)) *
        Real.exp (-((V - ((m : ℝ) - c_bfh K T)) ^ 2 / L_delta δ) + C'_G * (z_bfh K T) ^ 2) := by
    refine (P_disc_sub_biUnion_le _ T S _).trans (Finset.sum_le_sum fun m hm => (P_disc_sub_le_P_disc T S _).trans ?_)
    have hcK : 100 ≤ c_bfh K T := hc_100 hK1 le_rfl
    have hm_le : (m : ℝ) ≤ 2 * c_bfh K T := (Nat.cast_le.mpr (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm))).trans (Nat.floor_le (by linarith only [hcK]))
    have hu_eq : U_ell V K T - (m : ℝ) = V - ((m : ℝ) - c_bfh K T) := by unfold U_ell; ring
    have hbd := hG (u := U_ell V K T - (m : ℝ)) hK1 le_rfl le_rfl
      (fun _ => ⟨by unfold L_ell' U_ell; linarith only [hm_le, hcK], by unfold U_ell' U_ell; linarith only [Nat.cast_nonneg (α := ℝ) m, hcK]⟩)
      (fun hKeq1 => by
        have hc1 : c_bfh K T ≤ MicroWindow.SeamC.L_2 T := by
          rw [hKeq1, c_bfh_one hL2_pos]; conv_rhs => rw [← Real.rpow_one (MicroWindow.SeamC.L_2 T)]
          exact Real.rpow_le_rpow_of_exponent_le (by linarith only [hL2_1000]) (by norm_num)
        unfold U_ell; exact abs_le.mpr ⟨by nlinarith only [hV0, hm_le, hc1, hBk, hC0_ge1, hL2_pos], by nlinarith only [hVB, hc1, hC0_ge1, hL2_pos, Nat.cast_nonneg (α := ℝ) m]⟩)
    exact hbd.trans_eq (by rw [hu_eq])
  have hp3 : P_disc_sub T S (⋃ ℓ ∈ Finset.Icc 2 K, ⋃ j ∈ Finset.Icc ℓ K, ⋃ m ∈ Finset.range (⌊2 * c_bfh (ℓ - 1) T⌋₊ + 1),
        G_ell_j V T δ (ℓ - 1) j (U_ell V (ℓ - 1) T - (m : ℝ)) ∩ {t | 2 * c_bfh ℓ T < |S_ell_j ℓ j T δ t - S_ell_j (ℓ - 1) j T δ t|}) ≤
      ∑ ℓ ∈ Finset.Icc 2 K, ∑ _j ∈ Finset.Icc ℓ K, ∑ m ∈ Finset.range (⌊2 * c_bfh (ℓ - 1) T⌋₊ + 1),
        C_B * (L_delta δ) ^ (-(1 / 2 : ℝ)) * Real.exp (-((V - ((m : ℝ) - c_bfh (ℓ - 1) T)) ^ 2 / L_delta δ) - (20 * k + 20) * c_bfh ℓ T + C'_B * (z_bfh (ℓ - 1) T) ^ 2) := by
    refine (P_disc_sub_biUnion_le _ T S _).trans (Finset.sum_le_sum fun ℓ hℓ =>
      (P_disc_sub_biUnion_le _ T S _).trans (Finset.sum_le_sum fun j hj =>
        (P_disc_sub_biUnion_le _ T S _).trans (Finset.sum_le_sum fun m hm => (P_disc_sub_le_P_disc T S _).trans ?_)))
    have hℓ2 : 2 ≤ ℓ := (Finset.mem_Icc.mp hℓ).1
    have hℓj : ℓ ≤ j := (Finset.mem_Icc.mp hj).1
    have hjK : j ≤ K := (Finset.mem_Icc.mp hj).2
    have hcm_ge : 100 ≤ c_bfh (ℓ - 1) T := hc_100 (by omega) (by omega)
    have hm_le : (m : ℝ) ≤ 2 * c_bfh (ℓ - 1) T := (Nat.cast_le.mpr (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm))).trans (Nat.floor_le (by linarith only [hcm_ge]))
    have hu_eq : U_ell V (ℓ - 1) T - (m : ℝ) = V - ((m : ℝ) - c_bfh (ℓ - 1) T) := by unfold U_ell; ring
    have hbd := hB (u := U_ell V (ℓ - 1) T - (m : ℝ)) hℓ2 hℓj hjK
      (fun _ => ⟨by unfold L_ell' U_ell; linarith only [hm_le, hcm_ge], by unfold U_ell' U_ell; linarith only [Nat.cast_nonneg (α := ℝ) m, hcm_ge]⟩)
      (fun hm1 => by
        have hc1 : c_bfh (ℓ - 1) T ≤ MicroWindow.SeamC.L_2 T := by
          rw [hm1, c_bfh_one hL2_pos]; conv_rhs => rw [← Real.rpow_one (MicroWindow.SeamC.L_2 T)]
          exact Real.rpow_le_rpow_of_exponent_le (by linarith only [hL2_1000]) (by norm_num)
        unfold U_ell; exact abs_le.mpr ⟨by nlinarith only [hV0, hm_le, hc1, hBk, hC0_ge1, hL2_pos], by nlinarith only [hVB, hc1, hC0_ge1, hL2_pos, Nat.cast_nonneg (α := ℝ) m]⟩)
    exact hbd.trans_eq (by rw [hu_eq])
  have hp4 : P_disc_sub T S (⋃ j ∈ Finset.Icc 1 K, ⋃ m ∈ Finset.range (⌊C_0 * MicroWindow.SeamC.L_2 T⌋₊ + 1),
        if U_ell V 1 T + 1 + (m : ℝ) ≤ C_0 * MicroWindow.SeamC.L_2 T + 1 then G_ell_j V T δ 1 j (U_ell V 1 T + 1 + (m : ℝ)) else ∅) ≤
      ∑ _j ∈ Finset.Icc 1 K, ∑ m ∈ Finset.range (⌊C_0 * MicroWindow.SeamC.L_2 T⌋₊ + 1),
        C_G * (L_delta δ) ^ (-(1 / 2 : ℝ)) * Real.exp (-((V - (-(c_bfh 1 T + 1 + (m : ℝ)))) ^ 2 / L_delta δ) + C'_G * (z_bfh 1 T) ^ 2) := by
    refine (P_disc_sub_biUnion_le _ T S _).trans (Finset.sum_le_sum fun j hj =>
      (P_disc_sub_biUnion_le _ T S _).trans (Finset.sum_le_sum fun m _ => ?_))
    split_ifs with hcond
    · refine (P_disc_sub_le_P_disc T S _).trans ?_
      have hu_eq : U_ell V 1 T + 1 + (m : ℝ) = V - (-(c_bfh 1 T + 1 + (m : ℝ))) := by unfold U_ell; ring
      have hc1 : 100 ≤ c_bfh 1 T := hc_100 le_rfl hK1
      have hbd := hG (u := U_ell V 1 T + 1 + (m : ℝ)) le_rfl (Finset.mem_Icc.mp hj).1 (Finset.mem_Icc.mp hj).2
        (fun h => by omega) (fun _ => abs_le.mpr ⟨by unfold U_ell; nlinarith only [hV0, hc1, Nat.cast_nonneg (α := ℝ) m, hBk, hC0_ge1, hL2_pos],
          by nlinarith only [hcond, hBk, hL2_1000]⟩)
      exact hbd.trans_eq (by rw [hu_eq])
    · have h0 : P_disc_sub T S ∅ = 0 := by unfold P_disc_sub; simp
      rw [h0]; positivity
  have hp5 : P_disc_sub T S (⋃ ℓ ∈ Finset.Icc 2 K, ⋃ j ∈ Finset.Icc ℓ K, ⋃ m ∈ Finset.range (⌊3 * c_bfh ℓ T⌋₊ + 1),
        G_ell_j V T δ ℓ j (U_ell' V ℓ T - (m : ℝ))) ≤
      ∑ ℓ ∈ Finset.Icc 2 K, ∑ _j ∈ Finset.Icc ℓ K, ∑ m ∈ Finset.range (⌊3 * c_bfh ℓ T⌋₊ + 1),
        C_G * (L_delta δ) ^ (-(1 / 2 : ℝ)) * Real.exp (-((V - (-(4 * c_bfh ℓ T - (m : ℝ)))) ^ 2 / L_delta δ) + C'_G * (z_bfh ℓ T) ^ 2) := by
    refine (P_disc_sub_biUnion_le _ T S _).trans (Finset.sum_le_sum fun ℓ hℓ =>
      (P_disc_sub_biUnion_le _ T S _).trans (Finset.sum_le_sum fun j hj =>
        (P_disc_sub_biUnion_le _ T S _).trans (Finset.sum_le_sum fun m hm => (P_disc_sub_le_P_disc T S _).trans ?_)))
    have hℓ2 : 2 ≤ ℓ := (Finset.mem_Icc.mp hℓ).1
    have hcℓ_ge : 100 ≤ c_bfh ℓ T := hc_100 (by omega) (Finset.mem_Icc.mp hℓ).2
    have hm_le : (m : ℝ) ≤ 3 * c_bfh ℓ T := (Nat.cast_le.mpr (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm))).trans (Nat.floor_le (by linarith only [hcℓ_ge]))
    have hu_eq : U_ell' V ℓ T - (m : ℝ) = V - (-(4 * c_bfh ℓ T - (m : ℝ))) := by unfold U_ell'; ring
    have hbd := hG (u := U_ell' V ℓ T - (m : ℝ)) (by omega) (Finset.mem_Icc.mp hj).1 (Finset.mem_Icc.mp hj).2
      (fun _ => ⟨by unfold L_ell' U_ell'; linarith only [hm_le, hcℓ_ge], by unfold U_ell'; linarith only [Nat.cast_nonneg (α := ℝ) m]⟩) (fun h => by omega)
    exact hbd.trans_eq (by rw [hu_eq])
  have hsqrt_eq : (Real.sqrt (L_delta δ))⁻¹ = (L_delta δ) ^ (-(1 / 2 : ℝ)) := by
    rw [Real.sqrt_eq_rpow, Real.rpow_neg hLδ_pos.le]
  have hp6 : P_disc_sub T S (⋃ j ∈ Finset.Icc 1 K, ⋃ m ∈ Finset.range (⌊(B_k + C_0) * MicroWindow.SeamC.L_2 T⌋₊ + 1),
        if -C_0 * MicroWindow.SeamC.L_2 T ≤ L_ell V 1 T - (m : ℝ) then {t | V < W_delta δ t} ∩ G_ell_j V T δ 1 j (L_ell V 1 T - (m : ℝ)) else ∅) ≤
      ∑ _j ∈ Finset.Icc 1 K, ∑ m ∈ Finset.range (M_b 1), C_34 * (L_delta δ) ^ (-(1 / 2 : ℝ)) *
        Real.exp (-((V - (c_bfh 1 T + (m : ℝ))) ^ 2 / L_delta δ) - 2 * k * (c_bfh 1 T + (m : ℝ)) -
          (c_bfh 1 T + (m : ℝ)) / (2 * Real.log (c_bfh 1 T + (m : ℝ))) + C'_34 * (z_bfh 1 T) ^ 2) := by
    refine (P_disc_sub_biUnion_le _ T S _).trans (Finset.sum_le_sum fun j hj =>
      (P_disc_sub_biUnion_le _ T S _).trans (Finset.sum_le_sum fun m _ => ?_))
    split_ifs with hcond
    · have hbd := h34 (u := L_ell V 1 T - (m : ℝ)) le_rfl (Finset.mem_Icc.mp hj).1 (Finset.mem_Icc.mp hj).2
        (fun h => by omega) (fun _ => ⟨hcond, by linarith only [Nat.cast_nonneg (α := ℝ) m]⟩)
      rw [hsqrt_eq] at hbd
      have hu_eq : L_ell V 1 T - (m : ℝ) = V - (c_bfh 1 T + (m : ℝ)) := by unfold L_ell; ring
      have hW_eq : V - (L_ell V 1 T - (m : ℝ)) = c_bfh 1 T + (m : ℝ) := by rw [hu_eq]; ring
      have hW_ge : 100 ≤ c_bfh 1 T + (m : ℝ) := by linarith only [hc_100 le_rfl hK1, Nat.cast_nonneg (α := ℝ) m]
      have hlogW : 0 < Real.log (c_bfh 1 T + (m : ℝ)) := Real.log_pos (by linarith only [hW_ge])
      rw [hW_eq, hu_eq] at hbd
      rw [hu_eq]
      refine hbd.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity))
      have h1 : 2 * k * (c_bfh 1 T + (m : ℝ)) ≤ κ_H * (c_bfh 1 T + (m : ℝ)) := mul_le_mul_of_nonneg_right (by linarith only [hk_le]) (by linarith only [hW_ge])
      have h2 : (c_bfh 1 T + (m : ℝ)) / (2 * Real.log (c_bfh 1 T + (m : ℝ))) ≤ κ_H * (c_bfh 1 T + (m : ℝ)) / (2 * Real.log (c_bfh 1 T + (m : ℝ))) :=
        div_le_div_of_nonneg_right (by nlinarith only [hκ_ge2, hW_ge]) (by positivity)
      dsimp only [κ_H] at h1 h2; linarith only [h1, h2]
    · have h0 : P_disc_sub T S ∅ = 0 := by unfold P_disc_sub; simp
      rw [h0]; positivity
  have hp7 : P_disc_sub T S (⋃ ℓ ∈ Finset.Icc 2 K, ⋃ j ∈ Finset.Icc ℓ K, ⋃ m ∈ Finset.range (⌊4 * c_bfh ℓ T⌋₊ + 1),
        {t | V < W_delta δ t} ∩ G_ell_j V T δ ℓ j (L_ell V ℓ T - (m : ℝ))) ≤
      ∑ ℓ ∈ Finset.Icc 2 K, ∑ _j ∈ Finset.Icc ℓ K, ∑ m ∈ Finset.range (M_b ℓ), C_34 * (L_delta δ) ^ (-(1 / 2 : ℝ)) *
        Real.exp (-((V - (c_bfh ℓ T + (m : ℝ))) ^ 2 / L_delta δ) - 2 * k * (c_bfh ℓ T + (m : ℝ)) -
          (c_bfh ℓ T + (m : ℝ)) / (2 * Real.log (c_bfh ℓ T + (m : ℝ))) + C'_34 * (z_bfh ℓ T) ^ 2) := by
    refine (P_disc_sub_biUnion_le _ T S _).trans (Finset.sum_le_sum fun ℓ hℓ =>
      (P_disc_sub_biUnion_le _ T S _).trans (Finset.sum_le_sum fun j hj => by
        have hℓ2 : 2 ≤ ℓ := (Finset.mem_Icc.mp hℓ).1
        have hMb : M_b ℓ = ⌊4 * c_bfh ℓ T⌋₊ + 1 := by simp only [M_b, show ℓ ≠ 1 by omega, ↓reduceIte]
        rw [hMb]
        refine (P_disc_sub_biUnion_le _ T S _).trans (Finset.sum_le_sum fun m hm => ?_)
        have hcℓ_ge : 100 ≤ c_bfh ℓ T := hc_100 (by omega) (Finset.mem_Icc.mp hℓ).2
        have hm_le : (m : ℝ) ≤ 4 * c_bfh ℓ T := (Nat.cast_le.mpr (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm))).trans (Nat.floor_le (by linarith only [hcℓ_ge]))
        have hbd := h34 (u := L_ell V ℓ T - (m : ℝ)) (by omega) (Finset.mem_Icc.mp hj).1 (Finset.mem_Icc.mp hj).2
          (fun _ => ⟨by unfold L_ell' L_ell; linarith only [hm_le], by unfold L_ell; linarith only [Nat.cast_nonneg (α := ℝ) m]⟩) (fun h => by omega)
        rw [hsqrt_eq] at hbd
        have hu_eq : L_ell V ℓ T - (m : ℝ) = V - (c_bfh ℓ T + (m : ℝ)) := by unfold L_ell; ring
        have hW_eq : V - (L_ell V ℓ T - (m : ℝ)) = c_bfh ℓ T + (m : ℝ) := by rw [hu_eq]; ring
        have hW_ge : 100 ≤ c_bfh ℓ T + (m : ℝ) := by linarith only [hcℓ_ge, Nat.cast_nonneg (α := ℝ) m]
        have hlogW : 0 < Real.log (c_bfh ℓ T + (m : ℝ)) := Real.log_pos (by linarith only [hW_ge])
        rw [hW_eq, hu_eq] at hbd
        rw [hu_eq]
        refine hbd.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity))
        have h1 : 2 * k * (c_bfh ℓ T + (m : ℝ)) ≤ κ_H * (c_bfh ℓ T + (m : ℝ)) := mul_le_mul_of_nonneg_right (by linarith only [hk_le]) (by linarith only [hW_ge])
        have h2 : (c_bfh ℓ T + (m : ℝ)) / (2 * Real.log (c_bfh ℓ T + (m : ℝ))) ≤ κ_H * (c_bfh ℓ T + (m : ℝ)) / (2 * Real.log (c_bfh ℓ T + (m : ℝ))) :=
          div_le_div_of_nonneg_right (by nlinarith only [hκ_ge2, hW_ge]) (by positivity)
        dsimp only [κ_H] at h1 h2; linarith only [h1, h2]))
  have hIcc_split : Finset.Icc 1 K = insert 1 (Finset.Icc 2 K) := by ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hsum_split :
      (∑ ℓ ∈ Finset.Icc 1 K, ∑ _j ∈ Finset.Icc ℓ K, ∑ m ∈ Finset.range (M_b ℓ),
        C_34 * (L_delta δ) ^ (-(1 / 2 : ℝ)) *
          Real.exp (-((V - (c_bfh ℓ T + (m : ℝ))) ^ 2 / L_delta δ) - 2 * k * (c_bfh ℓ T + (m : ℝ)) -
            (c_bfh ℓ T + (m : ℝ)) / (2 * Real.log (c_bfh ℓ T + (m : ℝ))) + C'_34 * (z_bfh ℓ T) ^ 2)) =
      (∑ _j ∈ Finset.Icc 1 K, ∑ m ∈ Finset.range (M_b 1),
        C_34 * (L_delta δ) ^ (-(1 / 2 : ℝ)) *
          Real.exp (-((V - (c_bfh 1 T + (m : ℝ))) ^ 2 / L_delta δ) - 2 * k * (c_bfh 1 T + (m : ℝ)) -
            (c_bfh 1 T + (m : ℝ)) / (2 * Real.log (c_bfh 1 T + (m : ℝ))) + C'_34 * (z_bfh 1 T) ^ 2)) +
      (∑ ℓ ∈ Finset.Icc 2 K, ∑ _j ∈ Finset.Icc ℓ K, ∑ m ∈ Finset.range (M_b ℓ),
        C_34 * (L_delta δ) ^ (-(1 / 2 : ℝ)) *
          Real.exp (-((V - (c_bfh ℓ T + (m : ℝ))) ^ 2 / L_delta δ) - 2 * k * (c_bfh ℓ T + (m : ℝ)) -
            (c_bfh ℓ T + (m : ℝ)) / (2 * Real.log (c_bfh ℓ T + (m : ℝ))) + C'_34 * (z_bfh ℓ T) ^ 2)) := by
    conv_lhs => rw [hIcc_split, Finset.sum_insert (by simp)]
  have htot := hPsub.trans ((P_disc_sub_union_le T S _ _).trans (add_le_add
    ((P_disc_sub_union_le T S _ _).trans (add_le_add
      ((P_disc_sub_union_le T S _ _).trans (add_le_add
        ((P_disc_sub_union_le T S _ _).trans (add_le_add
          ((P_disc_sub_union_le T S _ _).trans (add_le_add
            ((P_disc_sub_union_le T S _ _).trans (add_le_add hp1 hp2)) hp3)) hp4)) hp5)) hp6)) hp7))
  rw [hsum_split]; exact htot.trans_eq (by ring)

/-- Concrete non-vacuity witness for `OptLambdaRange2Pointwise`: `K_bfh` monotonicity at `θ = 1/20 ≤ 1/10`. -/
example : K_bfh (1 / 20) (Real.exp (Real.exp 100)) ≤ K_bfh (1 / 10) (Real.exp (Real.exp 100)) := by
  have hL2 : 0 < MicroWindow.SeamC.L_2 (Real.exp (Real.exp 100)) := by
    unfold MicroWindow.SeamC.L_2; rw [Real.log_exp, Real.log_exp]; norm_num
  exact K_bfh_le_mono_pt (by norm_num) (by norm_num) hL2

end
end MultiscaleBulk.OptB2Closure
