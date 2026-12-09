/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import MultiscaleBulk.OptB2Closure.OptLambdaSeamAB
import MicroWindow.Main.BridgeDefs

/-!
# Paper B2-5 v2.0.0 — General-`k` Range-2 Partition & Zero-Floor Gaussian Helpers (`OptLambdaRange2Aux`)

Modular helper shard for `OptLambdaRange2` providing:
1. `gaussian_shifted_k_interval_integral_le`: general-`k > 0` shifted Gaussian integral bound
   `∫ V in Set.Icc A B, (2 k) e^{2 k V} L_δ^{-1/2} exp(-(V - W)²/L_δ - 2 k W) ≤ 4 k δ^{-k²}`.
2. `opt_range2_set_partition`: general-`B_k` tight fixed-`W` set partition of `{t | V < W_delta δ t}`
   into `max |S_1|`, binned `G_K`, binned `bfhUpperEv 1`, binned `bfhUpperEv ℓ`, binned `G_{ℓ-1} ∩ A_ℓᶜ`,
   and binned Seam (b) lower-barrier events — every bin directly in `SeamAB.G_ell_j` with `W` independent of `V`.
3. `opt_range2_G_ell_j_prob_le`: zero-floor pure-Gaussian bound via `prop32_G_ell_j_both` and
   `seam_b_sigma_to_Ldelta` (bad-increment bound `opt_range2_bad_inc_prob_le` lives in `OptLambdaRange2BadInc`).
-/

set_option autoImplicit false

open scoped BigOperators Classical
open Complex Real Finset MeasureTheory Set Filter
open MultiscaleBulk.Bulk
open HardGapBarrier1
open MicroWindow
open MicroWindow.SeamC
  (W_delta L_delta P_disc E_disc c_prime c_primeSq Z_lam Z_lam_nonneg beta0
   primeIoc primeIoc_prime P_disc_mono)
open MicroWindow.SeamAB
open MicroWindow.Main

namespace MultiscaleBulk.OptB2Closure

noncomputable section

/-! ## 1. General-`k > 0` Shifted Gaussian Integral & Sum Helpers -/

lemma gaussian_shifted_k_interval_integral_le {k A B Lδ δ W : ℝ}
    (hk : 0 < k) (hδ : 0 < δ) (hLδ_pos : 0 < Lδ) (hLδ_eq : Lδ = L_delta δ) :
    ∫ V in Set.Icc A B,
        (2 * k) * Real.exp (2 * k * V) *
          (Lδ ^ (-(1 / 2 : ℝ)) * Real.exp (-((V - W) ^ 2 / Lδ) - 2 * k * W)) ≤
      4 * k * δ ^ (-(k ^ 2)) := by
  have hexp_Lδk : Real.exp (k ^ 2 * Lδ) = δ ^ (-(k ^ 2)) := by
    rw [hLδ_eq]; unfold L_delta
    rw [mul_comm (k ^ 2), ← Real.rpow_def_of_pos (by positivity : (0 : ℝ) < 1 / δ),
      one_div, Real.inv_rpow hδ.le, ← Real.rpow_neg hδ.le]
  have hfun_eq : ∀ V : ℝ,
      (2 * k) * Real.exp (2 * k * V) *
          (Lδ ^ (-(1 / 2 : ℝ)) * Real.exp (-((V - W) ^ 2 / Lδ) - 2 * k * W)) =
        (2 * k * δ ^ (-(k ^ 2)) * Lδ ^ (-(1 / 2 : ℝ))) *
          Real.exp (-(1 / Lδ) * (V - (W + k * Lδ)) ^ 2) := fun V => by
    rw [← hexp_Lδk]
    have halg : 2 * k * V + (-((V - W) ^ 2 / Lδ) - 2 * k * W) =
        k ^ 2 * Lδ + (-(1 / Lδ) * (V - (W + k * Lδ)) ^ 2) := by
      field_simp [hLδ_pos.ne']; ring
    calc (2 * k) * Real.exp (2 * k * V) *
            (Lδ ^ (-(1 / 2 : ℝ)) * Real.exp (-((V - W) ^ 2 / Lδ) - 2 * k * W))
        = (2 * k) * Lδ ^ (-(1 / 2 : ℝ)) *
            (Real.exp (2 * k * V) * Real.exp (-((V - W) ^ 2 / Lδ) - 2 * k * W)) := by ring
      _ = (2 * k) * Lδ ^ (-(1 / 2 : ℝ)) * Real.exp (2 * k * V + (-((V - W) ^ 2 / Lδ) - 2 * k * W)) := by
            rw [Real.exp_add]
      _ = (2 * k) * Lδ ^ (-(1 / 2 : ℝ)) *
            (Real.exp (k ^ 2 * Lδ) * Real.exp (-(1 / Lδ) * (V - (W + k * Lδ)) ^ 2)) := by
            rw [halg, Real.exp_add]
      _ = _ := by ring
  have hgauss_int : Integrable (fun V : ℝ => Real.exp (-(1 / Lδ) * (V - (W + k * Lδ)) ^ 2)) volume := by
    simpa only [neg_mul] using
      (integrable_exp_neg_mul_sq (by positivity : 0 < 1 / Lδ)).comp_sub_right (W + k * Lδ)
  simp_rw [hfun_eq]
  rw [MeasureTheory.integral_const_mul]
  have hle_full : ∫ V in Set.Icc A B, Real.exp (-(1 / Lδ) * (V - (W + k * Lδ)) ^ 2) ≤
      ∫ V : ℝ, Real.exp (-(1 / Lδ) * (V - (W + k * Lδ)) ^ 2) :=
    MeasureTheory.setIntegral_le_integral hgauss_int (Filter.Eventually.of_forall fun _ => (Real.exp_pos _).le)
  have hfull_eq : ∫ V : ℝ, Real.exp (-(1 / Lδ) * (V - (W + k * Lδ)) ^ 2) =
      Real.sqrt Real.pi * Lδ ^ (1 / 2 : ℝ) := by
    rw [MeasureTheory.integral_sub_right_eq_self (fun x => Real.exp (-(1 / Lδ) * x ^ 2)) (W + k * Lδ)]
    rw [integral_gaussian (1 / Lδ), one_div, div_inv_eq_mul,
      Real.sqrt_mul Real.pi_pos.le, Real.sqrt_eq_rpow Lδ]
  have hmul := mul_le_mul_of_nonneg_left (hle_full.trans_eq hfull_eq)
    (mul_nonneg (mul_nonneg (show 0 ≤ 2 * k by positivity) (Real.rpow_nonneg hδ.le (-(k ^ 2))))
      (Real.rpow_nonneg hLδ_pos.le (-(1 / 2 : ℝ))))
  have hcancel : 2 * k * δ ^ (-(k ^ 2)) * Lδ ^ (-(1 / 2 : ℝ)) * (Real.sqrt Real.pi * Lδ ^ (1 / 2 : ℝ)) =
      2 * k * Real.sqrt Real.pi * δ ^ (-(k ^ 2)) := by
    calc _ = 2 * k * Real.sqrt Real.pi * δ ^ (-(k ^ 2)) * (Lδ ^ (-(1 / 2 : ℝ)) * Lδ ^ (1 / 2 : ℝ)) := by ring
      _ = 2 * k * Real.sqrt Real.pi * δ ^ (-(k ^ 2)) * Lδ ^ (-(1 / 2 : ℝ) + 1 / 2) := by rw [← Real.rpow_add hLδ_pos]
      _ = 2 * k * Real.sqrt Real.pi * δ ^ (-(k ^ 2)) := by norm_num
  rw [hcancel] at hmul
  have hsqpi : Real.sqrt Real.pi ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; linarith [Real.pi_lt_four]
  exact hmul.trans (mul_le_mul_of_nonneg_right (by nlinarith only [hsqpi, hk]) (Real.rpow_nonneg hδ.le _))

lemma gaussian_shifted_k_unweighted_integral_le {k A B Lδ δ W : ℝ}
    (hk : 0 < k) (hδ : 0 < δ) (hLδ_pos : 0 < Lδ) (hLδ_eq : Lδ = L_delta δ) :
    ∫ V in Set.Icc A B,
        (2 * k) * Real.exp (2 * k * V) *
          (Lδ ^ (-(1 / 2 : ℝ)) * Real.exp (-((V - W) ^ 2 / Lδ))) ≤
      4 * k * Real.exp (2 * k * W) * δ ^ (-(k ^ 2)) := by
  have hrew : ∀ V : ℝ,
      (2 * k) * Real.exp (2 * k * V) * (Lδ ^ (-(1 / 2 : ℝ)) * Real.exp (-((V - W) ^ 2 / Lδ))) =
        Real.exp (2 * k * W) *
          ((2 * k) * Real.exp (2 * k * V) *
            (Lδ ^ (-(1 / 2 : ℝ)) * Real.exp (-((V - W) ^ 2 / Lδ) - 2 * k * W))) := fun V => by
    have h1 : Real.exp (2 * k * W) * Real.exp (-((V - W) ^ 2 / Lδ) - 2 * k * W) =
        Real.exp (-((V - W) ^ 2 / Lδ)) := by rw [← Real.exp_add]; congr 1; ring
    calc _ = (2 * k) * Real.exp (2 * k * V) * (Lδ ^ (-(1 / 2 : ℝ)) *
            (Real.exp (2 * k * W) * Real.exp (-((V - W) ^ 2 / Lδ) - 2 * k * W))) := by rw [h1]
      _ = _ := by ring
  simp_rw [hrew]
  rw [MeasureTheory.integral_const_mul]
  exact (mul_le_mul_of_nonneg_left
    (gaussian_shifted_k_interval_integral_le hk hδ hLδ_pos hLδ_eq) (Real.exp_pos _).le).trans_eq (by ring)

lemma sum_exp_neg_nat_le {a : ℝ} (ha : 0 < a) (N : ℕ) :
    ∑ m ∈ Finset.range N, Real.exp (-a * (m : ℝ)) ≤ 1 / (1 - Real.exp (-a)) := by
  have hlt : Real.exp (-a) < 1 := Real.exp_lt_one_iff.mpr (by linarith only [ha])
  have h1 : ∀ m : ℕ, Real.exp (-a * (m : ℝ)) = (Real.exp (-a)) ^ m := fun m => by
    rw [← Real.exp_nat_mul]; congr 1; ring
  simp_rw [h1]
  rw [geom_sum_eq hlt.ne]
  have hden : 0 < 1 - Real.exp (-a) := by linarith only [hlt]
  rw [show (Real.exp (-a) ^ N - 1) / (Real.exp (-a) - 1) = (1 - Real.exp (-a) ^ N) / (1 - Real.exp (-a)) by
    field_simp [hden.ne', (show Real.exp (-a) - 1 ≠ 0 by linarith only [hlt])]; ring]
  exact div_le_div_of_nonneg_right (by linarith only [pow_nonneg (Real.exp_pos (-a)).le N]) hden.le

/-! ## 2. General-`B_k` Fully Binned Fixed-`W` Range-2 Set Partition -/

/-- General-`B_k` fully binned Range-2 set partition: EVERY non-`max S_1` event is binned into
`SeamAB.G_ell_j V T δ ℓ j u` with `u = V - W` where `W` is strictly independent of `V`. -/
lemma opt_range2_set_partition {B_k C_0 V T δ θ : ℝ}
    (hT : Real.exp (Real.exp (Real.exp 200)) ≤ T)
    (hV_nn : 0 ≤ V)
    (hV_hi : V ≤ B_k * MicroWindow.SeamC.L_2 T) :
    {t | V < W_delta δ t} ⊆
      {t | ∃ m ∈ Finset.Icc 1 (K_bfh θ T), C_0 * MicroWindow.SeamC.L_2 T < |S_ell_j 1 m T δ t|} ∪
      (⋃ m ∈ Finset.range (⌊2 * c_bfh (K_bfh θ T) T⌋₊ + 1),
        G_ell_j V T δ (K_bfh θ T) (K_bfh θ T) (U_ell V (K_bfh θ T) T - (m : ℝ))) ∪
      (⋃ ℓ ∈ Finset.Icc 2 (K_bfh θ T),
        ⋃ j ∈ Finset.Icc ℓ (K_bfh θ T),
          ⋃ m ∈ Finset.range (⌊2 * c_bfh (ℓ - 1) T⌋₊ + 1),
            G_ell_j V T δ (ℓ - 1) j (U_ell V (ℓ - 1) T - (m : ℝ)) ∩
              {t | 2 * c_bfh ℓ T < |S_ell_j ℓ j T δ t - S_ell_j (ℓ - 1) j T δ t|}) ∪
      (⋃ j ∈ Finset.Icc 1 (K_bfh θ T),
        ⋃ m ∈ Finset.range (⌊C_0 * MicroWindow.SeamC.L_2 T⌋₊ + 1),
          if U_ell V 1 T + 1 + (m : ℝ) ≤ C_0 * MicroWindow.SeamC.L_2 T + 1 then
            G_ell_j V T δ 1 j (U_ell V 1 T + 1 + (m : ℝ))
          else ∅) ∪
      (⋃ ℓ ∈ Finset.Icc 2 (K_bfh θ T),
        ⋃ j ∈ Finset.Icc ℓ (K_bfh θ T),
          ⋃ m ∈ Finset.range (⌊3 * c_bfh ℓ T⌋₊ + 1),
            G_ell_j V T δ ℓ j (U_ell' V ℓ T - (m : ℝ))) ∪
      (⋃ j ∈ Finset.Icc 1 (K_bfh θ T),
        ⋃ m ∈ Finset.range (⌊(B_k + C_0) * MicroWindow.SeamC.L_2 T⌋₊ + 1),
          if -C_0 * MicroWindow.SeamC.L_2 T ≤ L_ell V 1 T - (m : ℝ) then
            {t | V < W_delta δ t} ∩ G_ell_j V T δ 1 j (L_ell V 1 T - (m : ℝ))
          else ∅) ∪
      (⋃ ℓ ∈ Finset.Icc 2 (K_bfh θ T),
        ⋃ j ∈ Finset.Icc ℓ (K_bfh θ T),
          ⋃ m ∈ Finset.range (⌊4 * c_bfh ℓ T⌋₊ + 1),
            {t | V < W_delta δ t} ∩ G_ell_j V T δ ℓ j (L_ell V ℓ T - (m : ℝ))) := by
  intro t htW
  have hK1 : 1 ≤ K_bfh θ T := by unfold K_bfh; omega
  have hL2_pos : 0 < MicroWindow.SeamC.L_2 T := by
    have h1 : Real.exp (Real.exp 200) ≤ MicroWindow.SeamC.L_T T := by
      unfold MicroWindow.SeamC.L_T; rw [← Real.log_exp (Real.exp (Real.exp 200))]
      exact Real.log_le_log (Real.exp_pos _) hT
    have h2 : Real.exp 200 ≤ MicroWindow.SeamC.L_2 T := by
      unfold MicroWindow.SeamC.L_2; rw [← Real.log_exp (Real.exp 200)]
      exact Real.log_le_log (Real.exp_pos _) h1
    linarith only [h2, Real.exp_pos (200 : ℝ)]
  by_cases hS1 : ∃ m ∈ Finset.Icc 1 (K_bfh θ T), C_0 * MicroWindow.SeamC.L_2 T < |S_ell_j 1 m T δ t|
  · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hS1)))))
  push Not at hS1
  -- Helper: bridge `S_ell_j` on `LargeLambda` vs `SeamAB`
  have hS_br : ∀ {a b : ℕ}, 1 ≤ a → a ≤ b → LargeLambda.S_ell_j a b T δ t = S_ell_j a b T δ t :=
    fun ha hab => S_ell_j_bridge ha hab hT
  by_cases hGK : t ∈ LargeLambda.G_ell V T δ θ (LargeLambda.K_bfh θ T)
  · -- Bin `S_K^{(K)}` from right: `u = U_K - m`
    have hSK := hGK (K_bfh θ T) (Finset.mem_Icc.mpr ⟨hK1, le_rfl⟩) (K_bfh θ T) (Finset.mem_Icc.mpr ⟨le_rfl, le_rfl⟩)
    rw [hS_br hK1 le_rfl, L_ell_bridge, U_ell_bridge] at hSK
    set d : ℝ := U_ell V (K_bfh θ T) T - S_ell_j (K_bfh θ T) (K_bfh θ T) T δ t
    have hd_nn : 0 ≤ d := by dsimp only [d]; linarith only [hSK.2]
    have hd_le : d ≤ 2 * c_bfh (K_bfh θ T) T := by
      dsimp only [d]; unfold U_ell L_ell at *; linarith only [hSK.1]
    set m : ℕ := ⌊d⌋₊
    have hm_mem : m ∈ Finset.range (⌊2 * c_bfh (K_bfh θ T) T⌋₊ + 1) :=
      Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.floor_mono hd_le))
    have hG : t ∈ G_ell_j V T δ (K_bfh θ T) (K_bfh θ T) (U_ell V (K_bfh θ T) T - (m : ℝ)) := by
      refine ⟨fun i hi => ?_, ⟨by linarith only [Nat.lt_floor_add_one d], by linarith only [Nat.floor_le hd_nn]⟩⟩
      have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
      have hiK : i ≤ K_bfh θ T := (Finset.mem_Icc.mp hi).2.trans (Nat.sub_le _ _)
      have h1 := hGK i (Finset.mem_Icc.mpr ⟨hi1, hiK⟩) (K_bfh θ T) (Finset.mem_Icc.mpr ⟨hiK, le_rfl⟩)
      rwa [hS_br hi1 hiK, L_ell_bridge, U_ell_bridge] at h1
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Set.mem_biUnion hm_mem hG))))))
  -- Find minimal failing `ℓ ∈ [1, K]`
  have hfail_ex : ∃ m : ℕ, m ∈ Finset.Icc 1 (LargeLambda.K_bfh θ T) ∧
      ∃ j ∈ Finset.Icc m (LargeLambda.K_bfh θ T),
        LargeLambda.S_ell_j m j T δ t ∉ Set.Icc (LargeLambda.L_ell V m T) (LargeLambda.U_ell V m T) := by
    have hnot : ¬ (∀ m ∈ Finset.Icc 1 (LargeLambda.K_bfh θ T),
        ∀ j ∈ Finset.Icc m (LargeLambda.K_bfh θ T),
          LargeLambda.S_ell_j m j T δ t ∈ Set.Icc (LargeLambda.L_ell V m T) (LargeLambda.U_ell V m T)) := hGK
    push Not at hnot; exact hnot
  have hℓ_spec := Nat.find_spec hfail_ex
  have hℓ_min := fun k (hk : k < Nat.find hfail_ex) => Nat.find_min hfail_ex hk
  generalize hℓ_def : Nat.find hfail_ex = ℓ at hℓ_spec hℓ_min
  have hℓ_mem : ℓ ∈ Finset.Icc 1 (K_bfh θ T) := hℓ_spec.1
  have hℓ1 : 1 ≤ ℓ := (Finset.mem_Icc.mp hℓ_mem).1
  have hℓK : ℓ ≤ K_bfh θ T := (Finset.mem_Icc.mp hℓ_mem).2
  have hG_prev : t ∈ LargeLambda.G_ell V T δ θ (ℓ - 1) := by
    intro m hm j hj
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
    have hm_lt : m < ℓ := by have := (Finset.mem_Icc.mp hm).2; omega
    have hnot := hℓ_min m hm_lt
    push Not at hnot
    exact hnot (Finset.mem_Icc.mpr ⟨hm1, hm_lt.le.trans hℓK⟩) j hj
  obtain ⟨j, hj_mem, hj_out⟩ := hℓ_spec.2
  have hℓj : ℓ ≤ j := (Finset.mem_Icc.mp hj_mem).1
  have hjK : j ≤ K_bfh θ T := (Finset.mem_Icc.mp hj_mem).2
  have hG_prev_Seam : ∀ i ∈ Finset.Icc 1 (ℓ - 1), S_ell_j i j T δ t ∈ Set.Icc (L_ell V i T) (U_ell V i T) :=
    fun i hi => by
      have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
      have hij : i ≤ j := ((Finset.mem_Icc.mp hi).2.trans (Nat.sub_le ℓ 1)).trans hℓj
      have h1 := hG_prev i hi j (Finset.mem_Icc.mpr ⟨hij, hjK⟩)
      rwa [hS_br hi1 hij, L_ell_bridge, U_ell_bridge] at h1
  by_cases hℓ_eq1 : ℓ = 1
  · subst hℓ_eq1
    rw [hS_br le_rfl hℓj, L_ell_bridge, U_ell_bridge] at hj_out
    have habs := abs_le.mp (hS1 j hj_mem)
    by_cases hhi : U_ell V 1 T < S_ell_j 1 j T δ t
    · -- Bin `bfhUpperEv 1` from left: `u = U_1 + 1 + m`
      set d : ℝ := S_ell_j 1 j T δ t - U_ell V 1 T
      have hd_pos : 0 < d := by dsimp only [d]; linarith only [hhi]
      have hc1_pos : 0 < c_bfh 1 T := by
        rw [← c_bfh_bridge]; exact (LargeLambda.c_bfh_pos_and_anti (i := 1) le_rfl hT).1
      have hU1_pos : 0 < U_ell V 1 T := by unfold U_ell; linarith only [hV_nn, hc1_pos]
      have hd_le : d ≤ C_0 * MicroWindow.SeamC.L_2 T := by
        dsimp only [d]; linarith only [habs.2, hU1_pos]
      set m : ℕ := ⌊d⌋₊
      have hm_mem : m ∈ Finset.range (⌊C_0 * MicroWindow.SeamC.L_2 T⌋₊ + 1) :=
        Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.floor_mono hd_le))
      have hu_le : U_ell V 1 T + 1 + (m : ℝ) ≤ C_0 * MicroWindow.SeamC.L_2 T + 1 := by
        have := Nat.floor_le hd_pos.le; dsimp only [d] at this; linarith only [this, habs.2]
      have hGj : t ∈ G_ell_j V T δ 1 j (U_ell V 1 T + 1 + (m : ℝ)) := by
        refine ⟨fun i hi => by have := Finset.mem_Icc.mp hi; omega,
          ⟨by have := Nat.floor_le hd_pos.le; dsimp only [d] at this; linarith only [this],
           by have := Nat.lt_floor_add_one d; dsimp only [d] at this; linarith only [this]⟩⟩
      refine Or.inl (Or.inl (Or.inl (Or.inr (Set.mem_biUnion hj_mem (Set.mem_biUnion hm_mem ?_)))))
      simp only [hu_le, ↓reduceIte]; exact hGj
    · push Not at hhi
      have hlo : S_ell_j 1 j T δ t < L_ell V 1 T := by
        by_contra hge; push Not at hge; exact hj_out ⟨hge, hhi⟩
      set d : ℝ := L_ell V 1 T - S_ell_j 1 j T δ t
      have hd_pos : 0 < d := by dsimp only [d]; linarith only [hlo]
      have hc1_pos : 0 < c_bfh 1 T := by rw [← c_bfh_bridge]; exact (LargeLambda.c_bfh_pos_and_anti (i := 1) le_rfl hT).1
      have hd_le : d ≤ (B_k + C_0) * MicroWindow.SeamC.L_2 T := by
        dsimp only [d]; unfold L_ell; linarith only [hV_hi, habs.1, hc1_pos]
      set m : ℕ := ⌊d⌋₊
      have hm_mem : m ∈ Finset.range (⌊(B_k + C_0) * MicroWindow.SeamC.L_2 T⌋₊ + 1) :=
        Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.floor_mono hd_le))
      have hu_ge : -C_0 * MicroWindow.SeamC.L_2 T ≤ L_ell V 1 T - (m : ℝ) := by
        have := Nat.floor_le hd_pos.le; dsimp only [d] at this; linarith only [this, habs.1]
      have hGj : t ∈ G_ell_j V T δ 1 j (L_ell V 1 T - (m : ℝ)) := by
        refine ⟨fun i hi => by have := Finset.mem_Icc.mp hi; omega,
          ⟨by have := Nat.lt_floor_add_one d; dsimp only [d] at this; linarith only [this],
           by have := Nat.floor_le hd_pos.le; dsimp only [d] at this; linarith only [this]⟩⟩
      refine Or.inl (Or.inr (Set.mem_biUnion hj_mem (Set.mem_biUnion hm_mem ?_)))
      simp only [hu_ge, ↓reduceIte]; exact ⟨htW, hGj⟩
  · have hℓ2 : 2 ≤ ℓ := by omega
    have hℓ_mem2 : ℓ ∈ Finset.Icc 2 (K_bfh θ T) := Finset.mem_Icc.mpr ⟨hℓ2, hℓK⟩
    by_cases htA : t ∈ LargeLambda.A_ell V T δ θ ℓ
    · rw [hS_br hℓ1 hℓj, L_ell_bridge, U_ell_bridge] at hj_out
      have hprime := LargeLambda.G_ell_inter_A_ell_mem_Icc_prime hT hℓ2 hℓj hjK hG_prev htA
      rw [hS_br hℓ1 hℓj, L_ell'_bridge, U_ell'_bridge] at hprime
      by_cases hhi : U_ell V ℓ T < S_ell_j ℓ j T δ t
      · -- Bin `bfhUpperEv ℓ` from right: `u = U'_ℓ - m`
        set d : ℝ := U_ell' V ℓ T - S_ell_j ℓ j T δ t
        have hd_nn : 0 ≤ d := by dsimp only [d]; linarith only [hprime.2]
        have hd_le : d ≤ 3 * c_bfh ℓ T := by
          dsimp only [d]; unfold U_ell' U_ell at *; linarith only [hhi]
        set m : ℕ := ⌊d⌋₊
        have hm_mem : m ∈ Finset.range (⌊3 * c_bfh ℓ T⌋₊ + 1) :=
          Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.floor_mono hd_le))
        have hGj : t ∈ G_ell_j V T δ ℓ j (U_ell' V ℓ T - (m : ℝ)) :=
          ⟨hG_prev_Seam, ⟨by have := Nat.lt_floor_add_one d; dsimp only [d] at this; linarith only [this],
            by have := Nat.floor_le hd_nn; dsimp only [d] at this; linarith only [this]⟩⟩
        exact Or.inl (Or.inl (Or.inr (Set.mem_biUnion hℓ_mem2 (Set.mem_biUnion hj_mem (Set.mem_biUnion hm_mem hGj)))))
      · push Not at hhi
        have hlo : S_ell_j ℓ j T δ t < L_ell V ℓ T := by
          by_contra hge; push Not at hge; exact hj_out ⟨hge, hhi⟩
        set d : ℝ := L_ell V ℓ T - S_ell_j ℓ j T δ t
        have hd_pos : 0 < d := by dsimp only [d]; linarith only [hlo]
        have hd_le : d ≤ 4 * c_bfh ℓ T := by
          dsimp only [d]; unfold L_ell L_ell' at *; linarith only [hprime.1]
        set m : ℕ := ⌊d⌋₊
        have hm_mem : m ∈ Finset.range (⌊4 * c_bfh ℓ T⌋₊ + 1) :=
          Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.floor_mono hd_le))
        have hGj : t ∈ G_ell_j V T δ ℓ j (L_ell V ℓ T - (m : ℝ)) :=
          ⟨hG_prev_Seam, ⟨by have := Nat.lt_floor_add_one d; dsimp only [d] at this; linarith only [this],
            by have := Nat.floor_le hd_pos.le; dsimp only [d] at this; linarith only [this]⟩⟩
        exact Or.inr (Set.mem_biUnion hℓ_mem2 (Set.mem_biUnion hj_mem (Set.mem_biUnion hm_mem ⟨htW, hGj⟩)))
    · -- `t ∉ A_ell V T δ θ ℓ`: pick `j' ∈ [ℓ, K]` with `|S_ℓ^{(j')} - S_{ℓ-1}^{(j')}| > 2 c_ℓ` and bin `S_{ℓ-1}^{(j')}`!
      have hnotA : ¬ (∀ j' ∈ Finset.Icc ℓ (LargeLambda.K_bfh θ T),
          |LargeLambda.S_ell_j ℓ j' T δ t - LargeLambda.S_ell_j (ℓ - 1) j' T δ t| ≤ 2 * LargeLambda.c_bfh ℓ T) := htA
      push Not at hnotA
      obtain ⟨j', hj'_mem, hinc_gt⟩ := hnotA
      have hℓj' : ℓ ≤ j' := (Finset.mem_Icc.mp hj'_mem).1
      have hj'K : j' ≤ K_bfh θ T := (Finset.mem_Icc.mp hj'_mem).2
      rw [hS_br hℓ1 hℓj', hS_br (by omega) (by omega), c_bfh_bridge] at hinc_gt
      have hSprev := hG_prev (ℓ - 1) (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩) j' (Finset.mem_Icc.mpr ⟨by omega, hj'K⟩)
      rw [hS_br (by omega) (by omega), L_ell_bridge, U_ell_bridge] at hSprev
      set d : ℝ := U_ell V (ℓ - 1) T - S_ell_j (ℓ - 1) j' T δ t
      have hd_nn : 0 ≤ d := by dsimp only [d]; linarith only [hSprev.2]
      have hd_le : d ≤ 2 * c_bfh (ℓ - 1) T := by
        dsimp only [d]; unfold U_ell L_ell at *; linarith only [hSprev.1]
      set m : ℕ := ⌊d⌋₊
      have hm_mem : m ∈ Finset.range (⌊2 * c_bfh (ℓ - 1) T⌋₊ + 1) :=
        Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.floor_mono hd_le))
      have hGprev_j' : t ∈ G_ell_j V T δ (ℓ - 1) j' (U_ell V (ℓ - 1) T - (m : ℝ)) := by
        refine ⟨fun i hi => ?_, ⟨by have := Nat.lt_floor_add_one d; dsimp only [d] at this; linarith only [this],
          by have := Nat.floor_le hd_nn; dsimp only [d] at this; linarith only [this]⟩⟩
        have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
        have hi_le : i ≤ ℓ - 1 := (Finset.mem_Icc.mp hi).2.trans (Nat.sub_le _ _)
        have h1 := hG_prev i (Finset.mem_Icc.mpr ⟨hi1, hi_le⟩) j' (Finset.mem_Icc.mpr ⟨hi_le.trans (by omega), hj'K⟩)
        rwa [hS_br hi1 (hi_le.trans (by omega)), L_ell_bridge, U_ell_bridge] at h1
      exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr
        (Set.mem_biUnion hℓ_mem2 (Set.mem_biUnion hj'_mem (Set.mem_biUnion hm_mem ⟨hGprev_j', hinc_gt⟩)))))))

/-! ## 3. Zero-Floor `G_ell_j` & Bad-Increment Bounds via `prop32_G_ell_j_both` -/

/-- Pure-Gaussian zero-floor bound for `P_disc T (G_ell_j V T δ ℓ j u)` via `prop32_G_ell_j_both`
and `seam_b_sigma_to_Ldelta` (zero `-3000 L_2` / `-4000 L_2` floor!). -/
lemma opt_range2_G_ell_j_prob_le {c B C0 : ℝ} (hc : 0 < c) (hB : 1 ≤ B) (hC0 : 1 ≤ C0) :
    ∃ C C' θ₀ T₀ : ℝ, 0 < C ∧ 0 < C' ∧ 0 < θ₀ ∧ θ₀ ≤ 1 / 100 ∧
      Real.exp (Real.exp (Real.exp (Real.exp 3))) ≤ T₀ ∧
      ∀ {θ T δ V u : ℝ} {ℓ j : ℕ},
        RiemannHypothesis → 0 < θ → θ ≤ θ₀ → T₀ ≤ T →
        c / MicroWindow.SeamC.L_T T ≤ δ → δ * MicroWindow.SeamC.L_T T ≤ (MicroWindow.SeamC.L_2 T) ^ (13 : ℕ) →
        δ ≤ 1 / 2 → 0 < V → V ≤ B * MicroWindow.SeamC.L_2 T →
        1 ≤ ℓ → ℓ ≤ j → j ≤ K_bfh θ T →
        (2 ≤ ℓ → u ∈ Set.Icc (L_ell' V ℓ T) (U_ell' V ℓ T)) →
        (ℓ = 1 → |u| ≤ (B + C0 + 2) * MicroWindow.SeamC.L_2 T) →
        P_disc T (G_ell_j V T δ ℓ j u) ≤
          C * (L_delta δ) ^ (-(1 / 2 : ℝ)) *
            Real.exp (-(u ^ 2 / L_delta δ) + C' * (z_bfh ℓ T) ^ 2) := by
  obtain ⟨C_32, θ_32, T_32, hC32_pos, hθ32_pos, hθ32_le, hT32_e4, hprop32⟩ :=
    prop32_G_ell_j_both hc hB hC0
  obtain ⟨θ_ms, T_ms, hθms_pos, _, _, hsetup⟩ :=
    exists_T0_multiscale hc hB hC0 one_pos (by norm_num : (10 : ℝ) ≤ 12)
  set C' : ℝ := 4 * (B + C0 + 10) ^ 2 * (15000 * (1 + |Real.log (1 / c)|) ^ 2)
  set θ₀ : ℝ := min θ_32 θ_ms
  set T₀ : ℝ := max (max T_32 T_ms) (Real.exp (Real.exp (4 * |Real.log c| + 100)))
  refine ⟨6 * C_32, C', θ₀, T₀, by positivity, by positivity, lt_min hθ32_pos hθms_pos,
    (min_le_left _ _).trans hθ32_le, hT32_e4.trans ((le_max_left _ _).trans (le_max_left _ _)), ?_⟩
  intro θ T δ V u ℓ j hRH hθ_pos hθ_le hT hδ_lb hδ_ub hδ_half hV0 hVB hℓ1 hℓj hjK hu2 hu1
  have hθ_32 : θ ≤ θ_32 := hθ_le.trans (min_le_left _ _)
  have hθ_ms : θ ≤ θ_ms := hθ_le.trans (min_le_right _ _)
  have hT_32 : T_32 ≤ T := ((le_max_left _ _).trans (le_max_left _ _)).trans hT
  have hT_ms : T_ms ≤ T := ((le_max_right _ _).trans (le_max_left _ _)).trans hT
  have hT_logc : Real.exp (Real.exp (4 * |Real.log c| + 100)) ≤ T := (le_max_right _ _).trans hT
  obtain ⟨hT_gt1, hL3_200, _, hL2_26, _, hL2_31, hT1_e6, hL3_sm, _, _, _, _, _, _, _, ha_half⟩ :=
    hsetup hθ_pos hθ_ms hT_ms hℓ1 (hℓj.trans hjK)
  have hT_pos : 0 < T := by linarith only [hT_gt1]
  have hLT_pos : 0 < MicroWindow.SeamC.L_T T := Real.log_pos hT_gt1
  have hL2_1000 : 1000 ≤ MicroWindow.SeamC.L_2 T := le_trans (by norm_num) hL2_26
  have hL2_pos : 0 < MicroWindow.SeamC.L_2 T := by linarith only [hL2_1000]
  have hL2_logc : 4 * |Real.log c| + 100 ≤ MicroWindow.SeamC.L_2 T := by
    have h1 : Real.exp (4 * |Real.log c| + 100) ≤ MicroWindow.SeamC.L_T T := by
      unfold MicroWindow.SeamC.L_T; rw [← Real.log_exp (Real.exp (4 * |Real.log c| + 100))]
      exact Real.log_le_log (Real.exp_pos _) hT_logc
    unfold MicroWindow.SeamC.L_2; rw [← Real.log_exp (4 * |Real.log c| + 100)]
    exact Real.log_le_log (Real.exp_pos _) h1
  have hlogc_L2 : |Real.log c| + 13 * MicroWindow.SeamC.L_3 T ≤ (1 / 2 : ℝ) * MicroWindow.SeamC.L_2 T := by
    have h1 : |Real.log c| ≤ (1 / 4 : ℝ) * MicroWindow.SeamC.L_2 T := by linarith only [hL2_logc]
    have h2 : 13 * MicroWindow.SeamC.L_3 T ≤ (1 / 4 : ℝ) * MicroWindow.SeamC.L_2 T := by
      have hlog_nn : 0 ≤ Real.log (1000 * (1 + |Real.log (1 / c)|) * MicroWindow.SeamC.L_3 T) :=
        Real.log_nonneg (by nlinarith only [hL3_200, abs_nonneg (Real.log (1 / c))])
      linarith only [hL3_sm, hlog_nn, hL3_200]
    linarith only [h1, h2]
  have hβ_le100 : β_j ℓ T ≤ 1 / 100 := by
    by_cases hβ0 : beta0 T ≤ θ
    · exact (β_j_le_theta hθ_pos hL2_pos hβ0 (hℓj.trans hjK)).trans (hθ_32.trans hθ32_le)
    · push Not at hβ0
      have hK1 : K_bfh θ T = 1 := by
        unfold K_bfh
        have hneg : Real.log (θ / beta0 T) / Real.log (101 / 100) ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg (Real.log_nonpos (div_pos hθ_pos (by unfold beta0; positivity)).le
            ((div_le_one (by unfold beta0; positivity)).mpr hβ0.le)) (Real.log_nonneg (by norm_num))
        rw [Nat.floor_eq_zero.mpr (lt_of_le_of_lt hneg one_pos)]
      have hℓeq1 : ℓ = 1 := by have := hℓj.trans hjK; omega
      rw [hℓeq1, β_j_one]; unfold beta0
      rw [show -(30 : ℝ) = -((30 : ℕ) : ℝ) by norm_num, Real.rpow_neg hL2_pos.le, Real.rpow_natCast,
        show (1 / 100 : ℝ) = (100 : ℝ)⁻¹ by norm_num, inv_le_inv₀ (pow_pos hL2_pos 30) (by norm_num)]
      exact (by linarith only [hL2_1000] : (100 : ℝ) ≤ MicroWindow.SeamC.L_2 T).trans
        (le_self_pow₀ (by linarith only [hL2_1000]) (by decide))
  have hβ_le1 : β_j ℓ T ≤ 1 := hβ_le100.trans (by norm_num)
  have hz1 : 1 ≤ z_bfh ℓ T := by
    unfold z_bfh; rw [one_div, Real.log_inv]
    have h2 : Real.log (β_j ℓ T) ≤ -Real.log 100 := by
      have := Real.log_le_log (β_j_pos ℓ hL2_pos) hβ_le100; rwa [one_div, Real.log_inv] at this
    have h3 : 1 ≤ Real.log 100 := by
      rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
    linarith only [h2, h3]
  have hu_abs : |u| ≤ (B + C0 + 10) * MicroWindow.SeamC.L_2 T := by
    by_cases hℓ2 : 2 ≤ ℓ
    · have hu := hu2 hℓ2; unfold L_ell' U_ell' at hu
      have hc1 : c_bfh ℓ T ≤ MicroWindow.SeamC.L_2 T := (c_bfh_anti hℓ1 hL2_pos).trans (by
        rw [c_bfh_one hL2_pos]; conv_rhs => rw [← Real.rpow_one (MicroWindow.SeamC.L_2 T)]
        exact Real.rpow_le_rpow_of_exponent_le (by linarith only [hL2_1000]) (by norm_num))
      exact abs_le.mpr ⟨by nlinarith only [hu.1, hV0, hc1, hB, hC0, hL2_pos], by nlinarith only [hu.2, hVB, hc1, hC0, hL2_pos]⟩
    · exact (hu1 (by omega)).trans (by nlinarith only [hL2_pos])
  have ha_nn : 0 ≤ a_ell (100 * (B + C0 + 10)) ℓ T := by linarith only [ha_half]
  have hE := (hprop32 hθ_pos hθ_32 hT_32 hδ_lb hδ_ub hV0 hVB hℓ1 hℓj hjK hu2 hu1
    (X_Q := 1) (q₀ := 0) (S_Q := ∅) (q := fun n => if n = 1 then 1 else 0)
    le_rfl (by rw [Nat.cast_one]; exact Real.one_le_rpow hT_gt1.le ha_nn)
    (fun _ hp => absurd hp (Finset.notMem_empty _))
    (fun n _ hq => by
      have hn1 : n = 1 := by by_contra h; simp [h] at hq
      subst hn1; simp)
    (fun n _ hq => by
      have hn1 : n = 1 := by by_contra h; simp [h] at hq
      subst hn1; simp)).2 hRH
  have hP_eq : P_disc T (G_ell_j V T δ ℓ j u) =
      E_disc T (fun t => if t ∈ G_ell_j V T δ ℓ j u then
        ‖∑ n ∈ Finset.Icc (1 : ℕ) 1, (if n = 1 then (1 : ℂ) else 0) * (n : ℂ) ^ (-(t : ℂ) * Complex.I)‖ ^ 2 else 0) := by
    unfold P_disc E_disc
    congr 1
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun ρ _ => ?_
    by_cases h : ρ.im ∈ G_ell_j V T δ ℓ j u <;> simp [h]
  have hsum_q : ∑ n ∈ Finset.Icc (1 : ℕ) 1, ‖if n = 1 then (1 : ℂ) else 0‖ ^ 2 = 1 := by simp
  rw [hP_eq]
  rw [hsum_q, mul_one] at hE
  have hconv := seam_b_sigma_to_Ldelta hc hB hC0 hℓ1 hℓj hT_gt1 hL3_200 hL2_1000 hL2_31 hT1_e6
    hL3_sm hlogc_L2 hβ_le1 hz1 hδ_lb hδ_ub hu_abs
  have hδ_pos : 0 < δ := lt_of_lt_of_le (div_pos hc hLT_pos) hδ_lb
  have hLδ_nn : 0 ≤ L_delta δ := Real.log_nonneg ((one_le_div hδ_pos).mpr (by linarith only [hδ_half]))
  have hsqrt_eq : (Real.sqrt (L_delta δ))⁻¹ = (L_delta δ) ^ (-(1 / 2 : ℝ)) := by
    rw [Real.sqrt_eq_rpow, Real.rpow_neg hLδ_nn]
  refine hE.trans ?_
  rw [mul_assoc C_32]
  exact (mul_le_mul_of_nonneg_left hconv hC32_pos.le).trans_eq (by
    rw [hsqrt_eq]; dsimp only [C']; ring)

/-! ## 4. Concrete Non-Vacuity Witness -/

/-- Concrete non-vacuity witness for `OptLambdaRange2Aux`. -/
example : ∑ m ∈ Finset.range 3, Real.exp (-(1 : ℝ) * (m : ℝ)) ≤ 1 / (1 - Real.exp (-1)) :=
  sum_exp_neg_nat_le one_pos 3

end

end MultiscaleBulk.OptB2Closure
