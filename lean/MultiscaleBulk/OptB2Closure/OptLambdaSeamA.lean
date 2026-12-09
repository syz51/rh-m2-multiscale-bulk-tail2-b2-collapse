/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import MultiscaleBulk.OptB2Closure.OptLambdaSeamABridge
import MultiscaleBulk.OptB2Closure.OptLambdaSeamAParams

/-!
# Paper B2-5 v2 — Shifted Optimal-`λ_*` Seam (a) (`OptLambdaSeamA`)

100% pure-Mathlib (`Bucket B = 0`, zero `sorry`, zero proxies) generalization of
`F141SeamAB.f141_prop33_seam_a_disc` to shifted `δ₁ ≥ δ` (`(δ₁ - δ) * log(T_j ℓ T) ≤ 1`),
arbitrary `T_j ℓ T ≤ √x`, threshold `w₀ ∈ [W / (100 log W), W]`, and arbitrary decay `κ_target ≥ 10`.
-/

set_option autoImplicit false

open scoped BigOperators Classical
open Complex Real Finset MeasureTheory Set
open HardGapBarrier1
open MicroWindow
open MicroWindow.RationalMVT
open MicroWindow.SeamC
open MicroWindow.Localization
open MicroWindow.SeamAB

namespace MultiscaleBulk.OptB2Closure

noncomputable section


private lemma double_sum_combine {α β : Type*} (s : Finset α) (t : α → Finset β)
    (a b c : ℝ) (f1 f2 g1 g2 : α → β → ℝ) :
    ∑ x ∈ s, ∑ y ∈ t x, (a * (f1 x y + f2 x y) + b * (c * (g1 x y + g2 x y))) =
      a * (∑ x ∈ s, ∑ y ∈ t x, f1 x y) + a * (∑ x ∈ s, ∑ y ∈ t x, f2 x y) +
      b * (c * (∑ x ∈ s, ∑ y ∈ t x, g1 x y) + c * (∑ x ∈ s, ∑ y ∈ t x, g2 x y)) := by
  simp_rw [Finset.sum_add_distrib, mul_add, Finset.sum_add_distrib, ← Finset.mul_sum]

set_option maxHeartbeats 1200000 in
/-- **Shifted General-`κ_target` Discrete Seam (a):**
Under `RiemannHypothesis`, for any `c > 0`, `B ≥ 1`, `C0 ≥ 1`, and `κ_target ≥ 10`, there exist
`C, θ₀, T₀` such that uniformly over `0 < θ ≤ θ₀`, `T ≥ T₀`, `c / L_T T ≤ δ`,
`δ * L_T T ≤ (L_2 T)^13`, `δ ≤ δ₁` with `(δ₁ - δ) * log(T_j ℓ T) ≤ 1`, `T_j ℓ T ≤ √x`,
`0 < V ≤ B * L_2 T`, `1 ≤ ℓ ≤ j ≤ K_bfh θ T`, `u` in the Seam (a) window (`W = V - u`), and
`W / (100 * log W) ≤ w₀ ≤ W`:
`P_disc T (G_ell_j V T δ ℓ j u ∩ {t | w₀ < S_ell_x ℓ x T δ₁ t - S_ell_j ℓ j T δ t}) ≤`
`  C * (√(σ_ℓ^{(j)}))⁻¹ * exp(-u² / (2 (σ_ℓ^{(j)})²) - κ_target * W)`. -/
theorem opt_lambda_seam_a_shifted_disc {c B C0 κ_target : ℝ}
    (hc : 0 < c) (hB : 1 ≤ B) (hC0 : 1 ≤ C0) (hκ : 10 ≤ κ_target) :
    ∃ C θ₀ T₀ : ℝ, 0 < C ∧ 0 < θ₀ ∧ θ₀ ≤ 1 / 100 ∧
      Real.exp (Real.exp (Real.exp (Real.exp 3))) ≤ T₀ ∧
      ∀ {θ T δ δ₁ x V u w₀ : ℝ} {ℓ j : ℕ},
        RiemannHypothesis →
        0 < θ → θ ≤ θ₀ → T₀ ≤ T →
        c / L_T T ≤ δ → δ * L_T T ≤ (L_2 T) ^ (13 : ℕ) →
        δ ≤ δ₁ → (δ₁ - δ) * Real.log (T_j ℓ T) ≤ 1 →
        T_j ℓ T ≤ Real.sqrt x →
        0 < V → V ≤ B * L_2 T →
        1 ≤ ℓ → ℓ ≤ j → j ≤ K_bfh θ T →
        (2 ≤ ℓ → u ∈ Set.Icc (L_ell' V ℓ T) (L_ell V ℓ T)) →
        (ℓ = 1 → u ∈ Set.Icc (-C0 * L_2 T) (L_ell V 1 T + 1)) →
        let W := V - u
        W / (100 * Real.log W) ≤ w₀ → w₀ ≤ W →
        P_disc T (G_ell_j V T δ ℓ j u ∩ {t | w₀ < S_ell_x ℓ x T δ₁ t - S_ell_j ℓ j T δ t}) ≤
          C * (Real.sqrt (sigma_sq_ell_j ℓ j T δ))⁻¹ *
            Real.exp (-(u ^ 2 / (2 * sigma_sq_ell_j ℓ j T δ)) - κ_target * W) := by
  obtain ⟨C_LG, T_LG, hCLG_pos, _, hLG_E0⟩ := rational_lg_mvt_E0
  obtain ⟨T_N, _, _⟩ := Ncount_lower_bound_of_RvM
  set T_min : ℝ := max (max T_LG T_N) 10
  have hTmin_ge10 : 10 ≤ T_min := le_max_right _ _
  obtain ⟨θ₁, T₁, hθ₁_pos, hθ₁_le, hT₁_ge, hsetup⟩ :=
    exists_T0_multiscale hc hB hC0 hCLG_pos hTmin_ge10
  set C₁_opt : ℝ := 4 * C1_seamA c B C0
  have hC1_opt_ge : 40000 ≤ C₁_opt := by dsimp only [C₁_opt]; linarith [C1_seamA_ge_10000 (c := c) hB hC0]
  set K_W : ℝ := 2 * max (Real.exp (Real.exp (10 + |Real.log c|)))
    ((10 ^ 16 * κ_target * C₁_opt * (2 + |Real.log (1 / c)|)) ^ 5)
  have hKW_ge1 : 1 ≤ K_W := by
    have h1 : (1 : ℝ) ≤ Real.exp (Real.exp (10 + |Real.log c|)) := Real.one_le_exp (Real.exp_pos _).le
    have h2 := le_max_left (Real.exp (Real.exp (10 + |Real.log c|)))
      ((10 ^ 16 * κ_target * C₁_opt * (2 + |Real.log (1 / c)|)) ^ 5)
    dsimp only [K_W]; linarith
  set θ₀ : ℝ := min θ₁ (K_W ^ (-(90 : ℝ)))
  have hθ₀_pos : 0 < θ₀ := lt_min hθ₁_pos (Real.rpow_pos_of_pos (by linarith) _)
  have hθ₀_le_θ₁ : θ₀ ≤ θ₁ := min_le_left _ _
  have hθ₀_le : θ₀ ≤ 1 / 100 := hθ₀_le_θ₁.trans hθ₁_le
  set T₀ : ℝ := max T₁ (Real.exp (Real.exp (θ₀⁻¹)))
  have hT₀_ge_T₁ : T₁ ≤ T₀ := le_max_left _ _
  have hT₀_ge_e4 : Real.exp (Real.exp (Real.exp (Real.exp 3))) ≤ T₀ :=
    (le_max_right T_min _).trans (hT₁_ge.trans hT₀_ge_T₁)
  set C1' : ℝ := 100 * (B + C0 + 10)
  set C_B : ℝ := 10 ^ 6 * Real.exp (200 * (B + C0 + 10))
  set C_final : ℝ := 10 ^ 6 * C_B * Real.exp (300 * (16 * (B + C0 + 10)) ^ 3 + 2)
  refine ⟨C_final, θ₀, T₀, by positivity, hθ₀_pos, hθ₀_le, hT₀_ge_e4, ?_⟩
  intro θ T δ δ₁ x V u w₀ ℓ j hRH hθ_pos hθ_le hT_ge hδ_lb hδ_ub hδ_le hshift_sm hTℓ_sqrtx
    hV0 hVB hℓ1 hℓj hjK hu_ge2 hu_eq1 W hw₀_lo hw₀_hi
  have hℓK : ℓ ≤ K_bfh θ T := hℓj.trans hjK
  obtain ⟨hT_gt1, hL3_200, _, hL2_26, hL3_6, hL2_31, hT1_e6, hL3_sm,
    _, hℓm1_le, hC1_L2, hc_ge_Kc, hL2_z, hMVT_bd, hδ_ell_8, _⟩ :=
    hsetup hθ_pos (hθ_le.trans hθ₀_le_θ₁) (hT₀_ge_T₁.trans hT_ge) hℓ1 hℓK
  have hT_pos : 0 < T := by linarith
  have hLT_pos : 0 < L_T T := Real.log_pos hT_gt1
  have hL2_100 : (100 : ℝ) ≤ L_2 T := le_trans (by norm_num) hL2_26
  have hL2_pos : 0 < L_2 T := by linarith
  have hT1_ge2 : 2 ≤ T_j 1 T := le_trans (by linarith [Real.add_one_le_exp (6 : ℝ)]) hT1_e6
  have hTmin_le : T_min ≤ T := (le_max_left _ _).trans (hT₁_ge.trans (hT₀_ge_T₁.trans hT_ge))
  have hβℓ_le_θ₀ : β_j ℓ T ≤ θ₀ := by
    have hL2_ge_inv : θ₀⁻¹ ≤ L_2 T := by
      have h1 : Real.exp (Real.exp (θ₀⁻¹)) ≤ T := (le_max_right _ _).trans hT_ge
      have h2 : Real.exp (θ₀⁻¹) ≤ L_T T := by
        unfold L_T; rw [← Real.log_exp (Real.exp (θ₀⁻¹))]; exact Real.log_le_log (Real.exp_pos _) h1
      unfold L_2; rw [← Real.log_exp (θ₀⁻¹)]; exact Real.log_le_log (Real.exp_pos _) h2
    have hβ0_le : beta0 T ≤ θ₀ := by
      unfold beta0
      rw [show -(30 : ℝ) = -((30 : ℕ) : ℝ) by norm_num, Real.rpow_neg hL2_pos.le, Real.rpow_natCast]
      have h1 : θ₀⁻¹ ≤ (L_2 T) ^ 30 := hL2_ge_inv.trans (le_self_pow₀ (by linarith) (by omega))
      simpa [inv_inv] using inv_anti₀ (inv_pos.mpr hθ₀_pos) h1
    exact β_j_le_theta0_of_le_K hθ_pos hθ_le hL2_pos hβ0_le hℓ1 hℓK
  have hW_c_big : K_W ≤ c_bfh ℓ T := by
    have hβ_le_KW : β_j ℓ T ≤ K_W ^ (-(90 : ℝ)) := hβℓ_le_θ₀.trans (min_le_right _ _)
    unfold c_bfh
    calc K_W = (K_W ^ (-(90 : ℝ))) ^ (-(1 / 90 : ℝ)) := by
          rw [← Real.rpow_mul (by linarith)]; norm_num
      _ ≤ (β_j ℓ T) ^ (-(1 / 90 : ℝ)) :=
          Real.rpow_le_rpow_of_nonpos (β_j_pos ℓ hL2_pos) hβ_le_KW (by norm_num)
  -- Index `ℓ = m + 1`
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, ℓ = m + 1 := ⟨ℓ - 1, by omega⟩
  have hm_le : (m : ℝ) ≤ 10 ^ 5 * L_3 T := by simpa [Nat.add_sub_cancel] using hℓm1_le
  obtain ⟨hcm_1e5, hW_pos, hw₀_pos, hμ_pos, hq_ge1, h2qβ, hslack, hu_ge2', hu_1,
    hσ_sq_pos, hlam_le, hsmall, hF_shift, hcross, hWF⟩ :=
    opt_seam_a_params_verify hc hB hC0 hκ hℓj hT_gt1 hL2_26 hL3_200 hL2_31 hT1_e6 hL3_sm
      hδ_lb hδ_ub hδ_le hshift_sm hTℓ_sqrtx hV0 hVB (hβℓ_le_θ₀.trans hθ₀_le) hC1_L2 hW_c_big
      hu_ge2 hu_eq1 hw₀_lo hw₀_hi
  set μ : ℝ := w₀ / (2 * C₁_opt * (z_bfh (m + 1) T) ^ 2)
  set q : ℕ := ⌊μ * w₀ / 2⌋₊
  set σ : ℝ := Real.sqrt (sigma_sq_ell_j (m + 1) j T δ)
  have hσ_pos : 0 < σ := Real.sqrt_pos.mpr hσ_sq_pos
  set lam : ℝ := u / sigma_sq_ell_j (m + 1) j T δ
  set v_F : ℕ → ℂ := fun p => v_x x δ₁ p - v_x (T_j j T) δ p
  set w_F : ℕ → ℂ := fun p => w_x x δ₁ p - w_x (T_j j T) δ p
  set Δ : Fin (m + 1) → ℝ := fun i => Δ_blk C1' (i.1 + 1) T
  set X : Fin (m + 1) → ℝ := fun i => X_blk C1' (i.1 + 1) T
  set B_blk : Fin (m + 1) → ℕ := fun i => ⌊T_j (i.1 + 1) T⌋₊
  set B_F : ℕ := ⌊T_j (m + 1) T⌋₊
  have hB_ge1 : ∀ i : Fin (m + 1), 1 ≤ B_blk i := fun i =>
    Nat.le_floor (by push_cast; linarith [hT1_ge2, T_j_mono (by omega : 1 ≤ i.1 + 1) hT_gt1.le hL2_pos])
  have hBF_ge1 : 1 ≤ B_F := Nat.le_floor (by push_cast; linarith [hT1_ge2, T_j_mono hℓ1 hT_gt1.le hL2_pos])
  set N_prod : ℕ := ∏ i : Fin (m + 1), (B_blk i) ^ (2 * (bfhBumpPoly (Δ i) (X i)).natDegree)
  have hN_ge1 : 1 ≤ N_prod := Finset.one_le_prod fun i _ => Nat.one_le_pow _ _ (hB_ge1 i)
  set X_rat : ℕ := B_F ^ (2 * q) * N_prod
  have hXrat_ge1 : 1 ≤ X_rat := Nat.mul_pos (Nat.one_le_pow _ _ hBF_ge1) hN_ge1
  set M : ℕ := max B_F X_rat
  have hBF_le_M : B_F ≤ M := le_max_left _ _
  have hXrat_le_M : X_rat ≤ M := le_max_right _ _
  have hBM : ∀ i : Fin (m + 1), B_blk i ≤ M := fun i =>
    (Nat.floor_mono (T_j_mono (by have := i.isLt; omega : i.1 + 1 ≤ m + 1) hT_gt1.le hL2_pos)).trans hBF_le_M
  have hSiM : ∀ i : Fin (m + 1), S_block (i.1 + 1) T ⊆ primesUpTo M := fun i _ hp =>
    mem_primesUpTo.mpr ⟨(mem_primesUpTo.mp (S_block_subset_primesUpTo (by omega) T hp)).1.trans (hBM i),
      (mem_primesUpTo.mp (S_block_subset_primesUpTo (by omega) T hp)).2⟩
  have hN_le := block_N_prod_le (C1' := C1') (m := m) hT_gt1.le hL2_pos
  have hlen := seam_a_length_budget hT_gt1 hL2_100 hL2_31 (Nat.floor_le (T_j_pos _ hT_pos).le) h2qβ hN_le hδ_ell_8
  let Ŷ : Fin (m + 1) → SteinhausSpace M → ℝ := fun i =>
    steinhausPrimeBlockSum M (S_block (i.1 + 1) T) (hSiM i) (v_x (T_j j T) δ) (w_x (T_j j T) δ)
  let F_hat : Fin (m + 1) → SteinhausSpace M → ℝ := fun i =>
    steinhausPrimeBlockSum M (S_block (i.1 + 1) T) (hSiM i) v_F w_F
  have hZ_tilted : ∀ μ_s : ℝ, |μ_s| = μ →
      Real.exp (-μ * w₀ + 2) * (Real.exp (-lam * u) *
        (∫ ω : SteinhausSpace M, Real.exp (lam * (∑ i : Fin (m + 1), Ŷ i ω) +
          μ_s * (∑ i : Fin (m + 1), F_hat i ω)) ∂(steinhausMeasure M))) ≤
        Real.exp (300 * (16 * (B + C0 + 10)) ^ 3 + 2) *
          Real.exp (-(u ^ 2 / (2 * sigma_sq_ell_j (m + 1) j T δ)) - κ_target * W) := fun μ_s hμs =>
    opt_seam_a_Z_all_tilted_le hc hB hC0 hκ hℓj hT_gt1 hL2_26 hL2_31 hT1_e6 hL3_sm hδ_lb hδ_le hshift_sm
      (hβℓ_le_θ₀.trans hθ₀_le) hTℓ_sqrtx hσ_sq_pos hlam_le hW_pos hw₀_pos rfl hμs hslack hSiM
      (fun p hp => by rw [hμs]; exact hsmall p hp)
  have hcollapse_sign : ∀ (τ μ_s : ℝ), |μ_s| = μ →
      let I_tail : Fin m → Finset ℤ := fun k => tailGrid (Δ k.succ) τ (10 * c_bfh (k.1 + 2) T)
      let a_win : (Fin m → ℤ) → ℝ := fun n_tail => u - ∑ k : Fin m, gridPoint (Δ k.succ) τ (n_tail k)
      let Eb : Fin (m + 1) → ℤ → ℝ := fun i n =>
        ∫ ω : SteinhausSpace M, Real.exp (μ_s * F_hat i ω) *
          (bfhBumpSq (Δ i) (X i)).eval (Ŷ i ω - gridPoint (Δ i) τ n) ∂(steinhausMeasure M)
      let Ed : Fin (m + 1) → ℤ → ℝ := fun i n =>
        ∫ ω : SteinhausSpace M, Real.exp (μ_s * F_hat i ω) *
          blockDerivEnv (Δ i) (X i) (Ŷ i ω - gridPoint (Δ i) τ n) ∂(steinhausMeasure M)
      let w_blk : Fin (m + 1) → ℝ := fun i =>
        ∑ p ∈ S_block (i.1 + 1) T, (Real.log (p : ℝ) / Real.sqrt (p : ℝ)) * ‖v_x (T_j j T) δ p‖
      (Real.exp (-μ * w₀ + 2) * ∑ n_tail ∈ Fintype.piFinset I_tail, ∑ n₀ ∈ block1Grid (Δ 0) τ (a_win n_tail),
          Eb 0 n₀ * ∏ k : Fin m, Eb k.succ (n_tail k) ≤
        C_B * Real.exp (300 * (16 * (B + C0 + 10)) ^ 3 + 2) * σ⁻¹ *
          Real.exp (-(u ^ 2 / (2 * sigma_sq_ell_j (m + 1) j T δ)) - κ_target * W)) ∧
      (Real.exp (-μ * w₀ + 2) * ((16 / L_T T) * ∑ n_tail ∈ Fintype.piFinset I_tail, ∑ n₀ ∈ block1Grid (Δ 0) τ (a_win n_tail),
          (w_blk 0 * (Ed 0 n₀ * ∏ k : Fin m, Eb k.succ (n_tail k)) +
            ∑ r : Fin m, w_blk r.succ * (Eb 0 n₀ * (Ed r.succ (n_tail r) * ∏ k ∈ Finset.univ.erase r, Eb k.succ (n_tail k))))) ≤
        C_B * Real.exp (300 * (16 * (B + C0 + 10)) ^ 3 + 2) * σ⁻¹ *
          Real.exp (-(u ^ 2 / (2 * sigma_sq_ell_j (m + 1) j T δ)) - κ_target * W)) := fun τ μ_s hμs => by
    have hcol := multiscale_sigma_grid_collapse (M := M) (m := m) (j := j) (τ := τ) (μ_s := μ_s)
      hc hB hC0 hℓj hT_gt1 (le_trans (by norm_num) hL2_26) hL3_6 hL2_31 hT1_e6 hL3_sm hδ_lb hδ_ub
      (hβℓ_le_θ₀.trans (hθ₀_le.trans (by norm_num))) hm_le hV0 hVB (fun hm => hu_ge2' (by omega))
      (fun hm0 => hu_1 (by omega)) hC1_L2 hc_ge_Kc hL2_z hSiM v_F w_F
      (fun p hp => by rw [hμs]; exact hsmall p hp)
      (fun i => by rw [hμs]; exact hcross i)
      (fun i => by rw [← sq_abs μ_s, hμs]; exact hWF i)
    have hZt := hZ_tilted μ_s hμs
    have hCB_nn : 0 ≤ C_B * σ⁻¹ := by positivity
    refine ⟨(mul_le_mul_of_nonneg_left hcol.1 (Real.exp_pos _).le).trans ?_,
      (mul_le_mul_of_nonneg_left hcol.2 (Real.exp_pos _).le).trans ?_⟩
    · calc Real.exp (-μ * w₀ + 2) * (C_B * σ⁻¹ * Real.exp (-lam * u) * _)
          = (C_B * σ⁻¹) * (Real.exp (-μ * w₀ + 2) * (Real.exp (-lam * u) * _)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hZt hCB_nn
        _ = _ := by ring
    · calc Real.exp (-μ * w₀ + 2) * (C_B * σ⁻¹ * Real.exp (-lam * u) * _)
          = (C_B * σ⁻¹) * (Real.exp (-μ * w₀ + 2) * (Real.exp (-lam * u) * _)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hZt hCB_nn
        _ = _ := by ring
  have hTℓ_le_x : T_j (m + 1) T ≤ x := by
    have hTℓ_ge2 : 2 ≤ T_j (m + 1) T := hT1_ge2.trans (T_j_mono hℓ1 hT_gt1.le hL2_pos)
    have hsq := pow_le_pow_left₀ (by linarith only [hTℓ_ge2]) hTℓ_sqrtx 2
    rw [Real.sq_sqrt (by
      by_contra hlt; push Not at hlt
      rw [Real.sqrt_eq_zero_of_nonpos hlt.le] at hTℓ_sqrtx; linarith only [hTℓ_ge2, hTℓ_sqrtx])] at hsq
    nlinarith only [hsq, hTℓ_ge2]
  let F_fn : ℝ → ℝ := fun t => (S_ell_x (m + 1) x T δ₁ t - S_ell_j (m + 1) j T δ t) ^ (2 * q)
  have hF_nn : ∀ t, 0 ≤ F_fn t := fun t => by dsimp only [F_fn]; rw [mul_comm 2 q, pow_mul]; positivity
  have hpt_bridge := fun (τ : ℝ) (n_tail : Fin m → ℤ) (n₀ : ℤ) =>
    opt_seam_a_grid_point_bridge (M := M) hc hB hC0 hℓj hT_gt1 hL2_26 hL3_200 hL3_6 hL2_31 hT1_ge2
      hδ_lb hC1_L2 hcm_1e5 hTℓ_le_x hw₀_pos hμ_pos hq_ge1 rfl hBF_le_M hXrat_le_M hlen.1
      hF_shift hsmall hSiM τ n_tail n₀
  set E_ev : Set ℝ := G_ell_j V T δ (m + 1) j u ∩ {t | w₀ < S_ell_x (m + 1) x T δ₁ t - S_ell_j (m + 1) j T δ t}
  let g_fn : ℝ → ℝ := fun t => if t ∈ G_ell_j V T δ (m + 1) j u then F_fn t else 0
  have hg_nn : ∀ t, 0 ≤ g_fn t := fun t => by dsimp only [g_fn]; split_ifs <;> [exact hF_nn t; exact le_rfl]
  have hg_ge : ∀ t ∈ E_ev, w₀ ^ (2 * q) ≤ g_fn t := fun t ht => by
    dsimp only [g_fn]; rw [ite_eq_left ht.1]; exact pow_le_pow_left₀ hw₀_pos.le ht.2.le (2 * q)
  have hw₀_pow_pos : 0 < w₀ ^ (2 * q) := pow_pos hw₀_pos (2 * q)
  refine (markov_disc T hg_nn hw₀_pow_pos hg_ge).trans ?_
  obtain ⟨τ, _, hphase⟩ := exists_good_phase_G_ell_j_disc (C1' := C1') hℓj hT_gt1.le hL2_100 hT1_ge2
    (by dsimp only [C1']; linarith) hcm_1e5 (fun hm => hu_ge2' (by omega)) F_fn hF_nn
  dsimp only at hphase
  set I_tail : Fin m → Finset ℤ := fun k => tailGrid (Δ k.succ) τ (10 * c_bfh (k.1 + 2) T)
  set a_win : (Fin m → ℤ) → ℝ := fun n_tail => u - ∑ k : Fin m, gridPoint (Δ k.succ) τ (n_tail k)
  let Eb_p : Fin (m + 1) → ℤ → ℝ := fun i n =>
    ∫ ω : SteinhausSpace M, Real.exp (μ * F_hat i ω) * (bfhBumpSq (Δ i) (X i)).eval (Ŷ i ω - gridPoint (Δ i) τ n) ∂(steinhausMeasure M)
  let Eb_m : Fin (m + 1) → ℤ → ℝ := fun i n =>
    ∫ ω : SteinhausSpace M, Real.exp ((-μ) * F_hat i ω) * (bfhBumpSq (Δ i) (X i)).eval (Ŷ i ω - gridPoint (Δ i) τ n) ∂(steinhausMeasure M)
  let Ed_p : Fin (m + 1) → ℤ → ℝ := fun i n =>
    ∫ ω : SteinhausSpace M, Real.exp (μ * F_hat i ω) * blockDerivEnv (Δ i) (X i) (Ŷ i ω - gridPoint (Δ i) τ n) ∂(steinhausMeasure M)
  let Ed_m : Fin (m + 1) → ℤ → ℝ := fun i n =>
    ∫ ω : SteinhausSpace M, Real.exp ((-μ) * F_hat i ω) * blockDerivEnv (Δ i) (X i) (Ŷ i ω - gridPoint (Δ i) τ n) ∂(steinhausMeasure M)
  let w_blk : Fin (m + 1) → ℝ := fun i =>
    ∑ p ∈ S_block (i.1 + 1) T, (Real.log (p : ℝ) / Real.sqrt (p : ℝ)) * ‖v_x (T_j j T) δ p‖
  have hN_ge := hLG_E0.1 T ((le_max_left T_LG T_N).trans ((le_max_left _ 10).trans hTmin_le))
  have hN_pos : 0 < (Zeta23.Ncount T (2 * T) : ℝ) :=
    lt_of_lt_of_le (mul_pos (div_pos hT_pos (mul_pos (by norm_num) Real.pi_pos)) hLT_pos) hN_ge
  have hT_piN : T / (Real.pi * (Zeta23.Ncount T (2 * T) : ℝ)) ≤ 8 / L_T T := by
    rw [div_le_div_iff₀ (mul_pos Real.pi_pos hN_pos) hLT_pos]
    have h1 := mul_le_mul_of_nonneg_left hN_ge (by positivity : 0 ≤ 8 * Real.pi)
    have heq : 8 * Real.pi * (T / (8 * Real.pi) * Real.log T) = T * L_T T := by unfold L_T; field_simp [Real.pi_ne_zero]
    linarith
  have herr_le1 : C_LG * ((X_rat : ℝ) * (X_rat : ℝ) ^ ((3 : ℝ) / 2) *
      (Real.log (2 * (X_rat : ℝ) * (X_rat : ℝ) * T)) ^ ((5 : ℝ) / 2) / (T * Real.log T)) ≤ 1 := by
    have hLT1 : 1 ≤ L_T T := le_trans (by linarith) ((le_self_pow₀ (by linarith) (by decide)).trans hL2_31)
    have hX12_T : (X_rat : ℝ) * (X_rat : ℝ) ≤ T := hlen.1.trans (div_le_self hT_pos.le (one_le_pow₀ hLT1))
    have hlog_le : Real.log (2 * (X_rat : ℝ) * (X_rat : ℝ) * T) ≤ Real.log (2 * T ^ 3) := by
      refine Real.log_le_log (by positivity) ?_
      have h1 : (X_rat : ℝ) * (X_rat : ℝ) ≤ T ^ 2 := hX12_T.trans (le_self_pow₀ hT_gt1.le (by decide))
      have hmul := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 2)) hT_pos.le
      linarith only [hmul, show 2 * ((X_rat : ℝ) * (X_rat : ℝ)) * T = 2 * (X_rat : ℝ) * (X_rat : ℝ) * T by ring,
        show 2 * T ^ 2 * T = 2 * T ^ 3 by ring]
    have h2X_ge1 : (1 : ℝ) ≤ 2 * (X_rat : ℝ) * (X_rat : ℝ) * T := by
      have h1 : (1 : ℝ) ≤ (X_rat : ℝ) * (X_rat : ℝ) := by exact_mod_cast Nat.mul_pos hXrat_ge1 hXrat_ge1
      have h2 : (1 : ℝ) ≤ ((X_rat : ℝ) * (X_rat : ℝ)) * T := one_le_mul_of_one_le_of_one_le h1 hT_gt1.le
      linarith only [h2, show 2 * (X_rat : ℝ) * (X_rat : ℝ) * T = 2 * (((X_rat : ℝ) * (X_rat : ℝ)) * T) by ring]
    have hrpow_le := Real.rpow_le_rpow (Real.log_nonneg h2X_ge1) hlog_le (by norm_num : (0 : ℝ) ≤ 5 / 2)
    have hnum_le := mul_le_mul hlen.2 hrpow_le (Real.rpow_nonneg (Real.log_nonneg h2X_ge1) _) (div_nonneg hT_pos.le (pow_nonneg hLT_pos.le 5))
    have hdiv_eq : (T / (L_T T) ^ 5) * (Real.log (2 * T ^ 3)) ^ ((5 : ℝ) / 2) / (T * Real.log T) =
        (Real.log (2 * T ^ 3)) ^ ((5 : ℝ) / 2) / (L_T T) ^ 6 := by unfold L_T; field_simp [hT_pos.ne', hLT_pos.ne']
    calc C_LG * ((X_rat : ℝ) * (X_rat : ℝ) ^ ((3 : ℝ) / 2) *
            (Real.log (2 * (X_rat : ℝ) * (X_rat : ℝ) * T)) ^ ((5 : ℝ) / 2) / (T * Real.log T))
        ≤ C_LG * (((T / (L_T T) ^ 5) * (Real.log (2 * T ^ 3)) ^ ((5 : ℝ) / 2)) / (T * Real.log T)) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hnum_le (mul_nonneg hT_pos.le hLT_pos.le)) hCLG_pos.le
      _ = C_LG * ((Real.log (2 * T ^ 3)) ^ ((5 : ℝ) / 2) / (L_T T) ^ 6) := by rw [hdiv_eq]
      _ ≤ 1 := hMVT_bd
  have hterm : ∀ n_tail ∈ Fintype.piFinset I_tail, ∀ n₀ ∈ block1Grid (Δ 0) τ (a_win n_tail),
      E_disc T (fun t => F_fn t *
        ((bfhBumpSq (Δ 0) (X 0)).eval (Y_block 1 (T_j j T) T δ t - gridPoint (Δ 0) τ n₀) *
          ∏ k : Fin m, (bfhBumpSq (Δ k.succ) (X k.succ)).eval
            (Y_block (k.1 + 2) (T_j j T) T δ t - gridPoint (Δ k.succ) τ (n_tail k)))) / w₀ ^ (2 * q) ≤
      40003 * Real.exp (-μ * w₀ + 2) * (Eb_p 0 n₀ * ∏ k : Fin m, Eb_p k.succ (n_tail k) +
        Eb_m 0 n₀ * ∏ k : Fin m, Eb_m k.succ (n_tail k)) +
      2 * (Real.exp (-μ * w₀ + 2) * ((16 / L_T T) *
        ((w_blk 0 * (Ed_p 0 n₀ * ∏ k : Fin m, Eb_p k.succ (n_tail k)) +
            ∑ r : Fin m, w_blk r.succ * (Eb_p 0 n₀ * (Ed_p r.succ (n_tail r) * ∏ k ∈ Finset.univ.erase r, Eb_p k.succ (n_tail k)))) +
         (w_blk 0 * (Ed_m 0 n₀ * ∏ k : Fin m, Eb_m k.succ (n_tail k)) +
            ∑ r : Fin m, w_blk r.succ * (Eb_m 0 n₀ * (Ed_m r.succ (n_tail r) * ∏ k ∈ Finset.univ.erase r, Eb_m k.succ (n_tail k))))))) := fun n_tail _ n₀ _ => by
    obtain ⟨c_H, hdet_sq, hdiag_le, hsh_le⟩ := hpt_bridge τ n_tail n₀
    rw [show (fun t => F_fn t *
        ((bfhBumpSq (Δ 0) (X 0)).eval (Y_block 1 (T_j j T) T δ t - gridPoint (Δ 0) τ n₀) *
          ∏ k : Fin m, (bfhBumpSq (Δ k.succ) (X k.succ)).eval
            (Y_block (k.1 + 2) (T_j j T) T δ t - gridPoint (Δ k.succ) τ (n_tail k)))) =
        fun t => ‖ratPoly X_rat X_rat c_H t‖ ^ 2 from funext hdet_sq]
    change ratZeroAvg X_rat X_rat T c_H / w₀ ^ (2 * q) ≤ _
    have hlg := (abs_le.mp (hLG_E0.2 hRH X_rat X_rat T c_H hXrat_ge1 hXrat_ge1
      ((le_max_left T_LG T_N).trans ((le_max_left _ 10).trans hTmin_le)))).2
    have hdiag_nn := ratDiag_nonneg X_rat X_rat c_H
    have hsh_abs : -(T / (Real.pi * (Zeta23.Ncount T (2 * T) : ℝ))) * ratShift X_rat X_rat c_H ≤
        (8 / L_T T) * |ratShift X_rat X_rat c_H| := by
      have h1 : -(T / (Real.pi * (Zeta23.Ncount T (2 * T) : ℝ))) * ratShift X_rat X_rat c_H ≤
          (T / (Real.pi * (Zeta23.Ncount T (2 * T) : ℝ))) * |ratShift X_rat X_rat c_H| := by
        have hnn : (0 : ℝ) ≤ T / (Real.pi * (Zeta23.Ncount T (2 * T) : ℝ)) := by positivity
        nlinarith only [neg_le_abs (ratShift X_rat X_rat c_H), hnn]
      exact h1.trans (mul_le_mul_of_nonneg_right hT_piN (abs_nonneg _))
    have herr_diag : C_LG * ((X_rat : ℝ) * (X_rat : ℝ) ^ ((3 : ℝ) / 2) *
        (Real.log (2 * (X_rat : ℝ) * (X_rat : ℝ) * T)) ^ ((5 : ℝ) / 2) / (T * Real.log T)) * ratDiag X_rat X_rat c_H ≤
        ratDiag X_rat X_rat c_H := mul_le_of_le_one_left hdiag_nn herr_le1
    have havg_le : ratZeroAvg X_rat X_rat T c_H ≤ 2 * ratDiag X_rat X_rat c_H + (8 / L_T T) * |ratShift X_rat X_rat c_H| := by
      linarith only [hlg, hsh_abs, herr_diag]
    have hdiv := div_le_div_of_nonneg_right havg_le hw₀_pow_pos.le
    rw [add_div, mul_div_assoc (2 : ℝ)] at hdiv
    have h2 := mul_le_mul_of_nonneg_left hdiag_le (by norm_num : (0 : ℝ) ≤ 2)
    have hsum_le : 2 * (ratDiag X_rat X_rat c_H / w₀ ^ (2 * q)) +
        (8 / L_T T) * |ratShift X_rat X_rat c_H| / w₀ ^ (2 * q) ≤
        2 * (Real.exp (-μ * w₀ + 2) * (Eb_p 0 n₀ * ∏ k : Fin m, Eb_p k.succ (n_tail k) +
          Eb_m 0 n₀ * ∏ k : Fin m, Eb_m k.succ (n_tail k))) +
        (40001 * Real.exp (-μ * w₀ + 2) * (Eb_p 0 n₀ * ∏ k : Fin m, Eb_p k.succ (n_tail k) +
          Eb_m 0 n₀ * ∏ k : Fin m, Eb_m k.succ (n_tail k)) +
        2 * (Real.exp (-μ * w₀ + 2) * ((16 / L_T T) *
          ((w_blk 0 * (Ed_p 0 n₀ * ∏ k : Fin m, Eb_p k.succ (n_tail k)) +
              ∑ r : Fin m, w_blk r.succ * (Eb_p 0 n₀ * (Ed_p r.succ (n_tail r) * ∏ k ∈ Finset.univ.erase r, Eb_p k.succ (n_tail k)))) +
           (w_blk 0 * (Ed_m 0 n₀ * ∏ k : Fin m, Eb_m k.succ (n_tail k)) +
              ∑ r : Fin m, w_blk r.succ * (Eb_m 0 n₀ * (Ed_m r.succ (n_tail r) * ∏ k ∈ Finset.univ.erase r, Eb_m k.succ (n_tail k)))))))) :=
      add_le_add h2 hsh_le
    refine (hdiv.trans hsum_le).trans_eq ?_; ring
  have hdiv_phase : E_disc T g_fn / w₀ ^ (2 * q) ≤
      4 * ∑ n_tail ∈ Fintype.piFinset I_tail, ∑ n₀ ∈ block1Grid (Δ 0) τ (a_win n_tail),
        E_disc T (fun t => F_fn t *
          ((bfhBumpSq (Δ 0) (X 0)).eval (Y_block 1 (T_j j T) T δ t - gridPoint (Δ 0) τ n₀) *
            ∏ k : Fin m, (bfhBumpSq (Δ k.succ) (X k.succ)).eval
              (Y_block (k.1 + 2) (T_j j T) T δ t - gridPoint (Δ k.succ) τ (n_tail k)))) / w₀ ^ (2 * q) := by
    refine (div_le_div_of_nonneg_right hphase hw₀_pow_pos.le).trans_eq ?_
    rw [mul_div_assoc, Finset.sum_div]; congr 1; refine Finset.sum_congr rfl fun _ _ => Finset.sum_div _ _ _
  have hsum := Finset.sum_le_sum fun n_tail hnt => Finset.sum_le_sum fun n₀ hn₀ => hterm n_tail hnt n₀ hn₀
  have hcol_p := hcollapse_sign τ μ (abs_of_pos hμ_pos)
  have hcol_m := hcollapse_sign τ (-μ) (by rw [abs_neg, abs_of_pos hμ_pos])
  set RHS := C_B * Real.exp (300 * (16 * (B + C0 + 10)) ^ 3 + 2) * σ⁻¹ *
    Real.exp (-(u ^ 2 / (2 * sigma_sq_ell_j (m + 1) j T δ)) - κ_target * W)
  have hRHS_nn : 0 ≤ RHS := by positivity
  have hsplit_sum := double_sum_combine (Fintype.piFinset I_tail) (fun n_tail => block1Grid (Δ 0) τ (a_win n_tail))
    (40003 * Real.exp (-μ * w₀ + 2)) (2 : ℝ) (Real.exp (-μ * w₀ + 2) * (16 / L_T T))
    (fun n_tail n₀ => Eb_p 0 n₀ * ∏ k : Fin m, Eb_p k.succ (n_tail k))
    (fun n_tail n₀ => Eb_m 0 n₀ * ∏ k : Fin m, Eb_m k.succ (n_tail k))
    (fun n_tail n₀ => w_blk 0 * (Ed_p 0 n₀ * ∏ k : Fin m, Eb_p k.succ (n_tail k)) +
      ∑ r : Fin m, w_blk r.succ * (Eb_p 0 n₀ * (Ed_p r.succ (n_tail r) * ∏ k ∈ Finset.univ.erase r, Eb_p k.succ (n_tail k))))
    (fun n_tail n₀ => w_blk 0 * (Ed_m 0 n₀ * ∏ k : Fin m, Eb_m k.succ (n_tail k)) +
      ∑ r : Fin m, w_blk r.succ * (Eb_m 0 n₀ * (Ed_m r.succ (n_tail r) * ∏ k ∈ Finset.univ.erase r, Eb_m k.succ (n_tail k))))
  have hsum_eq : ∑ n_tail ∈ Fintype.piFinset I_tail, ∑ n₀ ∈ block1Grid (Δ 0) τ (a_win n_tail),
        (40003 * Real.exp (-μ * w₀ + 2) * (Eb_p 0 n₀ * ∏ k : Fin m, Eb_p k.succ (n_tail k) +
          Eb_m 0 n₀ * ∏ k : Fin m, Eb_m k.succ (n_tail k)) +
        2 * (Real.exp (-μ * w₀ + 2) * ((16 / L_T T) *
          ((w_blk 0 * (Ed_p 0 n₀ * ∏ k : Fin m, Eb_p k.succ (n_tail k)) +
              ∑ r : Fin m, w_blk r.succ * (Eb_p 0 n₀ * (Ed_p r.succ (n_tail r) * ∏ k ∈ Finset.univ.erase r, Eb_p k.succ (n_tail k)))) +
           (w_blk 0 * (Ed_m 0 n₀ * ∏ k : Fin m, Eb_m k.succ (n_tail k)) +
              ∑ r : Fin m, w_blk r.succ * (Eb_m 0 n₀ * (Ed_m r.succ (n_tail r) * ∏ k ∈ Finset.univ.erase r, Eb_m k.succ (n_tail k)))))))) =
      40003 * (Real.exp (-μ * w₀ + 2) * ∑ n_tail ∈ Fintype.piFinset I_tail, ∑ n₀ ∈ block1Grid (Δ 0) τ (a_win n_tail),
            Eb_p 0 n₀ * ∏ k : Fin m, Eb_p k.succ (n_tail k)) +
      40003 * (Real.exp (-μ * w₀ + 2) * ∑ n_tail ∈ Fintype.piFinset I_tail, ∑ n₀ ∈ block1Grid (Δ 0) τ (a_win n_tail),
            Eb_m 0 n₀ * ∏ k : Fin m, Eb_m k.succ (n_tail k)) +
      2 * (Real.exp (-μ * w₀ + 2) * ((16 / L_T T) * ∑ n_tail ∈ Fintype.piFinset I_tail, ∑ n₀ ∈ block1Grid (Δ 0) τ (a_win n_tail),
            (w_blk 0 * (Ed_p 0 n₀ * ∏ k : Fin m, Eb_p k.succ (n_tail k)) +
              ∑ r : Fin m, w_blk r.succ * (Eb_p 0 n₀ * (Ed_p r.succ (n_tail r) * ∏ k ∈ Finset.univ.erase r, Eb_p k.succ (n_tail k))))) +
          Real.exp (-μ * w₀ + 2) * ((16 / L_T T) * ∑ n_tail ∈ Fintype.piFinset I_tail, ∑ n₀ ∈ block1Grid (Δ 0) τ (a_win n_tail),
            (w_blk 0 * (Ed_m 0 n₀ * ∏ k : Fin m, Eb_m k.succ (n_tail k)) +
              ∑ r : Fin m, w_blk r.succ * (Eb_m 0 n₀ * (Ed_m r.succ (n_tail r) * ∏ k ∈ Finset.univ.erase r, Eb_m k.succ (n_tail k)))))) := by
    have hmul_assoc : ∀ x y z : ℝ, x * (y * z) = (x * y) * z := fun _ _ _ => (mul_assoc _ _ _).symm
    simp_rw [hmul_assoc (Real.exp (-μ * w₀ + 2))]
    rw [hsplit_sum]; ring
  rw [hsum_eq] at hsum
  have hsum_le : ∑ n_tail ∈ Fintype.piFinset I_tail, ∑ n₀ ∈ block1Grid (Δ 0) τ (a_win n_tail),
        E_disc T (fun t => F_fn t *
          ((bfhBumpSq (Δ 0) (X 0)).eval (Y_block 1 (T_j j T) T δ t - gridPoint (Δ 0) τ n₀) *
            ∏ k : Fin m, (bfhBumpSq (Δ k.succ) (X k.succ)).eval
              (Y_block (k.1 + 2) (T_j j T) T δ t - gridPoint (Δ k.succ) τ (n_tail k)))) / w₀ ^ (2 * q) ≤
      80010 * RHS := by
    linarith only [hsum, hcol_p.1, hcol_p.2, hcol_m.1, hcol_m.2]
  have hfin := hdiv_phase.trans (mul_le_mul_of_nonneg_left hsum_le (by norm_num))
  refine hfin.trans ?_; dsimp only [C_final, RHS]; nlinarith only [hRHS_nn]

/-! ## 4. Concrete Non-Vacuity Witness -/

/-- Concrete non-vacuity witness for `OptLambdaSeamA`:
instantiates `opt_lambda_seam_a_shifted_disc` at `c = 2π`, `B = 60`, `C0 = 100`, `κ_target = 10`. -/
example :
    ∃ C θ₀ T₀ : ℝ, 0 < C ∧ 0 < θ₀ ∧ θ₀ ≤ 1 / 100 ∧
      Real.exp (Real.exp (Real.exp (Real.exp 3))) ≤ T₀ := by
  obtain ⟨C, θ₀, T₀, hC, hθ₀, hθ₁, hT₀, _⟩ :=
    opt_lambda_seam_a_shifted_disc (c := 2 * Real.pi) (B := 60) (C0 := 100) (κ_target := 10)
      (by positivity) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨C, θ₀, T₀, hC, hθ₀, hθ₁, hT₀⟩

end

end MultiscaleBulk.OptB2Closure
