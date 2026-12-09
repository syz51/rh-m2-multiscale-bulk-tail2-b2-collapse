/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import MultiscaleBulk.OptB2Closure.OptLambdaRange2Aux

/-!
# Paper B2-5 v2.0.0 — General-`k` Range-2 Zero-Floor Bad-Increment Bound (`OptLambdaRange2BadInc`)

Modular helper shard for `OptLambdaRange2` providing `opt_range2_bad_inc_prob_le`:
pure-Gaussian zero-floor bound for `G_{ℓ-1}^{(j)}(u) ∩ {2 c_ℓ < |S_ℓ^{(j)} - S_{ℓ-1}^{(j)}|}`
via `S_ell_j_sub_prev_eq_Y_block`, `prop32_G_ell_j_prime{,Sq}_block_prob_of_bound`, and
`seam_b_sigma_to_Ldelta`, yielding `-(20 k + 20) c_ℓ` exponential decay with zero `-4000 L_2` floor.
-/

set_option autoImplicit false

open scoped BigOperators Classical
open Complex Real Finset MeasureTheory Set Filter
open MultiscaleBulk.Bulk
open HardGapBarrier1
open MicroWindow
open MicroWindow.SeamC
  (L_delta P_disc E_cont E_disc c_prime Z_lam Z_lam_nonneg beta0 primeIoc primeIoc_prime P_disc_mono)
open MicroWindow.Localization (primeBlockSum)
open MicroWindow.SeamAB

namespace MultiscaleBulk.OptB2Closure

noncomputable section

private lemma pow_neg_90_le_inv_100 {K : ℝ} (hK : 100 ≤ K) : K ^ (-(90 : ℝ)) ≤ 1 / 100 := by
  have hK1 : 1 ≤ K := by linarith only [hK]
  rw [show -(90 : ℝ) = -((90 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by linarith only [hK1]), Real.rpow_natCast,
    show (1 / 100 : ℝ) = (100 : ℝ)⁻¹ by norm_num, inv_le_inv₀ (pow_pos (by linarith only [hK1]) 90) (by norm_num)]
  exact hK.trans (le_self_pow₀ hK1 (by decide))

private lemma pow_neg_89_le_inv_two_mul {K : ℝ} (hK : 2 ≤ K) : K ^ (-(89 : ℝ)) ≤ (2 * K)⁻¹ := by
  have hK1 : 1 ≤ K := by linarith only [hK]
  rw [show -(89 : ℝ) = -((89 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by linarith only [hK1]), Real.rpow_natCast,
    inv_le_inv₀ (pow_pos (by linarith only [hK1]) 89) (by linarith only [hK1])]
  have h2_le : (2 : ℝ) ≤ K ^ 88 := hK.trans (le_self_pow₀ hK1 (by decide))
  rw [pow_succ', mul_comm (2 : ℝ) K]
  exact mul_le_mul_of_nonneg_left h2_le (by linarith only [hK1])

set_option maxHeartbeats 600000 in
/-- Zero-floor bound for `G_{ℓ-1}^{(j)}(u) ∩ {2 c_ℓ < |S_ℓ^{(j)} - S_{ℓ-1}^{(j)}|}` (`2 ≤ ℓ ≤ j ≤ K`)
via `S_ell_j_sub_prev_eq_Y_block`, `prop32_G_ell_j_prime{,Sq}_block_prob_of_bound`, and
`seam_b_sigma_to_Ldelta`: yields `-(20 k + 20) c_ℓ` exponential decay with zero `-4000 L_2` floor! -/
lemma opt_range2_bad_inc_prob_le {c B C0 k : ℝ} (hc : 0 < c) (hB : 1 ≤ B) (hC0 : 1 ≤ C0) (hk : 0 < k) :
    ∃ C C' θ₀ T₀ : ℝ, 0 < C ∧ 0 < C' ∧ 0 < θ₀ ∧ θ₀ ≤ 1 / 100 ∧
      Real.exp (Real.exp (Real.exp (Real.exp 3))) ≤ T₀ ∧
      ∀ {θ T δ V u : ℝ} {ℓ j : ℕ},
        RiemannHypothesis → 0 < θ → θ ≤ θ₀ → T₀ ≤ T →
        c / MicroWindow.SeamC.L_T T ≤ δ →
        δ * MicroWindow.SeamC.L_T T ≤ (MicroWindow.SeamC.L_2 T) ^ (13 : ℕ) →
        δ ≤ 1 / 2 → 0 < V → V ≤ B * MicroWindow.SeamC.L_2 T →
        2 ≤ ℓ → ℓ ≤ j → j ≤ K_bfh θ T →
        (2 ≤ ℓ - 1 → u ∈ Set.Icc (L_ell' V (ℓ - 1) T) (U_ell' V (ℓ - 1) T)) →
        (ℓ - 1 = 1 → |u| ≤ (B + C0 + 2) * MicroWindow.SeamC.L_2 T) →
        P_disc T (G_ell_j V T δ (ℓ - 1) j u ∩
            {t | 2 * c_bfh ℓ T < |S_ell_j ℓ j T δ t - S_ell_j (ℓ - 1) j T δ t|}) ≤
          C * (L_delta δ) ^ (-(1 / 2 : ℝ)) *
            Real.exp (-(u ^ 2 / L_delta δ) - (20 * k + 20) * c_bfh ℓ T + C' * (z_bfh (ℓ - 1) T) ^ 2) := by
  obtain ⟨C_32, θ_32, T_32, hC32_pos, hθ32_pos, hθ32_le, hT32_e4, hprop32⟩ :=
    prop32_G_ell_j_both hc hB hC0
  obtain ⟨θ_ms, T_ms, hθms_pos, _, _, hsetup⟩ :=
    exists_T0_multiscale hc hB hC0 one_pos (by norm_num : (10 : ℝ) ≤ 12)
  set A_c : ℝ := 1 + |Real.log (1 / c)|
  have hAc1 : 1 ≤ A_c := by dsimp only [A_c]; linarith only [abs_nonneg (Real.log (1 / c))]
  set K_c : ℝ := (10 ^ 10 * (10 * k + 11) * A_c ^ 2) ^ 2
  have hKc_big : (10 ^ 20 : ℝ) ≤ K_c := by
    dsimp only [K_c]
    have h1 : (10 ^ 10 : ℝ) ≤ 10 ^ 10 * (10 * k + 11) * A_c ^ 2 := by nlinarith only [hk, hAc1]
    have h2 := pow_le_pow_left₀ (by norm_num) h1 2; norm_num at h2 ⊢; exact h2
  have hKc1 : 1 ≤ K_c := le_trans (by norm_num) hKc_big
  set C' : ℝ := 4 * (B + C0 + 10) ^ 2 * (15000 * (1 + |Real.log (1 / c)|) ^ 2)
  set θ₀ : ℝ := min (min θ_32 θ_ms) (K_c ^ (-(90 : ℝ)))
  set T₀ : ℝ := max (max T_32 T_ms) (max (Real.exp (Real.exp (K_c ^ 3))) (Real.exp (Real.exp (4 * |Real.log c| + 100))))
  refine ⟨12 * C_32, C', θ₀, T₀, by positivity, by positivity,
    lt_min (lt_min hθ32_pos hθms_pos) (Real.rpow_pos_of_pos (by linarith only [hKc1]) _),
    ((min_le_left _ _).trans (min_le_left _ _)).trans hθ32_le,
    hT32_e4.trans ((le_max_left _ _).trans (le_max_left _ _)), ?_⟩
  intro θ T δ V u ℓ j hRH hθ_pos hθ_le hT hδ_lb hδ_ub hδ_half hV0 hVB hℓ2 hℓj hjK hu2 hu1
  have hθ_32 : θ ≤ θ_32 := hθ_le.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hθ_ms : θ ≤ θ_ms := hθ_le.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hθ_Kc : θ ≤ K_c ^ (-(90 : ℝ)) := hθ_le.trans (min_le_right _ _)
  have hT_32 : T_32 ≤ T := ((le_max_left _ _).trans (le_max_left _ _)).trans hT
  have hT_ms : T_ms ≤ T := ((le_max_right _ _).trans (le_max_left _ _)).trans hT
  have hT_logc : Real.exp (Real.exp (4 * |Real.log c| + 100)) ≤ T := ((le_max_right _ _).trans (le_max_right _ _)).trans hT
  have hℓm1_1 : 1 ≤ ℓ - 1 := by omega
  have hℓm1_j : ℓ - 1 ≤ j := by omega
  obtain ⟨hT_gt1, hL3_200, _, hL2_26, _, hL2_31, hT1_e6, hL3_sm, _, _, _, _, _, _, _, ha_half⟩ :=
    hsetup hθ_pos hθ_ms hT_ms hℓm1_1 (hℓm1_j.trans hjK)
  have hT_pos : 0 < T := by linarith only [hT_gt1]
  have hLT_pos : 0 < MicroWindow.SeamC.L_T T := Real.log_pos hT_gt1
  have hL2_1000 : 1000 ≤ MicroWindow.SeamC.L_2 T := le_trans (by norm_num) hL2_26
  have hL2_pos : 0 < MicroWindow.SeamC.L_2 T := by linarith only [hL2_1000]
  have hδ_pos : 0 < δ := lt_of_lt_of_le (div_pos hc hLT_pos) hδ_lb
  have hT1_ge2 : 2 ≤ T_j 1 T := le_trans (by linarith [Real.add_one_le_exp (6 : ℝ)]) hT1_e6
  have hT1_e4 : Real.exp 4 ≤ T_j 1 T := (Real.exp_le_exp.mpr (by norm_num)).trans hT1_e6
  have hβℓ_le_Kc : β_j ℓ T ≤ K_c ^ (-(90 : ℝ)) := by
    by_cases hβ0 : beta0 T ≤ θ
    · exact (β_j_le_theta hθ_pos hL2_pos hβ0 (hℓj.trans hjK)).trans hθ_Kc
    · push Not at hβ0
      have hK1 : K_bfh θ T = 1 := by
        unfold K_bfh
        have hneg : Real.log (θ / beta0 T) / Real.log (101 / 100) ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg (Real.log_nonpos (div_pos hθ_pos (beta0_pos hL2_pos)).le
            ((div_le_one (beta0_pos hL2_pos)).mpr hβ0.le)) (Real.log_nonneg (by norm_num))
        rw [Nat.floor_eq_zero.mpr (lt_of_le_of_lt hneg one_pos)]
      have : ℓ ≤ 1 := (hℓj.trans hjK).trans_eq hK1; omega
  have hβℓ_le100 : β_j ℓ T ≤ 1 / 100 :=
    hβℓ_le_Kc.trans (pow_neg_90_le_inv_100 (le_trans (by norm_num) hKc_big))
  have hβm1_le1 : β_j (ℓ - 1) T ≤ 1 := (β_j_mono (by omega) hL2_pos).trans (hβℓ_le100.trans (by norm_num))
  have hcℓ_ge_Kc : K_c ≤ c_bfh ℓ T := by
    unfold c_bfh
    calc K_c = (K_c ^ (-(90 : ℝ))) ^ (-(1 / 90 : ℝ)) := by rw [← Real.rpow_mul (by linarith only [hKc1])]; norm_num
      _ ≤ (β_j ℓ T) ^ (-(1 / 90 : ℝ)) := Real.rpow_le_rpow_of_nonpos (β_j_pos ℓ hL2_pos) hβℓ_le_Kc (by norm_num)
  have hcℓ_pos : 0 < c_bfh ℓ T := lt_of_lt_of_le (by linarith only [hKc1]) hcℓ_ge_Kc
  have hzℓ_ge1 : 1 ≤ z_bfh ℓ T := by
    unfold z_bfh; rw [one_div, Real.log_inv]
    have h1 := Real.log_le_log (β_j_pos ℓ hL2_pos) hβℓ_le100; rw [one_div, Real.log_inv] at h1
    have h2 : 1 ≤ Real.log 100 := by rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
    linarith only [h1, h2]
  have hzm1_ge1 : 1 ≤ z_bfh (ℓ - 1) T := by
    refine hzℓ_ge1.trans ?_; unfold z_bfh
    exact Real.log_le_log (one_div_pos.mpr (β_j_pos ℓ hL2_pos))
      (one_div_le_one_div_of_le (β_j_pos (ℓ - 1) hL2_pos) (β_j_mono (by omega) hL2_pos))
  set P_blk : Finset ℕ := S_block ℓ T
  have hP_eq : P_blk = primeIoc (T_j (ℓ - 1) T) (T_j ℓ T) := by
    dsimp only [P_blk]; unfold S_block; simp only [show ℓ ≠ 1 by omega, ↓reduceIte]
  have hP_pr : ∀ p ∈ P_blk, Nat.Prime p := fun p hp => by rw [hP_eq] at hp; exact primeIoc_prime _ _ p hp
  have hP_gt : ∀ p ∈ P_blk, T_j (ℓ - 1) T < (p : ℝ) := fun p hp => by
    rw [hP_eq] at hp
    exact Nat.lt_of_floor_lt (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).1
  set X_P : ℕ := ⌊T_j ℓ T⌋₊
  have hTℓ_ge2 : 2 ≤ T_j ℓ T := hT1_ge2.trans (T_j_mono (by omega) hT_gt1.le hL2_pos)
  have hXP1 : 1 ≤ X_P := Nat.le_floor (by norm_num; linarith only [hTℓ_ge2])
  have hP_le : ∀ p ∈ P_blk, p ≤ X_P := fun p hp => by rw [hP_eq] at hp; exact (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).2
  set γ_p : ℕ → ℂ := v_x (T_j j T) δ
  set γ_sq : ℕ → ℂ := w_x (T_j j T) δ
  have hsub_ev : G_ell_j V T δ (ℓ - 1) j u ∩ {t | 2 * c_bfh ℓ T < |S_ell_j ℓ j T δ t - S_ell_j (ℓ - 1) j T δ t|} ⊆
      (G_ell_j V T δ (ℓ - 1) j u ∩ {t | c_bfh ℓ T < ‖∑ p ∈ P_blk, γ_p p * (p : ℂ) ^ (-(t : ℂ) * Complex.I)‖}) ∪
      (G_ell_j V T δ (ℓ - 1) j u ∩ {t | c_bfh ℓ T < ‖∑ p ∈ P_blk, γ_sq p * ((p ^ 2 : ℕ) : ℂ) ^ (-(t : ℂ) * Complex.I)‖}) := by
    intro t ⟨hG, hgt⟩
    change 2 * c_bfh ℓ T < |S_ell_j ℓ j T δ t - S_ell_j (ℓ - 1) j T δ t| at hgt
    rw [S_ell_j_sub_prev_eq_Y_block (δ := δ) hℓ2 hℓj hT_gt1.le hL2_pos hT1_ge2 t] at hgt
    have hY_eq : Y_block ℓ (T_j j T) T δ t =
        (∑ p ∈ P_blk, γ_p p * (p : ℂ) ^ (-(t : ℂ) * Complex.I)).re +
        (∑ p ∈ P_blk, γ_sq p * ((p ^ 2 : ℕ) : ℂ) ^ (-(t : ℂ) * Complex.I)).re := by
      unfold Y_block primeBlockSum; dsimp only [P_blk, γ_p, γ_sq]
      rw [Finset.sum_add_distrib, Complex.add_re]
    have habs_le : |Y_block ℓ (T_j j T) T δ t| ≤
        ‖∑ p ∈ P_blk, γ_p p * (p : ℂ) ^ (-(t : ℂ) * Complex.I)‖ +
        ‖∑ p ∈ P_blk, γ_sq p * ((p ^ 2 : ℕ) : ℂ) ^ (-(t : ℂ) * Complex.I)‖ := by
      rw [hY_eq]
      exact (abs_add_le _ _).trans (add_le_add (Complex.abs_re_le_norm _) (Complex.abs_re_le_norm _))
    by_cases h1 : c_bfh ℓ T < ‖∑ p ∈ P_blk, γ_p p * (p : ℂ) ^ (-(t : ℂ) * Complex.I)‖
    · exact Or.inl ⟨hG, h1⟩
    · push Not at h1
      exact Or.inr ⟨hG, show c_bfh ℓ T < ‖∑ p ∈ P_blk, γ_sq p * ((p ^ 2 : ℕ) : ℂ) ^ (-(t : ℂ) * Complex.I)‖ by
        linarith only [hgt, habs_le, h1]⟩
  set q : ℕ := ⌊(10 * k + 11) * c_bfh ℓ T⌋₊
  have hq_le : (q : ℝ) ≤ (10 * k + 11) * c_bfh ℓ T := Nat.floor_le (by positivity)
  have hq_ge : (10 * k + 11) * c_bfh ℓ T - 1 < (q : ℝ) := Nat.sub_one_lt_floor _
  have h2qβ : 2 * (q : ℝ) * β_j ℓ T ≤ 1 / 2 := by
    have h1 : 2 * (q : ℝ) * β_j ℓ T ≤ 2 * (10 * k + 11) * (β_j ℓ T) ^ (89 / 90 : ℝ) := by
      have hcb : c_bfh ℓ T * β_j ℓ T = (β_j ℓ T) ^ (89 / 90 : ℝ) := by
        unfold c_bfh; rw [← Real.rpow_add_one (β_j_pos ℓ hL2_pos).ne']; congr 1; norm_num
      have := mul_le_mul_of_nonneg_right hq_le (β_j_pos ℓ hL2_pos).le
      rw [mul_assoc, hcb] at this; linarith only [this]
    have h2 : (β_j ℓ T) ^ (89 / 90 : ℝ) ≤ K_c ^ (-(89 : ℝ)) := by
      calc (β_j ℓ T) ^ (89 / 90 : ℝ) ≤ (K_c ^ (-(90 : ℝ))) ^ (89 / 90 : ℝ) :=
            Real.rpow_le_rpow (β_j_pos ℓ hL2_pos).le hβℓ_le_Kc (by norm_num)
        _ = K_c ^ (-(89 : ℝ)) := by rw [← Real.rpow_mul (by linarith only [hKc1])]; norm_num
    have h3 : 2 * (10 * k + 11) ≤ K_c := by
      have hAc2 : 1 ≤ A_c ^ 2 := by nlinarith only [hAc1]
      have h1' : 2 * (10 * k + 11) ≤ 10 ^ 10 * (10 * k + 11) * A_c ^ 2 := by nlinarith only [hk, hAc2]
      exact h1'.trans (le_self_pow₀ (by nlinarith only [hk, hAc2]) two_ne_zero)
    have h4 : K_c ^ (-(89 : ℝ)) ≤ (2 * K_c)⁻¹ := pow_neg_89_le_inv_two_mul (le_trans (by norm_num) hKc_big)
    have h5 := mul_le_mul_of_nonneg_left (h2.trans h4) (by positivity : 0 ≤ 2 * (10 * k + 11))
    have h6 : 2 * (10 * k + 11) * (2 * K_c)⁻¹ ≤ 1 / 2 := by
      rw [← div_eq_mul_inv, div_le_div_iff₀ (by linarith only [hKc1]) (by norm_num)]; linarith only [h3]
    exact h1.trans (h5.trans h6)
  have hXlen2q : ((X_P ^ (2 * q) : ℕ) : ℝ) ≤ T ^ a_ell (100 * (B + C0 + 10)) (ℓ - 1) T := by
    push_cast
    calc (X_P : ℝ) ^ (2 * q) ≤ (T_j ℓ T) ^ (2 * q) := pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le (T_j_pos ℓ hT_pos).le) _
      _ = T ^ (2 * (q : ℝ) * β_j ℓ T) := by
            unfold T_j; simp only [show ℓ ≠ 0 by omega, ↓reduceIte]
            rw [← Real.rpow_natCast, ← Real.rpow_mul hT_pos.le]; congr 1; push_cast; ring
      _ ≤ T ^ (1 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hT_gt1.le h2qβ
      _ ≤ T ^ a_ell (100 * (B + C0 + 10)) (ℓ - 1) T := Real.rpow_le_rpow_of_exponent_le hT_gt1.le ha_half
  have hXlenq : ((X_P ^ q : ℕ) : ℝ) ≤ T ^ a_ell (100 * (B + C0 + 10)) (ℓ - 1) T :=
    (show ((X_P ^ q : ℕ) : ℝ) ≤ ((X_P ^ (2 * q) : ℕ) : ℝ) by
      exact_mod_cast Nat.pow_le_pow_right hXP1 (by omega : q ≤ 2 * q)).trans hXlen2q
  have hZ_bd := Z_lam_T_j_le hc (by omega : 1 ≤ ℓ) hℓj hT_gt1 hL2_pos (hβℓ_le100.trans (by norm_num)) hδ_lb
  have hTℓ_le_j : T_j ℓ T ≤ T_j j T := T_j_mono hℓj hT_gt1.le hL2_pos
  have hZ_le : 11 + 2 * Z_lam (δ * Real.log (T_j j T)) ≤ 18 * A_c * z_bfh ℓ T := by
    have hAz : 1 ≤ A_c * z_bfh ℓ T := one_le_mul_of_one_le_of_one_le hAc1 hzℓ_ge1
    have hsum_le : z_bfh ℓ T + |Real.log (1 / c)| ≤ A_c * z_bfh ℓ T := by
      dsimp only [A_c]; nlinarith only [hzℓ_ge1, abs_nonneg (Real.log (1 / c))]
    linarith only [hZ_bd, hAz, hsum_le]
  have hsig_p : ∑ p ∈ P_blk, ‖γ_p p‖ ^ 2 ≤ 3240 * A_c ^ 2 * (z_bfh ℓ T) ^ 2 := by
    have hterm : ∀ p ∈ P_blk, ‖γ_p p‖ ^ 2 ≤ (18 * A_c * z_bfh ℓ T) ^ 2 * ((1 : ℝ) / (p : ℝ)) := fun p hp => by
      have hpr := hP_pr p hp
      have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hpr.pos
      have hp_le : (p : ℝ) ≤ T_j j T :=
        ((by exact_mod_cast hP_le p hp : (p : ℝ) ≤ (X_P : ℝ)).trans (Nat.floor_le (T_j_pos ℓ hT_pos).le)).trans hTℓ_le_j
      have hlogj_pos : 0 < Real.log (T_j j T) := Real.log_pos (by linarith only [hTℓ_ge2, hTℓ_le_j])
      have hu_nn : 0 ≤ Real.log (p : ℝ) / Real.log (T_j j T) := div_nonneg (Real.log_nonneg (by exact_mod_cast hpr.one_le)) hlogj_pos.le
      have hu_le1 : Real.log (p : ℝ) / Real.log (T_j j T) ≤ 1 := (div_le_one hlogj_pos).mpr (Real.log_le_log hp_pos hp_le)
      have hb := (MicroWindow.SeamC.abs_b_delta_prime_add_one_le hpr hp_le hδ_pos).2
      have hZnn : 0 ≤ Z_lam (δ * Real.log (T_j j T)) := Z_lam_nonneg (mul_pos hδ_pos hlogj_pos)
      have hprod : (Real.log (p : ℝ) / Real.log (T_j j T)) * (1 - Real.log (p : ℝ) / Real.log (T_j j T)) ≤ 1 := by
        nlinarith only [sq_nonneg (Real.log (p : ℝ) / Real.log (T_j j T) - 1 / 2)]
      have hcp : ‖c_prime (T_j j T) δ p‖ ≤ 18 * A_c * z_bfh ℓ T := by
        unfold c_prime
        rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hp_pos _)]
        have hrp : (p : ℝ) ^ (-δ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hpr.one_le) (by linarith only [hδ_pos])
        exact (mul_le_of_le_one_right (abs_nonneg _) hrp).trans (by nlinarith only [hb, hu_le1, hprod, hZnn, hZ_le])
      dsimp only [γ_p]; unfold v_x
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_inv, abs_of_pos (Real.sqrt_pos.mpr hp_pos),
        mul_pow, inv_pow, Real.sq_sqrt hp_pos.le, ← div_eq_mul_inv, mul_one_div]
      exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hcp 2) hp_pos.le
    calc _ ≤ (18 * A_c * z_bfh ℓ T) ^ 2 * ∑ p ∈ P_blk, (1 : ℝ) / (p : ℝ) := by rw [Finset.mul_sum]; exact Finset.sum_le_sum hterm
      _ ≤ (18 * A_c * z_bfh ℓ T) ^ 2 * 10 := mul_le_mul_of_nonneg_left (sum_inv_prime_S_block_le hℓ2 hT_gt1.le hL2_pos hT1_e4) (sq_nonneg _)
      _ = 3240 * A_c ^ 2 * (z_bfh ℓ T) ^ 2 := by ring
  have hsig_sq : ∑ p ∈ P_blk, ‖γ_sq p‖ ^ 2 ≤ 3240 * A_c ^ 2 * (z_bfh ℓ T) ^ 2 := by
    have h1 := (Finset.sum_le_sum_of_subset_of_nonneg (S_block_subset_primeSet (by omega : 1 ≤ ℓ) T)
      fun _ _ _ => sq_nonneg _).trans (sum_w_x_norm_sq_le hTℓ_ge2 hTℓ_le_j hδ_pos)
    have hZnn : 0 ≤ Z_lam (δ * Real.log (T_j j T)) := Z_lam_nonneg (mul_pos hδ_pos (Real.log_pos (by linarith only [hTℓ_ge2, hTℓ_le_j])))
    have h2 : (11 + Z_lam (δ * Real.log (T_j j T))) ^ 2 ≤ (18 * A_c * z_bfh ℓ T) ^ 2 :=
      pow_le_pow_left₀ (by linarith only [hZnn]) (by linarith only [hZ_le, hZnn]) 2
    nlinarith only [h1, h2]
  have hdecay : (Nat.factorial q : ℝ) * (3240 * A_c ^ 2 * (z_bfh ℓ T) ^ 2) ^ q / (c_bfh ℓ T) ^ (2 * q) ≤
      Real.exp (-(20 * k + 20) * c_bfh ℓ T) := by
    have hbase : (q : ℝ) * (3240 * A_c ^ 2 * (z_bfh ℓ T) ^ 2) / (c_bfh ℓ T) ^ 2 ≤ Real.exp (-2) := by
      have hz_eq : z_bfh ℓ T = 90 * Real.log (c_bfh ℓ T) := by
        unfold z_bfh c_bfh
        rw [Real.log_rpow (β_j_pos ℓ hL2_pos), one_div, Real.log_inv]; ring
      have hlog_c : Real.log (c_bfh ℓ T) ≤ 4 * (c_bfh ℓ T) ^ (1 / 4 : ℝ) := by
        have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hcℓ_pos (1 / 4 : ℝ))
        rw [Real.log_rpow hcℓ_pos] at h1; linarith only [h1]
      have hz2_le : (z_bfh ℓ T) ^ 2 ≤ 129600 * (c_bfh ℓ T) ^ (1 / 2 : ℝ) := by
        rw [hz_eq]
        have h1 := pow_le_pow_left₀ (Real.log_nonneg (by linarith only [hKc1, hcℓ_ge_Kc])) hlog_c 2
        rw [mul_pow, ← Real.rpow_natCast ((c_bfh ℓ T) ^ (1 / 4 : ℝ)) 2, ← Real.rpow_mul hcℓ_pos.le] at h1
        norm_num at h1 ⊢; nlinarith only [h1]
      have hcsqrt : 10 ^ 10 * (10 * k + 11) * A_c ^ 2 ≤ (c_bfh ℓ T) ^ (1 / 2 : ℝ) := by
        have h1 := Real.rpow_le_rpow (by linarith only [hKc1]) hcℓ_ge_Kc (by norm_num : (0 : ℝ) ≤ 1 / 2)
        dsimp only [K_c] at h1
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity)] at h1; norm_num at h1; linarith only [h1]
      have hsq_c : (c_bfh ℓ T) ^ (1 / 2 : ℝ) * (c_bfh ℓ T) ^ (1 / 2 : ℝ) = c_bfh ℓ T := by
        rw [← Real.rpow_add hcℓ_pos]; norm_num
      have he2 : (1 / 10 : ℝ) ≤ Real.exp (-2) := by
        rw [Real.exp_neg, show (2 : ℝ) = ((2 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul,
          show (1 / 10 : ℝ) = (10 : ℝ)⁻¹ by norm_num]
        have h1 : Real.exp 1 ^ 2 ≤ 10 := by nlinarith only [Real.exp_one_lt_d9, Real.exp_pos 1]
        exact inv_anti₀ (pow_pos (Real.exp_pos 1) 2) h1
      rw [div_le_iff₀ (sq_pos_of_pos hcℓ_pos)]
      have hnum : (q : ℝ) * (3240 * A_c ^ 2 * (z_bfh ℓ T) ^ 2) ≤
          ((10 * k + 11) * A_c ^ 2 * 3240 * 129600) * (c_bfh ℓ T) ^ (1 / 2 : ℝ) * c_bfh ℓ T := by
        have h1 := mul_le_mul hq_le (mul_le_mul_of_nonneg_left hz2_le (by positivity : 0 ≤ 3240 * A_c ^ 2)) (by positivity) (by positivity)
        linarith only [h1, show ((10 * k + 11) * c_bfh ℓ T) * (3240 * A_c ^ 2 * (129600 * (c_bfh ℓ T) ^ (1 / 2 : ℝ))) =
          ((10 * k + 11) * A_c ^ 2 * 3240 * 129600) * (c_bfh ℓ T) ^ (1 / 2 : ℝ) * c_bfh ℓ T by ring]
      have hden : ((10 * k + 11) * A_c ^ 2 * 3240 * 129600) * (c_bfh ℓ T) ^ (1 / 2 : ℝ) * c_bfh ℓ T ≤
          (1 / 10 : ℝ) * (c_bfh ℓ T) ^ 2 := by
        have hnn : 0 ≤ (10 * k + 11) * A_c ^ 2 := by positivity
        have h1 : (10 * k + 11) * A_c ^ 2 * 3240 * 129600 ≤ (1 / 10 : ℝ) * (c_bfh ℓ T) ^ (1 / 2 : ℝ) := by
          linarith only [hcsqrt, hnn]
        have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hcℓ_pos.le (1 / 2 : ℝ))) hcℓ_pos.le
        nlinarith only [h2, hsq_c, show (c_bfh ℓ T) ^ 2 = c_bfh ℓ T * c_bfh ℓ T by ring]
      exact hnum.trans (hden.trans (mul_le_mul_of_nonneg_right he2 (sq_nonneg _)))
    have hqf : (Nat.factorial q : ℝ) ≤ (q : ℝ) ^ q := by exact_mod_cast Nat.factorial_le_pow q
    have h1 : (Nat.factorial q : ℝ) * (3240 * A_c ^ 2 * (z_bfh ℓ T) ^ 2) ^ q / (c_bfh ℓ T) ^ (2 * q) ≤
        ((q : ℝ) * (3240 * A_c ^ 2 * (z_bfh ℓ T) ^ 2) / (c_bfh ℓ T) ^ 2) ^ q := by
      rw [div_pow, mul_pow (q : ℝ), ← pow_mul, mul_comm 2 q]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hqf (by positivity)) (by positivity)
    refine h1.trans ((pow_le_pow_left₀ (by positivity) hbase q).trans ?_)
    rw [← Real.exp_nat_mul]; exact Real.exp_le_exp.mpr (by linarith only [hq_ge, hcℓ_ge_Kc, hKc_big])
  have hE32 : ∀ {X_Q q₀ : ℕ} {S_Q : Finset ℕ} {q_c : ℕ → ℂ},
      1 ≤ X_Q → (X_Q : ℝ) ≤ T ^ a_ell (100 * (B + C0 + 10)) (ℓ - 1) T →
      (∀ p ∈ S_Q, Nat.Prime p ∧ T_j (ℓ - 1) T < (p : ℝ)) →
      (∀ n ∈ Finset.Icc 1 X_Q, q_c n ≠ 0 → n.primeFactors ⊆ S_Q) →
      (∀ n ∈ Finset.Icc 1 X_Q, q_c n ≠ 0 → n.primeFactorsList.length = q₀) →
      E_cont T (fun t => if t ∈ G_ell_j V T δ (ℓ - 1) j u then
          ‖∑ n ∈ Finset.Icc 1 X_Q, q_c n * (n : ℂ) ^ (-(t : ℂ) * Complex.I)‖ ^ 2 else 0) ≤
        C_32 * (∑ n ∈ Finset.Icc 1 X_Q, ‖q_c n‖ ^ 2) *
          (Real.sqrt (sigma_sq_ell_j (ℓ - 1) j T δ))⁻¹ * Real.exp (-(u ^ 2 / (2 * sigma_sq_ell_j (ℓ - 1) j T δ))) ∧
      E_disc T (fun t => if t ∈ G_ell_j V T δ (ℓ - 1) j u then
          ‖∑ n ∈ Finset.Icc 1 X_Q, q_c n * (n : ℂ) ^ (-(t : ℂ) * Complex.I)‖ ^ 2 else 0) ≤
        C_32 * (∑ n ∈ Finset.Icc 1 X_Q, ‖q_c n‖ ^ 2) *
          (Real.sqrt (sigma_sq_ell_j (ℓ - 1) j T δ))⁻¹ * Real.exp (-(u ^ 2 / (2 * sigma_sq_ell_j (ℓ - 1) j T δ))) :=
    fun h1 h2 h3 h4 h5 =>
      have hb := hprop32 hθ_pos hθ_32 hT_32 hδ_lb hδ_ub hV0 hVB hℓm1_1 hℓm1_j hjK hu2 hu1 h1 h2 h3 h4 h5
      ⟨hb.1, hb.2 hRH⟩
  have hmp := (prop32_G_ell_j_prime_block_prob_of_bound (C := C_32) (T := T) (δ := δ) (V := V) (u := u)
    (lam_th := c_bfh ℓ T) (ℓ := ℓ - 1) (j := j) (X_P := X_P) (q := q) (P := P_blk) (γ := γ_p)
    hT_pos hcℓ_pos hC32_pos.le hP_pr hXP1 hP_le
    (fun q_c hs hh => (hE32 (one_le_pow₀ hXP1) hXlenq (fun p hp => ⟨hP_pr p hp, hP_gt p hp⟩) hs hh).1)
    (fun q_c hs hh => (hE32 (one_le_pow₀ hXP1) hXlenq (fun p hp => ⟨hP_pr p hp, hP_gt p hp⟩) hs hh).2)).2
  have hms := (prop32_G_ell_j_primeSq_block_prob_of_bound (C := C_32) (T := T) (δ := δ) (V := V) (u := u)
    (lam_th := c_bfh ℓ T) (ℓ := ℓ - 1) (j := j) (X_P := X_P) (q := q) (P := P_blk) (γ := γ_sq)
    hT_pos hcℓ_pos hC32_pos.le hP_pr hXP1 hP_le
    (fun q_c hs hh => (hE32 (one_le_pow₀ hXP1) hXlen2q (fun p hp => ⟨hP_pr p hp, hP_gt p hp⟩) hs hh).1)
    (fun q_c hs hh => (hE32 (one_le_pow₀ hXP1) hXlen2q (fun p hp => ⟨hP_pr p hp, hP_gt p hp⟩) hs hh).2)).2
  have hfac_p : (Nat.factorial q : ℝ) * (∑ p ∈ P_blk, ‖γ_p p‖ ^ 2) ^ q / (c_bfh ℓ T) ^ (2 * q) ≤
      Real.exp (-(20 * k + 20) * c_bfh ℓ T) :=
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => sq_nonneg _) hsig_p q) (Nat.cast_nonneg _)) (by positivity)).trans hdecay
  have hfac_sq : (Nat.factorial q : ℝ) * (∑ p ∈ P_blk, ‖γ_sq p‖ ^ 2) ^ q / (c_bfh ℓ T) ^ (2 * q) ≤
      Real.exp (-(20 * k + 20) * c_bfh ℓ T) :=
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => sq_nonneg _) hsig_sq q) (Nat.cast_nonneg _)) (by positivity)).trans hdecay
  have hP_tot : P_disc T (G_ell_j V T δ (ℓ - 1) j u ∩
        {t | 2 * c_bfh ℓ T < |S_ell_j ℓ j T δ t - S_ell_j (ℓ - 1) j T δ t|}) ≤
      2 * C_32 * Real.exp (-(20 * k + 20) * c_bfh ℓ T) *
        ((Real.sqrt (sigma_sq_ell_j (ℓ - 1) j T δ))⁻¹ * Real.exp (-(u ^ 2 / (2 * sigma_sq_ell_j (ℓ - 1) j T δ)))) := by
    have h1 := (P_disc_mono T hsub_ev).trans (MicroWindow.SeamC.P_disc_union_le T _ _)
    have hp' := hmp.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hfac_p hC32_pos.le) (inv_nonneg.mpr (Real.sqrt_nonneg _))) (Real.exp_pos _).le)
    have hs' := hms.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hfac_sq hC32_pos.le) (inv_nonneg.mpr (Real.sqrt_nonneg _))) (Real.exp_pos _).le)
    linarith only [h1, hp', hs']
  have hlogc_L2 : |Real.log c| + 13 * MicroWindow.SeamC.L_3 T ≤ (1 / 2 : ℝ) * MicroWindow.SeamC.L_2 T := by
    have hL2_logc : 4 * |Real.log c| + 100 ≤ MicroWindow.SeamC.L_2 T := by
      have h1 : Real.exp (4 * |Real.log c| + 100) ≤ MicroWindow.SeamC.L_T T := by
        unfold MicroWindow.SeamC.L_T; rw [← Real.log_exp (Real.exp (4 * |Real.log c| + 100))]
        exact Real.log_le_log (Real.exp_pos _) hT_logc
      unfold MicroWindow.SeamC.L_2; rw [← Real.log_exp (4 * |Real.log c| + 100)]
      exact Real.log_le_log (Real.exp_pos _) h1
    have hlog_nn : 0 ≤ Real.log (1000 * (1 + |Real.log (1 / c)|) * MicroWindow.SeamC.L_3 T) :=
      Real.log_nonneg (by nlinarith only [hL3_200, abs_nonneg (Real.log (1 / c))])
    linarith only [hL2_logc, hL3_sm, hlog_nn, hL3_200]
  have hu_abs : |u| ≤ (B + C0 + 10) * MicroWindow.SeamC.L_2 T := by
    by_cases hm2 : 2 ≤ ℓ - 1
    · have hu := hu2 hm2; unfold L_ell' U_ell' at hu
      have hc1 : c_bfh (ℓ - 1) T ≤ MicroWindow.SeamC.L_2 T := (c_bfh_anti hℓm1_1 hL2_pos).trans (by
        rw [c_bfh_one hL2_pos]; conv_rhs => rw [← Real.rpow_one (MicroWindow.SeamC.L_2 T)]
        exact Real.rpow_le_rpow_of_exponent_le (by linarith only [hL2_1000]) (by norm_num))
      exact abs_le.mpr ⟨by nlinarith only [hu.1, hV0, hc1, hB, hC0, hL2_pos], by nlinarith only [hu.2, hVB, hc1, hC0, hL2_pos]⟩
    · exact (hu1 (by omega)).trans (by nlinarith only [hL2_pos])
  have hconv := seam_b_sigma_to_Ldelta hc hB hC0 hℓm1_1 hℓm1_j hT_gt1 hL3_200 hL2_1000 hL2_31 hT1_e6
    hL3_sm hlogc_L2 hβm1_le1 hzm1_ge1 hδ_lb hδ_ub hu_abs
  have hLδ_nn : 0 ≤ L_delta δ := Real.log_nonneg ((one_le_div hδ_pos).mpr (by linarith only [hδ_half]))
  have hsqrt_eq : (Real.sqrt (L_delta δ))⁻¹ = (L_delta δ) ^ (-(1 / 2 : ℝ)) := by
    rw [Real.sqrt_eq_rpow, Real.rpow_neg hLδ_nn]
  refine hP_tot.trans ((mul_le_mul_of_nonneg_left hconv (by positivity)).trans_eq ?_)
  rw [hsqrt_eq]; dsimp only [C']
  calc 2 * C_32 * Real.exp (-(20 * k + 20) * c_bfh ℓ T) *
        (6 * (L_delta δ) ^ (-(1 / 2 : ℝ)) * Real.exp (-(u ^ 2 / L_delta δ) +
          4 * (B + C0 + 10) ^ 2 * (15000 * (1 + |Real.log (1 / c)|) ^ 2) * (z_bfh (ℓ - 1) T) ^ 2))
      = 12 * C_32 * (L_delta δ) ^ (-(1 / 2 : ℝ)) *
        (Real.exp (-(20 * k + 20) * c_bfh ℓ T) * Real.exp (-(u ^ 2 / L_delta δ) +
          4 * (B + C0 + 10) ^ 2 * (15000 * (1 + |Real.log (1 / c)|) ^ 2) * (z_bfh (ℓ - 1) T) ^ 2)) := by ring
    _ = _ := by rw [← Real.exp_add]; congr 2; ring

/-! ## Concrete Non-Vacuity Witness -/

/-- Concrete non-vacuity witness for `OptLambdaRange2BadInc`. -/
example : ∃ C C' θ₀ T₀ : ℝ, 0 < C ∧ 0 < C' ∧ 0 < θ₀ ∧ θ₀ ≤ 1 / 100 ∧ 0 < T₀ := by
  obtain ⟨C, C', θ₀, T₀, hC, hC', hθ0, hθle, hT0, _⟩ :=
    opt_range2_bad_inc_prob_le (c := 2 * Real.pi) (B := 60) (C0 := 100) (k := 1)
      (by positivity) (by norm_num) (by norm_num) one_pos
  exact ⟨C, C', θ₀, T₀, hC, hC', hθ0, hθle, lt_of_lt_of_le (Real.exp_pos _) hT0⟩

end

end MultiscaleBulk.OptB2Closure
