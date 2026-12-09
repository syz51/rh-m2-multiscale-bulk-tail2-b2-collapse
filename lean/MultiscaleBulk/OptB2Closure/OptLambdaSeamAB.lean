/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import MultiscaleBulk.OptB2Closure.OptLambdaSeamA
import MultiscaleBulk.OptB2Closure.OptLambdaSeamBBlocks

/-!
# Paper B2-5 v2.0.0 — Optimal-`λ_*` Seam (b) (`Prop 3.4`) under `HasPolyShiftDom` (`OptLambdaSeamAB`)

100% pure-Mathlib (`Bucket B = 0`, zero `sorry`, standard axioms only) replacement of `SeamBProp34`
(`F141SeamAB`) under `HasPolyShiftDom T S α_H A_H D_H` (`α_H ∈ (1, 2]`, `κ_H = α_H / (α_H - 1)`):
- `opt_lambda_seam_b_prop34_disc`: RH pointwise bound on `P_disc_sub T S ({V < W_δ} ∩ G_{ℓ,j}(u))`
  with rate `-u² / L_δ - κ_H W - κ_H W / (2 log W) + C' z_ℓ²` (`W = V - u`), combining
  `opt_lambda_seam_a_shifted_disc`, `opt_lambda_main_gap_le`, `opt_seam_b_Esq_prob_le`,
  `opt_seam_b_E0_prob_le`, `opt_seam_b_Er_sum_prob_le`, and `seam_b_sigma_to_Ldelta`.
-/

set_option autoImplicit false

open scoped BigOperators Classical
open Complex Real Finset MeasureTheory Set
open MultiscaleBulk.Bulk
open HardGapBarrier1
open MicroWindow
open MicroWindow.RationalMVT
open MicroWindow.SeamC
  (W_delta P_x Q_sq_x c_prime c_primeSq Z_lam primeIoc beta0 L_delta P_disc E_disc E_cont
   P_disc_mono P_disc_union_le finset_union_bound sum_inv_sq_Ico_le_two)
open MicroWindow.Localization
open MicroWindow.SeamAB

namespace MultiscaleBulk.OptB2Closure

noncomputable section

private lemma seam_b_mul_le_W {M K W a c : ℝ}
    (hM100 : 100 ≤ M) (hK : 0 ≤ K) (hW_K : 10 ^ 12 * (K + 100) ^ 2 ≤ W) (hW_M : 1000 * M ^ 3 ≤ W)
    (ha : 0 ≤ a) (ha_le : a ≤ 100) (hc : 0 ≤ c) (hc_le : c ≤ 2 * (K + 100)) :
    a * M * c ≤ W := by
  have hM_pos : 0 < M := by linarith only [hM100]
  rcases le_total (a * M) (10 ^ 10 * (K + 100)) with h | h
  · have h1 := mul_le_mul h hc_le hc (by linarith only [hK])
    nlinarith only [h1, hW_K, hK]
  · have hK_le : K + 100 ≤ M := by nlinarith only [h, ha_le, hK, hM_pos]
    have h1 := mul_le_mul_of_nonneg_left (hc_le.trans (show 2 * (K + 100) ≤ 2 * M by linarith only [hK_le])) (mul_nonneg ha hM_pos.le)
    have h2 : a * M * (2 * M) ≤ 200 * M ^ 2 := by nlinarith only [ha_le, hM_pos, sq_nonneg M]
    nlinarith only [h1, h2, hW_M, hM100, sq_nonneg M, show M ^ 3 = M * M ^ 2 by ring]

/-- Stage 1 helper for `opt_lambda_seam_b_prop34_disc`: derives the optimal-`λ_*` main gap
and all prime-cut/shift-smallness bounds with `K_param, K_logM, C_U` opaque (zero let-tower blowup). -/
private lemma seam_b_gap_and_shift {T W α_H A_H D_H K_param C_U : ℝ} {ℓ M : ℕ} {S : Set ℂ}
    (hRH : RiemannHypothesis) (hT_gt1 : 1 < T) (hT_1000 : 1000 ≤ T)
    (hα1 : 1 < α_H) (hα2 : α_H ≤ 2) (hA : 0 < A_H) (hD : 0 ≤ D_H) (hCU_pos : 0 < C_U)
    (hdom : HasPolyShiftDom T S α_H A_H D_H)
    (hL2_100 : (100 : ℝ) ≤ L_2 T) (hL2_31 : (L_2 T) ^ 31 ≤ Real.log T) (hT1_ge2 : 2 ≤ T_j 1 T)
    (hℓ1 : 1 ≤ ℓ) (hc_ge_1e7 : (10 ^ 7 : ℝ) ≤ c_bfh ℓ T) (hc_le_L2 : c_bfh ℓ T ≤ L_2 T)
    (hK_le_c : K_param ≤ c_bfh ℓ T)
    (hKparam_ge_32κ : 32 * (α_H / (α_H - 1)) ≤ K_param)
    (hKparam_ge_max : max 1 (max (α_H * A_H) ((2 * Real.pi * (α_H * A_H) ^ (-(1 / α_H))) ^ (α_H / (α_H - 1)))) ≤ K_param)
    (hKparam_ge_CU : C_U + 4 ≤ K_param + 100)
    (hKparam_ge_4pi : 4 * Real.pi * (α_H * A_H) ^ (-(1 / α_H)) ≤ K_param)
    (hW_50 : (10 ^ 50 : ℝ) ≤ W) (hW_param : 10 ^ 12 * (K_param + 100) ^ 2 ≤ W)
    (hW_M3 : 1000 * (M : ℝ) ^ 3 ≤ W) (hW_L2sq : W ≤ (L_2 T) ^ 2) (hW_c6 : W ≤ (c_bfh ℓ T) ^ 6)
    (hM_eq : M = ⌊Real.log W⌋₊) (hM_ge100 : (100 : ℝ) ≤ (M : ℝ))
    (hM_big : Real.exp (8 * (α_H / (α_H - 1)) * (C_opt_shift α_H A_H D_H + 10) + 100) ≤ (M : ℝ))
    (hmaj : ∀ {x' : ℝ}, 2 ≤ x' → x' ≤ T →
      let β' := Real.log x' / MultiscaleBulk.Bulk.L_T T
      let b' := optBStar α_H A_H β'
      let δ' := (1 + b') * alpha0 T
      α_H * A_H * β' ≤ 1 → 2 * Real.pi * b' * β' ≤ 1 → (1 + b') * alpha0 T ≤ 3 / 2 →
      ∀ {ρ₀ : ℂ}, ρ₀ ∈ S → T ≤ ρ₀.im → ρ₀.im ≤ 2 * T →
        W_delta (alpha0 T) ρ₀.im ≤
          (P_x x' δ' (((1 / 2 : ℝ) : ℂ) + (ρ₀.im : ℂ) * Complex.I) +
            Q_sq_x x' δ' (((1 / 2 : ℝ) : ℂ) + (ρ₀.im : ℂ) * Complex.I)).re +
            (((α_H - 1) / α_H) / β') * Real.log (1 / β') + C_opt_shift α_H A_H D_H / β' + C_U + 1) :
    let κ_H := α_H / (α_H - 1)
    let x := T ^ ((M : ℝ) / (κ_H * W))
    let β := Real.log x / MultiscaleBulk.Bulk.L_T T
    let δ₁ := (1 + optBStar α_H A_H β) * alpha0 T
    let w := W * Real.log (M : ℝ) / (16 * (M : ℝ))
    0 < δ₁ ∧ 2 ≤ x ∧ Z_lam (δ₁ * Real.log x) ≤ 2 * (M : ℝ) ∧
    32 * κ_H * W ≤ MultiscaleBulk.Bulk.L_T T ∧
    T_j ℓ T ≤ T ^ ((1 : ℝ) / (κ_H * W)) ∧ T_j ℓ T ≤ Real.sqrt x ∧
    alpha0 T ≤ δ₁ ∧ (δ₁ - alpha0 T) * Real.log (T_j ℓ T) ≤ 1 ∧
    ∀ {ρ₀ : ℂ}, ρ₀ ∈ S → T ≤ ρ₀.im → ρ₀.im ≤ 2 * T →
      W_delta (alpha0 T) ρ₀.im ≤
        (P_x x δ₁ (((1 / 2 : ℝ) : ℂ) + (ρ₀.im : ℂ) * Complex.I) +
          Q_sq_x x δ₁ (((1 / 2 : ℝ) : ℂ) + (ρ₀.im : ℂ) * Complex.I)).re + W - 2 * w := by
  intro κ_H x β δ₁ w
  have hT_pos : 0 < T := (by linarith only [hT_1000]); have hL2_pos : 0 < L_2 T := (by linarith only [hL2_100])
  have hBLT_pos : 0 < MultiscaleBulk.Bulk.L_T T := L_T_pos (by linarith only [hT_1000, Real.pi_lt_four])
  have hδ_pos : 0 < alpha0 T := alpha0_pos (by linarith only [hT_1000, Real.pi_lt_four])
  have hα_pos : 0 < α_H := (by linarith only [hα1]); have hκ_ge2 : 2 ≤ κ_H := (by dsimp only [κ_H]; rw [le_div_iff₀ (by linarith only [hα1])]; linarith only [hα2])
  have hκ_pos : 0 < κ_H := (by linarith only [hκ_ge2]); have hW_pos : 0 < W := (by linarith only [hW_50])
  have hM_pos : (0 : ℝ) < (M : ℝ) := (by linarith only [hM_ge100]); have hκW_pos : 0 < κ_H * W := mul_pos hκ_pos hW_pos
  have hαA_pos : 0 < α_H * A_H := mul_pos hα_pos hA; have hKp_nn : 0 ≤ K_param := (by linarith only [hKparam_ge_32κ, hκ_pos])
  have hκ_le_c : κ_H ≤ c_bfh ℓ T := (by linarith only [hKparam_ge_32κ, hK_le_c, hκ_pos])
  have hW_LT : 32 * κ_H * W ≤ MultiscaleBulk.Bulk.L_T T := by
    have hκW_le : 32 * κ_H * W ≤ (L_2 T) ^ 4 := by
      have h1 : 32 * κ_H ≤ W := by nlinarith only [hKparam_ge_32κ, hW_param, hKp_nn]
      calc 32 * κ_H * W ≤ W * W := mul_le_mul_of_nonneg_right h1 hW_pos.le
        _ ≤ (L_2 T) ^ 2 * (L_2 T) ^ 2 := mul_le_mul hW_L2sq hW_L2sq hW_pos.le (sq_nonneg _)
        _ = (L_2 T) ^ 4 := by ring
    have hhalf := half_log_le_L_T (by linarith only [hT_1000] : (100 : ℝ) ≤ T)
    have h27 : (2 : ℝ) ≤ (L_2 T) ^ 27 := (by linarith only [hL2_100] : (2 : ℝ) ≤ L_2 T).trans (le_self_pow₀ (by linarith only [hL2_100]) (by decide))
    have h31 : 2 * (L_2 T) ^ 4 ≤ (L_2 T) ^ 31 := by
      have := mul_le_mul_of_nonneg_right h27 (pow_nonneg hL2_pos.le 4); rwa [← pow_add] at this
    linarith only [hκW_le, h31, hL2_31, hhalf]
  have hlogT_hi : Real.log T ≤ (3 / 2 : ℝ) * MultiscaleBulk.Bulk.L_T T := by
    have hL2_big : 2 * Real.log (2 * Real.pi) ≤ (1 / 2 : ℝ) * Real.log T := by
      have h1 : Real.log (2 * Real.pi) ≤ 3 := by
        have h2pi : 2 * Real.pi ≤ 8 := by linarith [Real.pi_lt_four]
        have h8 : (8 : ℝ) ≤ Real.exp 3 := by
          have hs := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 3) 4
          simp [Finset.sum_range_succ, Nat.factorial] at hs; norm_num at hs; linarith
        calc Real.log (2 * Real.pi) ≤ Real.log (Real.exp 3) := Real.log_le_log (by positivity) (h2pi.trans h8)
          _ = 3 := Real.log_exp 3
      have hLT_big : (100 : ℝ) ≤ Real.log T := hL2_100.trans ((le_self_pow₀ (by linarith only [hL2_100]) (n := 31) (by decide)).trans hL2_31)
      linarith only [h1, hLT_big]
    have hdef : MultiscaleBulk.Bulk.L_T T = Real.log T - Real.log (2 * Real.pi) := Real.log_div hT_pos.ne' (by positivity)
    linarith only [hL2_big, hdef, hBLT_pos]
  have hW_lo_gap : 8 * (M : ℝ) * max 1 (max (α_H * A_H) ((2 * Real.pi * (α_H * A_H) ^ (-(1 / α_H))) ^ (α_H / (α_H - 1)))) ≤ W :=
    seam_b_mul_le_W hM_ge100 hKp_nn hW_param hW_M3 (by norm_num) (by norm_num)
      (le_trans (by norm_num) (le_max_left _ _)) (by linarith only [hKparam_ge_max, hKp_nn])
  have hW_lo_CU : 64 * (C_U + 4) * (M : ℝ) ≤ W := by
    rw [mul_right_comm]
    exact seam_b_mul_le_W hM_ge100 hKp_nn hW_param hW_M3 (by norm_num) (by norm_num)
      (by linarith only [hCU_pos]) (by linarith only [hKparam_ge_CU, hKp_nn])
  have hlogx_lb_L2 : (L_2 T) ^ 20 ≤ ((M : ℝ) / (κ_H * W)) * Real.log T := by
    have hκW_3 : κ_H * W ≤ (L_2 T) ^ 3 := by
      have := mul_le_mul (hκ_le_c.trans hc_le_L2) hW_L2sq hW_pos.le hL2_pos.le
      linarith only [this, show L_2 T * (L_2 T) ^ 2 = (L_2 T) ^ 3 by ring]
    rw [div_mul_eq_mul_div, le_div_iff₀ hκW_pos]
    have h1 : (L_2 T) ^ 20 * (κ_H * W) ≤ (L_2 T) ^ 23 := by
      have := mul_le_mul_of_nonneg_left hκW_3 (pow_nonneg hL2_pos.le 20)
      linarith only [this, show (L_2 T) ^ 20 * (L_2 T) ^ 3 = (L_2 T) ^ 23 by ring]
    have h2 : (L_2 T) ^ 23 ≤ Real.log T := (pow_le_pow_right₀ (by linarith only [hL2_100]) (by decide : 23 ≤ 31)).trans hL2_31
    exact h1.trans (by nlinarith only [h2, hM_ge100, pow_nonneg hL2_pos.le 23])
  have hlogx_ge2 : 2 ≤ ((M : ℝ) / (κ_H * W)) * Real.log T :=
    ((show (2 : ℝ) ≤ L_2 T by linarith only [hL2_100]).trans (le_self_pow₀ (by linarith only [hL2_100]) (n := 20) (by decide))).trans hlogx_lb_L2
  have hβ_small : (α_H * A_H + (2 * Real.pi * (α_H * A_H) ^ (-(1 / α_H))) ^ (α_H / (α_H - 1)) + 10) *
      (((M : ℝ) / (κ_H * W)) * Real.log T / MultiscaleBulk.Bulk.L_T T) ≤ 1 := by
    have hC_le : α_H * A_H + (2 * Real.pi * (α_H * A_H) ^ (-(1 / α_H))) ^ (α_H / (α_H - 1)) + 10 ≤ 2 * K_param + 10 := by
      have h1 : α_H * A_H ≤ K_param := ((le_max_left _ _).trans (le_max_right _ _)).trans hKparam_ge_max
      have h2 : (2 * Real.pi * (α_H * A_H) ^ (-(1 / α_H))) ^ (α_H / (α_H - 1)) ≤ K_param := ((le_max_right _ _).trans (le_max_right _ _)).trans hKparam_ge_max
      linarith only [h1, h2]
    have hfrac_le : ((M : ℝ) / (κ_H * W)) * Real.log T / MultiscaleBulk.Bulk.L_T T ≤ (3 / 2 : ℝ) * ((M : ℝ) / (κ_H * W)) := by
      rw [div_le_iff₀ hBLT_pos]
      have := mul_le_mul_of_nonneg_left hlogT_hi (div_nonneg hM_pos.le hκW_pos.le)
      linarith only [this, show (M : ℝ) / (κ_H * W) * (3 / 2 * MultiscaleBulk.Bulk.L_T T) = 3 / 2 * ((M : ℝ) / (κ_H * W)) * MultiscaleBulk.Bulk.L_T T by ring]
    have hMW : (2 * K_param + 10) * ((3 / 2 : ℝ) * (M : ℝ)) ≤ κ_H * W := by
      have h1 : (3 / 2 : ℝ) * (M : ℝ) * (2 * K_param + 10) ≤ W :=
        seam_b_mul_le_W hM_ge100 hKp_nn hW_param hW_M3 (by norm_num) (by norm_num) (by linarith only [hKp_nn]) (by linarith only [hKp_nn])
      nlinarith only [h1, hκ_ge2, hW_pos, show (2 * K_param + 10) * ((3 / 2 : ℝ) * (M : ℝ)) = (3 / 2 : ℝ) * (M : ℝ) * (2 * K_param + 10) by ring]
    calc _ ≤ (2 * K_param + 10) * ((3 / 2 : ℝ) * ((M : ℝ) / (κ_H * W))) :=
          mul_le_mul hC_le hfrac_le (div_nonneg (mul_nonneg (div_nonneg hM_pos.le hκW_pos.le) (Real.log_pos hT_gt1).le) hBLT_pos.le) (by linarith only [hKp_nn])
      _ = ((2 * K_param + 10) * ((3 / 2 : ℝ) * (M : ℝ))) / (κ_H * W) := by ring
      _ ≤ 1 := (div_le_one hκW_pos).mpr hMW
  have hδ1_le : (1 + optBStar α_H A_H (((M : ℝ) / (κ_H * W)) * Real.log T / MultiscaleBulk.Bulk.L_T T)) * alpha0 T ≤ 3 / 2 := by
    set β' := ((M : ℝ) / (κ_H * W)) * Real.log T / MultiscaleBulk.Bulk.L_T T
    have hβ'_pos : 0 < β' := div_pos (by linarith only [hlogx_ge2]) hBLT_pos
    have hβ'_le1 : β' ≤ 1 := by
      have ha : (10 : ℝ) ≤ α_H * A_H + (2 * Real.pi * (α_H * A_H) ^ (-(1 / α_H))) ^ (α_H / (α_H - 1)) + 10 := by
        have : 0 ≤ α_H * A_H + (2 * Real.pi * (α_H * A_H) ^ (-(1 / α_H))) ^ (α_H / (α_H - 1)) := by positivity
        linarith only [this]
      nlinarith only [mul_le_mul_of_nonneg_right ha hβ'_pos.le, hβ_small]
    have hb_le : optBStar α_H A_H β' ≤ (α_H * A_H) ^ (-(1 / α_H)) * (1 / β') := by
      unfold optBStar; rw [Real.mul_rpow hαA_pos.le hβ'_pos.le]
      refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hαA_pos.le _)
      rw [Real.rpow_neg hβ'_pos.le, one_div β']; refine inv_anti₀ hβ'_pos ?_
      calc β' = β' ^ (1 : ℝ) := (Real.rpow_one β').symm
        _ ≤ β' ^ (1 / α_H) := Real.rpow_le_rpow_of_exponent_ge hβ'_pos hβ'_le1 ((div_le_one hα_pos).mpr hα1.le)
    have hprod : (1 / β') * alpha0 T = 2 * Real.pi / (((M : ℝ) / (κ_H * W)) * Real.log T) := by
      dsimp only [β']; unfold alpha0; field_simp [hBLT_pos.ne', (by linarith only [hlogx_ge2] : ((M : ℝ) / (κ_H * W)) * Real.log T ≠ 0)]
    have hba : optBStar α_H A_H β' * alpha0 T ≤ 1 / 2 := by
      calc _ ≤ ((α_H * A_H) ^ (-(1 / α_H)) * (1 / β')) * alpha0 T := mul_le_mul_of_nonneg_right hb_le hδ_pos.le
        _ = (2 * Real.pi * (α_H * A_H) ^ (-(1 / α_H))) / (((M : ℝ) / (κ_H * W)) * Real.log T) := by rw [mul_assoc, hprod]; ring
        _ ≤ 1 / 2 := by
            rw [div_le_iff₀ (by linarith only [hlogx_ge2])]
            have hA4 : 4 * Real.pi * (α_H * A_H) ^ (-(1 / α_H)) ≤ (L_2 T) ^ 20 :=
              (hKparam_ge_4pi.trans (hK_le_c.trans hc_le_L2)).trans (le_self_pow₀ (by linarith only [hL2_100]) (n := 20) (by decide))
            linarith only [hA4, hlogx_lb_L2]
    have hδ_half : alpha0 T ≤ 1 := by
      unfold alpha0; rw [div_le_one hBLT_pos]
      have h100 : (100 : ℝ) ≤ Real.log T := hL2_100.trans ((le_self_pow₀ (by linarith only [hL2_100]) (n := 31) (by decide)).trans hL2_31)
      linarith only [h100, half_log_le_L_T (by linarith only [hT_1000] : (100 : ℝ) ≤ T), Real.pi_lt_four]
    linarith only [hba, hδ_half]
  obtain ⟨hδ1_pos, _, hx2, _, hZ_2M, hW_maj⟩ := opt_lambda_main_gap_le (X_base := T) (ε_X := 0)
    hRH hT_1000 hα1 hα2 hA hD hCU_pos hdom hT_gt1 le_rfl
    le_rfl (by norm_num) (by simpa using L_T_le_log hT_pos)
    hW_pos hM_eq hM_big (div_nonneg (Real.log_nonneg (by linarith only [hM_ge100])) (by linarith only [hM_pos]))
    hW_lo_CU hlogx_ge2 hβ_small hδ1_le hmaj
  have hβ_eq : β_j ℓ T = (c_bfh ℓ T) ^ (-(90 : ℝ)) := by
    unfold c_bfh; rw [← Real.rpow_mul (β_j_pos ℓ hL2_pos).le]; norm_num
  have hβκW_le1 : β_j ℓ T * (κ_H * W) ≤ 1 := by
    rw [hβ_eq, show -(90 : ℝ) = -((90 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by linarith only [hc_ge_1e7] : 0 ≤ c_bfh ℓ T),
      Real.rpow_natCast, inv_mul_le_iff₀ (pow_pos (by linarith only [hc_ge_1e7]) 90), mul_one]
    have hm := mul_le_mul hκ_le_c hW_c6 hW_pos.le (by linarith only [hc_ge_1e7])
    rw [← pow_succ'] at hm; exact hm.trans (pow_le_pow_right₀ (by linarith only [hc_ge_1e7]) (by decide))
  have hTℓ_y1 : T_j ℓ T ≤ T ^ ((1 : ℝ) / (κ_H * W)) := by
    unfold T_j; simp only [show ℓ ≠ 0 by omega, ↓reduceIte]
    exact Real.rpow_le_rpow_of_exponent_le hT_gt1.le ((le_div_iff₀ hκW_pos).mpr hβκW_le1)
  have hTℓ_sqrtx : T_j ℓ T ≤ Real.sqrt x := by
    have hsq : Real.sqrt x = T ^ (((M : ℝ) / (κ_H * W)) / 2) := by
      dsimp only [x]; rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hT_pos.le]; congr 1; ring
    rw [hsq]; refine hTℓ_y1.trans (Real.rpow_le_rpow_of_exponent_le hT_gt1.le ?_)
    rw [div_div, div_le_div_iff₀ hκW_pos (mul_pos hκW_pos two_pos)]
    nlinarith only [hM_ge100, hκW_pos]
  have hβ_pos : 0 < β := div_pos (Real.log_pos (by linarith only [hx2])) hBLT_pos
  have hb_ge1 : 1 ≤ optBStar α_H A_H β := by
    unfold optBStar
    have hβ_le : α_H * A_H * β ≤ 1 := by
      have hβ_hi : β ≤ (3 / 2 : ℝ) * ((M : ℝ) / (κ_H * W)) := by
        dsimp only [β, x]; rw [Real.log_rpow hT_pos, div_le_iff₀ hBLT_pos]
        have := mul_le_mul_of_nonneg_left hlogT_hi (div_nonneg hM_pos.le hκW_pos.le)
        linarith only [this, show (M : ℝ) / (κ_H * W) * (3 / 2 * MultiscaleBulk.Bulk.L_T T) = 3 / 2 * ((M : ℝ) / (κ_H * W)) * MultiscaleBulk.Bulk.L_T T by ring]
      have hm := mul_le_mul_of_nonneg_left hβ_hi hαA_pos.le
      have h1 : α_H * A_H ≤ max 1 (max (α_H * A_H) ((2 * Real.pi * (α_H * A_H) ^ (-(1 / α_H))) ^ (α_H / (α_H - 1)))) :=
        (le_max_left _ _).trans (le_max_right _ _)
      have h2 := mul_le_mul_of_nonneg_left h1 (mul_nonneg (by norm_num : (0 : ℝ) ≤ 8) hM_pos.le)
      refine hm.trans ?_
      have heq : α_H * A_H * (3 / 2 * ((M : ℝ) / (κ_H * W))) = (3 * α_H * A_H * (M : ℝ)) / (2 * (κ_H * W)) := by field_simp [hκW_pos.ne']
      rw [heq, div_le_one (mul_pos two_pos hκW_pos)]
      nlinarith only [h2, hW_lo_gap, hκ_ge2, hW_pos, mul_nonneg hαA_pos.le hM_pos.le]
    have hαAβ_pos : 0 < α_H * A_H * β := mul_pos hαA_pos hβ_pos
    rw [Real.rpow_neg hαAβ_pos.le, one_le_inv₀ (Real.rpow_pos_of_pos hαAβ_pos _)]
    exact Real.rpow_le_one hαAβ_pos.le hβ_le (div_nonneg zero_le_one hα_pos.le)
  have hδ_le_δ1 : alpha0 T ≤ δ₁ := by dsimp only [δ₁]; nlinarith only [hb_ge1, hδ_pos]
  have hshift_sm : (δ₁ - alpha0 T) * Real.log (T_j ℓ T) ≤ 1 := by
    rw [show δ₁ - alpha0 T = optBStar α_H A_H β * alpha0 T by dsimp only [δ₁]; ring]
    have hlogTℓ : Real.log (T_j ℓ T) = β_j ℓ T * Real.log T := by
      unfold T_j; simp only [show ℓ ≠ 0 by omega, ↓reduceIte]; rw [Real.log_rpow hT_pos]
    have hδlog : alpha0 T * Real.log (T_j ℓ T) ≤ 4 * Real.pi * β_j ℓ T := by
      rw [hlogTℓ]; unfold alpha0
      have hhalf := half_log_le_L_T (by linarith only [hT_1000] : (100 : ℝ) ≤ T)
      rw [show 2 * Real.pi / MultiscaleBulk.Bulk.L_T T * (β_j ℓ T * Real.log T) =
          (2 * Real.pi * Real.log T / MultiscaleBulk.Bulk.L_T T) * β_j ℓ T by ring]
      refine mul_le_mul_of_nonneg_right ((div_le_iff₀ hBLT_pos).mpr (by nlinarith only [hhalf, Real.pi_pos])) (β_j_pos ℓ hL2_pos).le
    have hb_le : optBStar α_H A_H β ≤ (α_H * A_H) ^ (-(1 / α_H)) * (κ_H * W) := by
      unfold optBStar
      have hβ_lo : (1 / 2 : ℝ) * ((M : ℝ) / (κ_H * W)) ≤ β := by
        dsimp only [β, x]; rw [Real.log_rpow hT_pos, le_div_iff₀ hBLT_pos]
        linarith only [mul_le_mul_of_nonneg_left (L_T_le_log hT_pos) (div_nonneg hM_pos.le hκW_pos.le),
          mul_nonneg (div_nonneg hM_pos.le hκW_pos.le) hBLT_pos.le]
      have hβ_lo2 : (κ_H * W)⁻¹ ≤ β := by
        refine le_trans ?_ hβ_lo
        rw [inv_eq_one_div, show 1 / 2 * ((M : ℝ) / (κ_H * W)) = (M : ℝ) / (2 * (κ_H * W)) by ring,
          div_le_div_iff₀ hκW_pos (mul_pos two_pos hκW_pos)]
        nlinarith only [hM_ge100, hκW_pos]
      rw [Real.mul_rpow hαA_pos.le hβ_pos.le]
      refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hαA_pos.le _)
      calc β ^ (-(1 / α_H)) ≤ ((κ_H * W)⁻¹) ^ (-(1 / α_H)) :=
            Real.rpow_le_rpow_of_nonpos (inv_pos.mpr hκW_pos) hβ_lo2 (neg_nonpos.mpr (div_nonneg zero_le_one hα_pos.le))
        _ = (κ_H * W) ^ (1 / α_H) := by rw [Real.inv_rpow hκW_pos.le, Real.rpow_neg hκW_pos.le, inv_inv]
        _ ≤ (κ_H * W) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by nlinarith only [hκ_ge2, hW_50]) ((div_le_one hα_pos).mpr hα1.le)
        _ = κ_H * W := Real.rpow_one _
    calc optBStar α_H A_H β * alpha0 T * Real.log (T_j ℓ T)
        = optBStar α_H A_H β * (alpha0 T * Real.log (T_j ℓ T)) := by ring
      _ ≤ ((α_H * A_H) ^ (-(1 / α_H)) * (κ_H * W)) * (4 * Real.pi * β_j ℓ T) :=
          mul_le_mul hb_le hδlog (mul_nonneg hδ_pos.le (Real.log_nonneg (by linarith only [hT1_ge2, T_j_mono hℓ1 hT_gt1.le hL2_pos])))
            (mul_nonneg (Real.rpow_nonneg hαA_pos.le _) hκW_pos.le)
      _ = (4 * Real.pi * (α_H * A_H) ^ (-(1 / α_H))) * (κ_H * W) * β_j ℓ T := by ring
      _ ≤ (c_bfh ℓ T) * (c_bfh ℓ T * (c_bfh ℓ T) ^ 6) * (c_bfh ℓ T) ^ (-(90 : ℝ)) := by
          rw [← hβ_eq]
          exact mul_le_mul_of_nonneg_right (mul_le_mul (hKparam_ge_4pi.trans hK_le_c)
            (mul_le_mul hκ_le_c hW_c6 hW_pos.le (by linarith only [hc_ge_1e7])) hκW_pos.le (by linarith only [hc_ge_1e7])) (β_j_pos ℓ hL2_pos).le
      _ ≤ 1 := by
          rw [show -(90 : ℝ) = -((90 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by linarith only [hc_ge_1e7] : 0 ≤ c_bfh ℓ T),
            Real.rpow_natCast, mul_inv_le_iff₀ (pow_pos (by linarith only [hc_ge_1e7]) 90), one_mul,
            show c_bfh ℓ T * (c_bfh ℓ T * (c_bfh ℓ T) ^ 6) = (c_bfh ℓ T) ^ 8 by ring]
          exact pow_le_pow_right₀ (by linarith only [hc_ge_1e7]) (by decide)
  exact ⟨hδ1_pos, hx2, hZ_2M, hW_LT, hTℓ_y1, hTℓ_sqrtx, hδ_le_δ1, hshift_sm, fun hS hlo hhi => hW_maj hS hlo hhi⟩

/-- Stage 2 helper for `opt_lambda_seam_b_prop34_disc`: combines the 4 Seam (b) blocks
(`E_A`, `E_sq`, `E_0`, `∑ E_r`) and converts variance via `seam_b_sigma_to_Ldelta`. -/
private lemma seam_b_four_blocks_and_conv
    {T V u W δ₁ C_32 C_A B C0 κ_H κ_target K_sig K_logM : ℝ} {ℓ j M : ℕ} {S : Set ℂ}
    (hB : 1 ≤ B) (hC0 : 1 ≤ C0) (hC32_pos : 0 < C_32) (hCA_pos : 0 < C_A)
    (hκ_ge2 : 2 ≤ κ_H) (hκt_ge : κ_H + 5 ≤ κ_target) (hKsig_ge : 900 ≤ K_sig) (hKsig_dyad : 225 * 3000 * 9 ≤ K_sig)
    (hKlogM_ge1 : 10 ^ 6 * κ_H * K_sig ≤ K_logM)
    (hT_gt1 : 1 < T) (hL3_200 : 200 ≤ L_3 T) (hL2_26 : 10 ^ 26 ≤ L_2 T)
    (hL2_31 : (L_2 T) ^ 31 ≤ MicroWindow.SeamC.L_T T) (hT1_e6 : Real.exp 6 ≤ T_j 1 T)
    (hL3_sm : 100 + 30 * MicroWindow.SeamC.L_3 T + Real.log (1000 * (1 + |Real.log (1 / (2 * Real.pi))|) * MicroWindow.SeamC.L_3 T) ≤ (1 / 2 : ℝ) * MicroWindow.SeamC.L_2 T)
    (hC1_L2 : (100 * (B + C0 + 10)) ^ 12 * (1 + |Real.log (1 / (2 * Real.pi))|) ≤ L_2 T)
    (hL2_C1'_22 : (100 * (B + C0 + 10)) ^ 22 * (1 + |Real.log (1 / (2 * Real.pi))|) * 10 ^ 10 ≤ L_2 T)
    (ha_half : 1 / 2 ≤ a_ell (100 * (B + C0 + 10)) ℓ T)
    (hδ_lb : 2 * Real.pi / MicroWindow.SeamC.L_T T ≤ alpha0 T)
    (hδ_ub : alpha0 T * MicroWindow.SeamC.L_T T ≤ (L_2 T) ^ 13)
    (hV0 : 0 < V) (hVB : V ≤ B * L_2 T) (hℓ1 : 1 ≤ ℓ) (hℓj : ℓ ≤ j)
    (hW_eq : W = V - u) (hβ_le1 : β_j ℓ T ≤ 1) (hc_ge_1e7 : (10 ^ 7 : ℝ) ≤ c_bfh ℓ T)
    (hW_lb_half : (1 / 2 : ℝ) * c_bfh ℓ T ≤ W) (hW_ub : W ≤ (B + C0 + 5) * L_2 T)
    (hW_c6 : W ≤ (c_bfh ℓ T) ^ 6) (hW_L2sq : W ≤ (L_2 T) ^ 2) (hW_LT : 32 * κ_H * W ≤ MultiscaleBulk.Bulk.L_T T)
    (hW_M3 : 1000 * (M : ℝ) ^ 3 ≤ W) (hlogW_ge : Real.exp (K_logM + 10) ≤ Real.log W)
    (hM_eq : M = ⌊Real.log W⌋₊) (hM_ge_expK : Real.exp K_logM ≤ (M : ℝ)) (hM_ge100 : (100 : ℝ) ≤ (M : ℝ))
    (hδ1_pos : 0 < δ₁) (hx2 : 2 ≤ T ^ ((M : ℝ) / (κ_H * W)))
    (hZ_2M : Z_lam (δ₁ * Real.log (T ^ ((M : ℝ) / (κ_H * W)))) ≤ 2 * (M : ℝ))
    (hTℓ_y1 : T_j ℓ T ≤ T ^ ((1 : ℝ) / (κ_H * W))) (hTℓ_sqrtx : T_j ℓ T ≤ Real.sqrt (T ^ ((M : ℝ) / (κ_H * W))))
    (hW_maj : ∀ {ρ₀ : ℂ}, ρ₀ ∈ S → T ≤ ρ₀.im → ρ₀.im ≤ 2 * T →
      W_delta (alpha0 T) ρ₀.im ≤ (P_x (T ^ ((M : ℝ) / (κ_H * W))) δ₁ (((1 / 2 : ℝ) : ℂ) + (ρ₀.im : ℂ) * Complex.I) +
        Q_sq_x (T ^ ((M : ℝ) / (κ_H * W))) δ₁ (((1 / 2 : ℝ) : ℂ) + (ρ₀.im : ℂ) * Complex.I)).re + W - 2 * (W * Real.log (M : ℝ) / (16 * (M : ℝ))))
    (hu_ge2 : 2 ≤ ℓ → u ∈ Set.Icc (L_ell' V ℓ T) (L_ell V ℓ T)) (hu_1 : ℓ = 1 → u ∈ Set.Icc (-C0 * L_2 T) (L_ell V 1 T + 1))
    (hEA_bd : ∀ {w' : ℝ}, W / (100 * Real.log W) ≤ w' → w' ≤ W →
      P_disc T (G_ell_j V T (alpha0 T) ℓ j u ∩ {t | w' < S_ell_x ℓ (T ^ ((M : ℝ) / (κ_H * W))) T δ₁ t - S_ell_j ℓ j T (alpha0 T) t}) ≤
        C_A * (Real.sqrt (sigma_sq_ell_j ℓ j T (alpha0 T)))⁻¹ * Real.exp (-(u ^ 2 / (2 * sigma_sq_ell_j ℓ j T (alpha0 T))) - κ_target * W))
    (hE32 : ∀ {X_Q q₀ : ℕ} {S_Q : Finset ℕ} {q_c : ℕ → ℂ},
      1 ≤ X_Q → (X_Q : ℝ) ≤ T ^ (a_ell (100 * (B + C0 + 10)) ℓ T) → (∀ p ∈ S_Q, Nat.Prime p ∧ T_j ℓ T < (p : ℝ)) →
      (∀ n ∈ Finset.Icc 1 X_Q, q_c n ≠ 0 → n.primeFactors ⊆ S_Q) → (∀ n ∈ Finset.Icc 1 X_Q, q_c n ≠ 0 → n.primeFactorsList.length = q₀) →
      E_cont T (fun t => if t ∈ G_ell_j V T (alpha0 T) ℓ j u then ‖∑ n ∈ Finset.Icc 1 X_Q, q_c n * (n : ℂ) ^ (-(t : ℂ) * Complex.I)‖ ^ 2 else 0) ≤
        C_32 * (∑ n ∈ Finset.Icc 1 X_Q, ‖q_c n‖ ^ 2) * (Real.sqrt (sigma_sq_ell_j ℓ j T (alpha0 T)))⁻¹ * Real.exp (-(u ^ 2 / (2 * sigma_sq_ell_j ℓ j T (alpha0 T)))) ∧
      E_disc T (fun t => if t ∈ G_ell_j V T (alpha0 T) ℓ j u then ‖∑ n ∈ Finset.Icc 1 X_Q, q_c n * (n : ℂ) ^ (-(t : ℂ) * Complex.I)‖ ^ 2 else 0) ≤
        C_32 * (∑ n ∈ Finset.Icc 1 X_Q, ‖q_c n‖ ^ 2) * (Real.sqrt (sigma_sq_ell_j ℓ j T (alpha0 T)))⁻¹ * Real.exp (-(u ^ 2 / (2 * sigma_sq_ell_j ℓ j T (alpha0 T))))) :
    P_disc_sub T S ({t | V < W_delta (alpha0 T) t} ∩ G_ell_j V T (alpha0 T) ℓ j u) ≤
      (6 * (C_A + 3 * C_32)) * (Real.sqrt (L_delta (alpha0 T)))⁻¹ *
        Real.exp (-(u ^ 2 / L_delta (alpha0 T)) - κ_H * W - κ_H * W / (2 * Real.log W) +
          (4 * (B + C0 + 10) ^ 2 * (15000 * (1 + |Real.log (1 / (2 * Real.pi))|) ^ 2)) * (z_bfh ℓ T) ^ 2) := by
  set c : ℝ := 2 * Real.pi; have hc : 0 < c := by positivity
  set δ : ℝ := alpha0 T; set x : ℝ := T ^ ((M : ℝ) / (κ_H * W))
  set y : ℕ → ℝ := fun r => T ^ ((r : ℝ) / (κ_H * W)); set w : ℝ := W * Real.log (M : ℝ) / (16 * (M : ℝ))
  have hT_pos : 0 < T := (by linarith only [hT_gt1]); have hLT_pos : 0 < MicroWindow.SeamC.L_T T := Real.log_pos hT_gt1
  have hL2_100 : (100 : ℝ) ≤ L_2 T := le_trans (by norm_num) hL2_26; have hL2_1000 : (1000 : ℝ) ≤ L_2 T := le_trans (by norm_num) hL2_26
  have hL2_pos : 0 < L_2 T := (by linarith only [hL2_100]); have hT1_ge2 : 2 ≤ T_j 1 T := le_trans (by linarith only [Real.add_one_le_exp (6 : ℝ)]) hT1_e6
  have hκ_pos : 0 < κ_H := (by linarith only [hκ_ge2]); have hW_pos : 0 < W := (by linarith only [hW_lb_half, hc_ge_1e7])
  have hM_pos : (0 : ℝ) < (M : ℝ) := (by linarith only [hM_ge100]); have hM1 : 1 ≤ M := (by exact_mod_cast (by linarith only [hM_ge100] : (1 : ℝ) ≤ (M : ℝ)))
  have hK_ge100 : (100 : ℝ) ≤ K_logM := le_trans (by nlinarith only [hκ_ge2, hKsig_ge]) hKlogM_ge1
  have hlogM_ge_K : K_logM ≤ Real.log (M : ℝ) := by rw [← Real.log_exp K_logM]; exact Real.log_le_log (Real.exp_pos _) hM_ge_expK
  have hlogM_ge1 : 1 ≤ Real.log (M : ℝ) := (by linarith only [hlogM_ge_K, hK_ge100])
  have hM_le_logW : (M : ℝ) ≤ Real.log W := by rw [hM_eq]; exact Nat.floor_le (by linarith only [hlogW_ge, Real.exp_pos (K_logM + 10)])
  have hlogW_ge10 : 10 ≤ Real.log W := (by linarith only [Real.add_one_le_exp (K_logM + 10), hlogW_ge, hK_ge100])
  have hw_pos : 0 < w := div_pos (mul_pos hW_pos (by linarith only [hlogM_ge1])) (by linarith only [hM_pos])
  set E_A : Set ℝ := G_ell_j V T δ ℓ j u ∩ {t | w / 2 < S_ell_x ℓ x T δ₁ t - S_ell_j ℓ j T δ t}
  set E_sq : Set ℝ := G_ell_j V T δ ℓ j u ∩ {t | w / 2 < ‖∑ p ∈ primeIoc (T_j ℓ T) (Real.sqrt x), (c_primeSq x δ₁ p * (((p : ℝ) : ℂ) ^ (-1 : ℂ))) * ((p ^ 2 : ℕ) : ℂ) ^ (-(t : ℂ) * Complex.I)‖}
  set E_0 : Set ℝ := G_ell_j V T δ ℓ j u ∩ {t | w / 2 < ‖∑ p ∈ primeIoc (T_j ℓ T) (y 1), (c_prime x δ₁ p * (((p : ℝ) : ℂ) ^ (-(1 / 2 : ℝ) : ℂ))) * (p : ℂ) ^ (-(t : ℂ) * Complex.I)‖}
  set E_r : ℕ → Set ℝ := fun r => G_ell_j V T δ ℓ j u ∩ {t | w / (4 * (((M - r : ℕ) : ℝ) ^ 2)) < ‖∑ p ∈ primeIoc (y r) (y (r + 1)), (c_prime x δ₁ p * (((p : ℝ) : ℂ) ^ (-(1 / 2 : ℝ) : ℂ))) * (p : ℂ) ^ (-(t : ℂ) * Complex.I)‖}
  have hpointwise : ∀ ρ ∈ zerosFinset T, ρ ∈ S →
      ρ.im ∈ {t | V < W_delta δ t} ∩ G_ell_j V T δ ℓ j u →
      ρ.im ∈ (E_A ∪ E_sq ∪ E_0) ∪ (⋃ r ∈ Finset.Ico 1 M, E_r r) := fun ρ hZ hS ⟨hW_gt, hG⟩ => by
    by_contra hnot
    dsimp only [E_A, E_sq, E_0, E_r] at hnot
    simp only [Set.mem_union, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq, not_or, not_exists, not_and, not_lt] at hnot
    obtain ⟨⟨⟨hA', hsq'⟩, h0'⟩, hr'⟩ := hnot
    have hmaj_ρ := hW_maj hS ((Set.Finite.mem_toFinset _).mp hZ).2.1.le ((Set.Finite.mem_toFinset _).mp hZ).2.2
    have hS_le_u : S_ell_j ℓ j T δ ρ.im ≤ u := hG.2.2
    have hdiff := P_x_add_Q_sq_sub_S_ell_x (δ₁ := δ₁) (W' := κ_H * W) hT_gt1 (mul_pos hκ_pos hW_pos) hM1 rfl
      (T_j_pos ℓ hT_pos).le (by simpa only [y] using hTℓ_y1) hTℓ_sqrtx ρ.im
    have hsum_r : (∑ r ∈ Finset.Ico 1 M, ∑ p ∈ primeIoc (y r) (y (r + 1)),
        (c_prime x δ₁ p * (((p : ℝ) : ℂ) ^ (-(1 / 2 : ℝ) : ℂ))) * (p : ℂ) ^ (-(ρ.im : ℂ) * Complex.I)).re ≤ w / 2 := by
      calc _ ≤ ‖∑ r ∈ Finset.Ico 1 M, ∑ p ∈ primeIoc (y r) (y (r + 1)),
            (c_prime x δ₁ p * (((p : ℝ) : ℂ) ^ (-(1 / 2 : ℝ) : ℂ))) * (p : ℂ) ^ (-(ρ.im : ℂ) * Complex.I)‖ := Complex.re_le_norm _
        _ ≤ ∑ r ∈ Finset.Ico 1 M, ‖∑ p ∈ primeIoc (y r) (y (r + 1)),
            (c_prime x δ₁ p * (((p : ℝ) : ℂ) ^ (-(1 / 2 : ℝ) : ℂ))) * (p : ℂ) ^ (-(ρ.im : ℂ) * Complex.I)‖ := norm_sum_le _ _
        _ ≤ ∑ r ∈ Finset.Ico 1 M, (w / 4) * ((1 : ℝ) / (((M - r : ℕ) : ℝ) ^ 2)) :=
            Finset.sum_le_sum fun r hr => by
              linarith only [hr' r hr hG, show (w / 4) * ((1 : ℝ) / (((M - r : ℕ) : ℝ) ^ 2)) = w / (4 * (((M - r : ℕ) : ℝ) ^ 2)) by ring]
        _ = (w / 4) * ∑ r ∈ Finset.Ico 1 M, (1 : ℝ) / (((M - r : ℕ) : ℝ) ^ 2) := (Finset.mul_sum _ _ _).symm
        _ ≤ (w / 4) * 2 := mul_le_mul_of_nonneg_left (sum_inv_sq_Ico_le_two M) (by linarith only [hw_pos])
        _ = w / 2 := by ring
    have hre0 := (Complex.re_le_norm _).trans (h0' hG)
    have hresq := (Complex.re_le_norm _).trans (hsq' hG)
    have hA_le : S_ell_x ℓ x T δ₁ ρ.im - S_ell_j ℓ j T δ ρ.im ≤ w / 2 := hA' hG
    change V < W_delta δ ρ.im at hW_gt
    dsimp only [x, y, w] at hre0 hresq hsum_r hA_le hmaj_ρ hdiff
    rw [Nat.cast_one] at hre0
    linarith only [hW_gt, hmaj_ρ, hW_eq, hS_le_u, hdiff, hsum_r, hre0, hresq, hA_le]
  set invσ : ℝ := (Real.sqrt (sigma_sq_ell_j ℓ j T δ))⁻¹
  set E_tail : ℝ := Real.exp (-(u ^ 2 / (2 * sigma_sq_ell_j ℓ j T δ)) - κ_H * W - κ_H * W / (2 * Real.log W))
  have hEA_le : P_disc T E_A ≤ C_A * invσ * E_tail := by
    have hw_lo : W / (100 * Real.log W) ≤ w / 2 := by
      dsimp only [w]; rw [div_div, div_le_div_iff₀ (by linarith only [hlogW_ge10]) (by linarith only [hM_pos])]
      have h1 : 32 * (M : ℝ) ≤ Real.log (M : ℝ) * (100 * Real.log W) := by nlinarith only [hlogM_ge1, hM_le_logW, hM_pos]
      have h2 := mul_le_mul_of_nonneg_left h1 hW_pos.le
      linarith only [h2, show W * (32 * (M : ℝ)) = W * (16 * (M : ℝ) * 2) by ring,
        show W * (Real.log (M : ℝ) * (100 * Real.log W)) = W * Real.log (M : ℝ) * (100 * Real.log W) by ring]
    have hw_hi : w / 2 ≤ W := by
      dsimp only [w]; rw [div_div, div_le_iff₀ (by linarith only [hM_pos])]
      have hlogM_le_M : Real.log (M : ℝ) ≤ (M : ℝ) := (Real.log_le_sub_one_of_pos hM_pos).trans (by linarith only [hM_pos])
      nlinarith only [hlogM_le_M, hW_pos, hM_pos]
    refine (hEA_bd hw_lo hw_hi).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_)
      (mul_nonneg hCA_pos.le (inv_nonneg.mpr (Real.sqrt_nonneg _))))
    have hdiv : κ_H * W / (2 * Real.log W) ≤ 5 * W := by
      rw [div_le_iff₀ (by linarith only [hlogW_ge10])]
      have h1 : κ_H ≤ 10 * Real.log W := by
        have : κ_H ≤ K_logM := le_trans (by nlinarith only [hκ_ge2, hKsig_ge]) hKlogM_ge1
        linarith only [Real.add_one_le_exp (K_logM + 10), hlogW_ge, hlogW_ge10, this]
      nlinarith only [h1, hW_pos]
    nlinarith only [hdiv, hκt_ge, hW_pos]
  have hlogM_big : 10 ^ 6 * κ_H ≤ Real.log (M : ℝ) :=
    le_trans (le_trans (by nlinarith only [hKsig_ge, hκ_ge2]) hKlogM_ge1) hlogM_ge_K
  have hEsq_le : P_disc T E_sq ≤ C_32 * invσ * E_tail := by
    have h1 := opt_seam_b_Esq_prob_le (C_32 := C_32) (T := T) (δ := δ) (δ₁ := δ₁) (V := V) (u := u)
      (W := W) (κ_H := κ_H) (a_L := a_ell (100 * (B + C0 + 10)) ℓ T) (ℓ := ℓ) (j := j) (M := M)
      hC32_pos hT_gt1 hL2_26 hL2_pos hT1_ge2 hℓ1 hκ_ge2 hW_pos hW_L2sq hM_eq hM_ge100 hlogM_big
      hW_M3 hδ1_pos ha_half hx2 hTℓ_sqrtx hZ_2M hE32
    simpa only [E_sq, invσ, E_tail, x, w] using h1
  have hE0_le : P_disc T E_0 ≤ C_32 * invσ * E_tail := by
    have h1 := opt_seam_b_E0_prob_le (C_32 := C_32) (T := T) (δ := δ) (δ₁ := δ₁) (V := V) (u := u)
      (W := W) (κ_H := κ_H) (a_L := a_ell (100 * (B + C0 + 10)) ℓ T) (ℓ := ℓ) (j := j) (M := M)
      hC32_pos hT_gt1 hL2_pos hT1_e6 hℓ1 hc_ge_1e7 hκ_ge2 hW_lb_half hM_eq hM_ge100 hlogM_big
      hW_M3 hδ1_pos ha_half hx2 (by simpa only [y, Nat.cast_one] using hTℓ_y1) hZ_2M hE32
    simpa only [E_0, invσ, E_tail, x, y, Nat.cast_one, w] using h1
  have ha_le1 : a_ell (100 * (B + C0 + 10)) ℓ T ≤ 1 := by
    unfold a_ell
    have hδ_nn : 0 ≤ δ_ell (100 * (B + C0 + 10)) ℓ T :=
      Finset.sum_nonneg fun i _ => mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) (β_j_pos i hL2_pos).le
    have hdiv_nn : 0 ≤ 5 * MicroWindow.SeamC.L_2 T / MicroWindow.SeamC.L_T T := div_nonneg (mul_nonneg (by norm_num) hL2_pos.le) hLT_pos.le
    linarith only [hδ_nn, hdiv_nn]
  have ha_W : (1 - a_ell (100 * (B + C0 + 10)) ℓ T) * W ≤ 1 :=
    one_sub_a_ell_mul_W_le_one hB hC0 hℓ1 hL2_100 hL2_31 hL2_C1'_22 hc_ge_1e7 hW_pos hW_ub hW_c6
  have hsum_Er : ∑ r ∈ Finset.Ico 1 M, P_disc T (E_r r) ≤ C_32 * invσ * E_tail := by
    have h1 := opt_seam_b_Er_sum_prob_le (C_32 := C_32) (T := T) (δ := δ) (δ₁ := δ₁) (V := V) (u := u)
      (W := W) (κ_H := κ_H) (K_sig := K_sig) (a_L := a_ell (100 * (B + C0 + 10)) ℓ T) (ℓ := ℓ) (j := j) (M := M)
      hC32_pos hT_gt1 hL2_pos hT1_ge2 hℓ1 hκ_ge2 hKsig_ge hKsig_dyad
      hW_pos (by linarith only [hW_LT, L_T_le_log hT_pos, mul_pos hκ_pos hW_pos]) ha_half ha_le1 (by nlinarith only [ha_W, hκ_pos])
      hM_eq ((Real.exp_le_exp.mpr hKlogM_ge1).trans hM_ge_expK) hδ1_pos
      (by simpa only [y, Nat.cast_one] using hTℓ_y1) hZ_2M hE32
    simpa only [E_r, invσ, E_tail, x, y, w] using h1
  have hP_empty : P_disc T ∅ = 0 := by unfold P_disc; simp
  have hP_red : P_disc_sub T S ({t | V < W_delta δ t} ∩ G_ell_j V T δ ℓ j u) ≤
      P_disc T E_A + P_disc T E_sq + P_disc T E_0 + ∑ r ∈ Finset.Ico 1 M, P_disc T (E_r r) :=
    (P_disc_sub_le_of_pointwise hpointwise).trans
      ((P_disc_union_le T _ _).trans (add_le_add ((P_disc_union_le T _ _).trans (add_le_add (P_disc_union_le T _ _) le_rfl))
        (finset_union_bound (fun hsub => P_disc_mono T hsub) (P_disc_union_le T) hP_empty _ _)))
  have htot : P_disc_sub T S ({t | V < W_delta δ t} ∩ G_ell_j V T δ ℓ j u) ≤ (C_A + 3 * C_32) * invσ * E_tail := by
    linarith only [hP_red, hEA_le, hEsq_le, hE0_le, hsum_Er]
  have hlogc_L2 : |Real.log c| + 13 * L_3 T ≤ (1 / 2 : ℝ) * L_2 T := by
    have h1 : |Real.log c| = |Real.log (1 / c)| := by rw [one_div, Real.log_inv, abs_neg]
    have hlogc_sm : |Real.log (1 / c)| ≤ (1 / 4 : ℝ) * L_2 T := by
      have hC1_ge : (4 : ℝ) ≤ (100 * (B + C0 + 10)) ^ 12 :=
        (by linarith only [hB, hC0] : (4 : ℝ) ≤ 100 * (B + C0 + 10)).trans (le_self_pow₀ (by linarith only [hB, hC0]) (by decide))
      nlinarith only [hC1_ge, hC1_L2, abs_nonneg (Real.log (1 / c))]
    have hL3_sm2 : 13 * L_3 T ≤ (1 / 4 : ℝ) * L_2 T := by
      have hlog_nn : 0 ≤ Real.log (1000 * (1 + |Real.log (1 / c)|) * L_3 T) :=
        Real.log_nonneg (by nlinarith only [hL3_200, abs_nonneg (Real.log (1 / c))])
      change 100 + 30 * L_3 T + Real.log (1000 * (1 + |Real.log (1 / c)|) * L_3 T) ≤ (1 / 2 : ℝ) * L_2 T at hL3_sm
      linarith only [hL3_sm, hlog_nn, hL3_200]
    linarith only [h1, hlogc_sm, hL3_sm2]
  have hu_le : |u| ≤ (B + C0 + 10) * L_2 T := by
    by_cases hℓ2 : 2 ≤ ℓ
    · have hu := hu_ge2 hℓ2; unfold L_ell' L_ell at hu
      have hc1 : c_bfh ℓ T ≤ L_2 T := (c_bfh_anti hℓ1 hL2_pos).trans (by
        rw [c_bfh_one hL2_pos]; conv_rhs => rw [← Real.rpow_one (L_2 T)]
        exact Real.rpow_le_rpow_of_exponent_le (le_trans (by norm_num) hL2_100) (by norm_num))
      exact abs_le.mpr ⟨by nlinarith only [hu.1, hc1, hV0, hB, hC0, hL2_pos], by nlinarith only [hu.2, hVB, hB, hC0, hL2_pos, hc_ge_1e7]⟩
    · have hℓeq1 : ℓ = 1 := by omega
      have hu := hu_1 hℓeq1; subst hℓeq1; unfold L_ell at hu
      exact abs_le.mpr ⟨by nlinarith only [hu.1, hB, hC0, hL2_pos], by nlinarith only [hu.2, hVB, hc_ge_1e7, hB, hC0, hL2_pos]⟩
  have hz1 : 1 ≤ z_bfh ℓ T := by
    rw [z_bfh_eq_90_log_c ℓ hL2_pos]
    have hlogc1 : (1 : ℝ) ≤ Real.log (c_bfh ℓ T) := by
      rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) ((by linarith only [Real.exp_one_lt_d9] : Real.exp 1 ≤ (10 ^ 7 : ℝ)).trans hc_ge_1e7)
    linarith only [hlogc1]
  have hconv := seam_b_sigma_to_Ldelta hc hB hC0 hℓ1 hℓj hT_gt1 hL3_200 hL2_1000 hL2_31 hT1_e6
    hL3_sm hlogc_L2 hβ_le1 hz1 hδ_lb hδ_ub hu_le
  refine htot.trans ?_
  have hmul := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hconv (Real.exp_pos (-κ_H * W - κ_H * W / (2 * Real.log W))).le)
    (by linarith only [hCA_pos, hC32_pos] : 0 ≤ C_A + 3 * C_32)
  have hlhs : (C_A + 3 * C_32) * invσ * E_tail =
      (C_A + 3 * C_32) * (invσ * Real.exp (-(u ^ 2 / (2 * sigma_sq_ell_j ℓ j T δ))) *
        Real.exp (-κ_H * W - κ_H * W / (2 * Real.log W))) := by
    dsimp only [invσ, E_tail]
    rw [mul_assoc (C_A + 3 * C_32), mul_assoc (Real.sqrt (sigma_sq_ell_j ℓ j T δ))⁻¹, ← Real.exp_add]
    congr 2; congr 1; ring
  have hrhs : (C_A + 3 * C_32) * (6 * (Real.sqrt (L_delta δ))⁻¹ *
        Real.exp (-(u ^ 2 / L_delta δ) + 4 * (B + C0 + 10) ^ 2 * (15000 * (1 + |Real.log (1 / c)|) ^ 2) * (z_bfh ℓ T) ^ 2) *
        Real.exp (-κ_H * W - κ_H * W / (2 * Real.log W))) =
      (6 * (C_A + 3 * C_32)) * (Real.sqrt (L_delta δ))⁻¹ *
        Real.exp (-(u ^ 2 / L_delta δ) - κ_H * W - κ_H * W / (2 * Real.log W) +
          (4 * (B + C0 + 10) ^ 2 * (15000 * (1 + |Real.log (1 / c)|) ^ 2)) * (z_bfh ℓ T) ^ 2) := by
    rw [mul_assoc (6 * (Real.sqrt (L_delta δ))⁻¹), ← Real.exp_add]
    have : -(u ^ 2 / L_delta δ) + 4 * (B + C0 + 10) ^ 2 * (15000 * (1 + |Real.log (1 / c)|) ^ 2) * (z_bfh ℓ T) ^ 2 +
        (-κ_H * W - κ_H * W / (2 * Real.log W)) =
        -(u ^ 2 / L_delta δ) - κ_H * W - κ_H * W / (2 * Real.log W) +
        4 * (B + C0 + 10) ^ 2 * (15000 * (1 + |Real.log (1 / c)|) ^ 2) * (z_bfh ℓ T) ^ 2 := by ring
    rw [this]; ring
  linarith only [hmul, hlhs, hrhs]

/-- **Optimal-`λ_*` Seam (b) under `HasPolyShiftDom` (`B_2`, `B_2^{(r)}`, `B_{2q}`):**
Under `RiemannHypothesis`, for any `α_H ∈ (1, 2]`, `A_H > 0`, `D_H ≥ 0` (`κ_H = α_H / (α_H - 1)`),
and arbitrary `B ≥ 1`, `C0 ≥ 1`, uniformly over `0 < θ ≤ θ₀`, `T ≥ T₀`, `0 < V ≤ B * L_2 T`,
`1 ≤ ℓ ≤ j ≤ K_bfh θ T`, and `u` in the Seam (b) window (`W = V - u`):
`P_disc_sub T S ({t | V < W_delta (alpha0 T) t} ∩ G_ell_j V T (alpha0 T) ℓ j u) ≤`
`  C * (√(L_delta (alpha0 T)))⁻¹ * exp(-u² / L_delta (alpha0 T) - κ_H W - κ_H W / (2 log W) + C' z_ℓ²)`. -/
theorem opt_lambda_seam_b_prop34_disc {α_H A_H D_H B C0 : ℝ}
    (hα1 : 1 < α_H) (hα2 : α_H ≤ 2) (hA : 0 < A_H) (hD : 0 ≤ D_H)
    (hB : 1 ≤ B) (hC0 : 1 ≤ C0) :
    ∃ C C' θ₀ T₀ : ℝ, 0 < C ∧ 0 < C' ∧ 0 < θ₀ ∧ θ₀ ≤ 1 / 100 ∧
      Real.exp (Real.exp (Real.exp (Real.exp 3))) ≤ T₀ ∧
      ∀ {θ T V u : ℝ} {ℓ j : ℕ} {S : Set ℂ},
        RiemannHypothesis → 0 < θ → θ ≤ θ₀ → T₀ ≤ T → HasPolyShiftDom T S α_H A_H D_H →
        0 < V → V ≤ B * L_2 T → 1 ≤ ℓ → ℓ ≤ j → j ≤ K_bfh θ T →
        (2 ≤ ℓ → u ∈ Set.Icc (L_ell' V ℓ T) (L_ell V ℓ T)) →
        (ℓ = 1 → u ∈ Set.Icc (-C0 * L_2 T) (L_ell V 1 T + 1)) →
        let W := V - u
        let δ := alpha0 T
        let κ_H := α_H / (α_H - 1)
        P_disc_sub T S ({t | V < W_delta δ t} ∩ G_ell_j V T δ ℓ j u) ≤
          C * (Real.sqrt (L_delta δ))⁻¹ *
            Real.exp (-(u ^ 2 / L_delta δ) - κ_H * W - κ_H * W / (2 * Real.log W) +
              C' * (z_bfh ℓ T) ^ 2) := by
  set c : ℝ := 2 * Real.pi; have hc : 0 < c := by positivity
  set κ_H : ℝ := α_H / (α_H - 1); have hα_pos : 0 < α_H := (by linarith only [hα1])
  have hκ_ge2 : 2 ≤ κ_H := (by dsimp only [κ_H]; rw [le_div_iff₀ (by linarith only [hα1])]; linarith only [hα2])
  have hκ_pos : 0 < κ_H := (by linarith only [hκ_ge2]); set κ_target : ℝ := max 10 (κ_H + 5)
  obtain ⟨C_U, hCU_pos, hmaj⟩ := W_delta_opt_lambda_majorant
  obtain ⟨C_32, θ_32, T_32, hC32_pos, hθ32_pos, hθ32_le, hT32_ge, hprop32⟩ := prop32_G_ell_j_both hc hB hC0
  obtain ⟨C_A, θ_A, T_A, hCA_pos, hθA_pos, hθA_le, hTA_ge, hseamA⟩ := opt_lambda_seam_a_shifted_disc hc hB hC0 (le_max_left _ _)
  obtain ⟨θ_ms, T_ms, hθms_pos, hθms_le, hTms_ge, hsetup⟩ := exists_T0_multiscale hc hB hC0 one_pos (by norm_num : (10 : ℝ) ≤ 1000)
  set K_sig : ℝ := 225 * 3000 * 9; have hKsig_ge : 900 ≤ K_sig := (by dsimp only [K_sig]; norm_num)
  set K_logM : ℝ := max (10 ^ 6 * κ_H * K_sig) (8 * κ_H * (C_opt_shift α_H A_H D_H + 10) + 100)
  set K_param : ℝ := 1000 * κ_H * (1 + α_H * A_H + (2 * Real.pi * (α_H * A_H) ^ (-(1 / α_H))) ^ (α_H / (α_H - 1)) +
    (α_H * A_H) ^ (-(1 / α_H)) + C_U)
  have hKparam_ge_32κ : 32 * κ_H ≤ K_param := by
    have h1 : (1 : ℝ) ≤ 1 + α_H * A_H + (2 * Real.pi * (α_H * A_H) ^ (-(1 / α_H))) ^ (α_H / (α_H - 1)) + (α_H * A_H) ^ (-(1 / α_H)) + C_U := by
      have : 0 ≤ α_H * A_H + (2 * Real.pi * (α_H * A_H) ^ (-(1 / α_H))) ^ (α_H / (α_H - 1)) + (α_H * A_H) ^ (-(1 / α_H)) + C_U := by positivity
      linarith only [this]
    dsimp only [K_param]; nlinarith only [h1, hκ_pos]
  have hKp_nn : 0 ≤ K_param := by linarith only [hKparam_ge_32κ, hκ_pos]
  have hKparam_ge_max : max 1 (max (α_H * A_H) ((2 * Real.pi * (α_H * A_H) ^ (-(1 / α_H))) ^ (α_H / (α_H - 1)))) ≤ K_param := by
    have h1 : 0 ≤ (α_H * A_H) ^ (-(1 / α_H)) := by positivity
    have h2 : 0 ≤ (2 * Real.pi * (α_H * A_H) ^ (-(1 / α_H))) ^ (α_H / (α_H - 1)) := by positivity
    have hαA : 0 ≤ α_H * A_H := by positivity
    have hS : max 1 (max (α_H * A_H) ((2 * Real.pi * (α_H * A_H) ^ (-(1 / α_H))) ^ (α_H / (α_H - 1)))) ≤
        1 + α_H * A_H + (2 * Real.pi * (α_H * A_H) ^ (-(1 / α_H))) ^ (α_H / (α_H - 1)) + (α_H * A_H) ^ (-(1 / α_H)) + C_U :=
      max_le (by linarith only [hαA, h1, h2, hCU_pos]) (max_le (by linarith only [hαA, h1, h2, hCU_pos]) (by linarith only [hαA, h1, h2, hCU_pos]))
    dsimp only [K_param]; exact hS.trans (le_mul_of_one_le_left (by positivity) (by linarith only [hκ_ge2]))
  have hKparam_ge_CU : C_U + 4 ≤ K_param + 100 := by
    have hS : C_U + 1 ≤ 1 + α_H * A_H + (2 * Real.pi * (α_H * A_H) ^ (-(1 / α_H))) ^ (α_H / (α_H - 1)) + (α_H * A_H) ^ (-(1 / α_H)) + C_U := by
      have : 0 ≤ α_H * A_H + (2 * Real.pi * (α_H * A_H) ^ (-(1 / α_H))) ^ (α_H / (α_H - 1)) + (α_H * A_H) ^ (-(1 / α_H)) := by positivity
      linarith only [this]
    have hm := hS.trans (le_mul_of_one_le_left (by positivity) (by linarith only [hκ_ge2] : (1 : ℝ) ≤ 1000 * κ_H))
    dsimp only [K_param]; linarith only [hm]
  have hKparam_ge_4pi : 4 * Real.pi * (α_H * A_H) ^ (-(1 / α_H)) ≤ K_param := by
    have hpi : 4 * Real.pi ≤ 16 := by linarith [Real.pi_lt_four]
    have h1 : 0 ≤ (α_H * A_H) ^ (-(1 / α_H)) := by positivity
    have hS : (α_H * A_H) ^ (-(1 / α_H)) ≤ 1 + α_H * A_H + (2 * Real.pi * (α_H * A_H) ^ (-(1 / α_H))) ^ (α_H / (α_H - 1)) + (α_H * A_H) ^ (-(1 / α_H)) + C_U := by
      have : 0 ≤ 1 + α_H * A_H + (2 * Real.pi * (α_H * A_H) ^ (-(1 / α_H))) ^ (α_H / (α_H - 1)) + C_U := by positivity
      linarith only [this]
    dsimp only [K_param]; exact (mul_le_mul_of_nonneg_right hpi h1).trans (mul_le_mul (by linarith only [hκ_ge2]) hS h1 (by positivity))
  set K_W : ℝ := 2 * max (Real.exp (Real.exp (K_logM + 10))) (max (10 ^ 50 : ℝ) (10 ^ 12 * (K_param + 100) ^ 2))
  have hKW_ge1 : 1 ≤ K_W := by
    have h1 : (1 : ℝ) ≤ Real.exp (Real.exp (K_logM + 10)) := Real.one_le_exp (Real.exp_pos _).le
    have h2 := le_max_left (Real.exp (Real.exp (K_logM + 10))) (max (10 ^ 50 : ℝ) (10 ^ 12 * (K_param + 100) ^ 2))
    dsimp only [K_W]; linarith only [h1, h2]
  set θ₀ : ℝ := min (min θ_32 θ_A) (min θ_ms (K_W ^ (-(90 : ℝ))))
  set T₀ : ℝ := max (max T_32 T_A) (max T_ms (max (Real.exp (Real.exp (K_W ^ 3)))
    (Real.exp (Real.exp ((100 * (B + C0 + 10)) ^ 22 * (1 + |Real.log (1 / c)|) * 10 ^ 10)))))
  refine ⟨6 * (C_A + 3 * C_32), 4 * (B + C0 + 10) ^ 2 * (15000 * (1 + |Real.log (1 / c)|) ^ 2), θ₀, T₀,
    by linarith only [hCA_pos, hC32_pos],
    by have : (1 : ℝ) ≤ 1 + |Real.log (1 / c)| := by linarith only [abs_nonneg (Real.log (1 / c))]
       have : (1 : ℝ) ≤ B + C0 + 10 := by linarith only [hB, hC0]
       positivity,
    lt_min (lt_min hθ32_pos hθA_pos) (lt_min hθms_pos (Real.rpow_pos_of_pos (by linarith only [hKW_ge1]) _)),
    ((min_le_left _ _).trans (min_le_left _ _)).trans hθ32_le,
    hT32_ge.trans ((le_max_left _ _).trans (le_max_left _ _)), ?_⟩
  intro θ T V u ℓ j S hRH hθ_pos hθ_le hT_ge hdom hV0 hVB hℓ1 hℓj hjK hu_ge2 hu_1 W δ κ_H'
  change P_disc_sub T S ({t | V < W_delta (alpha0 T) t} ∩ G_ell_j V T (alpha0 T) ℓ j u) ≤ _
  have hθ_32 : θ ≤ θ_32 := hθ_le.trans ((min_le_left _ _).trans (min_le_left _ _)); have hθ_A : θ ≤ θ_A := hθ_le.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hθ_ms : θ ≤ θ_ms := hθ_le.trans ((min_le_right _ _).trans (min_le_left _ _)); have hθ_KW : θ ≤ K_W ^ (-(90 : ℝ)) := hθ_le.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hT_32 : T_32 ≤ T := ((le_max_left _ _).trans (le_max_left _ _)).trans hT_ge; have hT_A : T_A ≤ T := ((le_max_right _ _).trans (le_max_left _ _)).trans hT_ge
  have hT_ms : T_ms ≤ T := ((le_max_left _ _).trans (le_max_right _ _)).trans hT_ge
  have hT_KW3 : Real.exp (Real.exp (K_W ^ 3)) ≤ T := ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hT_ge
  have hT_C1_22 : Real.exp (Real.exp ((100 * (B + C0 + 10)) ^ 22 * (1 + |Real.log (1 / c)|) * 10 ^ 10)) ≤ T :=
    ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hT_ge
  obtain ⟨hT_gt1, hL3_200, _, hL2_26, _, hL2_31, hT1_e6, hL3_sm, _, _, hC1_L2, _, _, _, _, ha_half⟩ := hsetup hθ_pos hθ_ms hT_ms hℓ1 (hℓj.trans hjK)
  have hT_1000 : 1000 ≤ T := ((le_max_left (1000 : ℝ) _).trans hTms_ge).trans hT_ms; have hL2_100 : (100 : ℝ) ≤ L_2 T := le_trans (by norm_num) hL2_26
  have hL2_pos : 0 < L_2 T := (by linarith only [hL2_100]); have hT1_ge2 : 2 ≤ T_j 1 T := le_trans (by linarith only [Real.add_one_le_exp (6 : ℝ)]) hT1_e6
  obtain ⟨hδ_lb, hδ_ub⟩ := alpha0_micro_window_bounds hT_1000 hL2_100
  have hβ_le_KW : β_j ℓ T ≤ K_W ^ (-(90 : ℝ)) := by
    by_cases hβ0 : beta0 T ≤ θ
    · exact (β_j_le_theta hθ_pos hL2_pos hβ0 (hℓj.trans hjK)).trans hθ_KW
    · push Not at hβ0
      have hK1 : K_bfh θ T = 1 := by
        unfold K_bfh
        have hneg : Real.log (θ / beta0 T) / Real.log (101 / 100) ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg (Real.log_nonpos (div_pos hθ_pos (beta0_pos hL2_pos)).le ((div_le_one (beta0_pos hL2_pos)).mpr hβ0.le))
            (Real.log_nonneg (by norm_num))
        rw [Nat.floor_eq_zero.mpr (lt_of_le_of_lt hneg one_pos)]
      have hℓeq1 : ℓ = 1 := by omega
      rw [hℓeq1, β_j_one]; unfold beta0
      have hL2_KW3 : K_W ^ 3 ≤ L_2 T := by
        have h1 : Real.exp (K_W ^ 3) ≤ MicroWindow.SeamC.L_T T := by
          rw [← Real.log_exp (Real.exp (K_W ^ 3))]; exact Real.log_le_log (Real.exp_pos _) hT_KW3
        rw [← Real.log_exp (K_W ^ 3)]; exact Real.log_le_log (Real.exp_pos _) h1
      calc (L_2 T) ^ (-(30 : ℝ)) ≤ (K_W ^ 3) ^ (-(30 : ℝ)) := Real.rpow_le_rpow_of_nonpos (pow_pos (by linarith only [hKW_ge1]) 3) hL2_KW3 (by norm_num)
        _ = K_W ^ (-(90 : ℝ)) := by rw [← Real.rpow_natCast K_W 3, ← Real.rpow_mul (by linarith only [hKW_ge1])]; norm_num
  have hβ_le1 : β_j ℓ T ≤ 1 := hβ_le_KW.trans (Real.rpow_le_one_of_one_le_of_nonpos hKW_ge1 (by norm_num))
  have hc_ge_KW : K_W ≤ c_bfh ℓ T := by
    unfold c_bfh
    have h1 := Real.rpow_le_rpow_of_nonpos (β_j_pos ℓ hL2_pos) hβ_le_KW (show -(1 / 90 : ℝ) ≤ 0 by norm_num)
    rwa [← Real.rpow_mul (by linarith only [hKW_ge1]), show -(90 : ℝ) * -(1 / 90 : ℝ) = 1 by norm_num, Real.rpow_one] at h1
  have hc_ge_1e7 : (10 ^ 7 : ℝ) ≤ c_bfh ℓ T := by
    have h1 : (10 ^ 7 : ℝ) ≤ (10 ^ 50 : ℝ) := pow_le_pow_right₀ (by norm_num) (by decide)
    have h2 : (10 ^ 50 : ℝ) ≤ K_W := by
      have ha := le_max_left (10 ^ 50 : ℝ) (10 ^ 12 * (K_param + 100) ^ 2)
      have hb := le_max_right (Real.exp (Real.exp (K_logM + 10))) (max (10 ^ 50 : ℝ) (10 ^ 12 * (K_param + 100) ^ 2))
      dsimp only [K_W]; linarith only [ha, hb]
    exact h1.trans (h2.trans hc_ge_KW)
  have hc_le_L2 : c_bfh ℓ T ≤ L_2 T := (c_bfh_anti hℓ1 hL2_pos).trans (by
    rw [c_bfh_one hL2_pos]; conv_rhs => rw [← Real.rpow_one (L_2 T)]
    exact Real.rpow_le_rpow_of_exponent_le (le_trans (by norm_num) hL2_100) (by norm_num))
  have hK_le_c : K_param ≤ c_bfh ℓ T := by
    have ha := le_max_right (10 ^ 50 : ℝ) (10 ^ 12 * (K_param + 100) ^ 2)
    have hb := le_max_right (Real.exp (Real.exp (K_logM + 10))) (max (10 ^ 50 : ℝ) (10 ^ 12 * (K_param + 100) ^ 2))
    dsimp only [K_W] at hc_ge_KW; nlinarith only [ha, hb, hc_ge_KW, hKp_nn]
  have hW_lb_half : (1 / 2 : ℝ) * c_bfh ℓ T ≤ W := by
    by_cases hℓ2 : 2 ≤ ℓ
    · have hu := (hu_ge2 hℓ2).2; unfold L_ell at hu; dsimp only [W]; linarith only [hu, hc_ge_1e7]
    · have hℓeq1 : ℓ = 1 := by omega
      subst hℓeq1; have hu := (hu_1 rfl).2; unfold L_ell at hu; dsimp only [W]; linarith only [hu, hc_ge_1e7]
  have hW_ub : W ≤ (B + C0 + 5) * L_2 T := by
    by_cases hℓ2 : 2 ≤ ℓ
    · have hu := (hu_ge2 hℓ2).1; unfold L_ell' at hu; dsimp only [W]; nlinarith only [hu, hc_le_L2, hB, hC0, hL2_pos]
    · have hℓeq1 : ℓ = 1 := by omega
      subst hℓeq1; have hu := (hu_1 rfl).1; dsimp only [W]; linarith only [hu, hVB, hL2_pos]
  have hW_ge_max : max (Real.exp (Real.exp (K_logM + 10))) (max (10 ^ 50 : ℝ) (10 ^ 12 * (K_param + 100) ^ 2)) ≤ W := by
    have h1 := (mul_le_mul_of_nonneg_left hc_ge_KW (by norm_num : (0 : ℝ) ≤ 1 / 2)).trans hW_lb_half
    rwa [show (1 / 2 : ℝ) * K_W = max (Real.exp (Real.exp (K_logM + 10))) (max (10 ^ 50 : ℝ) (10 ^ 12 * (K_param + 100) ^ 2)) by dsimp only [K_W]; ring] at h1
  have hW_expK : Real.exp (Real.exp (K_logM + 10)) ≤ W := (le_max_left _ _).trans hW_ge_max; have hW_50 : (10 ^ 50 : ℝ) ≤ W := ((le_max_left _ _).trans (le_max_right _ _)).trans hW_ge_max
  have hW_param : 10 ^ 12 * (K_param + 100) ^ 2 ≤ W := ((le_max_right _ _).trans (le_max_right _ _)).trans hW_ge_max; have hW_pos : 0 < W := (by linarith only [hW_50])
  have hBC_L2 : B + C0 + 5 ≤ L_2 T :=
    ((by linarith only [hB, hC0] : B + C0 + 5 ≤ 100 * (B + C0 + 10)).trans (le_self_pow₀ (by linarith only [hB, hC0]) (by decide))).trans
      ((le_mul_of_one_le_right (by positivity) (by linarith only [abs_nonneg (Real.log (1 / c))])).trans hC1_L2)
  have hW_L2sq : W ≤ (L_2 T) ^ 2 := by nlinarith only [hW_ub, hBC_L2, hL2_pos]
  have hW_c6 : W ≤ (c_bfh ℓ T) ^ 6 := by
    by_cases hℓ2 : 2 ≤ ℓ
    · have hu := (hu_ge2 hℓ2).1; unfold L_ell' at hu
      have h5 : (5 : ℝ) ≤ (c_bfh ℓ T) ^ 5 := (by linarith only [hc_ge_1e7] : (5 : ℝ) ≤ c_bfh ℓ T).trans (le_self_pow₀ (by linarith only [hc_ge_1e7]) (by decide))
      have hm := mul_le_mul_of_nonneg_right h5 (by linarith only [hc_ge_1e7] : 0 ≤ c_bfh ℓ T)
      dsimp only [W]; linarith only [hu, hm, show (c_bfh ℓ T) ^ 5 * c_bfh ℓ T = (c_bfh ℓ T) ^ 6 by ring]
    · have hℓeq1 : ℓ = 1 := by omega
      subst hℓeq1; rw [c_bfh_one hL2_pos, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ _),
        show (1 / 3 : ℝ) * (6 : ℕ) = (2 : ℕ) by norm_num, Real.rpow_natCast]
      exact hW_L2sq
  set M : ℕ := ⌊Real.log W⌋₊
  have hlogW_ge : Real.exp (K_logM + 10) ≤ Real.log W := by
    rw [← Real.log_exp (Real.exp (K_logM + 10))]; exact Real.log_le_log (Real.exp_pos _) hW_expK
  have hK_ge100 : (100 : ℝ) ≤ K_logM := le_trans (by nlinarith only [hκ_ge2, hKsig_ge]) (le_max_left _ _)
  have hM_ge_expK : Real.exp K_logM ≤ (M : ℝ) := by
    have hlt : Real.log W < (M : ℝ) + 1 := Nat.lt_floor_add_one _
    have he10 : 2 * Real.exp K_logM ≤ Real.exp (K_logM + 10) := by
      rw [Real.exp_add, mul_comm (Real.exp K_logM)]
      exact mul_le_mul_of_nonneg_right (show (2 : ℝ) ≤ Real.exp 10 by linarith only [Real.add_one_le_exp (10 : ℝ)]) (Real.exp_pos _).le
    have h1 : (1 : ℝ) ≤ Real.exp K_logM := Real.one_le_exp (by linarith only [hK_ge100])
    linarith only [hlt, he10, h1, hlogW_ge]
  have hM_ge100 : (100 : ℝ) ≤ (M : ℝ) := by linarith only [Real.add_one_le_exp K_logM, hM_ge_expK, hK_ge100]
  have hM_pos : (0 : ℝ) < (M : ℝ) := by linarith only [hM_ge100]
  have hW_M3 : 1000 * (M : ℝ) ^ 3 ≤ W := by
    have hW_expM : Real.exp (M : ℝ) ≤ W := by rw [← Real.exp_log hW_pos]; exact Real.exp_le_exp.mpr (Nat.floor_le (by linarith only [hlogW_ge, Real.exp_pos (K_logM + 10)]))
    have hs := Real.sum_le_exp_of_nonneg hM_pos.le 5; simp [Finset.sum_range_succ, Nat.factorial] at hs
    have hM24k : (24000 : ℝ) ≤ (M : ℝ) := by
      have h1 : (24000 : ℝ) ≤ K_logM := le_trans (by nlinarith only [hκ_ge2, hKsig_ge]) (le_max_left _ _)
      linarith only [Real.add_one_le_exp K_logM, hM_ge_expK, h1]
    have hM4 : 1000 * (M : ℝ) ^ 3 ≤ (M : ℝ) ^ 4 / 24 := by
      nlinarith only [hM24k, pow_nonneg hM_pos.le 3, show (M : ℝ) ^ 4 = (M : ℝ) * (M : ℝ) ^ 3 by ring]
    nlinarith only [hs, hW_expM, hM4, hM_pos, pow_nonneg hM_pos.le 2, pow_nonneg hM_pos.le 3]
  obtain ⟨hδ1_pos, hx2, hZ_2M, hW_LT, hTℓ_y1, hTℓ_sqrtx, hδ_le_δ1, hshift_sm, hW_maj⟩ :=
    seam_b_gap_and_shift hRH hT_gt1 hT_1000 hα1 hα2 hA hD hCU_pos hdom hL2_100 hL2_31 hT1_ge2
      hℓ1 hc_ge_1e7 hc_le_L2 hK_le_c hKparam_ge_32κ hKparam_ge_max hKparam_ge_CU hKparam_ge_4pi
      hW_50 hW_param hW_M3 hW_L2sq hW_c6 rfl hM_ge100 ((Real.exp_le_exp.mpr (le_max_right _ _)).trans hM_ge_expK)
      (fun {x'} hx2' hxT' h1 h2 h3 {ρ₀} hS hlo hhi => hmaj hRH hT_1000 hx2' hxT' hα1 hα2 hA hD hdom h1 h2 h3 hS hlo hhi)
  have hL2_C1'_22 : (100 * (B + C0 + 10)) ^ 22 * (1 + |Real.log (1 / c)|) * 10 ^ 10 ≤ L_2 T := by
    have h1 : Real.exp ((100 * (B + C0 + 10)) ^ 22 * (1 + |Real.log (1 / c)|) * 10 ^ 10) ≤ MicroWindow.SeamC.L_T T := by
      rw [← Real.log_exp (Real.exp ((100 * (B + C0 + 10)) ^ 22 * (1 + |Real.log (1 / c)|) * 10 ^ 10))]
      exact Real.log_le_log (Real.exp_pos _) hT_C1_22
    rw [← Real.log_exp ((100 * (B + C0 + 10)) ^ 22 * (1 + |Real.log (1 / c)|) * 10 ^ 10)]
    exact Real.log_le_log (Real.exp_pos _) h1
  have hu_prop32_2 : 2 ≤ ℓ → u ∈ Set.Icc (L_ell' V ℓ T) (U_ell' V ℓ T) := fun hℓ2 =>
    ⟨(hu_ge2 hℓ2).1, (hu_ge2 hℓ2).2.trans (by unfold L_ell U_ell'; linarith only [hc_ge_1e7])⟩
  have hu_prop32_1 : ℓ = 1 → |u| ≤ (B + C0 + 2) * L_2 T := fun hℓeq1 => by
    subst hℓeq1; have hu := hu_1 rfl; unfold L_ell at hu
    exact abs_le.mpr ⟨by nlinarith only [hu.1, hB, hC0, hL2_pos], by nlinarith only [hu.2, hVB, hc_ge_1e7, hB, hC0, hL2_pos]⟩
  exact seam_b_four_blocks_and_conv hB hC0 hC32_pos hCA_pos hκ_ge2 (le_max_right _ _) hKsig_ge le_rfl
    (le_max_left _ _) hT_gt1 hL3_200 hL2_26 hL2_31 hT1_e6 hL3_sm hC1_L2 hL2_C1'_22 ha_half
    hδ_lb hδ_ub hV0 hVB hℓ1 hℓj rfl hβ_le1 hc_ge_1e7 hW_lb_half hW_ub hW_c6 hW_L2sq hW_LT hW_M3
    hlogW_ge rfl hM_ge_expK hM_ge100 hδ1_pos hx2 hZ_2M hTℓ_y1 hTℓ_sqrtx hW_maj hu_ge2 hu_1
    (fun hw_lo hw_hi => hseamA hRH hθ_pos hθ_A hT_A hδ_lb hδ_ub hδ_le_δ1 hshift_sm hTℓ_sqrtx hV0 hVB hℓ1 hℓj hjK hu_ge2 hu_1 hw_lo hw_hi)
    (fun hXQ1 hXQl hSQp hsupp hhom => by
      have h := hprop32 hθ_pos hθ_32 hT_32 hδ_lb hδ_ub hV0 hVB hℓ1 hℓj hjK hu_prop32_2 hu_prop32_1 hXQ1 hXQl hSQp hsupp hhom
      exact ⟨h.1, h.2 hRH⟩)

/-! ## Concrete Non-Vacuity Witness -/

/-- Concrete non-vacuity witness for `OptLambdaSeamAB`:
instantiates `opt_lambda_seam_b_prop34_disc` at `α_H = 2, A_H = 1, D_H = 1, B = 60, C0 = 100`. -/
example :
    ∃ C C' θ₀ T₀ : ℝ, 0 < C ∧ 0 < C' ∧ 0 < θ₀ ∧ θ₀ ≤ 1 / 100 ∧
      Real.exp (Real.exp (Real.exp (Real.exp 3))) ≤ T₀ := by
  obtain ⟨C, C', θ₀, T₀, hC, hC', hθ₀, hθ₁, hT₀, _⟩ :=
    opt_lambda_seam_b_prop34_disc (α_H := 2) (A_H := 1) (D_H := 1) (B := 60) (C0 := 100)
      one_lt_two le_rfl one_pos zero_le_one (by norm_num) (by norm_num)
  exact ⟨C, C', θ₀, T₀, hC, hC', hθ₀, hθ₁, hT₀⟩

end

end MultiscaleBulk.OptB2Closure
