/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import MultiscaleBulk.OptB2Closure.OptLambdaSeamACumulant

/-!
# Paper B2-5 v2 — Shifted Seam (a) Parameter Verification (`OptLambdaSeamAParams`)

100% pure-Mathlib (`Bucket B = 0`, zero `sorry`, zero proxies) parameter verifier for
`opt_lambda_seam_a_shifted_disc`: verifies `q ≥ 1`, `2 q β_ℓ ≤ 1/8`, exponent slack
`8 κ_target C₁_opt W z² + 16 C₁_opt² z⁴ ≤ w₀²`, `hsmall`, `hF_shift`, `hcross`, and `hWF`.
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

set_option maxHeartbeats 600000 in
lemma opt_seam_a_params_verify {c B C0 κ_target T δ δ₁ x V u w₀ : ℝ} {m j : ℕ}
    (hc : 0 < c) (hB : 1 ≤ B) (hC0 : 1 ≤ C0) (hκ : 10 ≤ κ_target)
    (hℓj : m + 1 ≤ j) (hT_gt1 : 1 < T) (hL2_26 : (10 ^ 26 : ℝ) ≤ L_2 T)
    (hL3_200 : 200 ≤ L_3 T) (hL2_31 : (L_2 T) ^ (31 : ℕ) ≤ L_T T)
    (hT1_e6 : Real.exp 6 ≤ T_j 1 T)
    (hL3_sm : 100 + 30 * L_3 T + Real.log (1000 * (1 + |Real.log (1 / c)|) * L_3 T) ≤ (1 / 2 : ℝ) * L_2 T)
    (hδ_lb : c / L_T T ≤ δ) (hδ_ub : δ * L_T T ≤ (L_2 T) ^ (13 : ℕ))
    (hδ_le : δ ≤ δ₁) (hshift_sm : (δ₁ - δ) * Real.log (T_j (m + 1) T) ≤ 1)
    (hTℓ_sqrtx : T_j (m + 1) T ≤ Real.sqrt x)
    (hV0 : 0 < V) (hVB : V ≤ B * L_2 T)
    (hβm_le : β_j (m + 1) T ≤ 1 / 100)
    (hC1_L2 : (100 * (B + C0 + 10)) ^ 12 * (1 + |Real.log (1 / c)|) ≤ L_2 T)
    (hW_c_big : 2 * max (Real.exp (Real.exp (10 + |Real.log c|)))
      ((10 ^ 16 * κ_target * (4 * C1_seamA c B C0) * (2 + |Real.log (1 / c)|)) ^ 5) ≤ c_bfh (m + 1) T)
    (hu_ge2 : 2 ≤ m + 1 → u ∈ Set.Icc (L_ell' V (m + 1) T) (L_ell V (m + 1) T))
    (hu_eq1 : m + 1 = 1 → u ∈ Set.Icc (-C0 * L_2 T) (L_ell V 1 T + 1))
    (hw₀_lo : (V - u) / (100 * Real.log (V - u)) ≤ w₀) (hw₀_hi : w₀ ≤ V - u) :
    let W := V - u
    let C₁_opt := 4 * C1_seamA c B C0
    let C1' := 100 * (B + C0 + 10)
    let μ := w₀ / (2 * C₁_opt * (z_bfh (m + 1) T) ^ 2)
    let q := ⌊μ * w₀ / 2⌋₊
    (10 ^ 5 : ℝ) ≤ c_bfh (m + 1) T ∧ 0 < W ∧ 0 < w₀ ∧ 0 < μ ∧ 1 ≤ q ∧
    (2 * (q : ℝ)) * β_j (m + 1) T ≤ 1 / 8 ∧
    8 * κ_target * C₁_opt * W * (z_bfh (m + 1) T) ^ 2 + 16 * C₁_opt ^ 2 * (z_bfh (m + 1) T) ^ 4 ≤ w₀ ^ 2 ∧
    (2 ≤ m + 1 → u ∈ Set.Icc (L_ell' V (m + 1) T) (U_ell' V (m + 1) T)) ∧
    (m + 1 = 1 → |u| ≤ (B + C0 + 2) * L_2 T) ∧
    0 < sigma_sq_ell_j (m + 1) j T δ ∧
    |u / sigma_sq_ell_j (m + 1) j T δ| ≤ 16 * (B + C0 + 10) ∧
    (∀ p ∈ primeSet (T_j (m + 1) T),
      μ * (‖v_x x δ₁ p - v_x (T_j j T) δ p‖ + ‖w_x x δ₁ p - w_x (T_j j T) δ p‖) ≤ 1 / 2) ∧
    (8 / L_T T) * Real.exp 2 * μ *
      (∑ p ∈ primeSet (T_j (m + 1) T), (Real.log (p : ℝ) / Real.sqrt (p : ℝ)) *
        ‖v_x x δ₁ p - v_x (T_j j T) δ p‖) ≤ 1 ∧
    (∀ i : Fin (m + 1),
      4 * (|u| / sigma_sq_ell_j (m + 1) j T δ) * μ *
        ∑ p ∈ S_block (i.1 + 1) T,
          (‖v_x (T_j j T) δ p‖ + ‖w_x (T_j j T) δ p‖) *
            (‖v_x x δ₁ p - v_x (T_j j T) δ p‖ + ‖w_x x δ₁ p - w_x (T_j j T) δ p‖) ≤
      (1 / 4 : ℝ) * (Δ_blk C1' (i.1 + 1) T) ^ 2) ∧
    (∀ i : Fin (m + 1),
      μ ^ 2 * ∑ p ∈ S_block (i.1 + 1) T,
        (‖v_x x δ₁ p - v_x (T_j j T) δ p‖ + ‖w_x x δ₁ p - w_x (T_j j T) δ p‖) ^ 2 ≤
      (Δ_blk C1' (i.1 + 1) T) ^ 10) := by
  intro W C₁_opt C1' μ q
  have hℓ1 : 1 ≤ m + 1 := Nat.succ_pos m
  have hT_pos : 0 < T := by linarith
  have hLT_pos : 0 < L_T T := Real.log_pos hT_gt1
  have hL2_100 : (100 : ℝ) ≤ L_2 T := le_trans (by norm_num) hL2_26
  have hL2_pos : 0 < L_2 T := by linarith
  have hT1_ge2 : 2 ≤ T_j 1 T := le_trans (by linarith [Real.add_one_le_exp (6 : ℝ)]) hT1_e6
  have hC1_opt_ge : 40000 ≤ C₁_opt := by dsimp only [C₁_opt]; linarith [C1_seamA_ge_10000 (c := c) hB hC0]
  have hβℓ_le_θ₀ : β_j (m + 1) T ≤ 1 / 100 := hβm_le
  have hθ₀_le : (1 / 100 : ℝ) ≤ 1 / 100 := le_rfl
  have hbase_ge : (10 ^ 16 : ℝ) ≤ 10 ^ 16 * κ_target * C₁_opt * (2 + |Real.log (1 / c)|) := by
    have h1 : 1 ≤ κ_target * C₁_opt * (2 + |Real.log (1 / c)|) := by
      have habs : 0 ≤ |Real.log (1 / c)| := abs_nonneg _
      have h2 : 1 ≤ κ_target * C₁_opt := by nlinarith only [hκ, hC1_opt_ge]
      nlinarith only [h2, habs]
    nlinarith only [h1]
  have hc_big_C1 : 2 * (10 ^ 16 * κ_target * C₁_opt * (2 + |Real.log (1 / c)|)) ^ 5 ≤ c_bfh (m + 1) T :=
    (mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num)).trans hW_c_big
  have hcm_1e7 : (10 ^ 7 : ℝ) ≤ c_bfh (m + 1) T := by
    have h1 : (10 ^ 7 : ℝ) ≤ (10 ^ 16 * κ_target * C₁_opt * (2 + |Real.log (1 / c)|)) ^ 5 :=
      (by norm_num : (10 ^ 7 : ℝ) ≤ 10 ^ 16).trans (hbase_ge.trans (le_self_pow₀ (by linarith) (by decide)))
    linarith
  have hcm_1e5 : (10 ^ 5 : ℝ) ≤ c_bfh (m + 1) T := le_trans (by norm_num) hcm_1e7
  have hW_lb : (1 / 2 : ℝ) * c_bfh (m + 1) T ≤ W := by
    by_cases hm2 : 2 ≤ m + 1
    · have hu := (hu_ge2 hm2).2; unfold L_ell at hu; dsimp only [W]; linarith
    · have hm1 : m + 1 = 1 := by omega
      have hu := (hu_eq1 hm1).2; unfold L_ell at hu; rw [hm1] at hcm_1e7 ⊢; dsimp only [W]; linarith only [hu, hcm_1e7]
  have hW_pos : 0 < W := by linarith
  have hW_ub : W ≤ (B + C0 + 5) * L_2 T := by
    by_cases hm2 : 2 ≤ m + 1
    · have hu := (hu_ge2 hm2).1; unfold L_ell' at hu
      have hc_le_L2 : c_bfh (m + 1) T ≤ L_2 T := (c_bfh_anti hℓ1 hL2_pos).trans (by
        unfold c_bfh; rw [β_j_one]; unfold beta0; rw [← Real.rpow_mul hL2_pos.le]
        calc (L_2 T) ^ (-(30 : ℝ) * -(1 / 90 : ℝ)) ≤ (L_2 T) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
          _ = L_2 T := Real.rpow_one _)
      dsimp only [W]; nlinarith only [hu, hc_le_L2, hVB, hB, hC0, hL2_pos]
    · have hu := (hu_eq1 (by omega)).1; dsimp only [W]; nlinarith only [hu, hVB, hB, hC0, hL2_pos]
  have hW_c6 : W ≤ (c_bfh (m + 1) T) ^ 6 := by
    by_cases hm2 : 2 ≤ m + 1
    · have hu := (hu_ge2 hm2).1; unfold L_ell' at hu
      have h5 : (5 : ℝ) ≤ (c_bfh (m + 1) T) ^ 5 :=
        (by linarith : (5 : ℝ) ≤ c_bfh (m + 1) T).trans (le_self_pow₀ (by linarith) (by decide))
      have hm := mul_le_mul_of_nonneg_right h5 (by linarith only [hcm_1e7] : 0 ≤ c_bfh (m + 1) T)
      rw [← pow_succ] at hm; norm_num at hm; dsimp only [W]; linarith only [hu, hm]
    · have hm1 : m + 1 = 1 := by omega
      rw [hm1, c_bfh_one hL2_pos, ← Real.rpow_natCast, ← Real.rpow_mul hL2_pos.le,
        show (1 / 3 : ℝ) * (6 : ℕ) = (2 : ℕ) by norm_num, Real.rpow_natCast]
      have hBC : B + C0 + 5 ≤ L_2 T :=
        ((by linarith : B + C0 + 5 ≤ 100 * (B + C0 + 10)).trans
          (le_self_pow₀ (by linarith) (by decide))).trans
          ((le_mul_of_one_le_right (by positivity) (by linarith [abs_nonneg (Real.log (1 / c))])).trans hC1_L2)
      have hm := mul_le_mul_of_nonneg_right hBC hL2_pos.le; rw [← sq] at hm; exact hW_ub.trans hm
  have hz_ge1 : 1 ≤ z_bfh (m + 1) T := by
    unfold z_bfh; rw [one_div, Real.log_inv]
    have h1 : Real.log (β_j (m + 1) T) ≤ -Real.log 100 := by
      have := Real.log_le_log (β_j_pos _ hL2_pos) (hβm_le)
      rwa [one_div, Real.log_inv] at this
    have h3 : 1 ≤ Real.log 100 := by
      rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
    linarith
  have hz_le_100 : z_bfh (m + 1) T ≤ 100 * Real.log W := z_bfh_le_100_log_W hL2_pos hcm_1e7 hW_lb
  have hlogW_ge1 : 1 ≤ Real.log W := by
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9, hW_lb, hcm_1e7])
  have hw₀_pos : 0 < w₀ := lt_of_lt_of_le (div_pos hW_pos (by linarith)) hw₀_lo
  -- Slack `8 κ_target C₁_opt W z² + 16 C₁_opt² z⁴ ≤ w₀²` from `W ≥ (10^16 κ_target C₁_opt ...)^5`
  have hW_big5 : (10 ^ 16 * κ_target * C₁_opt * (2 + |Real.log (1 / c)|)) ^ 5 ≤ W := by linarith
  have hlogW_pow : (Real.log W) ^ 4 ≤ 10 ^ 4 * W ^ ((2 : ℝ) / 5) := by
    have h1 := log_le_ten_rpow_tenth hW_pos
    have h4 := pow_le_pow_left₀ (by linarith) h1 4
    rw [mul_pow, ← Real.rpow_natCast (W ^ _), ← Real.rpow_mul hW_pos.le] at h4
    norm_num at h4; exact h4.trans_eq (by ring)
  have hW35 : 10 ^ 16 * κ_target * C₁_opt * (2 + |Real.log (1 / c)|) ≤ W ^ ((1 : ℝ) / 5) := by
    have h1 := Real.rpow_le_rpow (by positivity) hW_big5 (by norm_num : (0 : ℝ) ≤ 1 / 5)
    rwa [← Real.rpow_natCast _ 5, ← Real.rpow_mul (by positivity), show (5 : ℕ) * (1 / 5 : ℝ) = 1 by norm_num,
      Real.rpow_one] at h1
  have hW_35_ge : (10 ^ 16 * κ_target * C₁_opt * (2 + |Real.log (1 / c)|)) ^ 3 ≤ W ^ ((3 : ℝ) / 5) := by
    have h1 := pow_le_pow_left₀ (by positivity) hW35 3
    rwa [← Real.rpow_natCast (W ^ _), ← Real.rpow_mul hW_pos.le, show (1 / 5 : ℝ) * (3 : ℕ) = 3 / 5 by norm_num] at h1
  have hA_ge1 : (1 : ℝ) ≤ 10 ^ 16 * κ_target * C₁_opt * (2 + |Real.log (1 / c)|) := by linarith only [hbase_ge]
  have hW_div_log4 : 10 ^ 12 * κ_target * C₁_opt ^ 2 * (Real.log W) ^ 4 ≤ W := by
    have hcoef : 10 ^ 12 * κ_target * C₁_opt ^ 2 * 10 ^ 4 ≤
        (10 ^ 16 * κ_target * C₁_opt * (2 + |Real.log (1 / c)|)) ^ 3 := by
      have h2 : (2 : ℝ) ≤ 2 + |Real.log (1 / c)| := by linarith [abs_nonneg (Real.log (1 / c))]
      have hsq1 : 10 ^ 16 * κ_target * C₁_opt ^ 2 ≤ (10 ^ 16 * κ_target * C₁_opt * (2 + |Real.log (1 / c)|)) ^ 2 := by
        have ha : (1 : ℝ) ≤ 10 ^ 16 * κ_target * (2 + |Real.log (1 / c)|) ^ 2 := by
          have hk1 : (1 : ℝ) ≤ 10 ^ 16 * κ_target := by nlinarith only [hκ]
          have h2sq : (1 : ℝ) ≤ (2 + |Real.log (1 / c)|) ^ 2 := by nlinarith only [h2]
          nlinarith only [hk1, h2sq]
        have hb : (10 ^ 16 * κ_target * C₁_opt * (2 + |Real.log (1 / c)|)) ^ 2 =
            (10 ^ 16 * κ_target * (2 + |Real.log (1 / c)|) ^ 2) * (10 ^ 16 * κ_target * C₁_opt ^ 2) := by ring
        rw [hb]; exact le_mul_of_one_le_left (by positivity) ha
      have h3 : 10 ^ 16 * κ_target * C₁_opt ^ 2 ≤ (10 ^ 16 * κ_target * C₁_opt * (2 + |Real.log (1 / c)|)) ^ 3 := by
        rw [show (10 ^ 16 * κ_target * C₁_opt * (2 + |Real.log (1 / c)|)) ^ 3 =
          (10 ^ 16 * κ_target * C₁_opt * (2 + |Real.log (1 / c)|)) * (10 ^ 16 * κ_target * C₁_opt * (2 + |Real.log (1 / c)|)) ^ 2 by ring]
        exact hsq1.trans (le_mul_of_one_le_left (sq_nonneg _) hA_ge1)
      linarith only [h3, show 10 ^ 12 * κ_target * C₁_opt ^ 2 * 10 ^ 4 = 10 ^ 16 * κ_target * C₁_opt ^ 2 by ring]
    have hmul := mul_le_mul (hcoef.trans hW_35_ge) hlogW_pow (by positivity) (by positivity)
    have hrhs : W ^ ((3 : ℝ) / 5) * (10 ^ 4 * W ^ ((2 : ℝ) / 5)) = 10 ^ 4 * W := by
      rw [mul_left_comm, ← Real.rpow_add hW_pos, show (3 : ℝ) / 5 + 2 / 5 = 1 by norm_num, Real.rpow_one]
    linarith [hrhs, hmul]
  have hslack : 8 * κ_target * C₁_opt * W * (z_bfh (m + 1) T) ^ 2 +
      16 * C₁_opt ^ 2 * (z_bfh (m + 1) T) ^ 4 ≤ w₀ ^ 2 := by
    have h1 : W ^ 2 / (10 ^ 4 * (Real.log W) ^ 2) ≤ w₀ ^ 2 := by
      have hsq := pow_le_pow_left₀ (by positivity) hw₀_lo 2
      rwa [div_pow, mul_pow, show (100 : ℝ) ^ 2 = 10 ^ 4 by norm_num] at hsq
    have hz2 : (z_bfh (m + 1) T) ^ 2 ≤ 10 ^ 4 * (Real.log W) ^ 2 := by
      have h := pow_le_pow_left₀ (by linarith only [hz_ge1]) hz_le_100 2
      rw [mul_pow] at h; linarith only [h, show (100 : ℝ) ^ 2 = 10 ^ 4 by norm_num]
    have hz4 : (z_bfh (m + 1) T) ^ 4 ≤ 10 ^ 8 * (Real.log W) ^ 4 := by
      have h := pow_le_pow_left₀ (by linarith only [hz_ge1]) hz_le_100 4
      rw [mul_pow] at h; linarith only [h, show (100 : ℝ) ^ 4 = 10 ^ 8 by norm_num]
    have hA : 8 * κ_target * C₁_opt * W * (z_bfh (m + 1) T) ^ 2 + 16 * C₁_opt ^ 2 * (z_bfh (m + 1) T) ^ 4 ≤
        W ^ 2 / (10 ^ 4 * (Real.log W) ^ 2) := by
      rw [le_div_iff₀ (by positivity : 0 < 10 ^ 4 * (Real.log W) ^ 2)]
      have hlogW_le_W : (Real.log W) ^ 2 ≤ W := by
        have h1' : (Real.log W) ^ 2 ≤ (Real.log W) ^ 4 := by
          have : (1 : ℝ) ≤ (Real.log W) ^ 2 := by nlinarith only [hlogW_ge1]
          nlinarith only [this, sq_nonneg (Real.log W), show (Real.log W) ^ 4 = (Real.log W) ^ 2 * (Real.log W) ^ 2 by ring]
        have h2' : (1 : ℝ) ≤ 10 ^ 12 * κ_target * C₁_opt ^ 2 := by
          have : (1 : ℝ) ≤ C₁_opt ^ 2 := by nlinarith only [hC1_opt_ge]
          nlinarith only [hκ, this]
        nlinarith only [hW_div_log4, h1', h2', pow_nonneg (by linarith only [hlogW_ge1] : 0 ≤ Real.log W) 4]
      have ht1 : 8 * κ_target * C₁_opt * W * (z_bfh (m + 1) T) ^ 2 * (10 ^ 4 * (Real.log W) ^ 2) ≤
          (1 / 2 : ℝ) * W ^ 2 := by
        have h1' := mul_le_mul_of_nonneg_left hz2 (show 0 ≤ 8 * κ_target * C₁_opt * W by positivity)
        have h2' := mul_le_mul_of_nonneg_right h1' (show 0 ≤ 10 ^ 4 * (Real.log W) ^ 2 by positivity)
        have h3' : 8 * κ_target * C₁_opt * W * (10 ^ 4 * (Real.log W) ^ 2) * (10 ^ 4 * (Real.log W) ^ 2) =
            (8 * 10 ^ 8 * κ_target * C₁_opt * (Real.log W) ^ 4) * W := by ring
        have h4' : 8 * 10 ^ 8 * κ_target * C₁_opt * (Real.log W) ^ 4 ≤ (1 / 2 : ℝ) * W := by
          have hcoef1 : 8 * 10 ^ 8 * κ_target * C₁_opt ≤ (1 / 2 : ℝ) * (10 ^ 12 * κ_target * C₁_opt ^ 2) := by
            have : (1 : ℝ) ≤ C₁_opt := by linarith only [hC1_opt_ge]
            have : 16 * 10 ^ 8 * C₁_opt ≤ 10 ^ 12 * C₁_opt ^ 2 := by nlinarith only [hC1_opt_ge]
            nlinarith only [this, hκ]
          have hm := mul_le_mul_of_nonneg_right hcoef1 (pow_nonneg (by linarith only [hlogW_ge1] : 0 ≤ Real.log W) 4)
          linarith only [hm, hW_div_log4, show (1 / 2 : ℝ) * (10 ^ 12 * κ_target * C₁_opt ^ 2) * (Real.log W) ^ 4 =
            (1 / 2 : ℝ) * (10 ^ 12 * κ_target * C₁_opt ^ 2 * (Real.log W) ^ 4) by ring]
        rw [h3'] at h2'
        have hm := mul_le_mul_of_nonneg_right h4' hW_pos.le
        linarith only [h2', hm, show (1 / 2 : ℝ) * W * W = (1 / 2 : ℝ) * W ^ 2 by ring]
      have ht2 : 16 * C₁_opt ^ 2 * (z_bfh (m + 1) T) ^ 4 * (10 ^ 4 * (Real.log W) ^ 2) ≤
          (1 / 2 : ℝ) * W ^ 2 := by
        have h1' := mul_le_mul_of_nonneg_left hz4 (show 0 ≤ 16 * C₁_opt ^ 2 by positivity)
        have h2' := mul_le_mul_of_nonneg_right h1' (show 0 ≤ 10 ^ 4 * (Real.log W) ^ 2 by positivity)
        have h3' : 16 * C₁_opt ^ 2 * (10 ^ 8 * (Real.log W) ^ 4) * (10 ^ 4 * (Real.log W) ^ 2) =
            (16 * 10 ^ 12 * C₁_opt ^ 2 * (Real.log W) ^ 4) * (Real.log W) ^ 2 := by ring
        have h4' : 16 * 10 ^ 12 * C₁_opt ^ 2 * (Real.log W) ^ 4 ≤ (1 / 2 : ℝ) * W := by
          have hcoef' : 32 * 10 ^ 12 * C₁_opt ^ 2 * 10 ^ 4 ≤
              (10 ^ 16 * κ_target * C₁_opt * (2 + |Real.log (1 / c)|)) ^ 3 := by
            have h2a : (2 : ℝ) ≤ 2 + |Real.log (1 / c)| := by linarith [abs_nonneg (Real.log (1 / c))]
            have hsq1 : 32 * 10 ^ 16 * C₁_opt ^ 2 ≤ (10 ^ 16 * κ_target * C₁_opt * (2 + |Real.log (1 / c)|)) ^ 2 := by
              have ha : (32 : ℝ) ≤ 10 ^ 16 * κ_target ^ 2 * (2 + |Real.log (1 / c)|) ^ 2 := by
                have hk2 : (100 : ℝ) ≤ κ_target ^ 2 := by nlinarith only [hκ]
                have h2sq : (4 : ℝ) ≤ (2 + |Real.log (1 / c)|) ^ 2 := by nlinarith only [h2a]
                nlinarith only [hk2, h2sq]
              have hb : (10 ^ 16 * κ_target * C₁_opt * (2 + |Real.log (1 / c)|)) ^ 2 =
                  (10 ^ 16 * κ_target ^ 2 * (2 + |Real.log (1 / c)|) ^ 2) * (10 ^ 16 * C₁_opt ^ 2) := by ring
              rw [hb]; nlinarith only [ha, show (0 : ℝ) ≤ 10 ^ 16 * C₁_opt ^ 2 by positivity]
            have h3a : 32 * 10 ^ 16 * C₁_opt ^ 2 ≤ (10 ^ 16 * κ_target * C₁_opt * (2 + |Real.log (1 / c)|)) ^ 3 := by
              rw [show (10 ^ 16 * κ_target * C₁_opt * (2 + |Real.log (1 / c)|)) ^ 3 =
                (10 ^ 16 * κ_target * C₁_opt * (2 + |Real.log (1 / c)|)) * (10 ^ 16 * κ_target * C₁_opt * (2 + |Real.log (1 / c)|)) ^ 2 by ring]
              exact hsq1.trans (le_mul_of_one_le_left (sq_nonneg _) hA_ge1)
            linarith only [h3a, show 32 * 10 ^ 12 * C₁_opt ^ 2 * 10 ^ 4 = 32 * 10 ^ 16 * C₁_opt ^ 2 by ring]
          have hmul' := mul_le_mul (hcoef'.trans hW_35_ge) hlogW_pow (by positivity) (by positivity)
          have hrhs' : W ^ ((3 : ℝ) / 5) * (10 ^ 4 * W ^ ((2 : ℝ) / 5)) = 10 ^ 4 * W := by
            rw [mul_left_comm, ← Real.rpow_add hW_pos, show (3 : ℝ) / 5 + 2 / 5 = 1 by norm_num, Real.rpow_one]
          linarith only [hmul', hrhs']
        rw [h3'] at h2'
        have hm := mul_le_mul h4' hlogW_le_W (sq_nonneg _) (by positivity)
        linarith only [h2', hm, show (1 / 2 : ℝ) * W * W = (1 / 2 : ℝ) * W ^ 2 by ring]
      linarith only [ht1, ht2]
    exact hA.trans h1
  -- Set `μ, q` and verify `q ≥ 1`, `2 q β_ℓ ≤ 1/8`, `hsmall`, `hF_shift`, `hcross`, `hWF`
  have hμ_pos : 0 < μ := div_pos hw₀_pos (by positivity)
  have hμ_le_W : μ ≤ W := by
    have hz2 : (1 : ℝ) ≤ (z_bfh (m + 1) T) ^ 2 := by nlinarith only [hz_ge1]
    have hden : (1 : ℝ) ≤ 2 * C₁_opt * (z_bfh (m + 1) T) ^ 2 := by nlinarith only [hC1_opt_ge, hz2]
    exact (div_le_self hw₀_pos.le hden).trans hw₀_hi
  have hq_ge1 : 1 ≤ q := Nat.le_floor (by
    push_cast; dsimp only [μ]
    have h1 : 8 * κ_target * C₁_opt * W * (z_bfh (m + 1) T) ^ 2 ≤ w₀ ^ 2 := by
      linarith only [hslack, show 0 ≤ 16 * C₁_opt ^ 2 * (z_bfh (m + 1) T) ^ 4 by positivity]
    have hrew : w₀ / (2 * C₁_opt * (z_bfh (m + 1) T) ^ 2) * w₀ / 2 = w₀ ^ 2 / (4 * C₁_opt * (z_bfh (m + 1) T) ^ 2) := by ring
    rw [hrew, one_le_div (by positivity)]
    have h2 : (1 : ℝ) ≤ 2 * κ_target * W := by nlinarith only [hκ, hW_lb, hcm_1e7]
    have h3 : 4 * C₁_opt * (z_bfh (m + 1) T) ^ 2 ≤ (2 * κ_target * W) * (4 * C₁_opt * (z_bfh (m + 1) T) ^ 2) :=
      le_mul_of_one_le_left (by positivity) h2
    linarith only [h1, h3, show (2 * κ_target * W) * (4 * C₁_opt * (z_bfh (m + 1) T) ^ 2) =
      8 * κ_target * C₁_opt * W * (z_bfh (m + 1) T) ^ 2 by ring])
  have hW2β : W ^ 2 * β_j (m + 1) T ≤ (10 ^ 8 * (2 + |Real.log (1 / c)|))⁻¹ := by
    have hβ_eq : β_j (m + 1) T = (c_bfh (m + 1) T) ^ (-(90 : ℝ)) := by
      unfold c_bfh; rw [← Real.rpow_mul (β_j_pos _ hL2_pos).le]; norm_num
    rw [hβ_eq, show -(90 : ℝ) = -((90 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by linarith : 0 ≤ c_bfh (m + 1) T),
      Real.rpow_natCast, mul_inv_le_iff₀ (pow_pos (by linarith) 90)]
    have h1 : W ^ 2 ≤ (c_bfh (m + 1) T) ^ 12 := by
      have := pow_le_pow_left₀ hW_pos.le hW_c6 2; rwa [← pow_mul] at this
    have h78 : 10 ^ 8 * (2 + |Real.log (1 / c)|) ≤ (c_bfh (m + 1) T) ^ 78 := by
      have h1' : 10 ^ 8 * (2 + |Real.log (1 / c)|) ≤ c_bfh (m + 1) T := by
        have hle1 : 10 ^ 8 * (2 + |Real.log (1 / c)|) ≤ 10 ^ 16 * κ_target * C₁_opt * (2 + |Real.log (1 / c)|) := by
          have h1'' : (1 : ℝ) ≤ 10 ^ 8 * κ_target * C₁_opt := by nlinarith only [hκ, hC1_opt_ge]
          have habs : 0 ≤ 2 + |Real.log (1 / c)| := by linarith [abs_nonneg (Real.log (1 / c))]
          nlinarith only [h1'', habs]
        have hpow5 : 10 ^ 16 * κ_target * C₁_opt * (2 + |Real.log (1 / c)|) ≤
            (10 ^ 16 * κ_target * C₁_opt * (2 + |Real.log (1 / c)|)) ^ 5 :=
          le_self_pow₀ hA_ge1 (by decide)
        have h2c : (10 ^ 16 * κ_target * C₁_opt * (2 + |Real.log (1 / c)|)) ^ 5 ≤ c_bfh (m + 1) T := by
          linarith only [hc_big_C1, pow_nonneg (by linarith only [hA_ge1] : (0 : ℝ) ≤ 10 ^ 16 * κ_target * C₁_opt * (2 + |Real.log (1 / c)|)) 5]
        exact hle1.trans (hpow5.trans h2c)
      exact h1'.trans (le_self_pow₀ (by linarith only [hcm_1e7]) (by decide))
    rw [← div_eq_inv_mul, le_div_iff₀ (by positivity)]
    have hm := mul_le_mul h1 h78 (by positivity) (by positivity)
    rwa [← pow_add] at hm
  have h2qβ : (2 * (q : ℝ)) * β_j (m + 1) T ≤ 1 / 8 := by
    have hq_le : (q : ℝ) ≤ μ * w₀ / 2 := Nat.floor_le (by positivity)
    have h2q_le : 2 * (q : ℝ) ≤ W ^ 2 := by nlinarith only [hq_le, hμ_le_W, hw₀_hi, hW_pos, hw₀_pos]
    have h1 := mul_le_mul_of_nonneg_right h2q_le (β_j_pos (m + 1) hL2_pos).le
    have hinv : (10 ^ 8 * (2 + |Real.log (1 / c)|))⁻¹ ≤ 1 / 8 := by
      rw [show (1 / 8 : ℝ) = (8 : ℝ)⁻¹ by norm_num, inv_le_inv₀ (by positivity) (by norm_num)]
      linarith [abs_nonneg (Real.log (1 / c))]
    exact h1.trans (hW2β.trans hinv)
  -- `u`, `σ`, `lam` bounds
  have hu_ge2' : 2 ≤ m + 1 → u ∈ Set.Icc (L_ell' V (m + 1) T) (U_ell' V (m + 1) T) := fun hm2 =>
    ⟨(hu_ge2 hm2).1, (hu_ge2 hm2).2.trans (by unfold L_ell U_ell'; linarith only [hcm_1e7])⟩
  have hu_1 : m + 1 = 1 → |u| ≤ (B + C0 + 2) * L_2 T := fun hm1 => by
    have h := hu_eq1 hm1; unfold L_ell at h
    have hc1_pos : 0 < c_bfh 1 T := by rw [hm1] at hcm_1e5; linarith only [hcm_1e5]
    exact abs_le.mpr ⟨by nlinarith only [h.1, hB, hL2_100], by nlinarith only [h.2, hVB, hc1_pos, hC0, hL2_100]⟩
  have hσ_lb : (1 / 16 : ℝ) * L_2 T ≤ sigma_sq_ell_j (m + 1) j T δ :=
    (sigma_sq_block1_lower hc hℓ1 hℓj hT_gt1 (le_trans (by norm_num) hL2_26) hL2_31 hL3_sm hδ_lb hδ_ub).2
  have hσ_sq_pos : 0 < sigma_sq_ell_j (m + 1) j T δ := by linarith only [hσ_lb, hL2_pos]
  set σ : ℝ := Real.sqrt (sigma_sq_ell_j (m + 1) j T δ)
  have hσ_pos : 0 < σ := Real.sqrt_pos.mpr hσ_sq_pos
  set lam : ℝ := u / sigma_sq_ell_j (m + 1) j T δ
  have hu_abs : |u| ≤ (B + C0 + 10) * L_2 T := by
    by_cases hm0 : m = 0
    · exact (hu_1 (by omega)).trans (by nlinarith only [hL2_pos])
    · have hmem := hu_ge2' (by omega)
      have hc_le_L2 : c_bfh (m + 1) T ≤ L_2 T := (c_bfh_anti hℓ1 hL2_pos).trans (by
        unfold c_bfh; rw [β_j_one]; unfold beta0; rw [← Real.rpow_mul hL2_pos.le]
        calc (L_2 T) ^ (-(30 : ℝ) * -(1 / 90 : ℝ)) ≤ (L_2 T) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by linarith only [hL2_100]) (by norm_num)
          _ = L_2 T := Real.rpow_one _)
      unfold L_ell' U_ell' at hmem
      exact abs_le.mpr ⟨by nlinarith only [hmem.1, hV0, hc_le_L2, hB, hC0, hL2_pos], by nlinarith only [hmem.2, hVB, hc_le_L2, hC0, hL2_pos]⟩
  have hlam_le : |lam| ≤ 16 * (B + C0 + 10) := by
    dsimp only [lam]; rw [abs_div, abs_of_pos hσ_sq_pos, div_le_iff₀ hσ_sq_pos]
    have h1 := mul_le_mul_of_nonneg_left hσ_lb (show 0 ≤ 16 * (B + C0 + 10) by linarith only [hB, hC0])
    linarith only [h1, hu_abs]
  -- Verify `hsmall`, `hF_shift`, `hcross`, `hWF`
  set K_z : ℝ := 1 + |Real.log (1 / c)| + z_bfh (m + 1) T
  have hKz_le : K_z ≤ (2 + |Real.log (1 / c)|) * z_bfh (m + 1) T := by
    dsimp only [K_z]; nlinarith only [hz_ge1, abs_nonneg (Real.log (1 / c))]
  have hF_sums := opt_seam_a_F_sums_le hc hℓ1 hℓj hT_gt1 hL2_pos hT1_e6
    ((hβm_le).trans (by norm_num)) hδ_lb hδ_le hshift_sm hTℓ_sqrtx
  have hsmall : ∀ p ∈ primeSet (T_j (m + 1) T),
      μ * (‖v_x x δ₁ p - v_x (T_j j T) δ p‖ + ‖w_x x δ₁ p - w_x (T_j j T) δ p‖) ≤ 1 / 2 := fun p hp => by
    have hpt := opt_seam_a_vF_wF_pointwise_le hc hℓ1 hℓj hT_gt1 hL2_pos hT1_ge2
      ((hβm_le).trans (by norm_num)) hδ_lb hδ_le hshift_sm hTℓ_sqrtx hp
    have hpr := primeSet_prime _ p hp
    have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hpr.pos
    have hlp_sqrt : Real.log (p : ℝ) / Real.sqrt (p : ℝ) ≤ 2 := by
      rw [div_le_iff₀ (Real.sqrt_pos.mpr hp_pos)]
      have h1 : Real.log (Real.sqrt (p : ℝ)) ≤ Real.sqrt (p : ℝ) :=
        (Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hp_pos)).trans (by linarith)
      rw [Real.log_sqrt hp_pos.le] at h1; linarith only [h1]
    have hlogTℓ_ge : (L_2 T) ^ 10 ≤ Real.log (T_j (m + 1) T) := by
      have h1 : β_j (m + 1) T * L_T T = Real.log (T_j (m + 1) T) := by
        unfold T_j L_T; simp only [Nat.succ_ne_zero, ↓reduceIte]; rw [Real.log_rpow hT_pos]
      have hβ_lb : (L_2 T) ^ (-(30 : ℝ)) ≤ β_j (m + 1) T := by
        have := β_j_mono (show 1 ≤ m + 1 by omega) hL2_pos; rwa [β_j_one, beta0] at this
      have h40 := L2_pow40_le_LT hLT_pos hL2_26
      rw [← h1]
      calc (L_2 T) ^ 10 = (L_2 T) ^ (-(30 : ℝ)) * (L_2 T) ^ 40 := by
            rw [show -(30 : ℝ) = -((30 : ℕ) : ℝ) by norm_num, Real.rpow_neg hL2_pos.le, Real.rpow_natCast]
            field_simp [hL2_pos.ne']
        _ ≤ β_j (m + 1) T * L_T T := mul_le_mul hβ_lb h40 (pow_nonneg hL2_pos.le 40) (β_j_pos _ hL2_pos).le
    have hlogTℓ_pos : 0 < Real.log (T_j (m + 1) T) := lt_of_lt_of_le (pow_pos hL2_pos 10) hlogTℓ_ge
    have hKz_L2 : K_z ≤ L_2 T := by
      have h1 : 1 + |Real.log (1 / c)| ≤ (1 / 2 : ℝ) * L_2 T := by
        have hC1 : (2 : ℝ) ≤ (100 * (B + C0 + 10)) ^ 12 :=
          (by linarith only [hB, hC0] : (2 : ℝ) ≤ 100 * (B + C0 + 10)).trans (le_self_pow₀ (by linarith only [hB, hC0]) (by decide))
        nlinarith only [hC1, hC1_L2, abs_nonneg (Real.log (1 / c))]
      have h2 : z_bfh (m + 1) T ≤ 30 * L_3 T := by
        have hβ_lb : (L_2 T) ^ (-(30 : ℝ)) ≤ β_j (m + 1) T := by
          have := β_j_mono hℓ1 hL2_pos; rwa [β_j_one, beta0] at this
        unfold z_bfh; rw [one_div, Real.log_inv]
        have hlog := Real.log_le_log (Real.rpow_pos_of_pos hL2_pos _) hβ_lb
        rw [Real.log_rpow hL2_pos] at hlog
        change -Real.log (β_j (m + 1) T) ≤ 30 * Real.log (L_2 T)
        linarith only [hlog]
      have h3 : 30 * L_3 T ≤ (1 / 2 : ℝ) * L_2 T := by
        have hlog_nn : 0 ≤ Real.log (1000 * (1 + |Real.log (1 / c)|) * L_3 T) :=
          Real.log_nonneg (by nlinarith only [hL3_200, abs_nonneg (Real.log (1 / c))])
        linarith only [hL3_sm, hlog_nn]
      dsimp only [K_z]; linarith only [h1, h2, h3]
    have hW_L2sq : W ≤ (L_2 T) ^ 2 := by
      have hBC : B + C0 + 5 ≤ L_2 T :=
        ((by linarith only [hB, hC0] : B + C0 + 5 ≤ 100 * (B + C0 + 10)).trans (le_self_pow₀ (by linarith only [hB, hC0]) (by decide))).trans
          ((le_mul_of_one_le_right (by positivity) (by linarith [abs_nonneg (Real.log (1 / c))])).trans hC1_L2)
      nlinarith only [hW_ub, hBC, hL2_pos]
    have hmul_pt := mul_le_mul_of_nonneg_left hpt hμ_pos.le
    refine hmul_pt.trans ?_
    have hdiv_rew : Real.log (p : ℝ) / (Real.log (T_j (m + 1) T) * Real.sqrt (p : ℝ)) =
        (Real.log (p : ℝ) / Real.sqrt (p : ℝ)) / Real.log (T_j (m + 1) T) := by ring
    rw [hdiv_rew]
    have hnum : μ * (120 * K_z * ((Real.log (p : ℝ) / Real.sqrt (p : ℝ)) / Real.log (T_j (m + 1) T))) ≤
        (240 * (L_2 T) ^ 3) / (L_2 T) ^ 10 := by
      have h1 : μ * K_z ≤ (L_2 T) ^ 3 := by
        calc μ * K_z ≤ W * L_2 T := mul_le_mul hμ_le_W hKz_L2 (by positivity) hW_pos.le
          _ ≤ (L_2 T) ^ 2 * L_2 T := mul_le_mul_of_nonneg_right hW_L2sq hL2_pos.le
          _ = (L_2 T) ^ 3 := by ring
      have h2 : (Real.log (p : ℝ) / Real.sqrt (p : ℝ)) / Real.log (T_j (m + 1) T) ≤ 2 / (L_2 T) ^ 10 :=
        div_le_div₀ (by norm_num) hlp_sqrt (pow_pos hL2_pos 10) hlogTℓ_ge
      calc μ * (120 * K_z * ((Real.log (p : ℝ) / Real.sqrt (p : ℝ)) / Real.log (T_j (m + 1) T)))
          = 120 * (μ * K_z) * ((Real.log (p : ℝ) / Real.sqrt (p : ℝ)) / Real.log (T_j (m + 1) T)) := by ring
        _ ≤ 120 * (L_2 T) ^ 3 * (2 / (L_2 T) ^ 10) := mul_le_mul (by linarith) h2 (by positivity) (by positivity)
        _ = 240 * (L_2 T) ^ 3 / (L_2 T) ^ 10 := by ring
    refine hnum.trans ?_
    rw [div_le_div_iff₀ (pow_pos hL2_pos 10) (by norm_num : (0 : ℝ) < 2)]
    have h7 : (480 : ℝ) ≤ (L_2 T) ^ 7 := by
      have h2 : (480 : ℝ) ≤ (100 : ℝ) ^ 2 := by norm_num
      exact h2.trans ((pow_le_pow_left₀ (by norm_num) hL2_100 2).trans (pow_le_pow_right₀ (by linarith) (by decide)))
    have hm := mul_le_mul_of_nonneg_right h7 (pow_nonneg hL2_pos.le 3)
    rw [← pow_add] at hm; norm_num at hm; linarith only [hm]
  have hF_shift : (8 / L_T T) * Real.exp 2 * μ *
      (∑ p ∈ primeSet (T_j (m + 1) T), (Real.log (p : ℝ) / Real.sqrt (p : ℝ)) *
        ‖v_x x δ₁ p - v_x (T_j j T) δ p‖) ≤ 1 := by
    have hlogTℓ_eq : Real.log (T_j (m + 1) T) = β_j (m + 1) T * L_T T := by
      unfold T_j L_T; simp only [Nat.succ_ne_zero, ↓reduceIte]; rw [Real.log_rpow hT_pos]
    have h1 := mul_le_mul_of_nonneg_left hF_sums.2.2 (show 0 ≤ (8 / L_T T) * Real.exp 2 * μ by positivity)
    rw [hlogTℓ_eq] at h1
    have hcancel : (8 / L_T T) * Real.exp 2 * μ * (240 * K_z * (β_j (m + 1) T * L_T T)) =
        (1920 * Real.exp 2) * (μ * K_z) * β_j (m + 1) T := by field_simp [hLT_pos.ne']; ring
    rw [hcancel] at h1
    have hμKz : μ * K_z ≤ (2 + |Real.log (1 / c)|) * W ^ 2 := by
      have hz_le_W : z_bfh (m + 1) T ≤ W := hz_le_100.trans (by
        have h1' := log_le_ten_rpow_tenth hW_pos
        have hW9 : (1000 : ℝ) ≤ W ^ ((9 : ℝ) / 10) := by
          have h50 : (1000 : ℝ) ≤ (10 ^ 7 : ℝ) ^ ((9 : ℝ) / 10) := by
            have : (1000 : ℝ) ^ 10 ≤ (10 ^ 7 : ℝ) ^ 9 := by norm_num
            have h10 := Real.rpow_le_rpow (by positivity) this (by norm_num : (0 : ℝ) ≤ 1 / 10)
            rwa [← Real.rpow_natCast (1000 : ℝ) 10, ← Real.rpow_mul (by norm_num),
              show (10 : ℕ) * (1 / 10 : ℝ) = 1 by norm_num, Real.rpow_one,
              ← Real.rpow_natCast (10 ^ 7 : ℝ) 9, ← Real.rpow_mul (by norm_num),
              show (9 : ℕ) * (1 / 10 : ℝ) = 9 / 10 by norm_num] at h10
          have hW_1e7 : (10 ^ 7 : ℝ) ≤ W :=
            (by norm_num : (10 ^ 7 : ℝ) ≤ 10 ^ 16).trans (hbase_ge.trans ((le_self_pow₀ hA_ge1 (by decide)).trans hW_big5))
          exact h50.trans (Real.rpow_le_rpow (by positivity) hW_1e7 (by norm_num))
        have hm := mul_le_mul hW9 h1' (by linarith) (by positivity)
        rw [mul_left_comm, ← Real.rpow_add hW_pos, show (9 : ℝ) / 10 + 1 / 10 = 1 by norm_num, Real.rpow_one] at hm
        linarith)
      calc μ * K_z ≤ W * ((2 + |Real.log (1 / c)|) * z_bfh (m + 1) T) := mul_le_mul hμ_le_W hKz_le (by positivity) hW_pos.le
        _ ≤ W * ((2 + |Real.log (1 / c)|) * W) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hz_le_W (by positivity)) hW_pos.le
        _ = (2 + |Real.log (1 / c)|) * W ^ 2 := by ring
    have he2 : 1920 * Real.exp 2 ≤ 20000 := by
      have : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      nlinarith only [this, Real.exp_one_lt_d9, Real.exp_pos 1]
    refine h1.trans ?_
    have h2 : (1920 * Real.exp 2) * (μ * K_z) * β_j (m + 1) T ≤
        20000 * (2 + |Real.log (1 / c)|) * (W ^ 2 * β_j (m + 1) T) := by
      have hm := mul_le_mul he2 hμKz (by positivity) (by norm_num)
      have hm2 := mul_le_mul_of_nonneg_right hm (β_j_pos (m + 1) hL2_pos).le
      linarith
    refine h2.trans ?_
    have hm3 := mul_le_mul_of_nonneg_left hW2β (show 0 ≤ 20000 * (2 + |Real.log (1 / c)|) by positivity)
    have hsimp : 20000 * (2 + |Real.log (1 / c)|) * (10 ^ 8 * (2 + |Real.log (1 / c)|))⁻¹ = 20000 / 10 ^ 8 := by
      field_simp [(show 2 + |Real.log (1 / c)| ≠ 0 by linarith [abs_nonneg (Real.log (1 / c))])]
    linarith [hm3, hsimp]
  have hcross : ∀ i : Fin (m + 1),
      4 * (|u| / sigma_sq_ell_j (m + 1) j T δ) * μ *
        ∑ p ∈ S_block (i.1 + 1) T,
          (‖v_x (T_j j T) δ p‖ + ‖w_x (T_j j T) δ p‖) *
            (‖v_x x δ₁ p - v_x (T_j j T) δ p‖ + ‖w_x x δ₁ p - w_x (T_j j T) δ p‖) ≤
      (1 / 4 : ℝ) * (Δ_blk C1' (i.1 + 1) T) ^ 2 := fun i => by
    have hsub_S : S_block (i.1 + 1) T ⊆ primeSet (T_j (m + 1) T) := fun p hp =>
      primeSet_mono (T_j_mono (by have := i.isLt; omega) hT_gt1.le hL2_pos) (S_block_subset_primeSet (by omega) T hp)
    have hsum_i : ∑ p ∈ S_block (i.1 + 1) T,
          (‖v_x (T_j j T) δ p‖ + ‖w_x (T_j j T) δ p‖) *
            (‖v_x x δ₁ p - v_x (T_j j T) δ p‖ + ‖w_x x δ₁ p - w_x (T_j j T) δ p‖) ≤ 6800 * K_z ^ 2 :=
      (Finset.sum_le_sum_of_subset_of_nonneg hsub_S fun _ _ _ => by positivity).trans hF_sums.2.1
    have hlam_eq : |u| / sigma_sq_ell_j (m + 1) j T δ = |lam| := by
      dsimp only [lam]; rw [abs_div, abs_of_pos hσ_sq_pos]
    rw [hlam_eq]
    have hKz2 : K_z ^ 2 ≤ (2 + |Real.log (1 / c)|) ^ 2 * (z_bfh (m + 1) T) ^ 2 := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) hKz_le 2
    have hA_B : 16 * (B + C0 + 10) ≤ 1 + 16 * (B + C0 + 10) * Real.exp (4 * (16 * (B + C0 + 10))) := by
      have h1 : 1 ≤ Real.exp (4 * (16 * (B + C0 + 10))) := Real.one_le_exp (by linarith only [hB, hC0])
      nlinarith only [h1, hB, hC0]
    have hprod_le_W : 4 * |lam| * μ * (6800 * K_z ^ 2) ≤ W := by
      have h1 : 4 * |lam| * μ * (6800 * K_z ^ 2) ≤
          4 * (16 * (B + C0 + 10)) * (w₀ / (2 * C₁_opt * (z_bfh (m + 1) T) ^ 2)) *
            (6800 * ((2 + |Real.log (1 / c)|) ^ 2 * (z_bfh (m + 1) T) ^ 2)) :=
        mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlam_le (by norm_num)) hμ_pos.le)
          (mul_le_mul_of_nonneg_left hKz2 (by norm_num)) (by positivity) (by positivity)
      have hC1_def : C₁_opt = 40000 * (2 + |Real.log (1 / c)|) ^ 2 *
          (1 + 16 * (B + C0 + 10) * Real.exp (4 * (16 * (B + C0 + 10)))) := by
        dsimp only [C₁_opt, C1_seamA]; ring
      have hcancel : 4 * (16 * (B + C0 + 10)) * (w₀ / (2 * C₁_opt * (z_bfh (m + 1) T) ^ 2)) *
            (6800 * ((2 + |Real.log (1 / c)|) ^ 2 * (z_bfh (m + 1) T) ^ 2)) ≤ w₀ := by
        rw [hC1_def]
        have hden_pos : 0 < 2 * (40000 * (2 + |Real.log (1 / c)|) ^ 2 *
            (1 + 16 * (B + C0 + 10) * Real.exp (4 * (16 * (B + C0 + 10))))) * (z_bfh (m + 1) T) ^ 2 := by positivity
        have hrew : 4 * (16 * (B + C0 + 10)) *
            (w₀ / (2 * (40000 * (2 + |Real.log (1 / c)|) ^ 2 *
              (1 + 16 * (B + C0 + 10) * Real.exp (4 * (16 * (B + C0 + 10))))) * (z_bfh (m + 1) T) ^ 2)) *
            (6800 * ((2 + |Real.log (1 / c)|) ^ 2 * (z_bfh (m + 1) T) ^ 2)) =
            w₀ * ((4 * 6800 * (16 * (B + C0 + 10))) /
              (80000 * (1 + 16 * (B + C0 + 10) * Real.exp (4 * (16 * (B + C0 + 10)))))) := by
          field_simp [hden_pos.ne', (show 2 + |Real.log (1 / c)| ≠ 0 by linarith [abs_nonneg (Real.log (1 / c))]),
            (show z_bfh (m + 1) T ≠ 0 by linarith)]
          ring
        rw [hrew]
        refine mul_le_of_le_one_right hw₀_pos.le ((div_le_one (by positivity)).mpr ?_)
        nlinarith only [hA_B, hB, hC0]
      exact h1.trans (hcancel.trans hw₀_hi)
    refine (mul_le_mul_of_nonneg_left hsum_i (by positivity)).trans (hprod_le_W.trans ?_)
    unfold Δ_blk; split_ifs with hi0
    · dsimp only [C1']; nlinarith only [hW_ub, hL2_100, hB, hC0]
    · have hm2 : 2 ≤ m + 1 := by have := i.isLt; omega
      have hu := (hu_ge2 hm2).1; unfold L_ell' at hu
      have hW5 : W ≤ 5 * c_bfh (m + 1) T := by dsimp only [W]; linarith only [hu]
      have hc_le : c_bfh (m + 1) T ≤ c_bfh (i.1 + 1) T := c_bfh_anti (by have := i.isLt; omega) hL2_pos
      nlinarith only [hW5, hc_le, hcm_1e7]
  have hWF : ∀ i : Fin (m + 1),
      μ ^ 2 * ∑ p ∈ S_block (i.1 + 1) T,
        (‖v_x x δ₁ p - v_x (T_j j T) δ p‖ + ‖w_x x δ₁ p - w_x (T_j j T) δ p‖) ^ 2 ≤
      (Δ_blk C1' (i.1 + 1) T) ^ 10 := fun i => by
    have hsub_S : S_block (i.1 + 1) T ⊆ primeSet (T_j (m + 1) T) := fun p hp =>
      primeSet_mono (T_j_mono (by have := i.isLt; omega) hT_gt1.le hL2_pos) (S_block_subset_primeSet (by omega) T hp)
    have hsum_i : ∑ p ∈ S_block (i.1 + 1) T,
          (‖v_x x δ₁ p - v_x (T_j j T) δ p‖ + ‖w_x x δ₁ p - w_x (T_j j T) δ p‖) ^ 2 ≤ 28800 * K_z ^ 2 :=
      (Finset.sum_le_sum_of_subset_of_nonneg hsub_S fun _ _ _ => by positivity).trans hF_sums.1
    have hKz2 : K_z ^ 2 ≤ (2 + |Real.log (1 / c)|) ^ 2 * (z_bfh (m + 1) T) ^ 2 := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) hKz_le 2
    have hμK_le_W : μ * (28800 * K_z ^ 2) ≤ W := by
      have hC1_def : C₁_opt = 40000 * (2 + |Real.log (1 / c)|) ^ 2 *
          (1 + 16 * (B + C0 + 10) * Real.exp (4 * (16 * (B + C0 + 10)))) := by
        dsimp only [C₁_opt, C1_seamA]; ring
      have hge1 : (1 : ℝ) ≤ 1 + 16 * (B + C0 + 10) * Real.exp (4 * (16 * (B + C0 + 10))) := by
        have : 0 ≤ 16 * (B + C0 + 10) * Real.exp (4 * (16 * (B + C0 + 10))) := by positivity
        linarith
      have h1 : μ * (28800 * K_z ^ 2) ≤
          (w₀ / (2 * C₁_opt * (z_bfh (m + 1) T) ^ 2)) * (28800 * ((2 + |Real.log (1 / c)|) ^ 2 * (z_bfh (m + 1) T) ^ 2)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hKz2 (by norm_num)) hμ_pos.le
      refine h1.trans (le_trans ?_ hw₀_hi)
      rw [hC1_def]
      have hrew : w₀ / (2 * (40000 * (2 + |Real.log (1 / c)|) ^ 2 *
            (1 + 16 * (B + C0 + 10) * Real.exp (4 * (16 * (B + C0 + 10))))) * (z_bfh (m + 1) T) ^ 2) *
          (28800 * ((2 + |Real.log (1 / c)|) ^ 2 * (z_bfh (m + 1) T) ^ 2)) =
          w₀ * (28800 / (80000 * (1 + 16 * (B + C0 + 10) * Real.exp (4 * (16 * (B + C0 + 10)))))) := by
        field_simp [(show 2 + |Real.log (1 / c)| ≠ 0 by linarith [abs_nonneg (Real.log (1 / c))]),
          (show z_bfh (m + 1) T ≠ 0 by linarith), (show (1 + 16 * (B + C0 + 10) * Real.exp (4 * (16 * (B + C0 + 10)))) ≠ 0 by linarith)]
        ring
      rw [hrew]; exact mul_le_of_le_one_right hw₀_pos.le ((div_le_one (by positivity)).mpr (by linarith))
    have hW2 : μ ^ 2 * ∑ p ∈ S_block (i.1 + 1) T,
          (‖v_x x δ₁ p - v_x (T_j j T) δ p‖ + ‖w_x x δ₁ p - w_x (T_j j T) δ p‖) ^ 2 ≤ W ^ 2 := by
      have h1 := mul_le_mul_of_nonneg_left hsum_i (sq_nonneg μ)
      have h2 : μ ^ 2 * (28800 * K_z ^ 2) = μ * (μ * (28800 * K_z ^ 2)) := by ring
      rw [h2] at h1
      exact h1.trans ((mul_le_mul hμ_le_W hμK_le_W (by positivity) hW_pos.le).trans_eq (sq W).symm)
    refine hW2.trans ?_
    unfold Δ_blk; split_ifs with hi0
    · have hle : W ≤ C1' * L_2 T := by dsimp only [C1']; nlinarith only [hW_ub, hB, hC0, hL2_pos]
      exact (pow_le_pow_left₀ hW_pos.le hle 2).trans (pow_le_pow_right₀ (by dsimp only [C1']; nlinarith only [hB, hC0, hL2_100]) (by decide))
    · have hm2 : 2 ≤ m + 1 := by have := i.isLt; omega
      have hu := (hu_ge2 hm2).1; unfold L_ell' at hu
      have hW5 : W ≤ 5 * c_bfh (m + 1) T := by dsimp only [W]; linarith
      have hc_le : c_bfh (m + 1) T ≤ c_bfh (i.1 + 1) T := c_bfh_anti (by have := i.isLt; omega) hL2_pos
      have hW5' : W ≤ 5 * c_bfh (i.1 + 1) T := by linarith only [hW5, hc_le]
      have hc5 : 5 ≤ c_bfh (i.1 + 1) T := by linarith only [hcm_1e5, hc_le]
      have hW_c2 : W ≤ (c_bfh (i.1 + 1) T) ^ 2 := by nlinarith only [hW5', hc5]
      have hW2_c4 : W ^ 2 ≤ (c_bfh (i.1 + 1) T) ^ 4 := by
        have := pow_le_pow_left₀ hW_pos.le hW_c2 2; rwa [← pow_mul] at this
      exact hW2_c4.trans (pow_le_pow_right₀ (by linarith only [hc5]) (by decide))
  -- Assemble rational polynomial parameters & collapse
  exact ⟨hcm_1e5, hW_pos, hw₀_pos, hμ_pos, hq_ge1, h2qβ, hslack, hu_ge2', hu_1,
    hσ_sq_pos, hlam_le, hsmall, hF_shift, hcross, hWF⟩

/-! ## Concrete Non-Vacuity Witness -/

/-- Concrete non-vacuity witness for `OptLambdaSeamAParams`:
instantiates the shifted prime-block decomposition `S_ell_x_sub_S_ell_j_shifted_eq`
at `T = exp 10`, `ℓ = j = 1`, `δ = δ₁ = 1`, `t = 0`. -/
example : S_ell_x 1 (T_j 1 (Real.exp 10)) (Real.exp 10) 1 0 - S_ell_j 1 1 (Real.exp 10) 1 0 =
    primeBlockSum (primeSet (T_j 1 (Real.exp 10)))
      (fun p => v_x (T_j 1 (Real.exp 10)) 1 p - v_x (T_j 1 (Real.exp 10)) 1 p)
      (fun p => w_x (T_j 1 (Real.exp 10)) 1 p - w_x (T_j 1 (Real.exp 10)) 1 p) 0 := by
  have hT : (1 : ℝ) ≤ Real.exp 10 := by linarith [Real.add_one_le_exp (10 : ℝ)]
  have hL2 : 0 < L_2 (Real.exp 10) := by
    unfold L_2; rw [Real.log_exp]; exact Real.log_pos (by norm_num)
  exact S_ell_x_sub_S_ell_j_shifted_eq hT hL2 le_rfl le_rfl 0

end

end MultiscaleBulk.OptB2Closure
