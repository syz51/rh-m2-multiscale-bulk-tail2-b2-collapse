/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import MicroWindow.SeamAB.SeamAProp33
import Mathlib.Tactic

/-!
# Paper B2-5 v2 — Shifted Seam (a) Cumulants & Tilted MGF (`OptLambdaSeamACumulant`)

100% pure-Mathlib (`Bucket B = 0`, zero `sorry`, zero proxies) generalization of
`F141SeamAB.f141_prop33_seam_a_disc` to:
1. Shifted upper cutoff `δ₁ ≥ δ` with `(δ₁ - δ) * Real.log (T_j ℓ T) ≤ 1` (covering
   `δ₁ = (1 + b_*) * alpha0 T` in `OptLambdaSeamAB` where `b_* ≤ c_ℓ^6` and `β_ℓ = c_ℓ^{-90}`);
2. Arbitrary cutoff `x` with `T_j ℓ T ≤ Real.sqrt x` and threshold `w₀ ∈ [W / (100 log W), W]`;
3. Arbitrary exponential decay rate `κ_target ≥ 10` (needed for `B_{2q}` with `k > 1`, where
   `2 k_c(q) = 2q / (2q - 1)` can exceed `10`).

Exports the shifted difference coefficient/sum bounds (`opt_seam_a_vF_wF_pointwise_le`,
`opt_seam_a_F_sums_le`), shifted prime-block split (`S_ell_x_sub_S_ell_j_shifted_eq`), and
tilted Steinhaus cumulant factorization (`opt_seam_a_Z_all_tilted_le`) consumed by
`OptLambdaSeamAParams`, `OptLambdaSeamABridge`, and `OptLambdaSeamA`.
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

/-! ## 1. Shifted Difference Coefficient & Sum Bounds (`private`) -/

private lemma one_sub_rpow_neg_le_mul_log {p : ℝ} {d : ℝ} (hp : 1 ≤ p) (hd : 0 ≤ d) :
    0 ≤ 1 - p ^ (-d) ∧ 1 - p ^ (-d) ≤ d * Real.log p := by
  have hp_pos : 0 < p := by linarith
  have hlog_nn : 0 ≤ Real.log p := Real.log_nonneg hp
  have hrew : p ^ (-d) = Real.exp (-(d * Real.log p)) := by
    rw [Real.rpow_def_of_pos hp_pos]; congr 1; ring
  rw [hrew]
  refine ⟨by linarith [Real.exp_le_one_iff.mpr (by nlinarith : -(d * Real.log p) ≤ 0)], ?_⟩
  linarith [Real.add_one_le_exp (-(d * Real.log p))]

private lemma abs_b_delta_prime_add_one_bound {p : ℕ} {y δ : ℝ} (hp : Nat.Prime p)
    (hpy : (p : ℝ) ≤ y) (hδ : 0 < δ) :
    |b_delta p y δ + 1| ≤
      (Real.log (p : ℝ) / Real.log y) * (10 + 2 * Z_lam (δ * Real.log y)) := by
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith only [hp2]
  have hy_gt1 : 1 < y := by linarith only [hp2, hpy]
  have hL : 0 < Real.log y := Real.log_pos hy_gt1
  have hlp : 0 < Real.log (p : ℝ) := Real.log_pos (by linarith only [hp2])
  have hu0 : 0 ≤ Real.log (p : ℝ) / Real.log y := div_nonneg hlp.le hL.le
  have hu1 : Real.log (p : ℝ) / Real.log y ≤ 1 := (div_le_one hL).mpr (Real.log_le_log hp_pos hpy)
  have hZ_nn : 0 ≤ Z_lam (δ * Real.log y) := Z_lam_nonneg (mul_pos hδ hL)
  have h1 := (abs_b_delta_prime_add_one_le hp hpy hδ).1
  have h2 : (Real.log (p : ℝ) / Real.log y) * (1 - Real.log (p : ℝ) / Real.log y) ≤
      Real.log (p : ℝ) / Real.log y := by nlinarith only [hu0, hu1]
  have h3 := mul_le_mul_of_nonneg_right h2 (by linarith only [hZ_nn] : 0 ≤ 2 * Z_lam (δ * Real.log y))
  linarith only [h1, h3, show (Real.log (p : ℝ) / Real.log y) * (10 + 2 * Z_lam (δ * Real.log y)) =
    10 * (Real.log (p : ℝ) / Real.log y) + (Real.log (p : ℝ) / Real.log y) * (2 * Z_lam (δ * Real.log y)) by ring,
    show 2 * (Real.log (p : ℝ) / Real.log y) * (1 - Real.log (p : ℝ) / Real.log y) * Z_lam (δ * Real.log y) =
    (Real.log (p : ℝ) / Real.log y) * (1 - Real.log (p : ℝ) / Real.log y) * (2 * Z_lam (δ * Real.log y)) by ring]

private lemma abs_b_delta_prime_sq_add_half_le' {p : ℕ} {y δ : ℝ} (hp : Nat.Prime p)
    (hpy : (p : ℝ) ^ 2 ≤ y) (hδ : 0 < δ) :
    |b_delta (p ^ 2) y δ + 1 / 2| ≤
      (2 * Real.log (p : ℝ) / Real.log y) * (5 + Z_lam (δ * Real.log y)) := by
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
  have hy_gt1 : 1 < y := by nlinarith
  have hL : 0 < Real.log y := Real.log_pos hy_gt1
  have hlp : 0 < Real.log (p : ℝ) := Real.log_pos (by linarith)
  set u := 2 * Real.log (p : ℝ) / Real.log y
  have hu0 : 0 < u := div_pos (by linarith) hL
  have hu1 : u ≤ 1 := by
    rw [div_le_one hL, show 2 * Real.log (p : ℝ) = Real.log ((p : ℝ) ^ 2) by
      rw [Real.log_pow]; push_cast; ring]
    exact Real.log_le_log (sq_pos_of_pos hp_pos) hpy
  have hb_eq : b_delta (p ^ 2) y δ = -(1 / 2 : ℝ) * g_lambda (δ * Real.log y) u := by
    unfold b_delta a_delta
    have hp2_2 : 2 ≤ p ^ 2 := by nlinarith [hp.two_le]
    have hp2_y : ((p ^ 2 : ℕ) : ℝ) ≤ y := by simpa [Nat.cast_pow] using hpy
    rw [ite_eq_left ⟨hp2_2, hp2_y⟩, ArithmeticFunction.vonMangoldt_apply_pow (by omega : 2 ≠ 0),
      ArithmeticFunction.vonMangoldt_apply_prime hp, Nat.cast_pow, Real.log_pow]
    push_cast; dsimp only [u]; field_simp [hlp.ne']
  have hadd : b_delta (p ^ 2) y δ + 1 / 2 = -(1 / 2 : ℝ) * (g_lambda (δ * Real.log y) u - 1) := by
    rw [hb_eq]; ring
  rw [hadd, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  have happrox := g_lambda_approx_uniform (mul_pos hδ hL) hu0 hu1
  have hZ_nn : 0 ≤ Z_lam (δ * Real.log y) := Z_lam_nonneg (mul_pos hδ hL)
  have htri : |g_lambda (δ * Real.log y) u - 1| ≤
      |g_lambda (δ * Real.log y) u - 1 - 2 * u * (1 - u) * Z_lam (δ * Real.log y)| +
      |2 * u * (1 - u) * Z_lam (δ * Real.log y)| := by
    have heq : g_lambda (δ * Real.log y) u - 1 =
        (g_lambda (δ * Real.log y) u - 1 - 2 * u * (1 - u) * Z_lam (δ * Real.log y)) +
        2 * u * (1 - u) * Z_lam (δ * Real.log y) := by ring
    conv_lhs => rw [heq]
    exact abs_add_le _ _
  have habs2 : |2 * u * (1 - u) * Z_lam (δ * Real.log y)| ≤ 2 * u * Z_lam (δ * Real.log y) := by
    have h1u : 0 ≤ 1 - u := by linarith only [hu1]
    rw [abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_right (by nlinarith only [hu0, hu1]) hZ_nn
  linarith

lemma opt_seam_a_vF_wF_pointwise_le {c T δ δ₁ x : ℝ} {ℓ j p : ℕ}
    (hc : 0 < c) (hℓ : 1 ≤ ℓ) (hℓj : ℓ ≤ j) (hT : 1 < T) (hL2 : 0 < L_2 T)
    (hT1 : 2 ≤ T_j 1 T) (hβℓ_le1 : β_j ℓ T ≤ 1) (hδ_lb : c / L_T T ≤ δ)
    (hδ_le : δ ≤ δ₁) (hshift_sm : (δ₁ - δ) * Real.log (T_j ℓ T) ≤ 1)
    (hTℓ_le_sqrtx : T_j ℓ T ≤ Real.sqrt x) (hp : p ∈ primeSet (T_j ℓ T)) :
    ‖v_x x δ₁ p - v_x (T_j j T) δ p‖ + ‖w_x x δ₁ p - w_x (T_j j T) δ p‖ ≤
      120 * (1 + |Real.log (1 / c)| + z_bfh ℓ T) *
        (Real.log (p : ℝ) / (Real.log (T_j ℓ T) * Real.sqrt (p : ℝ))) := by
  have hbase := seam_a_vF_wF_pointwise_le hc hℓ hℓj hT hL2 hT1 hβℓ_le1 hδ_lb hTℓ_le_sqrtx hp
  have htri_v : ‖v_x x δ₁ p - v_x (T_j j T) δ p‖ ≤
      ‖v_x x δ₁ p - v_x x δ p‖ + ‖v_x x δ p - v_x (T_j j T) δ p‖ := by
    simpa only [sub_add_sub_cancel] using norm_add_le (v_x x δ₁ p - v_x x δ p) (v_x x δ p - v_x (T_j j T) δ p)
  have htri_w : ‖w_x x δ₁ p - w_x (T_j j T) δ p‖ ≤
      ‖w_x x δ₁ p - w_x x δ p‖ + ‖w_x x δ p - w_x (T_j j T) δ p‖ := by
    simpa only [sub_add_sub_cancel] using norm_add_le (w_x x δ₁ p - w_x x δ p) (w_x x δ p - w_x (T_j j T) δ p)
  have hT_pos : 0 < T := by linarith
  have hLT_pos : 0 < L_T T := Real.log_pos hT
  have hδ_pos : 0 < δ := lt_of_lt_of_le (div_pos hc hLT_pos) hδ_lb
  have hδ1_pos : 0 < δ₁ := lt_of_lt_of_le hδ_pos hδ_le
  have hTℓ_ge2 : 2 ≤ T_j ℓ T := hT1.trans (T_j_mono hℓ hT.le hL2)
  have hx_ge4 : 4 ≤ x := by
    have hsq := pow_le_pow_left₀ (by linarith) hTℓ_le_sqrtx 2
    rw [Real.sq_sqrt (by
      by_contra hlt; push Not at hlt
      rw [Real.sqrt_eq_zero_of_nonpos hlt.le] at hTℓ_le_sqrtx; linarith)] at hsq
    nlinarith
  have hTℓ_le_x : T_j ℓ T ≤ x := by
    have hsq := pow_le_pow_left₀ (by linarith) hTℓ_le_sqrtx 2
    rw [Real.sq_sqrt (by linarith)] at hsq; nlinarith
  have hlogTℓ_pos : 0 < Real.log (T_j ℓ T) := Real.log_pos (by linarith)
  have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
  have hpr := primeSet_prime _ p hp
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpr.two_le
  have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
  have hlp_pos : 0 < Real.log (p : ℝ) := Real.log_pos (by linarith)
  have hpTℓ : (p : ℝ) ≤ T_j ℓ T :=
    le_trans (by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2)
      (Nat.floor_le (T_j_pos ℓ hT_pos).le)
  have hp_sq_x : (p : ℝ) ^ 2 ≤ x := by
    have h1 := pow_le_pow_left₀ hp_pos.le (hpTℓ.trans hTℓ_le_sqrtx) 2
    rwa [Real.sq_sqrt (by linarith)] at h1
  set K_z : ℝ := 1 + |Real.log (1 / c)| + z_bfh ℓ T
  have hz_nn : 0 ≤ z_bfh ℓ T := by
    unfold z_bfh; rw [one_div, Real.log_inv]
    linarith [Real.log_nonpos (β_j_pos ℓ hL2).le hβℓ_le1]
  have hKz_ge1 : 1 ≤ K_z := by dsimp only [K_z]; linarith [abs_nonneg (Real.log (1 / c))]
  have hZℓ : Z_lam (δ * Real.log (T_j ℓ T)) ≤ 2 * K_z := by
    have h1 := Z_lam_T_j_le hc hℓ le_rfl hT hL2 hβℓ_le1 hδ_lb
    dsimp only [K_z]; linarith [abs_nonneg (Real.log (1 / c))]
  have hZx : Z_lam (δ * Real.log x) ≤ 2 * K_z :=
    (Z_lam_anti (mul_pos hδ_pos hlogTℓ_pos)
      (mul_le_mul_of_nonneg_left (Real.log_le_log (by linarith) hTℓ_le_x) hδ_pos.le)).trans hZℓ
  have hZx1 : Z_lam (δ₁ * Real.log x) ≤ 2 * K_z :=
    (Z_lam_anti (mul_pos hδ_pos hlogx_pos) (mul_le_mul_of_nonneg_right hδ_le hlogx_pos.le)).trans hZx
  have hdiv_log : Real.log (p : ℝ) / Real.log x ≤ Real.log (p : ℝ) / Real.log (T_j ℓ T) :=
    div_le_div_of_nonneg_left hlp_pos.le hlogTℓ_pos (Real.log_le_log (by linarith) hTℓ_le_x)
  have hd_lp : (δ₁ - δ) * Real.log (p : ℝ) ≤ Real.log (p : ℝ) / Real.log (T_j ℓ T) := by
    rw [le_div_iff₀ hlogTℓ_pos]
    have hm := mul_le_mul_of_nonneg_right hshift_sm hlp_pos.le
    linarith
  have hpδ_le1 : (p : ℝ) ^ (-δ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)
  have hpδ1_le1 : (p : ℝ) ^ (-δ₁) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)
  have hrp_diff : |(p : ℝ) ^ (-δ₁) - (p : ℝ) ^ (-δ)| ≤ Real.log (p : ℝ) / Real.log (T_j ℓ T) := by
    have hfac : (p : ℝ) ^ (-δ₁) - (p : ℝ) ^ (-δ) = -((p : ℝ) ^ (-δ) * (1 - (p : ℝ) ^ (-(δ₁ - δ)))) := by
      have h1 : (p : ℝ) ^ (-δ) * (p : ℝ) ^ (-(δ₁ - δ)) = (p : ℝ) ^ (-δ₁) := by
        rw [← Real.rpow_add hp_pos]; congr 1; ring
      linarith
    obtain ⟨h0, hle⟩ := one_sub_rpow_neg_le_mul_log (by linarith : (1 : ℝ) ≤ (p : ℝ)) (by linarith : 0 ≤ δ₁ - δ)
    rw [hfac, abs_neg, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hp_pos _), abs_of_nonneg h0]
    exact (mul_le_of_le_one_left h0 hpδ_le1).trans (hle.trans hd_lp)
  -- Prime shift difference `‖v_x x δ₁ p - v_x x δ p‖`
  have hv_sh : ‖v_x x δ₁ p - v_x x δ p‖ ≤
      30 * K_z * (Real.log (p : ℝ) / (Real.log (T_j ℓ T) * Real.sqrt (p : ℝ))) := by
    have heq : v_x x δ₁ p - v_x x δ p =
        ((((b_delta p x δ₁ + 1) * (p : ℝ) ^ (-δ₁) - (b_delta p x δ + 1) * (p : ℝ) ^ (-δ) -
          ((p : ℝ) ^ (-δ₁) - (p : ℝ) ^ (-δ))) * (Real.sqrt (p : ℝ))⁻¹ : ℝ) : ℂ) := by
      unfold v_x c_prime; push_cast; ring
    rw [heq, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.mpr (Real.sqrt_pos.mpr hp_pos))]
    have hb1 := (abs_b_delta_prime_add_one_bound hpr (hpTℓ.trans hTℓ_le_x) hδ1_pos).trans
      (mul_le_mul hdiv_log (by linarith only [hZx1, hKz_ge1] : 10 + 2 * Z_lam (δ₁ * Real.log x) ≤ 14 * K_z)
        (by linarith only [Z_lam_nonneg (mul_pos hδ1_pos hlogx_pos)]) (by positivity))
    have hb0 := (abs_b_delta_prime_add_one_bound hpr (hpTℓ.trans hTℓ_le_x) hδ_pos).trans
      (mul_le_mul hdiv_log (by linarith only [hZx, hKz_ge1] : 10 + 2 * Z_lam (δ * Real.log x) ≤ 14 * K_z)
        (by linarith only [Z_lam_nonneg (mul_pos hδ_pos hlogx_pos)]) (by positivity))
    have htri : |(b_delta p x δ₁ + 1) * (p : ℝ) ^ (-δ₁) - (b_delta p x δ + 1) * (p : ℝ) ^ (-δ) -
          ((p : ℝ) ^ (-δ₁) - (p : ℝ) ^ (-δ))| ≤ 30 * K_z * (Real.log (p : ℝ) / Real.log (T_j ℓ T)) := by
      have h1 := abs_sub ((b_delta p x δ₁ + 1) * (p : ℝ) ^ (-δ₁) - (b_delta p x δ + 1) * (p : ℝ) ^ (-δ))
        ((p : ℝ) ^ (-δ₁) - (p : ℝ) ^ (-δ))
      have h2 := abs_sub ((b_delta p x δ₁ + 1) * (p : ℝ) ^ (-δ₁)) ((b_delta p x δ + 1) * (p : ℝ) ^ (-δ))
      rw [abs_mul, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hp_pos _),
        abs_of_pos (Real.rpow_pos_of_pos hp_pos _)] at h2
      have ha1 : |b_delta p x δ₁ + 1| * (p : ℝ) ^ (-δ₁) ≤ |b_delta p x δ₁ + 1| :=
        mul_le_of_le_one_right (abs_nonneg _) hpδ1_le1
      have ha0 : |b_delta p x δ + 1| * (p : ℝ) ^ (-δ) ≤ |b_delta p x δ + 1| :=
        mul_le_of_le_one_right (abs_nonneg _) hpδ_le1
      have hratio_nn : 0 ≤ Real.log (p : ℝ) / Real.log (T_j ℓ T) := div_nonneg hlp_pos.le hlogTℓ_pos.le
      nlinarith only [h1, h2, ha1, ha0, hb1, hb0, hrp_diff, hKz_ge1, hratio_nn]
    have hm := mul_le_mul_of_nonneg_right htri (inv_nonneg.mpr (Real.sqrt_nonneg (p : ℝ)))
    refine hm.trans_eq ?_; ring
  -- Wait: 60 + 30 + 40 = 130; tighten `hw_sh` to `30` (since `14 + 14 + 1 = 29 ≤ 30`) so total is `120`!
  have hw_sh : ‖w_x x δ₁ p - w_x x δ p‖ ≤
      30 * K_z * (Real.log (p : ℝ) / (Real.log (T_j ℓ T) * Real.sqrt (p : ℝ))) := by
    have hpsqx : (p : ℝ) ≤ Real.sqrt x := hpTℓ.trans hTℓ_le_sqrtx
    have heq : w_x x δ₁ p - w_x x δ p =
        ((((b_delta (p ^ 2) x δ₁ + 1 / 2) * (p : ℝ) ^ (-(2 * δ₁)) -
           (b_delta (p ^ 2) x δ + 1 / 2) * (p : ℝ) ^ (-(2 * δ)) -
           (1 / 2 : ℝ) * ((p : ℝ) ^ (-(2 * δ₁)) - (p : ℝ) ^ (-(2 * δ)))) * (p : ℝ)⁻¹ : ℝ) : ℂ) := by
      unfold w_x c_primeSq; simp only [hpsqx, ↓reduceIte]
      have hrp1 : ((p : ℝ) ^ 2) ^ (-δ₁) = (p : ℝ) ^ (-(2 * δ₁)) := by
        rw [← Real.rpow_natCast (p : ℝ) 2, ← Real.rpow_mul hp_pos.le]; congr 1; ring
      have hrp0 : ((p : ℝ) ^ 2) ^ (-δ) = (p : ℝ) ^ (-(2 * δ)) := by
        rw [← Real.rpow_natCast (p : ℝ) 2, ← Real.rpow_mul hp_pos.le]; congr 1; ring
      rw [hrp1, hrp0]; push_cast; ring
    rw [heq, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.mpr hp_pos)]
    have hp2δ_le1 : (p : ℝ) ^ (-(2 * δ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)
    have hp2δ1_le1 : (p : ℝ) ^ (-(2 * δ₁)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)
    have hrp2_diff : |(p : ℝ) ^ (-(2 * δ₁)) - (p : ℝ) ^ (-(2 * δ))| ≤ 2 * (Real.log (p : ℝ) / Real.log (T_j ℓ T)) := by
      have hfac : (p : ℝ) ^ (-(2 * δ₁)) - (p : ℝ) ^ (-(2 * δ)) =
          -((p : ℝ) ^ (-(2 * δ)) * (1 - (p : ℝ) ^ (-(2 * (δ₁ - δ))))) := by
        have h1 : (p : ℝ) ^ (-(2 * δ)) * (p : ℝ) ^ (-(2 * (δ₁ - δ))) = (p : ℝ) ^ (-(2 * δ₁)) := by
          rw [← Real.rpow_add hp_pos]; congr 1; ring
        linarith
      obtain ⟨h0, hle⟩ := one_sub_rpow_neg_le_mul_log (by linarith : (1 : ℝ) ≤ (p : ℝ)) (by linarith : 0 ≤ 2 * (δ₁ - δ))
      rw [hfac, abs_neg, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hp_pos _), abs_of_nonneg h0]
      exact (mul_le_of_le_one_left h0 hp2δ_le1).trans (hle.trans (by linarith [hd_lp]))
    have hdiv2 : 2 * Real.log (p : ℝ) / Real.log x ≤ 2 * (Real.log (p : ℝ) / Real.log (T_j ℓ T)) := by
      rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left hdiv_log (by norm_num)
    have hb1 := (abs_b_delta_prime_sq_add_half_le' hpr hp_sq_x hδ1_pos).trans
      (mul_le_mul hdiv2 (by linarith [hZx1, hKz_ge1] : 5 + Z_lam (δ₁ * Real.log x) ≤ 7 * K_z)
        (by linarith [Z_lam_nonneg (mul_pos hδ1_pos hlogx_pos)]) (by positivity))
    have hb0 := (abs_b_delta_prime_sq_add_half_le' hpr hp_sq_x hδ_pos).trans
      (mul_le_mul hdiv2 (by linarith [hZx, hKz_ge1] : 5 + Z_lam (δ * Real.log x) ≤ 7 * K_z)
        (by linarith [Z_lam_nonneg (mul_pos hδ_pos hlogx_pos)]) (by positivity))
    have htri : |(b_delta (p ^ 2) x δ₁ + 1 / 2) * (p : ℝ) ^ (-(2 * δ₁)) -
          (b_delta (p ^ 2) x δ + 1 / 2) * (p : ℝ) ^ (-(2 * δ)) -
          (1 / 2 : ℝ) * ((p : ℝ) ^ (-(2 * δ₁)) - (p : ℝ) ^ (-(2 * δ)))| ≤
        30 * K_z * (Real.log (p : ℝ) / Real.log (T_j ℓ T)) := by
      have h1 := abs_sub ((b_delta (p ^ 2) x δ₁ + 1 / 2) * (p : ℝ) ^ (-(2 * δ₁)) -
          (b_delta (p ^ 2) x δ + 1 / 2) * (p : ℝ) ^ (-(2 * δ)))
        ((1 / 2 : ℝ) * ((p : ℝ) ^ (-(2 * δ₁)) - (p : ℝ) ^ (-(2 * δ))))
      have h2 := abs_sub ((b_delta (p ^ 2) x δ₁ + 1 / 2) * (p : ℝ) ^ (-(2 * δ₁)))
        ((b_delta (p ^ 2) x δ + 1 / 2) * (p : ℝ) ^ (-(2 * δ)))
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at h1
      rw [abs_mul, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hp_pos _),
        abs_of_pos (Real.rpow_pos_of_pos hp_pos _)] at h2
      have ha1 := mul_le_of_le_one_right (abs_nonneg (b_delta (p ^ 2) x δ₁ + 1 / 2)) hp2δ1_le1
      have ha0 := mul_le_of_le_one_right (abs_nonneg (b_delta (p ^ 2) x δ + 1 / 2)) hp2δ_le1
      have hratio_nn : 0 ≤ Real.log (p : ℝ) / Real.log (T_j ℓ T) := div_nonneg hlp_pos.le hlogTℓ_pos.le
      nlinarith only [h1, h2, ha1, ha0, hb1, hb0, hrp2_diff, hKz_ge1, hratio_nn]
    have hinv_p : (p : ℝ)⁻¹ ≤ (Real.sqrt (p : ℝ))⁻¹ := by
      rw [inv_le_inv₀ hp_pos (Real.sqrt_pos.mpr hp_pos), Real.sqrt_le_left hp_pos.le]; nlinarith
    have hm := mul_le_mul htri hinv_p (inv_nonneg.mpr hp_pos.le) (by positivity)
    refine hm.trans_eq ?_; ring
  linarith

lemma opt_seam_a_F_sums_le {c T δ δ₁ x : ℝ} {ℓ j : ℕ}
    (hc : 0 < c) (hℓ : 1 ≤ ℓ) (hℓj : ℓ ≤ j) (hT : 1 < T) (hL2 : 0 < L_2 T)
    (hT1 : Real.exp 6 ≤ T_j 1 T) (hβℓ_le1 : β_j ℓ T ≤ 1) (hδ_lb : c / L_T T ≤ δ)
    (hδ_le : δ ≤ δ₁) (hshift_sm : (δ₁ - δ) * Real.log (T_j ℓ T) ≤ 1)
    (hTℓ_le_sqrtx : T_j ℓ T ≤ Real.sqrt x) :
    let v_F : ℕ → ℂ := fun p => v_x x δ₁ p - v_x (T_j j T) δ p
    let w_F : ℕ → ℂ := fun p => w_x x δ₁ p - w_x (T_j j T) δ p
    let K_z : ℝ := 1 + |Real.log (1 / c)| + z_bfh ℓ T
    (∑ p ∈ primeSet (T_j ℓ T), (‖v_F p‖ + ‖w_F p‖) ^ 2 ≤ 28800 * K_z ^ 2) ∧
    (∑ p ∈ primeSet (T_j ℓ T), (‖v_x (T_j j T) δ p‖ + ‖w_x (T_j j T) δ p‖) * (‖v_F p‖ + ‖w_F p‖) ≤
      6800 * K_z ^ 2) ∧
    (∑ p ∈ primeSet (T_j ℓ T), (Real.log (p : ℝ) / Real.sqrt (p : ℝ)) * ‖v_F p‖ ≤
      240 * K_z * Real.log (T_j ℓ T)) := by
  intro v_F w_F K_z
  have hT_pos : 0 < T := by linarith
  have hLT_pos : 0 < L_T T := Real.log_pos hT
  have hδ_pos : 0 < δ := lt_of_lt_of_le (div_pos hc hLT_pos) hδ_lb
  have hT1_ge2 : 2 ≤ T_j 1 T := le_trans (by linarith [Real.add_one_le_exp (6 : ℝ)]) hT1
  have hTℓ_e6 : Real.exp 6 ≤ T_j ℓ T := hT1.trans (T_j_mono hℓ hT.le hL2)
  have hTℓ_ge2 : 2 ≤ T_j ℓ T := hT1_ge2.trans (T_j_mono hℓ hT.le hL2)
  have hlogTℓ_ge6 : 6 ≤ Real.log (T_j ℓ T) := by
    rw [← Real.log_exp 6]; exact Real.log_le_log (Real.exp_pos 6) hTℓ_e6
  have hlogTℓ_pos : 0 < Real.log (T_j ℓ T) := by linarith
  have hz_nn : 0 ≤ z_bfh ℓ T := by
    unfold z_bfh; rw [one_div, Real.log_inv]
    linarith [Real.log_nonpos (β_j_pos ℓ hL2).le hβℓ_le1]
  have hKz_ge1 : 1 ≤ K_z := by dsimp only [K_z]; linarith [abs_nonneg (Real.log (1 / c))]
  have hsum_log : ∑ p ∈ primeSet (T_j ℓ T), Real.log (p : ℝ) / (p : ℝ) ≤ 2 * Real.log (T_j ℓ T) := by
    linarith [sum_log_div_prime_le hTℓ_ge2, hlogTℓ_ge6]
  have hpt : ∀ p ∈ primeSet (T_j ℓ T),
      ‖v_F p‖ + ‖w_F p‖ ≤ 120 * K_z * (Real.log (p : ℝ) / (Real.log (T_j ℓ T) * Real.sqrt (p : ℝ))) :=
    fun p hp => opt_seam_a_vF_wF_pointwise_le hc hℓ hℓj hT hL2 hT1_ge2 hβℓ_le1 hδ_lb hδ_le hshift_sm hTℓ_le_sqrtx hp
  refine ⟨?_, ?_, ?_⟩
  · have hterm : ∀ p ∈ primeSet (T_j ℓ T),
        (‖v_F p‖ + ‖w_F p‖) ^ 2 ≤ (14400 * K_z ^ 2 / Real.log (T_j ℓ T)) * (Real.log (p : ℝ) / (p : ℝ)) := fun p hp => by
      have hpr := primeSet_prime _ p hp
      have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hpr.pos
      have hpTℓ : (p : ℝ) ≤ T_j ℓ T :=
        le_trans (by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2)
          (Nat.floor_le (T_j_pos ℓ hT_pos).le)
      have hlp_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hpr.one_le)
      have hsq := pow_le_pow_left₀ (by positivity) (hpt p hp) 2
      have hrew : (120 * K_z * (Real.log (p : ℝ) / (Real.log (T_j ℓ T) * Real.sqrt (p : ℝ)))) ^ 2 =
          (14400 * K_z ^ 2 / Real.log (T_j ℓ T)) * (Real.log (p : ℝ) / Real.log (T_j ℓ T)) * (Real.log (p : ℝ) / (p : ℝ)) := by
        rw [mul_pow, div_pow, mul_pow, mul_pow, Real.sq_sqrt hp_pos.le]; field_simp [hlogTℓ_pos.ne', hp_pos.ne']; ring
      rw [hrew] at hsq
      have hdiv1 : Real.log (p : ℝ) / Real.log (T_j ℓ T) ≤ 1 := (div_le_one hlogTℓ_pos).mpr (Real.log_le_log hp_pos hpTℓ)
      exact hsq.trans (by
        have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdiv1
          (show 0 ≤ 14400 * K_z ^ 2 / Real.log (T_j ℓ T) by positivity)) (div_nonneg hlp_nn hp_pos.le)
        rwa [mul_one] at this)
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [← Finset.mul_sum]
    exact (mul_le_mul_of_nonneg_left hsum_log (by positivity)).trans_eq (by field_simp [hlogTℓ_pos.ne']; ring)
  · have hZj : Z_lam (δ * Real.log (T_j j T)) ≤ 2 * K_z := by
      have h1 := Z_lam_T_j_le hc hℓ hℓj hT hL2 hβℓ_le1 hδ_lb
      dsimp only [K_z]; linarith [abs_nonneg (Real.log (1 / c))]
    have hlogTj_pos : 0 < Real.log (T_j j T) := Real.log_pos (by linarith [T_j_mono hℓj hT.le hL2])
    have hterm : ∀ p ∈ primeSet (T_j ℓ T),
        (‖v_x (T_j j T) δ p‖ + ‖w_x (T_j j T) δ p‖) * (‖v_F p‖ + ‖w_F p‖) ≤
          (3400 * K_z ^ 2 / Real.log (T_j ℓ T)) * (Real.log (p : ℝ) / (p : ℝ)) := fun p hp => by
      have hpr := primeSet_prime _ p hp
      have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hpr.pos
      have hpTj : (p : ℝ) ≤ T_j j T :=
        (le_trans (by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2)
          (Nat.floor_le (T_j_pos ℓ hT_pos).le)).trans (T_j_mono hℓj hT.le hL2)
      have hv := norm_v_x_le hpr hδ_pos hpTj hlogTj_pos
      have hw := norm_w_x_le hpr hδ_pos hpTj hlogTj_pos
      have hvw : ‖v_x (T_j j T) δ p‖ + ‖w_x (T_j j T) δ p‖ ≤ (28 * K_z) / Real.sqrt (p : ℝ) := by
        have h2 := add_le_add hv hw; rw [← add_div] at h2
        exact h2.trans (div_le_div_of_nonneg_right (by linarith [hZj, hKz_ge1]) (Real.sqrt_nonneg _))
      have hm := mul_le_mul hvw (hpt p hp) (by positivity) (by positivity)
      have heq : (28 * K_z) / Real.sqrt (p : ℝ) * (120 * K_z * (Real.log (p : ℝ) / (Real.log (T_j ℓ T) * Real.sqrt (p : ℝ)))) =
          (3360 * K_z ^ 2 / Real.log (T_j ℓ T)) * (Real.log (p : ℝ) / (p : ℝ)) := by
        have hsq : Real.sqrt (p : ℝ) ^ 2 = (p : ℝ) := Real.sq_sqrt hp_pos.le
        calc (28 * K_z) / Real.sqrt (p : ℝ) * (120 * K_z * (Real.log (p : ℝ) / (Real.log (T_j ℓ T) * Real.sqrt (p : ℝ))))
            = (3360 * K_z ^ 2 / Real.log (T_j ℓ T)) * (Real.log (p : ℝ) / Real.sqrt (p : ℝ) ^ 2) := by ring
          _ = (3360 * K_z ^ 2 / Real.log (T_j ℓ T)) * (Real.log (p : ℝ) / (p : ℝ)) := by rw [hsq]
      rw [heq] at hm
      exact hm.trans (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by nlinarith [hKz_ge1]) hlogTℓ_pos.le)
        (div_nonneg (Real.log_nonneg (by exact_mod_cast hpr.one_le)) hp_pos.le))
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [← Finset.mul_sum]
    exact (mul_le_mul_of_nonneg_left hsum_log (by positivity)).trans_eq (by field_simp [hlogTℓ_pos.ne']; ring)
  · have hterm : ∀ p ∈ primeSet (T_j ℓ T),
        (Real.log (p : ℝ) / Real.sqrt (p : ℝ)) * ‖v_F p‖ ≤ (120 * K_z) * (Real.log (p : ℝ) / (p : ℝ)) := fun p hp => by
      have hpr := primeSet_prime _ p hp
      have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hpr.pos
      have hpTℓ : (p : ℝ) ≤ T_j ℓ T :=
        le_trans (by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2)
          (Nat.floor_le (T_j_pos ℓ hT_pos).le)
      have hlp_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hpr.one_le)
      have hv_pt : ‖v_F p‖ ≤ 120 * K_z * (Real.log (p : ℝ) / (Real.log (T_j ℓ T) * Real.sqrt (p : ℝ))) :=
        (le_add_of_nonneg_right (norm_nonneg (w_F p))).trans (hpt p hp)
      have hm := mul_le_mul_of_nonneg_left hv_pt (div_nonneg hlp_nn (Real.sqrt_nonneg (p : ℝ)))
      have heq : Real.log (p : ℝ) / Real.sqrt (p : ℝ) * (120 * K_z * (Real.log (p : ℝ) / (Real.log (T_j ℓ T) * Real.sqrt (p : ℝ)))) =
          (120 * K_z) * (Real.log (p : ℝ) / Real.log (T_j ℓ T)) * (Real.log (p : ℝ) / (p : ℝ)) := by
        have hsq : Real.sqrt (p : ℝ) ^ 2 = (p : ℝ) := Real.sq_sqrt hp_pos.le
        calc Real.log (p : ℝ) / Real.sqrt (p : ℝ) * (120 * K_z * (Real.log (p : ℝ) / (Real.log (T_j ℓ T) * Real.sqrt (p : ℝ))))
            = (120 * K_z) * (Real.log (p : ℝ) / Real.log (T_j ℓ T)) * (Real.log (p : ℝ) / Real.sqrt (p : ℝ) ^ 2) := by ring
          _ = (120 * K_z) * (Real.log (p : ℝ) / Real.log (T_j ℓ T)) * (Real.log (p : ℝ) / (p : ℝ)) := by rw [hsq]
      rw [heq] at hm
      have hdiv1 : Real.log (p : ℝ) / Real.log (T_j ℓ T) ≤ 1 := (div_le_one hlogTℓ_pos).mpr (Real.log_le_log hp_pos hpTℓ)
      exact hm.trans (by
        have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdiv1 (by positivity : 0 ≤ 120 * K_z))
          (div_nonneg hlp_nn hp_pos.le)
        rwa [mul_one] at this)
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [← Finset.mul_sum]
    exact (mul_le_mul_of_nonneg_left hsum_log (by positivity)).trans_eq (by ring)

/-! ## 2. General-`κ_target` Tilted MGF & Grid-Point Bridge (`private`) -/

private lemma opt_seam_a_exp_slack_le {C₁ z W w₀ κ_target : ℝ}
    (hC₁ : 0 < C₁) (hz : 0 < z) (hW : 0 ≤ W) (hκ : 0 ≤ κ_target) (hw₀ : 0 < w₀)
    (hslack : 8 * κ_target * C₁ * W * z ^ 2 + 16 * C₁ ^ 2 * z ^ 4 ≤ w₀ ^ 2) :
    let μ := w₀ / (2 * C₁ * z ^ 2);
    -μ * w₀ + C₁ * z ^ 2 * (μ + μ ^ 2) ≤ -κ_target * W := by
  intro μ
  have hD_pos : 0 < C₁ * z ^ 2 := by positivity
  have hw0_ge : 4 * C₁ * z ^ 2 ≤ w₀ := by
    have hsq : (4 * C₁ * z ^ 2) ^ 2 ≤ w₀ ^ 2 := by
      have : (4 * C₁ * z ^ 2) ^ 2 = 16 * C₁ ^ 2 * z ^ 4 := by ring
      have hnn : 0 ≤ 8 * κ_target * C₁ * W * z ^ 2 := by positivity
      linarith only [this, hnn, hslack]
    nlinarith only [hsq, hw₀, hD_pos]
  have hid : -μ * w₀ + C₁ * z ^ 2 * (μ + μ ^ 2) = -(w₀ ^ 2 - 2 * C₁ * z ^ 2 * w₀) / (4 * C₁ * z ^ 2) := by
    dsimp only [μ]; field_simp [hC₁.ne', hz.ne']; ring
  rw [hid, div_le_iff₀ (by positivity : 0 < 4 * C₁ * z ^ 2)]
  nlinarith only [hw0_ge, hw₀, hD_pos, hslack]

lemma S_ell_x_sub_S_ell_j_shifted_eq {T δ δ₁ x : ℝ} {ℓ j : ℕ}
    (hT : 1 ≤ T) (hL2 : 0 < L_2 T) (hℓj : ℓ ≤ j) (hTℓ_le_x : T_j ℓ T ≤ x) (t : ℝ) :
    S_ell_x ℓ x T δ₁ t - S_ell_j ℓ j T δ t =
      primeBlockSum (primeSet (T_j ℓ T)) (fun p => v_x x δ₁ p - v_x (T_j j T) δ p)
        (fun p => w_x x δ₁ p - w_x (T_j j T) δ p) t := by
  have hT_pos : 0 < T := by linarith
  unfold S_ell_j
  rw [S_ell_x_eq_primeBlockSum (T_j_pos ℓ hT_pos).le hTℓ_le_x t,
    S_ell_x_eq_primeBlockSum (T_j_pos ℓ hT_pos).le (T_j_mono hℓj hT hL2) t]
  unfold primeBlockSum
  rw [← Complex.sub_re, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun p _ => ?_
  ring

lemma opt_seam_a_Z_all_tilted_le {M m j : ℕ} {c B C0 κ_target T δ δ₁ u x W w₀ μ μ_s : ℝ}
    (hc : 0 < c) (hB : 1 ≤ B) (hC0 : 1 ≤ C0) (hκ : 10 ≤ κ_target) (hmj : m + 1 ≤ j)
    (hT : 1 < T) (hL2_26 : (10 ^ 26 : ℝ) ≤ L_2 T) (hL2_31 : (L_2 T) ^ (31 : ℕ) ≤ L_T T)
    (hT1_e6 : Real.exp 6 ≤ T_j 1 T)
    (hL3_small : 100 + 30 * L_3 T + Real.log (1000 * (1 + |Real.log (1 / c)|) * L_3 T) ≤ (1 / 2 : ℝ) * L_2 T)
    (hδ_lb : c / L_T T ≤ δ) (hδ_le : δ ≤ δ₁) (hshift_sm : (δ₁ - δ) * Real.log (T_j (m + 1) T) ≤ 1)
    (hβm_le : β_j (m + 1) T ≤ 1 / 100) (hTℓ_le_sqrtx : T_j (m + 1) T ≤ Real.sqrt x)
    (hσ_pos : 0 < sigma_sq_ell_j (m + 1) j T δ)
    (hlam_le : |u / sigma_sq_ell_j (m + 1) j T δ| ≤ 16 * (B + C0 + 10))
    (hW_pos : 0 < W) (hw₀_pos : 0 < w₀)
    (hμ_eq : μ = w₀ / (2 * (4 * C1_seamA c B C0) * (z_bfh (m + 1) T) ^ 2))
    (hμs_abs : |μ_s| = μ)
    (hslack : 8 * κ_target * (4 * C1_seamA c B C0) * W * (z_bfh (m + 1) T) ^ 2 +
      16 * (4 * C1_seamA c B C0) ^ 2 * (z_bfh (m + 1) T) ^ 4 ≤ w₀ ^ 2)
    (hSi : ∀ i : Fin (m + 1), S_block (i.1 + 1) T ⊆ primesUpTo M)
    (hsmall : ∀ p ∈ primeSet (T_j (m + 1) T),
      |μ_s| * (‖v_x x δ₁ p - v_x (T_j j T) δ p‖ + ‖w_x x δ₁ p - w_x (T_j j T) δ p‖) ≤ 1 / 2) :
    let lam := u / sigma_sq_ell_j (m + 1) j T δ
    let v_F : ℕ → ℂ := fun p => v_x x δ₁ p - v_x (T_j j T) δ p
    let w_F : ℕ → ℂ := fun p => w_x x δ₁ p - w_x (T_j j T) δ p
    let Ŷ : Fin (m + 1) → SteinhausSpace M → ℝ := fun i =>
      steinhausPrimeBlockSum M (S_block (i.1 + 1) T) (hSi i) (v_x (T_j j T) δ) (w_x (T_j j T) δ)
    let F_hat : Fin (m + 1) → SteinhausSpace M → ℝ := fun i =>
      steinhausPrimeBlockSum M (S_block (i.1 + 1) T) (hSi i) v_F w_F
    Real.exp (-μ * w₀ + 2) * (Real.exp (-lam * u) *
        (∫ ω : SteinhausSpace M, Real.exp (lam * (∑ i : Fin (m + 1), Ŷ i ω) +
          μ_s * (∑ i : Fin (m + 1), F_hat i ω)) ∂(steinhausMeasure M))) ≤
      Real.exp (300 * (16 * (B + C0 + 10)) ^ 3 + 2) *
        Real.exp (-(u ^ 2 / (2 * sigma_sq_ell_j (m + 1) j T δ)) - κ_target * W) := by
  intro lam v_F w_F Ŷ F_hat
  have hL2_100 : (100 : ℝ) ≤ L_2 T := le_trans (by norm_num) hL2_26
  have hL2_pos : 0 < L_2 T := by linarith
  have hT1_ge2 : 2 ≤ T_j 1 T := le_trans (by linarith [Real.add_one_le_exp (6 : ℝ)]) hT1_e6
  have hdisj : ∀ i₁ i₂ : Fin (m + 1), i₁ ≠ i₂ → Disjoint (S_block (i₁.1 + 1) T) (S_block (i₂.1 + 1) T) :=
    fun i₁ i₂ hne => S_block_pairwise_disjoint hT.le hL2_pos (by omega) (by omega)
      (fun h => hne (Fin.ext (by omega)))
  have hfact := steinhaus_multiblock_tilt_prod_Z (fun i : Fin (m + 1) => S_block (i.1 + 1) T) hSi hdisj
    (v_x (T_j j T) δ) (w_x (T_j j T) δ) v_F w_F lam μ_s
  have h4_all : ∀ p ∈ primeSet (T_j (m + 1) T), ‖v_x (T_j j T) δ p‖ + ‖w_x (T_j j T) δ p‖ ≤ 4 :=
    fun _ hp => prime_block_norm_le_four hc (by omega) hmj hT (le_trans (by norm_num) hL2_26) hL2_31 hL3_small hδ_lb hp
  have hunion : (Finset.univ : Finset (Fin (m + 1))).biUnion (fun i => S_block (i.1 + 1) T) ⊆
      primeSet (T_j (m + 1) T) := fun p hp => by
    obtain ⟨i, _, hpi⟩ := Finset.mem_biUnion.mp hp
    exact primeSet_mono (T_j_mono (by have := i.isLt; omega) hT.le hL2_pos) (S_block_subset_primeSet (by omega) T hpi)
  have hblk : ∀ i : Fin (m + 1),
      ∫ ω : SteinhausSpace M, Real.exp (lam * Ŷ i ω + μ_s * F_hat i ω) ∂(steinhausMeasure M) ≤
        Real.exp ((lam ^ 2 / 2) * blockVar (S_block (i.1 + 1) T) (v_x (T_j j T) δ) (w_x (T_j j T) δ) +
          |lam| ^ 3 * ∑ p ∈ S_block (i.1 + 1) T, (‖v_x (T_j j T) δ p‖ + ‖w_x (T_j j T) δ p‖) ^ 3 +
          |μ_s| * |lam| * Real.exp (4 * |lam|) *
            ∑ p ∈ S_block (i.1 + 1) T, (‖v_x (T_j j T) δ p‖ + ‖w_x (T_j j T) δ p‖) * (‖v_F p‖ + ‖w_F p‖) +
          μ_s ^ 2 * ∑ p ∈ S_block (i.1 + 1) T, (‖v_F p‖ + ‖w_F p‖) ^ 2) := fun i =>
    seam_a_joint_cumulant_le (S_block (i.1 + 1) T) (hSi i) (v_x (T_j j T) δ) (w_x (T_j j T) δ) v_F w_F lam μ_s
      (fun p hp => h4_all p (hunion (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hp⟩)))
      (fun p hp => hsmall p (hunion (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hp⟩)))
  have hvar_sum : ∑ i : Fin (m + 1), blockVar (S_block (i.1 + 1) T) (v_x (T_j j T) δ) (w_x (T_j j T) δ) =
      sigma_sq_ell_j (m + 1) j T δ := by
    rw [sigma_sq_ell_j_eq_sum (by omega : 1 ≤ m + 1) hT.le hL2_pos hT1_ge2]
    refine Finset.sum_bij (fun i _ => i.1 + 1)
      (fun i _ => Finset.mem_Icc.mpr ⟨by omega, by have := i.isLt; omega⟩)
      (fun _ _ _ _ heq => Fin.ext (by omega))
      (fun i hi => by rw [Finset.mem_Icc] at hi; exact ⟨⟨i - 1, by omega⟩, Finset.mem_univ _, by dsimp only; omega⟩)
      (fun _ _ => rfl)
  have hcube_sum : ∑ i : Fin (m + 1), ∑ p ∈ S_block (i.1 + 1) T,
      (‖v_x (T_j j T) δ p‖ + ‖w_x (T_j j T) δ p‖) ^ 3 ≤ 300 := by
    rw [← Finset.sum_biUnion (fun i₁ _ i₂ _ hne => hdisj i₁ i₂ hne)]
    exact (Finset.sum_le_sum_of_subset_of_nonneg hunion fun _ _ _ => by positivity).trans
      (sum_primeBlock_cube_le hc (by omega : 1 ≤ m + 1) hmj hT (le_trans (by norm_num) hL2_26) hL2_31 hL3_small hδ_lb)
  have hF_sums := opt_seam_a_F_sums_le hc (by omega : 1 ≤ m + 1) hmj hT hL2_pos hT1_e6
    (hβm_le.trans (by norm_num)) hδ_lb hδ_le hshift_sm hTℓ_le_sqrtx
  set K_z : ℝ := 1 + |Real.log (1 / c)| + z_bfh (m + 1) T
  have hcross_sum : ∑ i : Fin (m + 1), ∑ p ∈ S_block (i.1 + 1) T,
      (‖v_x (T_j j T) δ p‖ + ‖w_x (T_j j T) δ p‖) * (‖v_F p‖ + ‖w_F p‖) ≤ 6800 * K_z ^ 2 := by
    rw [← Finset.sum_biUnion (fun i₁ _ i₂ _ hne => hdisj i₁ i₂ hne)]
    exact (Finset.sum_le_sum_of_subset_of_nonneg hunion fun _ _ _ => by positivity).trans hF_sums.2.1
  have hsq_sum : ∑ i : Fin (m + 1), ∑ p ∈ S_block (i.1 + 1) T, (‖v_F p‖ + ‖w_F p‖) ^ 2 ≤ 28800 * K_z ^ 2 := by
    rw [← Finset.sum_biUnion (fun i₁ _ i₂ _ hne => hdisj i₁ i₂ hne)]
    exact (Finset.sum_le_sum_of_subset_of_nonneg hunion fun _ _ _ => by positivity).trans hF_sums.1
  have hz_ge1 : 1 ≤ z_bfh (m + 1) T := by
    unfold z_bfh; rw [one_div, Real.log_inv]
    have h1 : Real.log (β_j (m + 1) T) ≤ -Real.log 100 := by
      have := Real.log_le_log (β_j_pos _ hL2_pos) hβm_le
      rwa [one_div, Real.log_inv] at this
    have h3 : 1 ≤ Real.log 100 := by
      rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
    linarith
  have hKz2 : K_z ^ 2 ≤ (2 + |Real.log (1 / c)|) ^ 2 * (z_bfh (m + 1) T) ^ 2 := by
    rw [← mul_pow]; refine pow_le_pow_left₀ (by positivity) ?_ 2
    dsimp only [K_z]; nlinarith [abs_nonneg (Real.log (1 / c))]
  have hμ_nn : 0 ≤ μ := by rw [← hμs_abs]; exact abs_nonneg μ_s
  have hμ_sq : μ_s ^ 2 = μ ^ 2 := by rw [← sq_abs μ_s, hμs_abs]
  have hZ_le : ∫ ω : SteinhausSpace M, Real.exp (lam * (∑ i : Fin (m + 1), Ŷ i ω) +
        μ_s * (∑ i : Fin (m + 1), F_hat i ω)) ∂(steinhausMeasure M) ≤
      Real.exp ((lam ^ 2 / 2) * sigma_sq_ell_j (m + 1) j T δ +
        300 * (16 * (B + C0 + 10)) ^ 3 +
        (4 * C1_seamA c B C0) * (z_bfh (m + 1) T) ^ 2 * (μ + μ ^ 2)) := by
    rw [← hfact]
    refine (Finset.prod_le_prod₀ (fun _ _ => MeasureTheory.integral_nonneg fun _ => (Real.exp_pos _).le)
      fun i _ => hblk i).trans ?_
    rw [← Real.exp_sum, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, hvar_sum]
    refine Real.exp_le_exp.mpr ?_
    have ht_cube : |lam| ^ 3 * ∑ i : Fin (m + 1), ∑ p ∈ S_block (i.1 + 1) T,
          (‖v_x (T_j j T) δ p‖ + ‖w_x (T_j j T) δ p‖) ^ 3 ≤ 300 * (16 * (B + C0 + 10)) ^ 3 := by
      have h1 := mul_le_mul_of_nonneg_left hcube_sum (pow_nonneg (abs_nonneg lam) 3)
      have h2 := pow_le_pow_left₀ (abs_nonneg lam) hlam_le 3
      linarith
    have hAB_fac : |lam| * Real.exp (4 * |lam|) ≤ 1 + 16 * (B + C0 + 10) * Real.exp (4 * (16 * (B + C0 + 10))) := by
      have he_le : Real.exp (4 * |lam|) ≤ Real.exp (4 * (16 * (B + C0 + 10))) :=
        Real.exp_le_exp.mpr (by linarith only [hlam_le])
      have := mul_le_mul hlam_le he_le (Real.exp_pos _).le (by linarith only [hB, hC0])
      linarith only [this]
    have ht_cross : |μ_s| * |lam| * Real.exp (4 * |lam|) *
          (∑ i : Fin (m + 1), ∑ p ∈ S_block (i.1 + 1) T,
            (‖v_x (T_j j T) δ p‖ + ‖w_x (T_j j T) δ p‖) * (‖v_F p‖ + ‖w_F p‖)) ≤
        (4 * C1_seamA c B C0) * (z_bfh (m + 1) T) ^ 2 * μ := by
      rw [hμs_abs]
      have h1 := mul_le_mul_of_nonneg_left (hcross_sum.trans (mul_le_mul_of_nonneg_left hKz2 (by norm_num)))
        (show 0 ≤ μ * |lam| * Real.exp (4 * |lam|) by positivity)
      have h3 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hAB_fac hμ_nn)
        (show 0 ≤ 6800 * ((2 + |Real.log (1 / c)|) ^ 2 * (z_bfh (m + 1) T) ^ 2) by positivity)
      unfold C1_seamA
      have hnn : 0 ≤ μ * (1 + 16 * (B + C0 + 10) * Real.exp (4 * (16 * (B + C0 + 10)))) *
          ((2 + |Real.log (1 / c)|) ^ 2 * (z_bfh (m + 1) T) ^ 2) := by positivity
      linarith only [h1, h3, hnn,
        show μ * |lam| * Real.exp (4 * |lam|) * (6800 * ((2 + |Real.log (1 / c)|) ^ 2 * (z_bfh (m + 1) T) ^ 2)) =
          μ * (|lam| * Real.exp (4 * |lam|)) * (6800 * ((2 + |Real.log (1 / c)|) ^ 2 * (z_bfh (m + 1) T) ^ 2)) by ring,
        show 4 * (10000 * (2 + |Real.log (1 / c)|) ^ 2 * (1 + 16 * (B + C0 + 10) * Real.exp (4 * (16 * (B + C0 + 10))))) *
            (z_bfh (m + 1) T) ^ 2 * μ =
          40000 * (μ * (1 + 16 * (B + C0 + 10) * Real.exp (4 * (16 * (B + C0 + 10)))) *
            ((2 + |Real.log (1 / c)|) ^ 2 * (z_bfh (m + 1) T) ^ 2)) by ring,
        show μ * (1 + 16 * (B + C0 + 10) * Real.exp (4 * (16 * (B + C0 + 10)))) *
            (6800 * ((2 + |Real.log (1 / c)|) ^ 2 * (z_bfh (m + 1) T) ^ 2)) =
          6800 * (μ * (1 + 16 * (B + C0 + 10) * Real.exp (4 * (16 * (B + C0 + 10)))) *
            ((2 + |Real.log (1 / c)|) ^ 2 * (z_bfh (m + 1) T) ^ 2)) by ring]
    have ht_sq : μ_s ^ 2 * (∑ i : Fin (m + 1), ∑ p ∈ S_block (i.1 + 1) T, (‖v_F p‖ + ‖w_F p‖) ^ 2) ≤
        (4 * C1_seamA c B C0) * (z_bfh (m + 1) T) ^ 2 * μ ^ 2 := by
      rw [hμ_sq]
      have h1 := mul_le_mul_of_nonneg_left (hsq_sum.trans (mul_le_mul_of_nonneg_left hKz2 (by norm_num))) (sq_nonneg μ)
      unfold C1_seamA
      have h2 : (1 : ℝ) ≤ 1 + 16 * (B + C0 + 10) * Real.exp (4 * (16 * (B + C0 + 10))) := by
        have : 0 ≤ 16 * (B + C0 + 10) * Real.exp (4 * (16 * (B + C0 + 10))) := by positivity
        linarith only [this]
      have hnn : 0 ≤ μ ^ 2 * ((2 + |Real.log (1 / c)|) ^ 2 * (z_bfh (m + 1) T) ^ 2) := by positivity
      have hm := mul_le_mul_of_nonneg_right (show 28800 ≤ 40000 * (1 + 16 * (B + C0 + 10) * Real.exp (4 * (16 * (B + C0 + 10)))) by linarith only [h2]) hnn
      linarith only [h1, hm,
        show μ ^ 2 * (28800 * ((2 + |Real.log (1 / c)|) ^ 2 * (z_bfh (m + 1) T) ^ 2)) =
          28800 * (μ ^ 2 * ((2 + |Real.log (1 / c)|) ^ 2 * (z_bfh (m + 1) T) ^ 2)) by ring,
        show 4 * (10000 * (2 + |Real.log (1 / c)|) ^ 2 * (1 + 16 * (B + C0 + 10) * Real.exp (4 * (16 * (B + C0 + 10))))) *
            (z_bfh (m + 1) T) ^ 2 * μ ^ 2 =
          40000 * (1 + 16 * (B + C0 + 10) * Real.exp (4 * (16 * (B + C0 + 10)))) *
            (μ ^ 2 * ((2 + |Real.log (1 / c)|) ^ 2 * (z_bfh (m + 1) T) ^ 2)) by ring]
    linarith only [ht_cube, ht_cross, ht_sq,
      mul_add ((4 * C1_seamA c B C0) * (z_bfh (m + 1) T) ^ 2) μ (μ ^ 2)]
  have h1 := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hZ_le (Real.exp_pos (-lam * u)).le) (Real.exp_pos (-μ * w₀ + 2)).le
  rw [← Real.exp_add, ← Real.exp_add] at h1
  rw [← Real.exp_add]
  refine h1.trans (Real.exp_le_exp.mpr ?_)
  have hlam_eq : -lam * u + (lam ^ 2 / 2) * sigma_sq_ell_j (m + 1) j T δ =
      -(u ^ 2 / (2 * sigma_sq_ell_j (m + 1) j T δ)) := by
    dsimp only [lam]; field_simp [hσ_pos.ne']; ring
  have hC1_pos : 0 < 4 * C1_seamA c B C0 := by linarith only [C1_seamA_ge_10000 (c := c) hB hC0]
  have hslack_bd := opt_seam_a_exp_slack_le hC1_pos (by linarith only [hz_ge1]) hW_pos.le (by linarith only [hκ]) hw₀_pos hslack
  rw [← hμ_eq] at hslack_bd
  linarith only [hlam_eq, hslack_bd]


/-! ## 3. Concrete Non-Vacuity Witness -/

/-- Concrete non-vacuity witness for `OptLambdaSeamACumulant`:
`one_sub_rpow_neg_le_mul_log` at `p = 2, d = 1` gives `1 - 2^{-1} ≤ log 2`. -/
example : (1 : ℝ) - (2 : ℝ) ^ (-(1 : ℝ)) ≤ 1 * Real.log 2 :=
  (one_sub_rpow_neg_le_mul_log (by norm_num) zero_le_one).2

end

end MultiscaleBulk.OptB2Closure
