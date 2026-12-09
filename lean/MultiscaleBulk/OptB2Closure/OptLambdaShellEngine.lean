/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import MultiscaleBulk.OptB2Closure.OptLambdaBFHMajorant
import MicroWindow.SeamC.BFHWeightBounds
import MicroWindow

/-!
# Paper B2-5 v2.0.0 — Shared Optimal-`λ_*` Main-Term Gap & Homogeneous BFM Shell Engine

100% pure-Mathlib (`Bucket B = 0`, zero `sorry`, standard axioms only) shared core consumed by
Range 4 (`OptLambdaExtremeTail`), Seam (b) (`OptLambdaSeamAB`), and Seam (c) (`OptLambdaSeamC`):

1. `opt_lambda_shell_markov_base_le`: general homogeneous `BFM` shell decay (`m^8 e^{-m}` +
   `M ≤ (r + 1)(M - r)`) yielding `((q_r * σ_r² / lam_r²)^q_r) ≤ (1 / M) * exp(-κ_H W - κ_H W / (2 log W))`
   for arbitrary `K_sig ≥ 900` and `κ_H ≥ 2`.
2. `opt_lambda_dyadic_sigma_le`: unified dyadic variance bound handling BOTH `y_j ≥ e^4` (via
   `sigma_r_sq_le`) and `y_j < e^4` (`y_{j+1} ≤ 3000`).
3. `opt_lambda_main_gap_le`: deterministic optimal-`λ_*` gap
   `W_delta (alpha0 T) ρ₀.im ≤ (P_x x δ₁ + Q_sq_x x δ₁).re + W - 2 w` + `Z_lam(δ₁ log x) ≤ 2 M`.
4. `P_x_split_dyadic`: exact dyadic prime-block decomposition (prime-square splits live in
   `OptLambdaExtremeBlocks.Q_sq_split_at_Vsq` and `OptLambdaSeamCBlocks.Q_sq_x_split_x0`).
-/

set_option autoImplicit false

open scoped BigOperators ArithmeticFunction Classical
open Complex Real Finset MeasureTheory Set Filter
open HardGapBarrier1
open MultiscaleBulk.Bulk
open MicroWindow.SeamC
  (W_delta Z_lam Z_lam_nonneg P_x Q_sq_x c_prime c_primeSq b_delta
   primeSet primeIoc primeSet_prime primeIoc_prime
   sigma_r_sq_le abs_b_delta_prime_add_one_le)

namespace MultiscaleBulk.OptB2Closure

noncomputable section

/-! ## 1. Homogeneous `BFM` Shell Decay (`Range 4`, `Seam (b)`, `Seam (c)`) -/

private lemma m_pow8_mul_exp_neg_le {m : ℝ} (hm : 0 < m) :
    m ^ 8 * Real.exp (-m) ≤ (8 : ℝ) ^ 8 * Real.exp (-8) := by
  have h1 : Real.log (m / 8) ≤ m / 8 - 1 := Real.log_le_sub_one_of_pos (by positivity)
  rw [Real.log_div hm.ne' (by norm_num)] at h1
  have h2 : 8 * Real.log m - m ≤ 8 * Real.log 8 - 8 := by linarith
  have h3 := Real.exp_le_exp.mpr h2
  rw [show 8 * Real.log m - m = ((8 : ℕ) : ℝ) * Real.log m + (-m) by push_cast; ring,
    show 8 * Real.log 8 - 8 = ((8 : ℕ) : ℝ) * Real.log 8 + (-8) by push_cast; ring,
    Real.exp_add, Real.exp_add, Real.exp_nat_mul, Real.exp_nat_mul,
    Real.exp_log hm, Real.exp_log (by norm_num : (0 : ℝ) < 8)] at h3
  exact h3

set_option maxHeartbeats 400000 in
/-- **Shared Homogeneous `BFM` Shell Decay (`Range 4`, `Seam (b)`, `Seam (c)`):**
For any `κ_H ≥ 2`, `K_sig ≥ 900`, `W > 0`, `M = ⌊log W⌋₊` with `exp(10^6 * κ_H * K_sig) ≤ M`,
`a_len ∈ [1/2, 1]` with `(1 - a_len) * κ_H * W ≤ κ_H`, `1 ≤ r < M`, `m = M - r`,
`q_r = ⌊a_len * κ_H * W / (r + 1)⌋₊`, `w = W * Real.log M / (16 * M)`, `lam_r = w / (4 * m²)`,
and variance `σ_r² ≤ K_sig * m² / (r + 1)`:
`((q_r : ℝ) * σ_r² / lam_r²) ^ q_r ≤ (1 / M) * Real.exp (-κ_H * W - κ_H * W / (2 * Real.log W))`. -/
lemma opt_lambda_shell_markov_base_le {κ_H K_sig W a_len σ_sq : ℝ} {M r : ℕ}
    (hκ : 2 ≤ κ_H) (hKsig : 900 ≤ K_sig) (hW_pos : 0 < W)
    (ha_lo : 1 / 2 ≤ a_len) (ha_hi : a_len ≤ 1)
    (hM_eq : M = ⌊Real.log W⌋₊)
    (hM_big : Real.exp (10 ^ 6 * κ_H * K_sig) ≤ (M : ℝ))
    (ha_W : (1 - a_len) * κ_H * W ≤ κ_H)
    (hr1 : 1 ≤ r) (hrM : r < M)
    (hσ_nn : 0 ≤ σ_sq) (hσ_le : σ_sq ≤ K_sig * (((M - r : ℕ) : ℝ) ^ 2) / ((r + 1 : ℕ) : ℝ)) :
    let q_r : ℕ := ⌊a_len * κ_H * W / ((r + 1 : ℕ) : ℝ)⌋₊
    let w : ℝ := W * Real.log (M : ℝ) / (16 * (M : ℝ))
    let lam_r : ℝ := w / (4 * (((M - r : ℕ) : ℝ) ^ 2))
    1 ≤ q_r ∧
    ((q_r : ℝ) * σ_sq / lam_r ^ 2) ^ q_r ≤
      (1 / (M : ℝ)) * Real.exp (-κ_H * W - κ_H * W / (2 * Real.log W)) := by
  intro q_r w lam_r
  have hκ_pos : 0 < κ_H := by linarith
  have hKsig_pos : 0 < K_sig := by linarith
  have hlogM_ge : 10 ^ 6 * κ_H * K_sig ≤ Real.log (M : ℝ) := by
    rw [← Real.log_exp (10 ^ 6 * κ_H * K_sig)]; exact Real.log_le_log (Real.exp_pos _) hM_big
  have hM_ge100 : (100 : ℝ) ≤ (M : ℝ) := by
    have h1 : (100 : ℝ) ≤ 10 ^ 6 * κ_H * K_sig := by nlinarith
    linarith [Real.add_one_le_exp (10 ^ 6 * κ_H * K_sig), hM_big]
  have hM_pos : (0 : ℝ) < (M : ℝ) := by linarith
  have hlogM_pos : 0 < Real.log (M : ℝ) := by nlinarith
  have hlogW_geM : (M : ℝ) ≤ Real.log W := by
    rw [hM_eq]
    refine Nat.floor_le ?_
    by_contra hneg; push Not at hneg
    have hM0 : M = 0 := by rw [hM_eq]; exact Nat.floor_eq_zero.mpr (by linarith)
    rw [hM0] at hM_ge100; norm_num at hM_ge100
  have hW_ge_expM : Real.exp (M : ℝ) ≤ W := by
    rw [← Real.exp_log hW_pos]; exact Real.exp_le_exp.mpr hlogW_geM
  have hlogW_pos : 0 < Real.log W := by linarith
  have hW_ge_M3 : 1000 * (M : ℝ) ^ 3 ≤ W := by
    have hs := Real.sum_le_exp_of_nonneg hM_pos.le 5
    simp [Finset.sum_range_succ, Nat.factorial] at hs
    have hM4 : 1000 * (M : ℝ) ^ 3 ≤ (M : ℝ) ^ 4 / 24 := by
      have hM24k : (24000 : ℝ) ≤ (M : ℝ) := by
        have h1 : (24000 : ℝ) ≤ 10 ^ 6 * κ_H * K_sig := by nlinarith
        linarith [Real.add_one_le_exp (10 ^ 6 * κ_H * K_sig), hM_big]
      nlinarith [pow_nonneg hM_pos.le 3, show (M : ℝ) ^ 4 = (M : ℝ) * (M : ℝ) ^ 3 by ring]
    nlinarith [hs, hW_ge_expM, hM4, pow_nonneg hM_pos.le 2, pow_nonneg hM_pos.le 3]
  have hr1_pos : (0 : ℝ) < ((r + 1 : ℕ) : ℝ) := by positivity
  have hr1_leM : ((r + 1 : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast (by omega : r + 1 ≤ M)
  set m : ℕ := M - r
  have hm1 : 1 ≤ m := by dsimp only [m]; omega
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
  have hqr_ge_WM : κ_H * W / (3 * (M : ℝ)) ≤ (q_r : ℝ) := by
    have hfl : a_len * κ_H * W / ((r + 1 : ℕ) : ℝ) - 1 < (q_r : ℝ) := Nat.sub_one_lt_floor _
    have h1 : κ_H * W / (2 * (M : ℝ)) ≤ a_len * κ_H * W / ((r + 1 : ℕ) : ℝ) := by
      calc κ_H * W / (2 * (M : ℝ)) = ((1 / 2 : ℝ) * (κ_H * W)) / (M : ℝ) := by ring
        _ ≤ (a_len * κ_H * W) / (M : ℝ) :=
            div_le_div_of_nonneg_right (by nlinarith [mul_pos hκ_pos hW_pos]) hM_pos.le
        _ ≤ (a_len * κ_H * W) / ((r + 1 : ℕ) : ℝ) := div_le_div_of_nonneg_left (by positivity) hr1_pos hr1_leM
    have hM6 : 6 * (M : ℝ) ≤ 1000 * (M : ℝ) ^ 3 := by
      have hsq : (1 : ℝ) ≤ (M : ℝ) ^ 2 := by nlinarith only [hM_ge100]
      nlinarith only [hM_pos, hsq, show (M : ℝ) ^ 3 = (M : ℝ) * (M : ℝ) ^ 2 by ring]
    have h2 : 1 ≤ κ_H * W / (6 * (M : ℝ)) := by
      rw [one_le_div (by positivity)]; nlinarith only [hM6, hW_ge_M3, hκ, hM_pos]
    linarith [hfl, h1, h2, show κ_H * W / (2 * (M : ℝ)) - κ_H * W / (6 * (M : ℝ)) = κ_H * W / (3 * (M : ℝ)) by ring]
  have hqr_ge1 : 1 ≤ q_r := by
    have h1 : (1 : ℝ) ≤ (q_r : ℝ) := by
      have hM3 : 3 * (M : ℝ) ≤ 1000 * (M : ℝ) ^ 3 := by
        have hsq : (1 : ℝ) ≤ (M : ℝ) ^ 2 := by nlinarith only [hM_ge100]
        nlinarith only [hM_pos, hsq, show (M : ℝ) ^ 3 = (M : ℝ) * (M : ℝ) ^ 2 by ring]
      have : (1 : ℝ) ≤ κ_H * W / (3 * (M : ℝ)) := by
        rw [one_le_div (by positivity)]; nlinarith only [hM3, hW_ge_M3, hκ, hM_pos]
      linarith only [this, hqr_ge_WM]
    exact_mod_cast h1
  have hqr_le : (q_r : ℝ) ≤ κ_H * W / ((r + 1 : ℕ) : ℝ) :=
    (Nat.floor_le (by positivity)).trans (div_le_div_of_nonneg_right (by nlinarith [mul_pos hκ_pos hW_pos]) hr1_pos.le)
  have hw_pos : 0 < w := div_pos (mul_pos hW_pos hlogM_pos) (by positivity)
  have hlamr_pos : 0 < lam_r := div_pos hw_pos (by positivity)
  have hbase_le : (q_r : ℝ) * σ_sq / lam_r ^ 2 ≤ Real.exp (-(((r + 1 : ℕ) : ℝ) + 5)) := by
    have hnum_le : (q_r : ℝ) * σ_sq ≤ K_sig * κ_H * W * (m : ℝ) ^ 2 / ((r + 1 : ℕ) : ℝ) ^ 2 := by
      have h1 := mul_le_mul hqr_le hσ_le hσ_nn (by positivity)
      calc (q_r : ℝ) * σ_sq ≤ (κ_H * W / ((r + 1 : ℕ) : ℝ)) * (K_sig * (m : ℝ) ^ 2 / ((r + 1 : ℕ) : ℝ)) := h1
        _ = K_sig * κ_H * W * (m : ℝ) ^ 2 / ((r + 1 : ℕ) : ℝ) ^ 2 := by ring
    have hdiv_eq : (K_sig * κ_H * W * (m : ℝ) ^ 2 / ((r + 1 : ℕ) : ℝ) ^ 2) / lam_r ^ 2 =
        (K_sig * 64 ^ 2 * κ_H / (Real.log (M : ℝ)) ^ 2) *
          (((M : ℝ) / ((r + 1 : ℕ) : ℝ)) ^ 2 * (m : ℝ) ^ 6 / W) := by
      dsimp only [lam_r, w]
      field_simp [hW_pos.ne', hlogM_pos.ne', hM_pos.ne', hr1_pos.ne', hm_pos.ne']
      ring
    have hM_div_r1 : (M : ℝ) / ((r + 1 : ℕ) : ℝ) ≤ (m : ℝ) := by
      have hrj := (MicroWindow.multiscale_h_min_and_rj_bound.2.2.2 r M hr1 hrM).2
      have hrj' : (M : ℝ) ≤ ((r + 1 : ℕ) : ℝ) * (m : ℝ) := by exact_mod_cast hrj
      rw [div_le_iff₀ hr1_pos]; linarith only [hrj']
    have hfrac_le : ((M : ℝ) / ((r + 1 : ℕ) : ℝ)) ^ 2 * (m : ℝ) ^ 6 / W ≤
        (m : ℝ) ^ 8 * Real.exp (-(m : ℝ)) * Real.exp (-(r : ℝ)) := by
      have hpow2 : ((M : ℝ) / ((r + 1 : ℕ) : ℝ)) ^ 2 ≤ (m : ℝ) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hM_div_r1 2
      have hnum : ((M : ℝ) / ((r + 1 : ℕ) : ℝ)) ^ 2 * (m : ℝ) ^ 6 ≤ (m : ℝ) ^ 8 := by
        have := mul_le_mul_of_nonneg_right hpow2 (pow_nonneg hm_pos.le 6)
        linarith [show (m : ℝ) ^ 2 * (m : ℝ) ^ 6 = (m : ℝ) ^ 8 by ring]
      have hW_inv : W⁻¹ ≤ Real.exp (-(M : ℝ)) := by
        rw [Real.exp_neg]; exact inv_anti₀ (Real.exp_pos _) hW_ge_expM
      have hM_add : Real.exp (-(M : ℝ)) = Real.exp (-(m : ℝ)) * Real.exp (-(r : ℝ)) := by
        rw [← Real.exp_add]; congr 1
        have hMr : (M : ℝ) = (m : ℝ) + (r : ℝ) := by dsimp only [m]; exact_mod_cast (Nat.sub_add_cancel hrM.le).symm
        linarith
      calc ((M : ℝ) / ((r + 1 : ℕ) : ℝ)) ^ 2 * (m : ℝ) ^ 6 / W
          = (((M : ℝ) / ((r + 1 : ℕ) : ℝ)) ^ 2 * (m : ℝ) ^ 6) * W⁻¹ := div_eq_mul_inv _ _
        _ ≤ (m : ℝ) ^ 8 * Real.exp (-(M : ℝ)) := mul_le_mul hnum hW_inv (inv_nonneg.mpr hW_pos.le) (by positivity)
        _ = (m : ℝ) ^ 8 * Real.exp (-(m : ℝ)) * Real.exp (-(r : ℝ)) := by rw [hM_add]; ring
    have h88 : (m : ℝ) ^ 8 * Real.exp (-(m : ℝ)) ≤ (8 : ℝ) ^ 8 * Real.exp (-8) := m_pow8_mul_exp_neg_le hm_pos
    have hconst : (K_sig * 64 ^ 2 * κ_H / (Real.log (M : ℝ)) ^ 2) * ((8 : ℝ) ^ 8 * Real.exp (-8)) ≤ Real.exp (-6) := by
      have hlogM_sq : (10 ^ 6 * κ_H * K_sig) ^ 2 ≤ (Real.log (M : ℝ)) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hlogM_ge 2
      have he2 : Real.exp (-8) = Real.exp (-2) * Real.exp (-6) := by rw [← Real.exp_add]; norm_num
      rw [he2]
      have hle_one : (K_sig * 64 ^ 2 * κ_H / (Real.log (M : ℝ)) ^ 2) * ((8 : ℝ) ^ 8 * Real.exp (-2)) ≤ 1 := by
        have he2_lt : Real.exp (-2) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
        have hnum1 : K_sig * 64 ^ 2 * κ_H * ((8 : ℝ) ^ 8 * Real.exp (-2)) ≤
            64 ^ 2 * (8 : ℝ) ^ 8 * (κ_H * K_sig) := by
          have := mul_le_mul_of_nonneg_left he2_lt (by positivity : (0 : ℝ) ≤ K_sig * 64 ^ 2 * κ_H * (8 : ℝ) ^ 8)
          linarith [show K_sig * 64 ^ 2 * κ_H * ((8 : ℝ) ^ 8 * Real.exp (-2)) =
            K_sig * 64 ^ 2 * κ_H * (8 : ℝ) ^ 8 * Real.exp (-2) by ring,
            show K_sig * 64 ^ 2 * κ_H * (8 : ℝ) ^ 8 * 1 = 64 ^ 2 * (8 : ℝ) ^ 8 * (κ_H * K_sig) by ring]
        rw [div_mul_eq_mul_div, div_le_one (sq_pos_of_pos hlogM_pos)]
        have hbig : 64 ^ 2 * (8 : ℝ) ^ 8 ≤ (10 ^ 6 : ℝ) ^ 2 * 1800 := by norm_num
        have hκK : (1800 : ℝ) ≤ κ_H * K_sig := by nlinarith
        have hnum2 : 64 ^ 2 * (8 : ℝ) ^ 8 * (κ_H * K_sig) ≤ (10 ^ 6 * κ_H * K_sig) ^ 2 := by
          have h1 := mul_le_mul_of_nonneg_right hbig (by positivity : 0 ≤ κ_H * K_sig)
          have h2 : (10 ^ 6 : ℝ) ^ 2 * 1800 * (κ_H * K_sig) ≤ (10 ^ 6 : ℝ) ^ 2 * (κ_H * K_sig) * (κ_H * K_sig) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hκK (by positivity)) (by positivity)
          linarith [show (10 ^ 6 * κ_H * K_sig) ^ 2 = (10 ^ 6 : ℝ) ^ 2 * (κ_H * K_sig) * (κ_H * K_sig) by ring]
        linarith
      calc (K_sig * 64 ^ 2 * κ_H / (Real.log (M : ℝ)) ^ 2) * ((8 : ℝ) ^ 8 * (Real.exp (-2) * Real.exp (-6)))
          = ((K_sig * 64 ^ 2 * κ_H / (Real.log (M : ℝ)) ^ 2) * ((8 : ℝ) ^ 8 * Real.exp (-2))) * Real.exp (-6) := by ring
        _ ≤ 1 * Real.exp (-6) := mul_le_mul_of_nonneg_right hle_one (Real.exp_pos _).le
        _ = Real.exp (-6) := one_mul _
    calc (q_r : ℝ) * σ_sq / lam_r ^ 2
        ≤ (K_sig * κ_H * W * (m : ℝ) ^ 2 / ((r + 1 : ℕ) : ℝ) ^ 2) / lam_r ^ 2 :=
          div_le_div_of_nonneg_right hnum_le (sq_nonneg _)
      _ = (K_sig * 64 ^ 2 * κ_H / (Real.log (M : ℝ)) ^ 2) *
            (((M : ℝ) / ((r + 1 : ℕ) : ℝ)) ^ 2 * (m : ℝ) ^ 6 / W) := hdiv_eq
      _ ≤ (K_sig * 64 ^ 2 * κ_H / (Real.log (M : ℝ)) ^ 2) *
            ((8 : ℝ) ^ 8 * Real.exp (-8) * Real.exp (-(r : ℝ))) :=
          mul_le_mul_of_nonneg_left (hfrac_le.trans (mul_le_mul_of_nonneg_right h88 (Real.exp_pos _).le)) (by positivity)
      _ = ((K_sig * 64 ^ 2 * κ_H / (Real.log (M : ℝ)) ^ 2) * ((8 : ℝ) ^ 8 * Real.exp (-8))) * Real.exp (-(r : ℝ)) := by ring
      _ ≤ Real.exp (-6) * Real.exp (-(r : ℝ)) := mul_le_mul_of_nonneg_right hconst (Real.exp_pos _).le
      _ = Real.exp (-(((r + 1 : ℕ) : ℝ) + 5)) := by rw [← Real.exp_add]; congr 1; push_cast; ring
  have hexp_ge : κ_H * W + κ_H * W / (2 * Real.log W) + Real.log (M : ℝ) ≤
      (q_r : ℝ) * (((r + 1 : ℕ) : ℝ) + 5) := by
    have hfl : a_len * κ_H * W / ((r + 1 : ℕ) : ℝ) - 1 < (q_r : ℝ) := Nat.sub_one_lt_floor _
    have hm1' := mul_le_mul_of_nonneg_right hfl.le hr1_pos.le
    rw [sub_mul, div_mul_cancel₀ _ hr1_pos.ne', one_mul] at hm1'
    have hqr_r1 : κ_H * W - κ_H - (M : ℝ) ≤ (q_r : ℝ) * ((r + 1 : ℕ) : ℝ) := by
      have ha_eq : a_len * κ_H * W = κ_H * W - (1 - a_len) * κ_H * W := by ring
      linarith [hm1', ha_W, hr1_leM, ha_eq]
    have h5qr : (5 / 3 : ℝ) * (κ_H * W / (M : ℝ)) ≤ 5 * (q_r : ℝ) := by
      have hrew : (5 / 3 : ℝ) * (κ_H * W / (M : ℝ)) = 5 * (κ_H * W / (3 * (M : ℝ))) := by ring
      linarith only [hqr_ge_WM, hrew]
    have hWM_logW : κ_H * W / Real.log W ≤ κ_H * W / (M : ℝ) :=
      div_le_div_of_nonneg_left (by positivity) hM_pos hlogW_geM
    have hrem : κ_H + (M : ℝ) + Real.log (M : ℝ) ≤ κ_H * W / (M : ℝ) := by
      have hlogM_le : Real.log (M : ℝ) ≤ (M : ℝ) := by linarith [Real.log_le_sub_one_of_pos hM_pos]
      have h1 : κ_H + 2 * (M : ℝ) ≤ 1000 * κ_H * (M : ℝ) ^ 2 := by nlinarith [hM_ge100, hκ]
      have h2 : 1000 * κ_H * (M : ℝ) ^ 2 ≤ κ_H * W / (M : ℝ) := by
        rw [le_div_iff₀ hM_pos]
        nlinarith [hW_ge_M3, hκ_pos, show 1000 * κ_H * (M : ℝ) ^ 2 * (M : ℝ) = κ_H * (1000 * (M : ℝ) ^ 3) by ring]
      linarith
    have h53 : κ_H * W / (2 * Real.log W) + κ_H * W / (M : ℝ) ≤ (5 / 3 : ℝ) * (κ_H * W / (M : ℝ)) := by
      have : κ_H * W / (2 * Real.log W) = (1 / 2 : ℝ) * (κ_H * W / Real.log W) := by ring
      linarith [this, hWM_logW, show (0 : ℝ) ≤ κ_H * W / (M : ℝ) by positivity]
    nlinarith [hqr_r1, h5qr, hrem, h53]
  refine ⟨hqr_ge1, ?_⟩
  have hpow := pow_le_pow_left₀ (by positivity) hbase_le q_r
  rw [← Real.exp_nat_mul] at hpow
  have hM_inv : (1 / (M : ℝ)) * Real.exp (-κ_H * W - κ_H * W / (2 * Real.log W)) =
      Real.exp (-(κ_H * W + κ_H * W / (2 * Real.log W) + Real.log (M : ℝ))) := by
    conv_lhs => rw [one_div, ← Real.exp_log hM_pos, ← Real.exp_neg, ← Real.exp_add]
    congr 1; ring
  rw [hM_inv]
  refine hpow.trans (Real.exp_le_exp.mpr ?_)
  linarith [show (q_r : ℝ) * -(((r + 1 : ℕ) : ℝ) + 5) = -((q_r : ℝ) * (((r + 1 : ℕ) : ℝ) + 5)) by ring]

/-! ## 2. Unified Dyadic Variance Bound (`y_j ≥ e^4` and `y_j < e^4`) -/

/-- Unified dyadic block variance bound for `X_base > 1`, `W' > 0` with `W' / log X_base ≤ 2 C_*'`:
handles BOTH `y_j ≥ e^4` (via `sigma_r_sq_le`) AND `y_j < e^4` (`y_{j+1} ≤ 3000`). -/
lemma opt_lambda_dyadic_sigma_le {X_base W' δ C_star' : ℝ} {M j : ℕ}
    (hX : 1 < X_base) (hW' : 0 < W') (hδ : 0 < δ) (hCs : 1 ≤ C_star')
    (hW_div : W' / Real.log X_base ≤ 2 * C_star')
    (hj1 : 1 ≤ j) (hjM : j < M)
    (hlogx_pos : 0 < ((M : ℝ) / W') * Real.log X_base)
    (hZ : Z_lam (δ * Real.log (X_base ^ ((M : ℝ) / W'))) ≤ 2 * (M : ℝ)) :
    let x := X_base ^ ((M : ℝ) / W')
    let y : ℕ → ℝ := fun k => X_base ^ ((k : ℝ) / W')
    ∑ p ∈ primeIoc (y j) (y (j + 1)), ‖c_prime x δ p‖ ^ 2 / (p : ℝ) ≤
      (225 * 3000 * (8 * C_star' + 1)) * (((M - j : ℕ) : ℝ) ^ 2) / ((j + 1 : ℕ) : ℝ) := by
  intro x y
  have hX_pos : 0 < X_base := by linarith
  have hlogX_pos : 0 < Real.log X_base := Real.log_pos hX
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hj1_pos : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) := by positivity
  have hj1_le_M : ((j + 1 : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast hjM
  have hlogx_eq : Real.log x = ((M : ℝ) / W') * Real.log X_base := Real.log_rpow hX_pos _
  set K_sig : ℝ := 225 * 3000 * (8 * C_star' + 1)
  by_cases hy4 : Real.exp 4 ≤ y j
  · have hs := sigma_r_sq_le hX hW' hδ hj1 hjM hZ hy4
    have hj_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast hj1
    have h2 : 1 / (j : ℝ) ≤ 2 / ((j + 1 : ℕ) : ℝ) := by
      rw [div_le_div_iff₀ hj_pos hj1_pos]; push_cast; linarith [show (1 : ℝ) ≤ (j : ℝ) by exact_mod_cast hj1]
    have h3 : 32 * W' / ((j : ℝ) * Real.log X_base) ≤ 128 * C_star' / ((j + 1 : ℕ) : ℝ) := by
      rw [show 32 * W' / ((j : ℝ) * Real.log X_base) = 32 * (W' / Real.log X_base) * (1 / (j : ℝ)) by ring]
      have := mul_le_mul (mul_le_mul_of_nonneg_left hW_div (by norm_num : (0 : ℝ) ≤ 32)) h2 (by positivity) (by positivity)
      linarith [show 32 * (2 * C_star') * (2 / ((j + 1 : ℕ) : ℝ)) = 128 * C_star' / ((j + 1 : ℕ) : ℝ) by ring]
    have hrat : 1 / (j : ℝ) + 32 * W' / ((j : ℝ) * Real.log X_base) ≤ (2 + 128 * C_star') / ((j + 1 : ℕ) : ℝ) := by
      linarith [show (2 + 128 * C_star') / ((j + 1 : ℕ) : ℝ) = 2 / ((j + 1 : ℕ) : ℝ) + 128 * C_star' / ((j + 1 : ℕ) : ℝ) by ring]
    have hks : 225 * (2 + 128 * C_star') ≤ K_sig := by dsimp only [K_sig]; nlinarith
    calc _ ≤ (15 * ((M - j : ℕ) : ℝ)) ^ 2 * ((2 + 128 * C_star') / ((j + 1 : ℕ) : ℝ)) :=
          hs.trans (mul_le_mul_of_nonneg_left hrat (sq_nonneg _))
      _ = (225 * (2 + 128 * C_star')) * ((M - j : ℕ) : ℝ) ^ 2 / ((j + 1 : ℕ) : ℝ) := by ring
      _ ≤ K_sig * ((M - j : ℕ) : ℝ) ^ 2 / ((j + 1 : ℕ) : ℝ) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hks (sq_nonneg _)) hj1_pos.le
  · push Not at hy4
    have hlyj : Real.log (y j) < 4 := by
      have := Real.log_lt_log (Real.rpow_pos_of_pos hX_pos _) hy4; rwa [Real.log_exp] at this
    have hj_lt : ((j : ℝ) / W') * Real.log X_base < 4 := by dsimp only [y] at hlyj; rwa [Real.log_rpow hX_pos] at hlyj
    have hj_bd : ((j + 1 : ℕ) : ℝ) ≤ 8 * C_star' + 1 := by
      have h1 : (j : ℝ) < 4 * (W' / Real.log X_base) := by
        rw [mul_div_assoc', lt_div_iff₀ hlogX_pos]
        have := (div_mul_eq_mul_div (j : ℝ) W' (Real.log X_base)) ▸ hj_lt
        linarith [(div_lt_iff₀ hW').mp this]
      push_cast; linarith
    have hyj1_le : y (j + 1) ≤ 3000 := by
      have h1 : Real.log (y (j + 1)) ≤ 8 := by
        dsimp only [y]; rw [Real.log_rpow hX_pos]
        have hstep : (1 / W') * Real.log X_base ≤ ((j : ℝ) / W') * Real.log X_base :=
          mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by exact_mod_cast hj1) hW'.le) hlogX_pos.le
        push_cast; linarith [show (((j : ℝ) + 1) / W') * Real.log X_base = ((j : ℝ) / W') * Real.log X_base + (1 / W') * Real.log X_base by ring]
      have h2 : Real.exp 8 ≤ 3000 := by
        have h3 : (Real.exp 1) ^ 8 ≤ (2.72 : ℝ) ^ 8 := pow_le_pow_left₀ (Real.exp_pos 1).le (by linarith [Real.exp_one_lt_d9]) 8
        rw [← Real.exp_nat_mul] at h3; norm_num at h3 ⊢; linarith
      dsimp only [y]; rw [← Real.exp_log (Real.rpow_pos_of_pos hX_pos _)]
      exact (Real.exp_le_exp.mpr h1).trans h2
    have hterm : ∀ p ∈ primeIoc (y j) (y (j + 1)), ‖c_prime x δ p‖ ^ 2 / (p : ℝ) ≤ (15 * ((M - j : ℕ) : ℝ)) ^ 2 := fun p hp => by
      have hpr := primeIoc_prime _ _ p hp
      have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpr.pos
      have hIoc := Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1
      have hpy : y j < (p : ℝ) := (Nat.floor_lt (by positivity)).mp hIoc.1
      have hpx : (p : ℝ) ≤ x := (le_trans (by exact_mod_cast hIoc.2) (Nat.floor_le (by positivity))).trans
        (Real.rpow_le_rpow_of_exponent_le hX.le (div_le_div_of_nonneg_right hj1_le_M hW'.le))
      have h1mu : 1 - Real.log (p : ℝ) / Real.log x ≤ ((M - j : ℕ) : ℝ) / (M : ℝ) := by
        have hlp_gt : Real.log (y j) < Real.log (p : ℝ) := Real.log_lt_log (by positivity) hpy
        have hly : Real.log (y j) = ((j : ℝ) / W') * Real.log X_base := by dsimp only [y]; rw [Real.log_rpow hX_pos]
        have hu_gt : (j : ℝ) / (M : ℝ) < Real.log (p : ℝ) / Real.log x := by
          rw [div_lt_div_iff₀ hM_pos (by rw [hlogx_eq]; exact hlogx_pos), hlogx_eq]; rw [hly] at hlp_gt
          have := mul_lt_mul_of_pos_right hlp_gt hM_pos
          linarith [show (j : ℝ) * ((M : ℝ) / W' * Real.log X_base) = ((j : ℝ) / W' * Real.log X_base) * (M : ℝ) by ring]
        rw [Nat.cast_sub hjM.le, sub_div, div_self hM_pos.ne']; linarith
      have hu_le1 : Real.log (p : ℝ) / Real.log x ≤ 1 := (div_le_one (by rw [hlogx_eq]; exact hlogx_pos)).mpr (Real.log_le_log hp_pos hpx)
      have hb := (abs_b_delta_prime_add_one_le hpr hpx hδ).2
      have hZ_nn : 0 ≤ Z_lam (δ * Real.log x) := Z_lam_nonneg (mul_pos hδ (by rw [hlogx_eq]; exact hlogx_pos))
      have hu_nn : 0 ≤ Real.log (p : ℝ) / Real.log x := div_nonneg (Real.log_nonneg (by exact_mod_cast hpr.one_le)) (by rw [hlogx_eq]; exact hlogx_pos.le)
      have hc_le : ‖c_prime x δ p‖ ≤ 15 * ((M - j : ℕ) : ℝ) := by
        unfold c_prime
        rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hp_pos _)]
        have hrp : (p : ℝ) ^ (-δ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hpr.one_le) (by linarith)
        have h2u : 2 * (Real.log (p : ℝ) / Real.log x) * (1 - Real.log (p : ℝ) / Real.log x) * Z_lam (δ * Real.log x) ≤
            4 * ((M - j : ℕ) : ℝ) := by
          have h1 : 2 * (Real.log (p : ℝ) / Real.log x) * (1 - Real.log (p : ℝ) / Real.log x) ≤
              2 * (((M - j : ℕ) : ℝ) / (M : ℝ)) := by nlinarith
          have h2 := mul_le_mul h1 hZ hZ_nn (by positivity)
          have h3 : 2 * (((M - j : ℕ) : ℝ) / (M : ℝ)) * (2 * (M : ℝ)) = 4 * ((M - j : ℕ) : ℝ) := by field_simp [hM_pos.ne']; ring
          linarith
        have hm1 : (1 : ℝ) ≤ ((M - j : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ M - j)
        calc |b_delta p x δ| * (p : ℝ) ^ (-δ) ≤ |b_delta p x δ| * 1 := mul_le_mul_of_nonneg_left hrp (abs_nonneg _)
          _ = |b_delta p x δ| := mul_one _
          _ ≤ 11 + 4 * ((M - j : ℕ) : ℝ) := by linarith
          _ ≤ 15 * ((M - j : ℕ) : ℝ) := by linarith
      calc ‖c_prime x δ p‖ ^ 2 / (p : ℝ) ≤ ‖c_prime x δ p‖ ^ 2 / 1 :=
            div_le_div_of_nonneg_left (sq_nonneg _) one_pos (by exact_mod_cast hpr.one_le)
        _ = ‖c_prime x δ p‖ ^ 2 := div_one _
        _ ≤ (15 * ((M - j : ℕ) : ℝ)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hc_le 2
    have hcard : ((primeIoc (y j) (y (j + 1))).card : ℝ) ≤ 3000 := by
      have hsub : primeIoc (y j) (y (j + 1)) ⊆ Finset.Icc 1 ⌊y (j + 1)⌋₊ := fun p hp => by
        have h1 := Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1
        exact Finset.mem_Icc.mpr ⟨(primeIoc_prime _ _ p hp).pos, h1.2⟩
      have hc : (primeIoc (y j) (y (j + 1))).card ≤ ⌊y (j + 1)⌋₊ := by
        simpa [Nat.card_Icc] using Finset.card_le_card hsub
      exact (by exact_mod_cast hc : ((primeIoc (y j) (y (j + 1))).card : ℝ) ≤ (⌊y (j + 1)⌋₊ : ℝ)).trans
        ((Nat.floor_le (by positivity)).trans hyj1_le)
    calc ∑ p ∈ primeIoc (y j) (y (j + 1)), ‖c_prime x δ p‖ ^ 2 / (p : ℝ)
        ≤ ((primeIoc (y j) (y (j + 1))).card : ℝ) * (15 * ((M - j : ℕ) : ℝ)) ^ 2 := by
          simpa [Finset.sum_const, nsmul_eq_mul] using Finset.sum_le_sum hterm
      _ ≤ 3000 * (15 * ((M - j : ℕ) : ℝ)) ^ 2 := mul_le_mul_of_nonneg_right hcard (sq_nonneg _)
      _ = (225 * 3000) * ((M - j : ℕ) : ℝ) ^ 2 := by ring
      _ ≤ K_sig * ((M - j : ℕ) : ℝ) ^ 2 / ((j + 1 : ℕ) : ℝ) := by
          rw [le_div_iff₀ hj1_pos]; dsimp only [K_sig]
          have := mul_le_mul_of_nonneg_left hj_bd (by positivity : (0 : ℝ) ≤ 225 * 3000 * ((M - j : ℕ) : ℝ) ^ 2)
          linarith

/-! ## 3. Deterministic Optimal-`λ_*` Main-Term Gap & Block Splits -/

set_option maxHeartbeats 600000 in
/-- **Deterministic Optimal-`λ_*` Main-Term Gap (Shared across Range 4, Seam (b), Seam (c)):**
Given `HasPolyShiftDom T S α_H A_H D_H` (`1 < α_H ≤ 2`, `0 < A_H`, `0 ≤ D_H`, `κ_H = α_H / (α_H - 1)`),
`X_base ∈ (1, T]` with `(1 - ε_X) * L_T T ≤ Real.log X_base`, `ε_X ≤ Real.log M / (32 * M)`,
`M = ⌊Real.log W⌋₊` sufficiently large, and `x = X_base ^ (M / (κ_H * W))`:
proves BOTH `W_delta (alpha0 T) ρ₀.im ≤ (P_x x δ₁ + Q_sq_x x δ₁).re + W - 2 * w` (with
`w = W * log M / (16 * M)`) AND `Z_lam (δ₁ * Real.log x) ≤ 2 * M`. -/
lemma opt_lambda_main_gap_le {T X_base α_H A_H D_H W ε_X C_U : ℝ} {M : ℕ} {S : Set ℂ}
    (_hRH : RiemannHypothesis) (hT : 1000 ≤ T) (hα1 : 1 < α_H) (hα2 : α_H ≤ 2)
    (hA : 0 < A_H) (hD : 0 ≤ D_H) (hCU : 0 < C_U)
    (_hdom : HasPolyShiftDom T S α_H A_H D_H)
    (hX_gt1 : 1 < X_base) (hX_leT : X_base ≤ T)
    (hε_nn : 0 ≤ ε_X) (hε_half : ε_X ≤ 1 / 4)
    (hlogX_lo : (1 - ε_X) * L_T T ≤ Real.log X_base)
    (hW_pos : 0 < W) (hM_eq : M = ⌊Real.log W⌋₊)
    (hM_big : Real.exp (8 * (α_H / (α_H - 1)) * (C_opt_shift α_H A_H D_H + 10) + 100) ≤ (M : ℝ))
    (hε_M : ε_X ≤ Real.log (M : ℝ) / (32 * (M : ℝ)))
    (hW_lo : 64 * (C_U + 4) * (M : ℝ) ≤ W)
    (hlogx_ge2 : 2 ≤ ((M : ℝ) / ((α_H / (α_H - 1)) * W)) * Real.log X_base)
    (hβ_small : (α_H * A_H + (2 * Real.pi * (α_H * A_H) ^ (-(1 / α_H))) ^ (α_H / (α_H - 1)) + 10) *
      (((M : ℝ) / ((α_H / (α_H - 1)) * W)) * Real.log X_base / L_T T) ≤ 1)
    (hδ1_le : (1 + optBStar α_H A_H (((M : ℝ) / ((α_H / (α_H - 1)) * W)) * Real.log X_base / L_T T)) *
      alpha0 T ≤ 3 / 2)
    (hmaj : ∀ {x' : ℝ}, 2 ≤ x' → x' ≤ T →
      let β' := Real.log x' / L_T T
      let b' := optBStar α_H A_H β'
      let δ' := (1 + b') * alpha0 T
      α_H * A_H * β' ≤ 1 → 2 * Real.pi * b' * β' ≤ 1 → (1 + b') * alpha0 T ≤ 3 / 2 →
      ∀ {ρ₀ : ℂ}, ρ₀ ∈ S → T ≤ ρ₀.im → ρ₀.im ≤ 2 * T →
        W_delta (alpha0 T) ρ₀.im ≤
          (P_x x' δ' (((1 / 2 : ℝ) : ℂ) + (ρ₀.im : ℂ) * Complex.I) +
           Q_sq_x x' δ' (((1 / 2 : ℝ) : ℂ) + (ρ₀.im : ℂ) * Complex.I)).re +
            (((α_H - 1) / α_H) / β') * Real.log (1 / β') + C_opt_shift α_H A_H D_H / β' + C_U + 1) :
    let κ_H : ℝ := α_H / (α_H - 1)
    let x : ℝ := X_base ^ ((M : ℝ) / (κ_H * W))
    let β : ℝ := Real.log x / L_T T
    let b_star : ℝ := optBStar α_H A_H β
    let δ₁ : ℝ := (1 + b_star) * alpha0 T
    let w : ℝ := W * Real.log (M : ℝ) / (16 * (M : ℝ))
    0 < δ₁ ∧ δ₁ ≤ 3 / 2 ∧ 2 ≤ x ∧ x ≤ T ∧
    Z_lam (δ₁ * Real.log x) ≤ 2 * (M : ℝ) ∧
    (∀ {ρ₀ : ℂ}, ρ₀ ∈ S → T ≤ ρ₀.im → ρ₀.im ≤ 2 * T →
      W_delta (alpha0 T) ρ₀.im ≤
        (P_x x δ₁ (((1 / 2 : ℝ) : ℂ) + (ρ₀.im : ℂ) * Complex.I) +
         Q_sq_x x δ₁ (((1 / 2 : ℝ) : ℂ) + (ρ₀.im : ℂ) * Complex.I)).re + W - 2 * w) := by
  intro κ_H x β b_star δ₁ w
  have hT_pi : 2 * Real.pi < T := by linarith [Real.pi_lt_four]
  have hLT_pos : 0 < L_T T := L_T_pos hT_pi
  have hα_pos : 0 < α_H := by linarith
  have hκ_ge2 : 2 ≤ κ_H := by dsimp only [κ_H]; rw [le_div_iff₀ (by linarith)]; linarith
  have hκ_pos : 0 < κ_H := by linarith
  set θ_H : ℝ := (α_H - 1) / α_H
  have hθ_pos : 0 < θ_H := div_pos (by linarith) hα_pos
  have hθκ : θ_H * κ_H = 1 := by dsimp only [θ_H, κ_H]; field_simp [hα_pos.ne', (by linarith : α_H - 1 ≠ 0)]
  have hCopt_nn : 0 ≤ C_opt_shift α_H A_H D_H := by unfold C_opt_shift; positivity
  have hlogM_ge : 8 * κ_H * (C_opt_shift α_H A_H D_H + 10) + 100 ≤ Real.log (M : ℝ) := by
    rw [← Real.log_exp (8 * κ_H * (C_opt_shift α_H A_H D_H + 10) + 100)]
    exact Real.log_le_log (Real.exp_pos _) hM_big
  have hM_ge100 : (100 : ℝ) ≤ (M : ℝ) := by
    have h0 : 0 ≤ 8 * κ_H * (C_opt_shift α_H A_H D_H + 10) := by positivity
    linarith [Real.add_one_le_exp (8 * κ_H * (C_opt_shift α_H A_H D_H + 10) + 100), hM_big, h0]
  have hM_pos : (0 : ℝ) < (M : ℝ) := by linarith
  have hlogM_pos : 0 < Real.log (M : ℝ) := by
    have h0 : 0 ≤ 8 * κ_H * (C_opt_shift α_H A_H D_H + 10) := by positivity
    linarith only [hlogM_ge, h0]
  have hX_pos : 0 < X_base := by linarith
  have hlogx_eq : Real.log x = ((M : ℝ) / (κ_H * W)) * Real.log X_base := by
    dsimp only [x]; exact Real.log_rpow hX_pos _
  have hx2 : 2 ≤ x := by
    have h1 : Real.log 2 ≤ Real.log x := by rw [hlogx_eq]; linarith [Real.log_two_lt_d9]
    have h2 := Real.exp_le_exp.mpr h1
    rwa [Real.exp_log (by norm_num : (0 : ℝ) < 2), Real.exp_log (Real.rpow_pos_of_pos hX_pos _)] at h2
  have hβ_eq : β = ((M : ℝ) / (κ_H * W)) * Real.log X_base / L_T T := by dsimp only [β]; rw [hlogx_eq]
  have hβ_pos : 0 < β := by rw [hβ_eq]; exact div_pos (by linarith) hLT_pos
  have hβ_le_1_10 : β ≤ 1 / 10 := by
    have h1 : (10 : ℝ) * β ≤ 1 := by
      have ha0 : 0 ≤ α_H * A_H + (2 * Real.pi * (α_H * A_H) ^ (-(1 / α_H))) ^ κ_H := by positivity
      have ha : (10 : ℝ) ≤ α_H * A_H + (2 * Real.pi * (α_H * A_H) ^ (-(1 / α_H))) ^ κ_H + 10 := by linarith only [ha0]
      have := mul_le_mul_of_nonneg_right ha hβ_pos.le
      rw [← hβ_eq] at hβ_small; linarith
    linarith
  have hlogW_lt : Real.log W < (M : ℝ) + 1 := by rw [hM_eq]; exact Nat.lt_floor_add_one _
  have hlogW_geM : (M : ℝ) ≤ Real.log W := by
    rw [hM_eq]; refine Nat.floor_le ?_
    by_contra hneg; push Not at hneg
    have hM0 : M = 0 := by rw [hM_eq]; exact Nat.floor_eq_zero.mpr (by linarith)
    rw [hM0] at hM_ge100; norm_num at hM_ge100
  have hM_le_W : (M : ℝ) ≤ W := hlogW_geM.trans (by linarith [Real.log_le_sub_one_of_pos hW_pos])
  have hxT : x ≤ T := by
    have hexp_le1 : (M : ℝ) / (κ_H * W) ≤ 1 := by
      rw [div_le_one (by positivity)]; nlinarith [hM_le_W, hκ_ge2]
    calc x = X_base ^ ((M : ℝ) / (κ_H * W)) := rfl
      _ ≤ X_base ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hX_gt1.le hexp_le1
      _ = X_base := Real.rpow_one X_base
      _ ≤ T := hX_leT
  have hβ_le1 : α_H * A_H * β ≤ 1 := by
    rw [← hβ_eq] at hβ_small
    have ha0 : 0 ≤ (2 * Real.pi * (α_H * A_H) ^ (-(1 / α_H))) ^ κ_H + 10 := by positivity
    have ha : α_H * A_H ≤ α_H * A_H + (2 * Real.pi * (α_H * A_H) ^ (-(1 / α_H))) ^ κ_H + 10 := by linarith only [ha0]
    nlinarith [mul_le_mul_of_nonneg_right ha hβ_pos.le, hβ_small]
  have hb_ge1 : 1 ≤ b_star := by
    dsimp only [b_star, optBStar]
    rw [Real.rpow_neg (by positivity), one_le_inv₀ (Real.rpow_pos_of_pos (by positivity) _)]
    exact Real.rpow_le_one (by positivity) hβ_le1 (by positivity)
  have hlam_le1 : 2 * Real.pi * b_star * β ≤ 1 := by
    have hprod : 2 * Real.pi * b_star * β = (2 * Real.pi * (α_H * A_H) ^ (-(1 / α_H))) * β ^ θ_H := by
      dsimp only [b_star, optBStar, θ_H]
      rw [Real.mul_rpow (by positivity) hβ_pos.le]
      have h1 : β ^ (-(1 / α_H)) * β = β ^ ((α_H - 1) / α_H) := by
        rw [← Real.rpow_add_one hβ_pos.ne']; congr 1; field_simp [hα_pos.ne']; ring
      calc 2 * Real.pi * ((α_H * A_H) ^ (-(1 / α_H)) * β ^ (-(1 / α_H))) * β
          = 2 * Real.pi * (α_H * A_H) ^ (-(1 / α_H)) * (β ^ (-(1 / α_H)) * β) := by ring
        _ = _ := by rw [h1]
    rw [hprod]
    set K := 2 * Real.pi * (α_H * A_H) ^ (-(1 / α_H))
    have hK_pos : 0 < K := by positivity
    rw [← hβ_eq] at hβ_small
    have hKβ : K ^ κ_H * β ≤ 1 := by
      have ha0 : 0 ≤ α_H * A_H + 10 := by positivity
      have ha : K ^ κ_H ≤ α_H * A_H + K ^ κ_H + 10 := by linarith only [ha0]
      nlinarith [mul_le_mul_of_nonneg_right ha hβ_pos.le, hβ_small]
    have hpow := Real.rpow_le_one (by positivity) hKβ hθ_pos.le
    rw [Real.mul_rpow (by positivity) hβ_pos.le, ← Real.rpow_mul hK_pos.le,
      show κ_H * θ_H = 1 by linarith, Real.rpow_one] at hpow
    exact hpow
  have hδ1_le' : (1 + b_star) * alpha0 T ≤ 3 / 2 := by simpa only [b_star, hβ_eq] using hδ1_le
  have hδ1_pos : 0 < δ₁ := mul_pos (by linarith) (alpha0_pos hT_pi)
  have hβ_lo : (1 - ε_X) * ((M : ℝ) / (κ_H * W)) ≤ β := by
    rw [hβ_eq]
    have h1 := mul_le_mul_of_nonneg_left hlogX_lo (show 0 ≤ (M : ℝ) / (κ_H * W) by positivity)
    have hdiv := div_le_div_of_nonneg_right h1 hLT_pos.le
    refine le_trans ?_ hdiv
    field_simp [hLT_pos.ne']; ring_nf; exact le_rfl
  have h1mε_pos : 0 < 1 - ε_X := by linarith
  have hinv_β_le : 1 / β ≤ (κ_H * W / (M : ℝ)) / (1 - ε_X) := by
    rw [one_div, inv_le_iff_one_le_mul₀ hβ_pos]
    have h1 := mul_le_mul_of_nonneg_left hβ_lo (show 0 ≤ (κ_H * W / (M : ℝ)) / (1 - ε_X) by positivity)
    have heq : (κ_H * W / (M : ℝ)) / (1 - ε_X) * ((1 - ε_X) * ((M : ℝ) / (κ_H * W))) = 1 := by
      field_simp [h1mε_pos.ne', hM_pos.ne', hκ_pos.ne', hW_pos.ne']
    linarith
  have hlog_inv_β : Real.log (1 / β) ≤ (M : ℝ) + Real.log κ_H - Real.log (M : ℝ) + 2 := by
    have h1 : 1 / β ≤ (2 * κ_H * W) / (M : ℝ) := by
      have : (κ_H * W / (M : ℝ)) / (1 - ε_X) ≤ (2 * κ_H * W) / (M : ℝ) := by
        rw [div_le_iff₀ h1mε_pos]
        have hnn : 0 ≤ κ_H * W / (M : ℝ) := by positivity
        nlinarith only [hε_half, hnn, show (2 * κ_H * W) / (M : ℝ) = 2 * (κ_H * W / (M : ℝ)) by ring]
      exact hinv_β_le.trans this
    calc Real.log (1 / β) ≤ Real.log ((2 * κ_H * W) / (M : ℝ)) := Real.log_le_log (one_div_pos.mpr hβ_pos) h1
      _ = Real.log 2 + Real.log κ_H + Real.log W - Real.log (M : ℝ) := by
          rw [Real.log_div (by positivity) hM_pos.ne', Real.log_mul (by positivity) hW_pos.ne',
            Real.log_mul (by norm_num) hκ_pos.ne']
      _ ≤ (M : ℝ) + Real.log κ_H - Real.log (M : ℝ) + 2 := by linarith [Real.log_two_lt_d9, hlogW_lt]
  have hZ_2M : Z_lam (δ₁ * Real.log x) ≤ 2 * (M : ℝ) := by
    have hlam_eq : δ₁ * Real.log x = (1 + b_star) * (2 * Real.pi * β) := by
      dsimp only [δ₁, β]; unfold alpha0; field_simp [hLT_pos.ne']
    have hlam_star_pos : 0 < 2 * Real.pi * b_star * β := by positivity
    have hlam_ge : 2 * Real.pi * b_star * β ≤ δ₁ * Real.log x := by
      rw [hlam_eq]; nlinarith only [Real.pi_pos, hβ_pos]
    have hZa : Z_lam (δ₁ * Real.log x) ≤ Real.log (1 / (2 * Real.pi * b_star * β)) + 1 := by
      have hexp_ge : 1 + 2 * Real.pi * b_star * β ≤ Real.exp (2 * Real.pi * b_star * β) := by
        linarith [Real.add_one_le_exp (2 * Real.pi * b_star * β)]
      have h1 : Z_lam (δ₁ * Real.log x) ≤ Z_lam (2 * Real.pi * b_star * β) := by
        unfold Z_lam
        have hden : 0 < 1 - Real.exp (-(2 * Real.pi * b_star * β)) := by
          rw [sub_pos, Real.exp_neg, inv_lt_one_iff₀]; exact Or.inr (by linarith)
        exact Real.log_le_log (one_div_pos.mpr (by linarith [hden, Real.exp_le_exp.mpr (neg_le_neg hlam_ge)]))
          (one_div_le_one_div_of_le hden (by linarith [Real.exp_le_exp.mpr (neg_le_neg hlam_ge)]))
      have h2 : Z_lam (2 * Real.pi * b_star * β) ≤ Real.log (1 / (2 * Real.pi * b_star * β)) + 1 := by
        unfold Z_lam
        have hden : 0 < 1 - Real.exp (-(2 * Real.pi * b_star * β)) := by
          rw [sub_pos, Real.exp_neg, inv_lt_one_iff₀]; exact Or.inr (by linarith)
        have hinv : 1 / (1 - Real.exp (-(2 * Real.pi * b_star * β))) ≤
            (1 + 2 * Real.pi * b_star * β) / (2 * Real.pi * b_star * β) := by
          set u : ℝ := 2 * Real.pi * b_star * β
          rw [div_le_div_iff₀ hden hlam_star_pos, Real.exp_neg]
          have he : 1 - (Real.exp u)⁻¹ = (Real.exp u - 1) / Real.exp u := by
            field_simp [(Real.exp_pos u).ne']
          rw [he, ← mul_div_assoc, le_div_iff₀ (Real.exp_pos u)]
          nlinarith only [hexp_ge, hlam_star_pos, Real.exp_pos u]
        calc Real.log (1 / (1 - Real.exp (-(2 * Real.pi * b_star * β))))
            ≤ Real.log ((1 + 2 * Real.pi * b_star * β) / (2 * Real.pi * b_star * β)) :=
              Real.log_le_log (by positivity) hinv
          _ = Real.log (1 + 2 * Real.pi * b_star * β) + Real.log (1 / (2 * Real.pi * b_star * β)) := by
              rw [Real.log_div (by positivity) hlam_star_pos.ne', one_div, Real.log_inv]; ring
          _ ≤ 1 + Real.log (1 / (2 * Real.pi * b_star * β)) := by
              linarith [Real.log_le_sub_one_of_pos (show 0 < 1 + 2 * Real.pi * b_star * β by positivity), hlam_le1]
          _ = Real.log (1 / (2 * Real.pi * b_star * β)) + 1 := by ring
      exact h1.trans h2
    have hlog_inv_le : Real.log (1 / (2 * Real.pi * b_star * β)) ≤ Real.log (1 / β) := by
      have hge1 : 1 ≤ 2 * Real.pi * b_star := by nlinarith only [Real.pi_gt_three, hb_ge1]
      exact Real.log_le_log (by positivity)
        (one_div_le_one_div_of_le hβ_pos (by nlinarith only [hge1, hβ_pos]))
    have hlogκ_le : Real.log κ_H ≤ κ_H := by linarith only [Real.log_le_sub_one_of_pos hκ_pos]
    have hκ_le_M : κ_H + 3 ≤ (M : ℝ) := by
      have h1 : κ_H + 3 ≤ Real.log (M : ℝ) := by nlinarith only [hlogM_ge, hCopt_nn, hκ_ge2]
      linarith only [h1, Real.log_le_sub_one_of_pos hM_pos]
    linarith only [hZa, hlog_inv_le, hlog_inv_β, hlogκ_le, hκ_le_M, hlogM_pos]
  refine ⟨hδ1_pos, hδ1_le', hx2, hxT, hZ_2M, fun {ρ₀} hS hγ_lo hγ_hi => ?_⟩
  have h1 := hmaj hx2 hxT hβ_le1 hlam_le1 hδ1_le' hS hγ_lo hγ_hi
  have hlogκ_le : Real.log κ_H ≤ κ_H := by linarith [Real.log_le_sub_one_of_pos hκ_pos]
  have hpar_le : θ_H * Real.log (1 / β) + C_opt_shift α_H A_H D_H ≤
      θ_H * ((M : ℝ) - (1 / 2 : ℝ) * Real.log (M : ℝ)) := by
    have h1' : θ_H * (Real.log κ_H + 2) + C_opt_shift α_H A_H D_H ≤ (1 / 2 : ℝ) * θ_H * Real.log (M : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_left hlogM_ge (show 0 ≤ (1 / 2 : ℝ) * θ_H by positivity)
      have hrew : (1 / 2 : ℝ) * θ_H * (8 * κ_H * (C_opt_shift α_H A_H D_H + 10) + 100) =
          4 * (C_opt_shift α_H A_H D_H + 10) + 50 * θ_H := by
        calc (1 / 2 : ℝ) * θ_H * (8 * κ_H * (C_opt_shift α_H A_H D_H + 10) + 100)
            = 4 * (θ_H * κ_H) * (C_opt_shift α_H A_H D_H + 10) + 50 * θ_H := by ring
          _ = 4 * (C_opt_shift α_H A_H D_H + 10) + 50 * θ_H := by rw [hθκ]; ring
      rw [hrew] at hmul
      have hθ_κ : θ_H * Real.log κ_H ≤ 1 := (mul_le_mul_of_nonneg_left hlogκ_le hθ_pos.le).trans_eq hθκ
      have h2θ : 2 * θ_H ≤ 1 := by dsimp only [θ_H]; rw [mul_div_assoc', div_le_one hα_pos]; linarith
      nlinarith [hmul, hθ_κ, h2θ, hCopt_nn, hθ_pos]
    have hm := mul_le_mul_of_nonneg_left hlog_inv_β hθ_pos.le
    linarith
  have hmain_prod : (θ_H / β) * Real.log (1 / β) + C_opt_shift α_H A_H D_H / β ≤ W - 4 * w := by
    have hfactor : (θ_H / β) * Real.log (1 / β) + C_opt_shift α_H A_H D_H / β =
        (1 / β) * (θ_H * Real.log (1 / β) + C_opt_shift α_H A_H D_H) := by ring
    rw [hfactor]
    have h2 : (1 / β) * (θ_H * Real.log (1 / β) + C_opt_shift α_H A_H D_H) ≤
        ((κ_H * W / (M : ℝ)) / (1 - ε_X)) * (θ_H * ((M : ℝ) - (1 / 2 : ℝ) * Real.log (M : ℝ))) :=
      mul_le_mul hinv_β_le hpar_le (by
        have h1β : 1 ≤ 1 / β := (one_le_div hβ_pos).mpr (by linarith)
        have hln : 0 ≤ Real.log (1 / β) := Real.log_nonneg h1β
        positivity) (by positivity)
    have hsimp : ((κ_H * W / (M : ℝ)) / (1 - ε_X)) * (θ_H * ((M : ℝ) - (1 / 2 : ℝ) * Real.log (M : ℝ))) =
        (W / (1 - ε_X)) * (1 - Real.log (M : ℝ) / (2 * (M : ℝ))) := by
      have hκθ : κ_H * θ_H = 1 := by linarith
      calc ((κ_H * W / (M : ℝ)) / (1 - ε_X)) * (θ_H * ((M : ℝ) - (1 / 2 : ℝ) * Real.log (M : ℝ)))
          = (κ_H * θ_H) * (W / (1 - ε_X)) * (((M : ℝ) - (1 / 2 : ℝ) * Real.log (M : ℝ)) / (M : ℝ)) := by ring
        _ = (W / (1 - ε_X)) * (1 - Real.log (M : ℝ) / (2 * (M : ℝ))) := by
            rw [hκθ, one_mul]; congr 1; field_simp [hM_pos.ne']
    rw [hsimp] at h2
    have hfrac_le : (1 - Real.log (M : ℝ) / (2 * (M : ℝ))) / (1 - ε_X) ≤
        1 - Real.log (M : ℝ) / (4 * (M : ℝ)) := by
      rw [div_le_iff₀ h1mε_pos]
      have hε_prod : 0 ≤ ε_X * (Real.log (M : ℝ) / (4 * (M : ℝ))) := by positivity
      have h32 : ε_X ≤ Real.log (M : ℝ) / (4 * (M : ℝ)) := by
        have hpos : 0 ≤ Real.log (M : ℝ) / (4 * (M : ℝ)) := by positivity
        have hrew : Real.log (M : ℝ) / (32 * (M : ℝ)) = (1 / 8 : ℝ) * (Real.log (M : ℝ) / (4 * (M : ℝ))) := by ring
        linarith only [hε_M, hpos, hrew]
      linarith only [h32, hε_prod,
        show (1 - Real.log (M : ℝ) / (4 * (M : ℝ))) * (1 - ε_X) =
          1 - Real.log (M : ℝ) / (4 * (M : ℝ)) - ε_X + ε_X * (Real.log (M : ℝ) / (4 * (M : ℝ))) by ring,
        show Real.log (M : ℝ) / (2 * (M : ℝ)) = 2 * (Real.log (M : ℝ) / (4 * (M : ℝ))) by ring]
    calc (1 / β) * (θ_H * Real.log (1 / β) + C_opt_shift α_H A_H D_H)
        ≤ W * ((1 - Real.log (M : ℝ) / (2 * (M : ℝ))) / (1 - ε_X)) := h2.trans_eq (by ring)
      _ ≤ W * (1 - Real.log (M : ℝ) / (4 * (M : ℝ))) := mul_le_mul_of_nonneg_left hfrac_le hW_pos.le
      _ = W - 4 * w := by dsimp only [w]; ring
  have hCU_le_2w : C_U + 1 ≤ 2 * w := by
    have h1' : (C_U + 1) * (8 * (M : ℝ)) ≤ W * 1 := by nlinarith only [hW_lo, hCU, hM_pos]
    have hlogM_1 : 1 ≤ Real.log (M : ℝ) := by nlinarith only [hlogM_ge, hCopt_nn, hκ_ge2]
    have h2 : W * 1 ≤ W * Real.log (M : ℝ) := mul_le_mul_of_nonneg_left hlogM_1 hW_pos.le
    dsimp only [w]; rw [show 2 * (W * Real.log (M : ℝ) / (16 * (M : ℝ))) = W * Real.log (M : ℝ) / (8 * (M : ℝ)) by ring,
      le_div_iff₀ (by positivity)]
    linarith only [h1', h2]
  dsimp only [θ_H, β, b_star, δ₁] at hmain_prod ⊢
  linarith only [h1, hmain_prod, hCU_le_2w]

/-- Exact dyadic split of `P_x (X_base ^ (M / W'))` into `[2, y_1]` and `⋃_{1 ≤ r < M} (y_r, y_{r+1}]`. -/
lemma P_x_split_dyadic {X_base W' δ : ℝ} {M : ℕ} (hX : 1 < X_base) (hW : 0 < W')
    (hM1 : 1 ≤ M) (t : ℝ) :
    P_x (X_base ^ ((M : ℝ) / W')) δ (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I) =
      (∑ p ∈ primeSet (X_base ^ ((1 : ℝ) / W')),
        c_prime (X_base ^ ((M : ℝ) / W')) δ p * (p : ℂ) ^ (-(((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I))) +
      ∑ r ∈ Finset.Ico 1 M,
        ∑ p ∈ primeIoc (X_base ^ ((r : ℝ) / W')) (X_base ^ (((r + 1 : ℕ) : ℝ) / W')),
          c_prime (X_base ^ ((M : ℝ) / W')) δ p * (p : ℂ) ^ (-(((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)) := by
  unfold P_x
  set f : ℕ → ℂ := fun p =>
    c_prime (X_base ^ ((M : ℝ) / W')) δ p * (p : ℂ) ^ (-(((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I))
  have hsub : ∀ k : ℕ, 1 ≤ k →
      ∑ p ∈ primeSet (X_base ^ ((k : ℝ) / W')), f p =
        (∑ p ∈ primeSet (X_base ^ ((1 : ℝ) / W')), f p) +
        ∑ r ∈ Finset.Ico 1 k, ∑ p ∈ primeIoc (X_base ^ ((r : ℝ) / W')) (X_base ^ (((r + 1 : ℕ) : ℝ) / W')), f p := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => simp
    | succ n hn ih =>
      have hdisj : Disjoint (primeSet (X_base ^ ((n : ℝ) / W')))
          (primeIoc (X_base ^ ((n : ℝ) / W')) (X_base ^ (((n + 1 : ℕ) : ℝ) / W'))) := by
        rw [Finset.disjoint_left]; intro p hp1 hp2
        have h1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp1).1).2
        have h2 := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp2).1).1
        omega
      have hunion : primeSet (X_base ^ (((n + 1 : ℕ) : ℝ) / W')) =
          primeSet (X_base ^ ((n : ℝ) / W')) ∪
          primeIoc (X_base ^ ((n : ℝ) / W')) (X_base ^ (((n + 1 : ℕ) : ℝ) / W')) := by
        ext p; simp only [primeSet, primeIoc, Finset.mem_union, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
        have hmono : ⌊X_base ^ ((n : ℝ) / W')⌋₊ ≤ ⌊X_base ^ (((n + 1 : ℕ) : ℝ) / W')⌋₊ :=
          Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hX.le
            (div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ n) hW.le))
        constructor
        · rintro ⟨⟨h2, hhi⟩, hpr⟩
          by_cases hle : p ≤ ⌊X_base ^ ((n : ℝ) / W')⌋₊
          · exact Or.inl ⟨⟨h2, hle⟩, hpr⟩
          · exact Or.inr ⟨⟨by omega, hhi⟩, hpr⟩
        · rintro (⟨⟨h2, hle⟩, hpr⟩ | ⟨⟨hgt, hhi⟩, hpr⟩)
          · exact ⟨⟨h2, hle.trans hmono⟩, hpr⟩
          · exact ⟨⟨hpr.two_le, hhi⟩, hpr⟩
      rw [hunion, Finset.sum_union hdisj, ih, Finset.sum_Ico_succ_top hn]; ring
  exact hsub M hM1

/-- Concrete non-vacuity witness for `OptLambdaShellEngine`:
at `m = 4`, `4^8 e^{-4} ≤ 8^8 e^{-8}` and `h₈^{(2)}(4) = 6 - 16 log 2 < -5.0903`. -/
example :
    (4 : ℝ) ^ 8 * Real.exp (-4) ≤ (8 : ℝ) ^ 8 * Real.exp (-8) ∧
    MultiscaleBulk.TargetCAux.h8Two 4 = 6 - 16 * Real.log 2 :=
  ⟨m_pow8_mul_exp_neg_le (by norm_num),
   MultiscaleBulk.TargetCAux.h8_two_global_min_and_seamc_k1_endpoint.2.1⟩

end

end MultiscaleBulk.OptB2Closure
