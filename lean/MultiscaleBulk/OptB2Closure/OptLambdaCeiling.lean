/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import MultiscaleBulk.OptB2Closure.OptLambdaBFHMajorant

/-!
# Paper B2-5 v2 — Deterministic Optimal-`λ_*` Littlewood Ceiling (`OptLambdaCeiling`)

100% pure-Mathlib (`Bucket B = 0`, zero `sorry`, zero proxies) deterministic upper ceiling
`V_* ≤ (θ_H / 2) L_T + O(L_T L_3 / L_2)` under `HasPolyShiftDom` (specializing on `B_2(C₀)` to
`V_*^{B₂} ≤ (1/4) L_T + O_{C₀}(L_T L_3 / L_2)`).
-/

set_option autoImplicit false

open scoped BigOperators Classical
open Complex Real Finset MeasureTheory Set
open MultiscaleBulk.Bulk
open MicroWindow.SeamC
  (W_delta P_x Q_sq_x c_prime c_primeSq b_delta Z_lam Z_lam_nonneg
   primeSet primeSet_prime abs_b_delta_prime_add_one_le sum_inv_sqrt_Icc_le)
open HardGapBarrier1

namespace MultiscaleBulk.OptB2Closure

noncomputable section

/-! ## 3. Deterministic Littlewood Ceiling (`V_*^{B₂} ≤ (1/4) L_T + O(L_T L_3 / L_2)`) -/

private lemma norm_P_x_add_Q_sq_le {x δ t : ℝ} (hx : 2 ≤ x) (hδ : 0 < δ) :
    (P_x x δ (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I) +
      Q_sq_x x δ (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)).re ≤
      (11 + Z_lam (δ * Real.log x)) * (4 * Real.sqrt x) := by
  have hx_pos : 0 < x := by linarith
  have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
  have hZ_nn : 0 ≤ Z_lam (δ * Real.log x) := Z_lam_nonneg (mul_pos hδ hlogx_pos)
  have hPx : (P_x x δ (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)).re ≤
      (11 + Z_lam (δ * Real.log x)) * (2 * Real.sqrt x) := by
    refine (Complex.re_le_norm _).trans ?_
    unfold P_x
    calc ‖∑ p ∈ primeSet x, c_prime x δ p * (p : ℂ) ^ (-(((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I))‖
        ≤ ∑ p ∈ primeSet x, ‖c_prime x δ p * (p : ℂ) ^ (-(((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I))‖ :=
          norm_sum_le _ _
      _ ≤ ∑ p ∈ primeSet x, (11 + Z_lam (δ * Real.log x)) * ((1 : ℝ) / Real.sqrt (p : ℝ)) := by
          refine Finset.sum_le_sum fun p hp => ?_
          have hpr := primeSet_prime x p hp
          have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpr.pos
          have hpx : (p : ℝ) ≤ x :=
            le_trans (by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2) (Nat.floor_le hx_pos.le)
          rw [norm_mul]
          have hcpow : ‖(p : ℂ) ^ (-(((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I))‖ = 1 / Real.sqrt (p : ℝ) := by
            rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hp_pos]
            simp only [Complex.neg_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
              Complex.I_re, Complex.ofReal_im, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero]
            rw [Real.rpow_neg hp_pos.le, ← Real.sqrt_eq_rpow, one_div]
          rw [hcpow]
          have hc_le : ‖c_prime x δ p‖ ≤ 11 + Z_lam (δ * Real.log x) := by
            unfold c_prime
            rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hp_pos _)]
            have hrp : (p : ℝ) ^ (-δ) ≤ 1 :=
              Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hpr.one_le) (by linarith)
            have hb := (abs_b_delta_prime_add_one_le hpr hpx hδ).2
            have hu_le : Real.log (p : ℝ) / Real.log x ≤ 1 :=
              (div_le_one hlogx_pos).mpr (Real.log_le_log hp_pos hpx)
            have h2u : 2 * (Real.log (p : ℝ) / Real.log x) * (1 - Real.log (p : ℝ) / Real.log x) ≤ 1 := by
              nlinarith [sq_nonneg (Real.log (p : ℝ) / Real.log x - 1 / 2)]
            calc |b_delta p x δ| * (p : ℝ) ^ (-δ) ≤ |b_delta p x δ| * 1 :=
                  mul_le_mul_of_nonneg_left hrp (abs_nonneg _)
              _ = |b_delta p x δ| := mul_one _
              _ ≤ 11 + Z_lam (δ * Real.log x) := by nlinarith only [hb, hu_le, h2u, hZ_nn]
          exact mul_le_mul_of_nonneg_right hc_le (by positivity)
      _ = (11 + Z_lam (δ * Real.log x)) * ∑ p ∈ primeSet x, (1 : ℝ) / Real.sqrt (p : ℝ) := (Finset.mul_sum _ _ _).symm
      _ ≤ (11 + Z_lam (δ * Real.log x)) * ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (1 : ℝ) / Real.sqrt (n : ℝ) :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum_of_subset_of_nonneg (fun p hp => by
              have h1 := Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1; exact Finset.mem_Icc.mpr ⟨by omega, h1.2⟩)
              fun _ _ _ => by positivity) (by linarith)
      _ ≤ (11 + Z_lam (δ * Real.log x)) * (2 * Real.sqrt (⌊x⌋₊ : ℝ)) :=
          mul_le_mul_of_nonneg_left (sum_inv_sqrt_Icc_le ⌊x⌋₊) (by linarith)
      _ ≤ (11 + Z_lam (δ * Real.log x)) * (2 * Real.sqrt x) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (Nat.floor_le hx_pos.le)) (by norm_num))
            (by linarith)
  have hQsq : (Q_sq_x x δ (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)).re ≤
      (11 + Z_lam (δ * Real.log x)) * (2 * Real.sqrt x) := by
    refine (Complex.re_le_norm _).trans ?_
    unfold Q_sq_x
    calc ‖∑ p ∈ primeSet (Real.sqrt x), c_primeSq x δ p * ((p ^ 2 : ℕ) : ℂ) ^ (-(((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I))‖
        ≤ ∑ p ∈ primeSet (Real.sqrt x), ‖c_primeSq x δ p * ((p ^ 2 : ℕ) : ℂ) ^ (-(((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I))‖ :=
          norm_sum_le _ _
      _ ≤ ∑ p ∈ primeSet (Real.sqrt x), (11 + Z_lam (δ * Real.log x)) * ((1 : ℝ) / (p : ℝ)) := by
          refine Finset.sum_le_sum fun p hp => ?_
          have hpr := primeSet_prime _ p hp
          have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpr.pos
          have hp_sq_le : (p : ℝ) ^ 2 ≤ x := by
            have h1 : (p : ℝ) ≤ Real.sqrt x :=
              le_trans (by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2) (Nat.floor_le (Real.sqrt_nonneg x))
            have h2 := pow_le_pow_left₀ hp_pos.le h1 2
            rwa [Real.sq_sqrt hx_pos.le] at h2
          rw [norm_mul]
          have hcpow : ‖((p ^ 2 : ℕ) : ℂ) ^ (-(((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I))‖ = 1 / (p : ℝ) := by
            have hp2_pos : (0 : ℝ) < ((p ^ 2 : ℕ) : ℝ) := by exact_mod_cast pow_pos hpr.pos 2
            rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hp2_pos]
            simp only [Complex.neg_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
              Complex.I_re, Complex.ofReal_im, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero]
            rw [Nat.cast_pow, Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow,
              Real.sqrt_sq hp_pos.le, one_div]
          rw [hcpow]
          have hcsq_le : ‖c_primeSq x δ p‖ ≤ 11 + Z_lam (δ * Real.log x) := by
            unfold c_primeSq
            rw [Complex.norm_real, Real.norm_eq_abs,
              MicroWindow.SeamC.b_delta_prime_sq_mul_rpow hpr hp_sq_le,
              abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
            have hu_pos : 0 < 2 * Real.log (p : ℝ) / Real.log x :=
              div_pos (mul_pos (by norm_num) (Real.log_pos (by exact_mod_cast hpr.one_lt))) hlogx_pos
            have hu_le1 : 2 * Real.log (p : ℝ) / Real.log x ≤ 1 := by
              rw [div_le_one hlogx_pos, show 2 * Real.log (p : ℝ) = Real.log ((p : ℝ) ^ 2) by rw [Real.log_pow]; push_cast; ring]
              exact Real.log_le_log (pow_pos hp_pos 2) hp_sq_le
            have hlam := mul_pos hδ hlogx_pos
            have hw_nn : 0 ≤ HardGapBarrier1.w_lambda (δ * Real.log x) (2 * Real.log (p : ℝ) / Real.log x) := by
              rw [← MicroWindow.SeamC.g_lambda_mul_exp_neg]
              exact mul_nonneg (MicroWindow.SeamC.g_lambda_bounds hlam hu_pos hu_le1).1 (Real.exp_pos _).le
            have hw_le := MicroWindow.SeamC.w_lambda_le_uniform hlam hu_pos hu_le1
            have h2u : 2 * (2 * Real.log (p : ℝ) / Real.log x) * (1 - 2 * Real.log (p : ℝ) / Real.log x) ≤ 1 := by
              nlinarith only [sq_nonneg (2 * Real.log (p : ℝ) / Real.log x - 1 / 2)]
            rw [abs_of_nonneg hw_nn]
            nlinarith only [hw_le, h2u, hu_le1, Z_lam_nonneg hlam]
          exact mul_le_mul_of_nonneg_right hcsq_le (by positivity)
      _ = (11 + Z_lam (δ * Real.log x)) * ∑ p ∈ primeSet (Real.sqrt x), (1 : ℝ) / (p : ℝ) := (Finset.mul_sum _ _ _).symm
      _ ≤ (11 + Z_lam (δ * Real.log x)) * (2 * Real.sqrt x) := by
          refine mul_le_mul_of_nonneg_left ?_ (by linarith)
          have h1 : ∑ p ∈ primeSet (Real.sqrt x), (1 : ℝ) / (p : ℝ) ≤
              ∑ p ∈ primeSet (Real.sqrt x), (1 : ℝ) :=
            Finset.sum_le_sum fun p hp => div_le_one_of_le₀ (by exact_mod_cast (primeSet_prime _ p hp).one_le) (by positivity)
          have hcard : ((primeSet (Real.sqrt x)).card : ℝ) ≤ Real.sqrt x := by
            have hsub : primeSet (Real.sqrt x) ⊆ Finset.Icc 1 ⌊Real.sqrt x⌋₊ := fun p hp => by
              have h2 := Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1
              exact Finset.mem_Icc.mpr ⟨by omega, h2.2⟩
            have hc : (primeSet (Real.sqrt x)).card ≤ ⌊Real.sqrt x⌋₊ := by
              simpa [Nat.card_Icc] using Finset.card_le_card hsub
            exact (by exact_mod_cast hc : ((primeSet (Real.sqrt x)).card : ℝ) ≤ (⌊Real.sqrt x⌋₊ : ℝ)).trans
              (Nat.floor_le (Real.sqrt_nonneg x))
          simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at h1
          linarith [Real.sqrt_nonneg x]
  rw [Complex.add_re]; linarith

set_option maxHeartbeats 400000 in
/-- **Deterministic Optimal-`λ_*` Littlewood Ceiling under `HasPolyShiftDom`:**
For any `α_H ∈ (1, 2]`, `A_H > 0`, `D_H ≥ 0` (`θ_H = (α_H - 1) / α_H`), there exist `C_ceil > 0`
and `T₀ ≥ 1000` such that under `RiemannHypothesis`, for all `T ≥ T₀` and any `S` satisfying
`HasPolyShiftDom T S α_H A_H D_H`:
every `ρ₀ ∈ S` with `T ≤ ρ₀.im ≤ 2 * T` obeys
`W_delta (alpha0 T) ρ₀.im ≤ (θ_H / 2) * L_T T + C_ceil * (L_T T * L_3 T / L_2 T)`. -/
theorem W_delta_ceiling_poly {α_H A_H D_H : ℝ} (hα1 : 1 < α_H) (hα2 : α_H ≤ 2)
    (hA : 0 < A_H) (hD : 0 ≤ D_H) :
    ∃ C_ceil T₀ : ℝ, 0 < C_ceil ∧ 1000 ≤ T₀ ∧
      ∀ {T : ℝ} {S : Set ℂ}, RiemannHypothesis → T₀ ≤ T →
        HasPolyShiftDom T S α_H A_H D_H →
        ∀ {ρ₀ : ℂ}, ρ₀ ∈ S → T ≤ ρ₀.im → ρ₀.im ≤ 2 * T →
          W_delta (alpha0 T) ρ₀.im ≤
            (((α_H - 1) / α_H) / 2) * L_T T + C_ceil * (L_T T * L_3 T / L_2 T) := by
  obtain ⟨C_U, hCU_pos, hmaj⟩ := W_delta_opt_lambda_majorant
  set θ_H : ℝ := (α_H - 1) / α_H
  have hα_pos : 0 < α_H := by linarith
  have hθ_pos : 0 < θ_H := div_pos (by linarith) hα_pos
  have hθ_le : θ_H ≤ 1 / 2 := by dsimp only [θ_H]; rw [div_le_iff₀ hα_pos]; linarith
  set C_opt : ℝ := C_opt_shift α_H A_H D_H
  have hCopt_pos : 0 < C_opt := by unfold C_opt C_opt_shift; positivity
  set C_ceil : ℝ := 2 * C_opt + C_U + 40
  -- Choose `T₀` large enough so `L_2 T ≥ 100`, `L_3 T ≤ L_2 T / 8`, and `β = log x / L_T` is small
  set M_req : ℝ := max (1000 : ℝ) (max (α_H * A_H)
    ((2 * Real.pi * (α_H * A_H) ^ (-(1 / α_H))) ^ (1 / θ_H) + (α_H * A_H) ^ (-(1 / α_H)) * 100))
  have hM_ge : (1000 : ℝ) ≤ M_req := le_max_left _ _
  -- Note `L_T T / L_2 T^2 ≥ M_req` once `L_2 T ≥ max 100 (4 M_req)` because `L_T T ≥ (L_2 T)^3 / 6`!
  set L2_req : ℝ := max (100 : ℝ) (10 * M_req + 100)
  set T₀ : ℝ := max 1000 (Real.exp (Real.exp L2_req))
  refine ⟨C_ceil, T₀, by positivity, le_max_left _ _, fun {T S} hRH hT hdom {ρ₀} hS hγ_lo hγ_hi => ?_⟩
  have hT1000 : 1000 ≤ T := (le_max_left _ _).trans hT
  have hTe2 : Real.exp (Real.exp L2_req) ≤ T := (le_max_right _ _).trans hT
  have hT_pos : 0 < T := by linarith
  have hT_pi : 2 * Real.pi < T := by linarith [Real.pi_lt_four]
  have hLT_pos : 0 < L_T T := L_T_pos hT_pi
  have hlogT_ge : Real.exp L2_req ≤ Real.log T := by
    rw [← Real.log_exp (Real.exp L2_req)]; exact Real.log_le_log (Real.exp_pos _) hTe2
  have hL2_ge : L2_req ≤ L_2 T := by
    unfold L_2; rw [← Real.log_exp L2_req]; exact Real.log_le_log (Real.exp_pos _) hlogT_ge
  have hL2_100 : (100 : ℝ) ≤ L_2 T := (le_max_left _ _).trans hL2_ge
  have hL2_pos : 0 < L_2 T := by linarith
  have hL3_pos : 0 < L_3 T := by unfold L_3; exact Real.log_pos (by linarith)
  have hL3_ge1 : 1 ≤ L_3 T := by
    unfold L_3; rw [Real.le_log_iff_exp_le hL2_pos]; linarith [Real.exp_one_lt_d9]
  have hL3_le : L_3 T ≤ (1 / 8 : ℝ) * L_2 T := by
    unfold L_3
    have h1 := Real.log_le_sub_one_of_pos (show 0 < L_2 T / 16 by positivity)
    rw [Real.log_div hL2_pos.ne' (by norm_num)] at h1
    have hlog16 : Real.log 16 ≤ 4 := by
      have h16 : (16 : ℝ) ≤ Real.exp 4 := by
        have hs := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 4) 4
        simp [Finset.sum_range_succ, Nat.factorial] at hs; norm_num at hs; linarith only [hs]
      calc Real.log 16 ≤ Real.log (Real.exp 4) := Real.log_le_log (by norm_num) h16
        _ = 4 := Real.log_exp 4
    linarith only [h1, hlog16, hL2_100]
  have hLT_ge_L2_4 : (L_2 T) ^ 4 ≤ L_T T := by
    have hsum := Real.sum_le_exp_of_nonneg hL2_pos.le 6
    simp [Finset.sum_range_succ, Nat.factorial] at hsum
    have hexp : Real.exp (L_2 T) = Real.log T := Real.exp_log (lt_of_lt_of_le (Real.exp_pos _) hlogT_ge)
    rw [hexp] at hsum
    have hhalf := half_log_le_L_T (by linarith : (100 : ℝ) ≤ T)
    have h5 : 2 * (L_2 T) ^ 4 ≤ (L_2 T) ^ 5 / 120 := by
      have h240 : (240 : ℝ) ≤ L_2 T := by
        have h1 : 10 * M_req + 100 ≤ L_2 T := (le_max_right _ _).trans hL2_ge
        linarith
      nlinarith [pow_nonneg hL2_pos.le 4, show (L_2 T) ^ 5 = L_2 T * (L_2 T) ^ 4 by ring]
    nlinarith [hsum, hhalf, h5, pow_nonneg hL2_pos.le 2, pow_nonneg hL2_pos.le 3, pow_nonneg hL2_pos.le 4]
  -- Pick `x = (L_T T / (L_2 T)^2)^2`
  set y : ℝ := L_T T / (L_2 T) ^ 2
  set x : ℝ := y ^ 2
  have hy_ge_L2sq : (L_2 T) ^ 2 ≤ y := by
    dsimp only [y]; rw [le_div_iff₀ (pow_pos hL2_pos 2)]
    nlinarith [hLT_ge_L2_4, show (L_2 T) ^ 2 * (L_2 T) ^ 2 = (L_2 T) ^ 4 by ring]
  have hy_pos : 0 < y := by nlinarith [hL2_100]
  have hx2 : 2 ≤ x := by
    have hy2 : 2 ≤ y := by nlinarith only [hy_ge_L2sq, hL2_100]
    dsimp only [x]; nlinarith only [hy2]
  have hxT : x ≤ T := by
    have hy_le : y ≤ Real.log T := by
      have h1 : L_T T ≤ Real.log T := L_T_le_log hT_pos
      exact (div_le_self hLT_pos.le (by nlinarith : 1 ≤ (L_2 T) ^ 2)).trans h1
    have hsq : x ≤ (Real.log T) ^ 2 := pow_le_pow_left₀ hy_pos.le hy_le 2
    have hlog2 : (Real.log T) ^ 2 ≤ T := by
      have hlogT_pos : 0 < Real.log T := lt_of_lt_of_le (Real.exp_pos _) hlogT_ge
      have hsum := Real.sum_le_exp_of_nonneg hlogT_pos.le 4
      simp [Finset.sum_range_succ, Nat.factorial] at hsum
      rw [Real.exp_log hT_pos] at hsum
      have hlogT_6 : (6 : ℝ) ≤ Real.log T := by nlinarith [hLT_ge_L2_4, hL2_100, L_T_le_log hT_pos]
      nlinarith [hsum, sq_nonneg (Real.log T), show (Real.log T) ^ 3 = Real.log T * (Real.log T) ^ 2 by ring]
    exact hsq.trans hlog2
  have hlogx_eq : Real.log x = 2 * (Real.log (L_T T) - 2 * L_3 T) := by
    dsimp only [x, y]
    rw [Real.log_pow, Real.log_div hLT_pos.ne' (pow_pos hL2_pos 2).ne', Real.log_pow]
    change (2 : ℕ) * (Real.log (L_T T) - (2 : ℕ) * L_3 T) = _
    push_cast; ring
  have hlogLT_lo : L_2 T - 1 ≤ Real.log (L_T T) := by
    have h1 := half_log_le_L_T (by linarith : (100 : ℝ) ≤ T)
    have hlogT_pos : 0 < Real.log T := lt_of_lt_of_le (Real.exp_pos _) hlogT_ge
    have h2 := Real.log_le_log (div_pos hlogT_pos two_pos) h1
    rw [Real.log_div hlogT_pos.ne' two_ne_zero] at h2
    change L_2 T - Real.log 2 ≤ Real.log (L_T T) at h2
    linarith [Real.log_two_lt_d9]
  have hlogLT_hi : Real.log (L_T T) ≤ L_2 T := by
    unfold L_2; exact Real.log_le_log hLT_pos (L_T_le_log hT_pos)
  have hlogx_lo : 2 * (L_2 T - 3 * L_3 T) ≤ Real.log x := by
    rw [hlogx_eq]; linarith
  have hlogx_half : L_2 T ≤ Real.log x := by linarith
  have hlogx_hi : Real.log x ≤ 2 * L_2 T := by rw [hlogx_eq]; linarith
  set β : ℝ := Real.log x / L_T T
  have hβ_pos : 0 < β := div_pos (by linarith) hLT_pos
  have hβ_ub : β ≤ 2 / (L_2 T) ^ 3 := by
    dsimp only [β]; rw [div_le_div_iff₀ hLT_pos (pow_pos hL2_pos 3)]
    nlinarith only [hlogx_hi, hLT_ge_L2_4, hL2_pos, pow_pos hL2_pos 3, show 2 * L_2 T * (L_2 T) ^ 3 = 2 * (L_2 T) ^ 4 by ring]
  have hL2_M : 10 * M_req ≤ L_2 T := by
    have h1 : 10 * M_req + 100 ≤ L_2 T := (le_max_right _ _).trans hL2_ge
    linarith
  have hβ_inv_M : M_req * β ≤ 1 / 100 := by
    have h1 : M_req * β ≤ M_req * (2 / (L_2 T) ^ 3) := mul_le_mul_of_nonneg_left hβ_ub (by linarith)
    have h2 : M_req * (2 / (L_2 T) ^ 3) ≤ 1 / 100 := by
      rw [mul_div_assoc', div_le_iff₀ (pow_pos hL2_pos 3)]
      have hsq : (10000 : ℝ) ≤ (L_2 T) ^ 2 := by nlinarith only [hL2_100]
      nlinarith only [hL2_M, hsq, hL2_pos, show (L_2 T) ^ 3 = L_2 T * (L_2 T) ^ 2 by ring]
    exact h1.trans h2
  have hβ_le1 : α_H * A_H * β ≤ 1 := by
    have h1 : α_H * A_H ≤ M_req := (le_max_left _ _).trans (le_max_right _ _)
    nlinarith [mul_le_mul_of_nonneg_right h1 hβ_pos.le, hβ_inv_M]
  set b_star : ℝ := optBStar α_H A_H β
  have hb_ge1 : 1 ≤ b_star := by
    dsimp only [b_star, optBStar]
    rw [Real.rpow_neg (by positivity), one_le_inv₀ (Real.rpow_pos_of_pos (by positivity) _)]
    exact Real.rpow_le_one (by positivity) hβ_le1 (by positivity)
  have hlam_le1 : 2 * Real.pi * b_star * β ≤ 1 := by
    have hprod : 2 * Real.pi * b_star * β = (2 * Real.pi * (α_H * A_H) ^ (-(1 / α_H))) * β ^ θ_H := by
      dsimp only [b_star, optBStar, θ_H]
      rw [Real.mul_rpow (by positivity) hβ_pos.le]
      have h1 : β ^ (-(1 / α_H)) * β = β ^ ((α_H - 1) / α_H) := by
        rw [← Real.rpow_add_one hβ_pos.ne']; congr 1
        rw [sub_div, div_self hα_pos.ne']; ring
      calc 2 * Real.pi * ((α_H * A_H) ^ (-(1 / α_H)) * β ^ (-(1 / α_H))) * β
          = 2 * Real.pi * (α_H * A_H) ^ (-(1 / α_H)) * (β ^ (-(1 / α_H)) * β) := by ring
        _ = _ := by rw [h1]
    rw [hprod]
    set K : ℝ := 2 * Real.pi * (α_H * A_H) ^ (-(1 / α_H))
    have hK_pos : 0 < K := by positivity
    have hK_le : K ^ (1 / θ_H) ≤ M_req := by
      have h0 : 0 ≤ (α_H * A_H) ^ (-(1 / α_H)) * 100 := by positivity
      have h1 : K ^ (1 / θ_H) ≤ K ^ (1 / θ_H) + (α_H * A_H) ^ (-(1 / α_H)) * 100 := by linarith only [h0]
      exact h1.trans ((le_max_right _ _).trans (le_max_right _ _))
    have hKβ : K ^ (1 / θ_H) * β ≤ 1 := by nlinarith [mul_le_mul_of_nonneg_right hK_le hβ_pos.le, hβ_inv_M]
    have hpow := Real.rpow_le_one (by positivity) hKβ hθ_pos.le
    rw [Real.mul_rpow (by positivity) hβ_pos.le, ← Real.rpow_mul hK_pos.le,
      one_div_mul_cancel hθ_pos.ne', Real.rpow_one] at hpow
    exact hpow
  have hδ1_le : (1 + b_star) * alpha0 T ≤ 3 / 2 := by
    have hb_le : b_star ≤ (α_H * A_H) ^ (-(1 / α_H)) * (1 / β) := by
      dsimp only [b_star, optBStar]
      rw [Real.mul_rpow (by positivity) hβ_pos.le]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [Real.rpow_neg hβ_pos.le, one_div β]
      refine inv_anti₀ hβ_pos ?_
      have hβ1 : β ≤ 1 := by nlinarith only [hβ_inv_M, hM_ge, hβ_pos]
      calc β = β ^ (1 : ℝ) := (Real.rpow_one β).symm
        _ ≤ β ^ (1 / α_H) := Real.rpow_le_rpow_of_exponent_ge hβ_pos hβ1 ((div_le_one hα_pos).mpr hα1.le)
    have hba : b_star * alpha0 T ≤ 1 / 2 := by
      have h1 : (1 / β) * alpha0 T = 2 * Real.pi / Real.log x := by
        dsimp only [β]; unfold alpha0; field_simp [hLT_pos.ne', (by linarith : Real.log x ≠ 0)]
      have h2 : (α_H * A_H) ^ (-(1 / α_H)) * 100 ≤ M_req := by
        have h0 : 0 ≤ (2 * Real.pi * (α_H * A_H) ^ (-(1 / α_H))) ^ (1 / θ_H) := by positivity
        have ha : (α_H * A_H) ^ (-(1 / α_H)) * 100 ≤
            (2 * Real.pi * (α_H * A_H) ^ (-(1 / α_H))) ^ (1 / θ_H) + (α_H * A_H) ^ (-(1 / α_H)) * 100 := by linarith only [h0]
        exact ha.trans ((le_max_right _ _).trans (le_max_right _ _))
      have h3 : b_star * alpha0 T ≤ (α_H * A_H) ^ (-(1 / α_H)) * (2 * Real.pi / Real.log x) := by
        calc b_star * alpha0 T ≤ ((α_H * A_H) ^ (-(1 / α_H)) * (1 / β)) * alpha0 T :=
              mul_le_mul_of_nonneg_right hb_le (alpha0_pos hT_pi).le
          _ = (α_H * A_H) ^ (-(1 / α_H)) * ((1 / β) * alpha0 T) := by ring
          _ = _ := by rw [h1]
      have h4 : (α_H * A_H) ^ (-(1 / α_H)) * (2 * Real.pi / Real.log x) ≤ 1 / 2 := by
        rw [mul_div_assoc', div_le_iff₀ (by linarith : 0 < Real.log x)]
        nlinarith [h2, hL2_M, hlogx_half, Real.pi_lt_four, Real.rpow_pos_of_pos (mul_pos hα_pos hA) (-(1 / α_H))]
      exact h3.trans h4
    have hα0_le1 : alpha0 T ≤ 1 := by
      unfold alpha0; rw [div_le_one hLT_pos]
      have h4 : (100 : ℝ) ^ 4 ≤ (L_2 T) ^ 4 := pow_le_pow_left₀ (by norm_num) hL2_100 4
      have : (10 : ℝ) ≤ L_T T := by linarith only [hLT_ge_L2_4, h4]
      linarith only [this, Real.pi_lt_four]
    linarith only [hba, hα0_le1]
  set δ₁ : ℝ := (1 + b_star) * alpha0 T
  have hδ1_pos : 0 < δ₁ := mul_pos (by linarith only [hb_ge1]) (alpha0_pos hT_pi)
  have h1 := hmaj hRH hT1000 hx2 hxT hα1 hα2 hA hD hdom hβ_le1 hlam_le1 hδ1_le hS hγ_lo hγ_hi
  have h2 := norm_P_x_add_Q_sq_le hx2 hδ1_pos (t := ρ₀.im)
  have hprime_le : (P_x x δ₁ (((1 / 2 : ℝ) : ℂ) + (ρ₀.im : ℂ) * Complex.I) +
      Q_sq_x x δ₁ (((1 / 2 : ℝ) : ℂ) + (ρ₀.im : ℂ) * Complex.I)).re ≤
      8 * (L_T T / L_2 T) := by
    have hZ2 : 11 + Z_lam (δ₁ * Real.log x) ≤ 2 * L_2 T := by
      have hlam_star_pos : 0 < 2 * Real.pi * b_star * β := by positivity
      have hlam_eq : δ₁ * Real.log x = (1 + b_star) * (2 * Real.pi * β) := by
        dsimp only [δ₁, β]; unfold alpha0; field_simp [hLT_pos.ne']
      have hlam_ge : 2 * Real.pi * b_star * β ≤ δ₁ * Real.log x := by
        rw [hlam_eq]; nlinarith only [Real.pi_pos, hβ_pos]
      have hZa := (MicroWindow.SeamC.Z_lam_anti hlam_star_pos hlam_ge).trans
        (MicroWindow.SeamC.Z_lam_le_log_one_add_inv hlam_star_pos)
      have hinv_le : 1 / (2 * Real.pi * b_star * β) ≤ L_T T := by
        rw [div_le_iff₀ hlam_star_pos]
        dsimp only [β]
        rw [show L_T T * (2 * Real.pi * b_star * (Real.log x / L_T T)) = 2 * Real.pi * b_star * Real.log x by field_simp [hLT_pos.ne']]
        have hge1 : 1 ≤ 2 * Real.pi * b_star := by nlinarith only [Real.pi_gt_three, hb_ge1]
        nlinarith only [hge1, hlogx_half, hL2_100]
      have h1add : 1 + 1 / (2 * Real.pi * b_star * β) ≤ 2 * L_T T := by
        have h4 : (100 : ℝ) ^ 4 ≤ (L_2 T) ^ 4 := pow_le_pow_left₀ (by norm_num) hL2_100 4
        linarith only [hinv_le, hLT_ge_L2_4, h4]
      have hlog_le : Real.log (1 + 1 / (2 * Real.pi * b_star * β)) ≤ Real.log 2 + L_2 T := by
        calc Real.log (1 + 1 / (2 * Real.pi * b_star * β))
            ≤ Real.log (2 * L_T T) := Real.log_le_log (by positivity) h1add
          _ = Real.log 2 + Real.log (L_T T) := Real.log_mul (by norm_num) hLT_pos.ne'
          _ ≤ Real.log 2 + L_2 T := by linarith only [hlogLT_hi]
      linarith only [hZa, hlog_le, Real.log_two_lt_d9, hL2_100]
    have hsrx : Real.sqrt x = L_T T / (L_2 T) ^ 2 := by
      dsimp only [x, y]; exact Real.sqrt_sq hy_pos.le
    calc _ ≤ (11 + Z_lam (δ₁ * Real.log x)) * (4 * Real.sqrt x) := h2
      _ ≤ (2 * L_2 T) * (4 * (L_T T / (L_2 T) ^ 2)) := by
          rw [hsrx]; exact mul_le_mul_of_nonneg_right hZ2 (by positivity)
      _ = 8 * (L_T T / L_2 T) := by field_simp [hL2_pos.ne']; ring
  -- Bound `(θ_H / β) * log(1 / β) ≤ (θ_H / 2) * L_T T + 2 * (L_T T * L_3 T / L_2 T)`
  have hlead_le : (θ_H / β) * Real.log (1 / β) ≤
      (θ_H / 2) * L_T T + 2 * (L_T T * L_3 T / L_2 T) := by
    have hlog_inv : Real.log (1 / β) ≤ L_2 T := by
      have h1 : 1 / β ≤ L_T T := by
        dsimp only [β]; rw [one_div_div, div_le_iff₀ (by linarith only [hlogx_half, hL2_100] : 0 < Real.log x)]
        nlinarith only [hlogx_half, hL2_100, hLT_pos]
      exact (Real.log_le_log (by positivity) h1).trans hlogLT_hi
    have hinv_β_le : 1 / β ≤ L_T T / (2 * (L_2 T - 3 * L_3 T)) := by
      dsimp only [β]; rw [one_div_div]
      exact div_le_div_of_nonneg_left hLT_pos.le (by linarith only [hL3_le, hL2_100]) hlogx_lo
    have hfrac : L_2 T / (2 * (L_2 T - 3 * L_3 T)) ≤ 1 / 2 + 4 * L_3 T / L_2 T := by
      rw [div_le_iff₀ (by linarith only [hL3_le, hL2_100] : 0 < 2 * (L_2 T - 3 * L_3 T))]
      have hrew : (1 / 2 + 4 * L_3 T / L_2 T) * (2 * (L_2 T - 3 * L_3 T)) =
          L_2 T + 5 * L_3 T - 24 * (L_3 T) ^ 2 / L_2 T := by field_simp [hL2_pos.ne']; ring
      rw [hrew]
      have h24 : 24 * (L_3 T) ^ 2 / L_2 T ≤ 3 * L_3 T := by
        rw [div_le_iff₀ hL2_pos]; nlinarith only [hL3_le, hL3_pos]
      linarith only [h24, hL3_pos]
    have hβ1_le : β ≤ 1 := by nlinarith only [hβ_inv_M, hM_ge, hβ_pos]
    have hlogβ_nn : 0 ≤ Real.log (1 / β) := Real.log_nonneg ((one_le_div hβ_pos).mpr hβ1_le)
    have hinv_den_pos : 0 < 2 * (L_2 T - 3 * L_3 T) := by linarith only [hL3_le, hL2_100]
    have hinv_nn : 0 ≤ L_T T / (2 * (L_2 T - 3 * L_3 T)) := div_nonneg hLT_pos.le hinv_den_pos.le
    have hθLT_nn : 0 ≤ θ_H * L_T T := mul_nonneg hθ_pos.le hLT_pos.le
    calc (θ_H / β) * Real.log (1 / β)
        = θ_H * ((1 / β) * Real.log (1 / β)) := by ring
      _ ≤ θ_H * ((L_T T / (2 * (L_2 T - 3 * L_3 T))) * L_2 T) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hinv_β_le hlog_inv hlogβ_nn hinv_nn) hθ_pos.le
      _ = θ_H * L_T T * (L_2 T / (2 * (L_2 T - 3 * L_3 T))) := by ring
      _ ≤ θ_H * L_T T * (1 / 2 + 4 * L_3 T / L_2 T) := mul_le_mul_of_nonneg_left hfrac hθLT_nn
      _ = (θ_H / 2) * L_T T + (4 * θ_H) * (L_T T * L_3 T / L_2 T) := by ring
      _ ≤ (θ_H / 2) * L_T T + 2 * (L_T T * L_3 T / L_2 T) := by
          have h4θ : 4 * θ_H ≤ 2 := by linarith only [hθ_le]
          have hrat_nn : 0 ≤ L_T T * L_3 T / L_2 T := by positivity
          nlinarith only [h4θ, hrat_nn]
  have hinv_β_L2 : 1 / β ≤ L_T T / L_2 T := by
    dsimp only [β]; rw [one_div_div]; exact div_le_div_of_nonneg_left hLT_pos.le hL2_pos hlogx_half
  have hL2_le_L3 : L_T T / L_2 T ≤ L_T T * L_3 T / L_2 T := by
    have : L_T T / L_2 T * 1 ≤ L_T T / L_2 T * L_3 T := mul_le_mul_of_nonneg_left hL3_ge1 (by positivity)
    linarith only [this, show L_T T / L_2 T * L_3 T = L_T T * L_3 T / L_2 T by ring]
  have h1_le_ratio : 1 ≤ L_T T * L_3 T / L_2 T := by
    have h4 : (100 : ℝ) ^ 4 ≤ (L_2 T) ^ 4 := pow_le_pow_left₀ (by norm_num) hL2_100 4
    have h1 : 1 ≤ L_T T / L_2 T := (one_le_div hL2_pos).mpr (by
      have hpow : L_2 T ≤ (L_2 T) ^ 4 := le_self_pow₀ (by linarith only [hL2_100]) (by decide)
      linarith only [hLT_ge_L2_4, hpow])
    linarith only [h1, hL2_le_L3]
  have hCopt_div : C_opt / β ≤ C_opt * (L_T T * L_3 T / L_2 T) := by
    calc C_opt / β = C_opt * (1 / β) := by ring
      _ ≤ C_opt * (L_T T / L_2 T) := mul_le_mul_of_nonneg_left hinv_β_L2 hCopt_pos.le
      _ ≤ C_opt * (L_T T * L_3 T / L_2 T) := mul_le_mul_of_nonneg_left hL2_le_L3 hCopt_pos.le
  have hCceil_bd : 8 * (L_T T / L_2 T) + 2 * (L_T T * L_3 T / L_2 T) +
      C_opt * (L_T T * L_3 T / L_2 T) + C_U + 1 ≤ C_ceil * (L_T T * L_3 T / L_2 T) := by
    dsimp only [C_ceil]
    nlinarith only [hL2_le_L3, h1_le_ratio, hCopt_pos, hCU_pos]
  dsimp only [θ_H, C_opt, β, b_star, δ₁] at hprime_le hlead_le hCopt_div hCceil_bd
  linarith only [h1, hprime_le, hlead_le, hCopt_div, hCceil_bd]

/-- **Sharp `B_2(C₀)` Deterministic Littlewood Ceiling (`V_*^{B₂} ≤ (1/4) L_T + O_{C₀}(L_T L_3 / L_2)`):**
Under `RiemannHypothesis`, for any `C₀ ≥ 2`, there exist `C_ceil > 0` and `T₀ ≥ 1000` such that
for all `T ≥ T₀` and every `ρ₀ ∈ B_2 T C₀` with `T ≤ ρ₀.im ≤ 2 * T`:
`W_delta (alpha0 T) ρ₀.im ≤ (1 / 4) * L_T T + C_ceil * (L_T T * L_3 T / L_2 T)`. -/
theorem W_delta_ceiling_B2 {C₀ : ℝ} (hC₀ : 2 ≤ C₀) :
    ∃ C_ceil T₀ : ℝ, 0 < C_ceil ∧ 1000 ≤ T₀ ∧
      ∀ {T : ℝ}, RiemannHypothesis → T₀ ≤ T →
        ∀ {ρ₀ : ℂ}, ρ₀ ∈ B_2 T C₀ → T ≤ ρ₀.im → ρ₀.im ≤ 2 * T →
          W_delta (alpha0 T) ρ₀.im ≤ (1 / 4 : ℝ) * L_T T + C_ceil * (L_T T * L_3 T / L_2 T) := by
  have hlog : 0 < Real.log C₀ := Real.log_pos (by linarith)
  obtain ⟨C_ceil, T₀, hCc, hT₀, hbd⟩ := W_delta_ceiling_poly (α_H := 2) (A_H := (3 / 2 : ℝ) * Real.log C₀)
    (D_H := 1) (by norm_num) le_rfl (by positivity) (by norm_num)
  refine ⟨C_ceil, T₀, hCc, hT₀, fun {T} hRH hT {ρ₀} hB2 hlo hhi => ?_⟩
  have h := hbd hRH hT (hasPolyShiftDom_B2 hRH (hT₀.trans hT) hC₀) hB2 hlo hhi
  norm_num at h; exact h

/-! ## 4. Concrete Non-Vacuity Witness -/

/-- Concrete non-vacuity witness for `OptLambdaCeiling`:
subset probability `P_disc_sub T (B_2 T 2) ∅ = 0`, `optBStar 2 (3/2 * log 2) (1/100) > 0`,
and existence of the sharp `1/4` Littlewood ceiling on `B_2 T 2`. -/
example :
    P_disc_sub 1000 (B_2 1000 2) ∅ = 0 ∧
    0 < optBStar 2 ((3 / 2 : ℝ) * Real.log 2) (1 / 100) ∧
    (∃ C_ceil T₀ : ℝ, 0 < C_ceil ∧ 1000 ≤ T₀ ∧
      ∀ {T : ℝ}, RiemannHypothesis → T₀ ≤ T →
        ∀ {ρ₀ : ℂ}, ρ₀ ∈ B_2 T 2 → T ≤ ρ₀.im → ρ₀.im ≤ 2 * T →
          W_delta (alpha0 T) ρ₀.im ≤ (1 / 4 : ℝ) * L_T T + C_ceil * (L_T T * L_3 T / L_2 T)) := by
  refine ⟨P_disc_sub_empty 1000 (B_2 1000 2), ?_, W_delta_ceiling_B2 le_rfl⟩
  unfold optBStar
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  positivity

end

end MultiscaleBulk.OptB2Closure
