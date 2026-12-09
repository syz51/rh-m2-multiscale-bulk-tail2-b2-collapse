/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import MultiscaleBulk.OptB2Closure.OptLambdaSeamCCaseA
import Mathlib.Tactic

/-!
# Paper B2-5 v2 — General-`k` Holomorphic Tilted Moments (`OptLambdaSeamCTilted`)

100% pure-Mathlib (`Bucket B = 0`, zero `sorry`, zero proxies) generalization of `F141SeamC`
holomorphic tilted moments from `k = 1/2` to arbitrary `k > 0`:
- `opt_seam_c_tilted_moment_k_disc`: discrete RH BFM Thm. 3.1 tilted moment for `E1_hol_k k N · Q^q`
  with variance exponent `k^2 * σ_{P_1}^2` (arbitrary `k > 0`).
-/

set_option autoImplicit false

open scoped BigOperators ArithmeticFunction Classical
open Complex Real Finset MeasureTheory Set Filter
open HardGapBarrier1
open HardGapBarrier1.LandauGonek
open HardGapBarrier1.HarperComb
open MicroWindow
open MicroWindow.SeamC

namespace MultiscaleBulk.OptB2Closure

noncomputable section

private lemma bfm_len_of_log_pow4 {T : ℝ} {X : ℕ}
    (hT : Real.exp 4 ≤ T) (hX1 : 1 ≤ X) (hX : (X : ℝ) ≤ T / (L_T T) ^ 4) :
    (X : ℝ) * (Real.log ((X : ℝ) * T)) ^ 2 ≤ T := by
  have hT_pos : 0 < T := lt_of_lt_of_le (Real.exp_pos 4) hT
  have hLT4 : 4 ≤ L_T T := by unfold L_T; rw [← Real.log_exp 4]; exact Real.log_le_log (Real.exp_pos 4) hT
  have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast hX1
  have hX_le_T : (X : ℝ) ≤ T := hX.trans (div_le_self hT_pos.le (one_le_pow₀ (by linarith)))
  have hlogXT : Real.log ((X : ℝ) * T) ≤ 2 * L_T T := by
    rw [Real.log_mul hX_pos.ne' hT_pos.ne']
    have hlogX : Real.log (X : ℝ) ≤ L_T T := Real.log_le_log hX_pos hX_le_T
    change Real.log (X : ℝ) + L_T T ≤ 2 * L_T T; linarith
  have hlogXT_nn : 0 ≤ Real.log ((X : ℝ) * T) :=
    Real.log_nonneg (by nlinarith [show (1 : ℝ) ≤ (X : ℝ) by exact_mod_cast hX1,
      show (1 : ℝ) ≤ T by linarith [hT, Real.add_one_le_exp (4 : ℝ)]])
  have hsq : (Real.log ((X : ℝ) * T)) ^ 2 ≤ 4 * (L_T T) ^ 2 := by
    have := pow_le_pow_left₀ hlogXT_nn hlogXT 2; linarith
  calc (X : ℝ) * (Real.log ((X : ℝ) * T)) ^ 2
      ≤ (T / (L_T T) ^ 4) * (4 * (L_T T) ^ 2) := mul_le_mul hX hsq (sq_nonneg _) (by positivity)
    _ = T * (4 / (L_T T) ^ 2) := by field_simp [(by linarith : L_T T ≠ 0)]
    _ ≤ T * 1 := mul_le_mul_of_nonneg_left ((div_le_one (by positivity)).mpr (by nlinarith)) hT_pos.le
    _ = T := mul_one T

/-! ## 1. General-`k` Holomorphic Tilted Moment (Discrete RH) -/

set_option maxHeartbeats 800000 in
/-- **General-`k` Discrete RH BFM Thm. 3.1 Tilted Moment (`E1_hol_k k N · Q^q`):**
Under `RiemannHypothesis`, for ANY `c > 0` and `k > 0`, there exist `C_t ≥ 1` and `T_t` such that
uniformly over `T ≥ T_t`, `c / L_T T ≤ δ ≤ 1/2`, `N : ℕ`, and `Q` disjoint from `primeSet (x0 T)`:
`E_disc T [‖E1_hol_k k N T δ‖² * ‖∑ p ∈ Q, coeff p * p^{-s}‖^{2 q}] ≤`
`  C_t * exp(k^2 * σ_{P_1}^2) * q! * σ_Q^{2 q}`. -/
lemma opt_seam_c_tilted_moment_k_disc {c k : ℝ} (hc : 0 < c) (hk : 0 < k) :
    ∃ C_t T_t : ℝ, 1 ≤ C_t ∧ Real.exp (Real.exp (Real.exp (Real.exp 3))) ≤ T_t ∧
      (RiemannHypothesis → ∀ {T δ : ℝ}, T_t ≤ T → c / L_T T ≤ δ → δ ≤ 1 / 2 →
        ∀ {N : ℕ} {Q : Finset ℕ}, (∀ p ∈ Q, Nat.Prime p) → Disjoint (primeSet (x0 T)) Q →
        ∀ {B_Q q : ℕ}, 1 ≤ B_Q → (∀ p ∈ Q, p ≤ B_Q) → ∀ coeff : ℕ → ℂ,
        ((⌊x0 T⌋₊ ^ N * B_Q ^ q : ℕ) : ℝ) ≤ T / (L_T T) ^ 4 →
        E_disc T (fun t => ‖E1_hol_k k N T δ (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2 *
            ‖∑ p ∈ Q, coeff p * (p : ℂ) ^ (-(((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I))‖ ^ (2 * q)) ≤
          C_t * Real.exp (k ^ 2 * ∑ p ∈ primeSet (x0 T), ‖c_prime (x0 T) δ p‖ ^ 2 / (p : ℝ)) *
            (Nat.factorial q : ℝ) * (∑ p ∈ Q, ‖coeff p‖ ^ 2 / (p : ℝ)) ^ q) := by
  obtain ⟨C_bfm, hCbfm, hbfm⟩ := bfm_shifted_moment_Ncount
  obtain ⟨T_N, hTN100, hTN⟩ := Ncount_lower_bound_of_RvM
  set C_c : ℝ := |Real.log (1 / c)| + 30
  set m_k : ℕ := ⌈17 * k⌉₊ + 2
  set L3_req : ℝ := max (Real.exp 3) (max (C_c + 1000 * (k + 1) ^ 2 + 200)
    (Real.log (((m_k + 3 : ℕ) : ℝ) ^ (m_k + 3) + 10 ^ 26) + 10))
  set T_t : ℝ := max T_N (Real.exp (Real.exp (Real.exp L3_req)))
  have hTe4 : Real.exp (Real.exp (Real.exp (Real.exp 3))) ≤ T_t :=
    (Real.exp_le_exp.mpr (Real.exp_le_exp.mpr (Real.exp_le_exp.mpr (le_max_left _ _)))).trans (le_max_right _ _)
  refine ⟨1 + 20 * (10 / Real.pi + C_bfm), T_t,
    by
      have hpi : (0 : ℝ) ≤ 10 / Real.pi := by positivity
      linarith only [hpi, hCbfm], hTe4,
    fun hRH {T δ} hT hδ_lb hδ_ub {N Q} hQ hdisj {B_Q q} hBQ hQB coeff hlen => ?_⟩
  have hTN_T : T_N ≤ T := (le_max_left _ _).trans hT
  have hTe3 : Real.exp (Real.exp (Real.exp L3_req)) ≤ T := (le_max_right _ _).trans hT
  have hT100 : 100 ≤ T := hTN100.trans hTN_T
  have hT_pos : 0 < T := by linarith
  have hLT_ge : Real.exp (Real.exp L3_req) ≤ L_T T := by
    unfold L_T; rw [← Real.log_exp (Real.exp (Real.exp L3_req))]; exact Real.log_le_log (Real.exp_pos _) hTe3
  have hL2_ge : Real.exp L3_req ≤ L_2 T := by
    unfold L_2 L_T at *; rw [← Real.log_exp (Real.exp L3_req)]; exact Real.log_le_log (Real.exp_pos _) hLT_ge
  have hL3_ge : L3_req ≤ L_3 T := by
    unfold L_3 L_2 at *; rw [← Real.log_exp L3_req]; exact Real.log_le_log (Real.exp_pos _) hL2_ge
  have hL3_big : C_c + 1000 * (k + 1) ^ 2 + 200 ≤ L_3 T :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hL3_ge
  have hL3_200 : 200 ≤ L_3 T := by
    have : 0 ≤ C_c := by dsimp only [C_c]; linarith [abs_nonneg (Real.log (1 / c))]
    nlinarith [hk]
  have hL3_pos : 0 < L_3 T := by linarith
  have hL2_pos : 0 < L_2 T := lt_of_lt_of_le (Real.exp_pos _) hL2_ge
  have hLT_pos : 0 < L_T T := lt_of_lt_of_le (Real.exp_pos _) hLT_ge
  have hδ_pos : 0 < δ := lt_of_lt_of_le (div_pos hc hLT_pos) hδ_lb
  have hL2_gt_L3 : (L_3 T) ^ 4 ≤ L_2 T := by
    have hs := Real.sum_le_exp_of_nonneg hL3_pos.le 6
    simp [Finset.sum_range_succ, Nat.factorial] at hs
    rw [show Real.exp (L_3 T) = L_2 T from Real.exp_log hL2_pos] at hs
    have h1 : (L_3 T) ^ 4 ≤ (L_3 T) ^ 5 / 120 := by
      nlinarith [hL3_200, pow_nonneg hL3_pos.le 4, show (L_3 T) ^ 5 = L_3 T * (L_3 T) ^ 4 by ring]
    nlinarith [hs, h1, hL3_pos, pow_nonneg hL3_pos.le 2, pow_nonneg hL3_pos.le 3, pow_nonneg hL3_pos.le 4]
  have hL2_mk : ((m_k + 3 : ℕ) : ℝ) ^ (m_k + 3) + 10 ^ 26 ≤ L_2 T := by
    have h1 : Real.log (((m_k + 3 : ℕ) : ℝ) ^ (m_k + 3) + 10 ^ 26) ≤ L_3 T := by
      have := (le_max_right _ _).trans ((le_max_right _ _).trans hL3_ge); linarith
    have h2 := Real.exp_le_exp.mpr h1
    rwa [Real.exp_log (by positivity), show Real.exp (L_3 T) = L_2 T from Real.exp_log hL2_pos] at h2
  have hL2_huge : (10 ^ 26 : ℝ) ≤ L_2 T := by linarith [hL2_mk, pow_nonneg (Nat.cast_nonneg (m_k + 3) : (0 : ℝ) ≤ _) (m_k + 3)]
  have hL2_ge1000 : 1000 ≤ L_2 T := le_trans (by norm_num) hL2_huge
  have hbeta0_eq : beta0 T = ((L_2 T) ^ 30)⁻¹ := by
    unfold beta0; rw [show (-30 : ℝ) = -((30 : ℕ) : ℝ) by norm_num, Real.rpow_neg hL2_pos.le, Real.rpow_natCast]
  have hlogx0_eq : Real.log (x0 T) = L_T T / (L_2 T) ^ 30 := by
    unfold x0; rw [Real.log_rpow hT_pos, hbeta0_eq, ← div_eq_inv_mul]; rfl
  have hlogx0_ge : 10 ≤ Real.log (x0 T) := by
    rw [hlogx0_eq, le_div_iff₀ (pow_pos hL2_pos 30)]
    have hLT_exp : (L_2 T / 32) ^ 32 ≤ L_T T := by
      have h2 := pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (L_2 T / 32)] : L_2 T / 32 ≤ Real.exp (L_2 T / 32)) 32
      rw [← Real.exp_nat_mul, show ((32 : ℕ) : ℝ) * (L_2 T / 32) = L_2 T by norm_num; ring,
        show Real.exp (L_2 T) = L_T T from Real.exp_log hLT_pos] at h2; exact h2
    have h32 : 10 * (L_2 T) ^ 30 ≤ (L_2 T / 32) ^ 32 := by
      have hbig : 10 * (32 : ℝ) ^ 32 ≤ (L_2 T) ^ 2 := by nlinarith [hL2_huge]
      rw [div_pow, le_div_iff₀ (by positivity), show (L_2 T) ^ 32 = (L_2 T) ^ 2 * (L_2 T) ^ 30 by ring]
      nlinarith [hbig, pow_nonneg hL2_pos.le 30]
    exact h32.trans hLT_exp
  have hx0_ge2 : 2 ≤ x0 T := by
    have hx0_pos : 0 < x0 T := Real.rpow_pos_of_pos hT_pos _
    rw [← Real.exp_log hx0_pos]
    exact (by linarith [Real.add_one_le_exp (10 : ℝ)] : (2 : ℝ) ≤ Real.exp 10).trans (Real.exp_le_exp.mpr hlogx0_ge)
  set P₁ : Finset ℕ := primeSet (x0 T)
  set B₁ : ℕ := ⌊x0 T⌋₊
  have hB1 : 1 ≤ B₁ := Nat.le_floor (by norm_num; linarith)
  have hP1B : ∀ p ∈ P₁, p ≤ B₁ := fun p hp => (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2
  set X₁ : ℕ := B₁ ^ N
  set X₂ : ℕ := B_Q ^ q
  set X : ℕ := X₁ * X₂
  have hX1 : 1 ≤ X := Nat.mul_pos (pow_pos hB1 N) (pow_pos hBQ q)
  set M₁ : ℝ := 15 + Z_lam (δ * Real.log (x0 T))
  have hM1_ge15 : 15 ≤ M₁ := by dsimp only [M₁]; linarith [Z_lam_nonneg (mul_pos hδ_pos (by linarith : 0 < Real.log (x0 T)))]
  have hM1_pos : 0 < M₁ := by linarith
  set k' : ℝ := k * M₁
  set c' : ℕ → ℂ := fun p => c_prime (x0 T) δ p / (M₁ : ℂ)
  have hc'_le1 : ∀ p ∈ P₁, ‖c' p‖ ≤ 1 := fun p hp => by
    have hpr := primeSet_prime (x0 T) p hp
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpr.pos
    have hpx : (p : ℝ) ≤ x0 T := le_trans (by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2) (Nat.floor_le (by linarith))
    have hcp : ‖c_prime (x0 T) δ p‖ ≤ M₁ := by
      unfold c_prime; rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hp_pos _)]
      have hrp : (p : ℝ) ^ (-δ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hpr.one_le) (by linarith)
      have hb := (abs_b_delta_prime_add_one_le hpr hpx hδ_pos).2
      have hu_le : Real.log (p : ℝ) / Real.log (x0 T) ≤ 1 := (div_le_one (by linarith)).mpr (Real.log_le_log hp_pos hpx)
      have h2u : (Real.log (p : ℝ) / Real.log (x0 T)) * (1 - Real.log (p : ℝ) / Real.log (x0 T)) ≤ 1 / 4 := by
        nlinarith [sq_nonneg (Real.log (p : ℝ) / Real.log (x0 T) - 1 / 2)]
      have hZ_nn : 0 ≤ Z_lam (δ * Real.log (x0 T)) := Z_lam_nonneg (mul_pos hδ_pos (by linarith))
      calc |b_delta p (x0 T) δ| * (p : ℝ) ^ (-δ) ≤ |b_delta p (x0 T) δ| * 1 := mul_le_mul_of_nonneg_left hrp (abs_nonneg _)
        _ = |b_delta p (x0 T) δ| := mul_one _
        _ ≤ M₁ := by dsimp only [M₁]; nlinarith
    dsimp only [c']; rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hM1_pos, div_le_one hM1_pos]; exact hcp
  set a₁ : ℕ → ℂ := blockExpCoeff P₁ k' N c'
  set a₂ : ℕ → ℂ := blockHomCoeff Q q coeff
  set a : ℕ → ℂ := dirichletConv a₁ a₂
  have hX1_sm : ∀ n, isSmoothOn P₁ n → n.primeFactorsList.length ≤ N → n ≤ X₁ := fun n hs hl => smooth_len_le_pow hP1B hB1 hs hl
  have hX2_sm : ∀ n, isSmoothOn Q n → n.primeFactorsList.length ≤ q → n ≤ X₂ := fun n hs hl => smooth_len_le_pow hQB hBQ hs hl
  have ha1_sm : ∀ n, ¬isSmoothOn P₁ n → a₁ n = 0 := fun n h => by unfold a₁ blockExpCoeff; simp [h]
  have ha2_sm : ∀ n, ¬isSmoothOn Q n → a₂ n = 0 := fun n h => by unfold a₂ blockHomCoeff; simp [h]
  have ha1_X : ∀ n, X₁ < n → a₁ n = 0 := fun n hgt => by unfold a₁ blockExpCoeff; rw [ite_eq_right_iff]; exact fun hc' => absurd (hX1_sm n hc'.1 hc'.2) (not_le.mpr hgt)
  have ha2_X : ∀ n, X₂ < n → a₂ n = 0 := fun n hgt => by unfold a₂ blockHomCoeff; rw [ite_eq_right_iff]; exact fun hc' => absurd (hX2_sm n hc'.1 hc'.2.le) (not_le.mpr hgt)
  have hpoly : ∀ t : ℝ,
      ‖E1_hol_k k N T δ (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2 *
        ‖∑ p ∈ Q, coeff p * (p : ℂ) ^ (-(((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I))‖ ^ (2 * q) =
      ‖dirichletPolyAt X a (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2 := fun t => by
    set s : ℂ := ((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I
    rw [dirichletPolyAt_dirichletConv le_rfl ha1_X ha2_X s,
      dirichletPolyAt_blockExp_eq (primeSet_prime (x0 T)) k' N X₁ c' s hX1_sm,
      dirichletPolyAt_blockHom_eq hQ q X₂ coeff s hX2_sm, norm_mul, mul_pow, norm_pow, ← pow_mul, mul_comm q 2]
    have hE_eq : truncExp N ((k' : ℂ) * ∑ p ∈ P₁, c' p * (p : ℂ) ^ (-s)) = E1_hol_k k N T δ s := by
      unfold E1_hol_k P_1 P_x
      refine congrArg (truncExp N) ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      have hM_ne : (M₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hM1_pos.ne'
      dsimp only [k', c']
      calc ((k * M₁ : ℝ) : ℂ) * (c_prime (x0 T) δ p / (M₁ : ℂ) * (p : ℂ) ^ (-s))
          = (k : ℂ) * ((M₁ : ℂ) * (c_prime (x0 T) δ p / (M₁ : ℂ))) * (p : ℂ) ^ (-s) := by push_cast; ring
        _ = (k : ℂ) * (c_prime (x0 T) δ p * (p : ℂ) ^ (-s)) := by rw [mul_div_cancel₀ _ hM_ne]; ring
    rw [hE_eq]
  have hdiag : dirichletPolyDiag X a ≤
      Real.exp (k ^ 2 * ∑ p ∈ P₁, ‖c_prime (x0 T) δ p‖ ^ 2 / (p : ℝ)) *
        ((Nat.factorial q : ℝ) * (∑ p ∈ Q, ‖coeff p‖ ^ 2 / (p : ℝ)) ^ q) := by
    rw [dirichletPolyDiag_dirichletConv hdisj le_rfl ha1_sm ha2_sm ha1_X ha2_X]
    have h1 := dirichletPolyDiag_blockExp_le (primeSet_prime (x0 T)) k' N X₁ c' hX1_sm
    have h1eq : k' ^ 2 * ∑ p ∈ P₁, ‖c' p‖ ^ 2 / (p : ℝ) =
        k ^ 2 * ∑ p ∈ P₁, ‖c_prime (x0 T) δ p‖ ^ 2 / (p : ℝ) := by
      have hterm : ∀ p ∈ P₁, k' ^ 2 * (‖c' p‖ ^ 2 / (p : ℝ)) = k ^ 2 * (‖c_prime (x0 T) δ p‖ ^ 2 / (p : ℝ)) := fun p _ => by
        have hcn : ‖c' p‖ = ‖c_prime (x0 T) δ p‖ / M₁ := by
          change ‖c_prime (x0 T) δ p / (M₁ : ℂ)‖ = ‖c_prime (x0 T) δ p‖ / M₁
          rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hM1_pos]
        rw [hcn, div_pow]
        change (k * M₁) ^ 2 * (‖c_prime (x0 T) δ p‖ ^ 2 / M₁ ^ 2 / (p : ℝ)) =
          k ^ 2 * (‖c_prime (x0 T) δ p‖ ^ 2 / (p : ℝ))
        have hM2 : M₁ ^ 2 ≠ 0 := pow_ne_zero 2 hM1_pos.ne'
        calc (k * M₁) ^ 2 * (‖c_prime (x0 T) δ p‖ ^ 2 / M₁ ^ 2 / (p : ℝ))
            = k ^ 2 * (M₁ ^ 2 / M₁ ^ 2) * (‖c_prime (x0 T) δ p‖ ^ 2 / (p : ℝ)) := by ring
          _ = k ^ 2 * (‖c_prime (x0 T) δ p‖ ^ 2 / (p : ℝ)) := by rw [div_self hM2, mul_one]
      rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl hterm
    rw [h1eq] at h1
    exact mul_le_mul h1 (dirichletPolyDiag_blockHom_le hQ q X₂ coeff hX2_sm) (dirichletPolyDiag_nonneg X₂ a₂) (Real.exp_pos _).le
  by_cases hX2 : 2 ≤ X
  · have ha_rec : ∀ p r n : ℕ, Nat.Prime p → 1 ≤ r → 1 ≤ n → a n ≠ 0 →
        ‖a (p ^ r * n)‖ ≤ k' ^ r / (Nat.factorial r : ℝ) * ‖a n‖ :=
      dirichletConv_prime_pow_rec hdisj (by positivity) ha1_sm ha2_sm
        (blockExpCoeff_prime_pow_rec (by positivity) N hc'_le1)
        (fun p r n hp hr hn han => by dsimp only [a₂] at han ⊢; rw [blockHomCoeff_prime_pow_zero p r n hp hr hn han, norm_zero]; positivity)
    have ha_vanish : ∀ p n : ℕ, Nat.Prime p → 1 ≤ n → a n ≠ 0 → x0 T < (p : ℝ) → a (p * n) = 0 := fun p n hp hn han hpgt => by
      have hp_not_P1 : p ∉ P₁ := fun hp1 => by
        have hle : (p : ℝ) ≤ x0 T := le_trans (by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hp1).1).2) (Nat.floor_le (by linarith))
        linarith
      by_cases hpQ : p ∈ Q
      · unfold a dirichletConv
        refine Finset.sum_eq_zero fun d hd => ?_
        by_cases ha1d : a₁ d = 0
        · simp [ha1d]
        have hd_sm : isSmoothOn P₁ d := by by_contra hnot; exact ha1d (ha1_sm d hnot)
        have hd_dvd : d ∣ p * n := (Nat.mem_divisors.mp hd).1
        have hp_not_dvd_d : ¬(p ∣ d) := fun hpd => hp_not_P1 (hd_sm.2 p (Nat.mem_primeFactors.mpr ⟨hp, hpd, by have := hd_sm.1; omega⟩))
        have hd_dvd_n : d ∣ n := (hp.coprime_iff_not_dvd.mpr hp_not_dvd_d).symm.dvd_of_dvd_mul_left hd_dvd
        rw [Nat.mul_div_assoc p hd_dvd_n]
        by_cases ha2q : a₂ (n / d) = 0
        · by_cases ha2pq : a₂ (p * (n / d)) = 0
          · rw [ha2pq, mul_zero]
          · exfalso
            have hpnd_sm : isSmoothOn Q (p * (n / d)) := by by_contra hnot; exact ha2pq (ha2_sm _ hnot)
            have hnd1 : 1 ≤ n / d := Nat.div_pos (Nat.le_of_dvd (by omega) hd_dvd_n) hd_sm.1
            have hnd_sm : isSmoothOn Q (n / d) := ⟨hnd1, fun r hr => hpnd_sm.2 r
              (Nat.mem_primeFactors.mpr ⟨(Nat.mem_primeFactors.mp hr).1, dvd_mul_of_dvd_right (Nat.mem_primeFactors.mp hr).2.1 p, by have := hpnd_sm.1; omega⟩)⟩
            have han_eq : a n = a₁ d * a₂ (n / d) := by
              conv_lhs => rw [← Nat.mul_div_cancel' hd_dvd_n]
              exact dirichletConv_mul_of_disjoint hdisj ha1_sm ha2_sm hd_sm hnd_sm
            exact han (by rw [han_eq, ha2q, mul_zero])
        · have hnd1 : 1 ≤ n / d := Nat.div_pos (Nat.le_of_dvd (by omega) hd_dvd_n) hd_sm.1
          have h0 := blockHomCoeff_prime_pow_zero (P := Q) (m := q) (c := coeff) p 1 (n / d) hp le_rfl hnd1 ha2q
          rw [pow_one] at h0; dsimp only [a₂]; rw [h0, mul_zero]
      · apply dirichletConv_smooth ha1_sm ha2_sm (p * n); intro hsm
        rcases Finset.mem_union.mp (hsm.2 p (Nat.mem_primeFactors.mpr ⟨hp, dvd_mul_right p n, by have := hsm.1; omega⟩)) with h1 | h2
        · exact hp_not_P1 h1
        · exact hpQ h2
    have hshift := seam_c_tilted_shift_bound (X := X) (B := x0 T) (k := k') (by linarith) (by positivity) a ha_vanish ha_rec
    have hk'_le : k' ≤ 34 * k * L_3 T := by
      have hlam_ge : c * beta0 T ≤ δ * Real.log (x0 T) := by
        unfold x0; rw [Real.log_rpow hT_pos]
        have h1 := mul_le_mul_of_nonneg_right hδ_lb (show 0 ≤ beta0 T * L_T T by unfold beta0; positivity)
        have h2 : c / L_T T * (beta0 T * L_T T) = c * beta0 T := by field_simp [hLT_pos.ne']
        change c * beta0 T ≤ δ * (beta0 T * L_T T); linarith
      have hZ := (Z_lam_anti (by unfold beta0; positivity) hlam_ge).trans (Z_lam_le_log_one_add_inv (by unfold beta0; positivity))
      have hinv : 1 / (c * beta0 T) = (1 / c) * (L_2 T) ^ 30 := by rw [hbeta0_eq]; field_simp [hc.ne', (pow_pos hL2_pos 30).ne']
      rw [hinv] at hZ
      have h1add : 1 + (1 / c) * (L_2 T) ^ 30 ≤ (1 + 1 / c) * (L_2 T) ^ 30 := by
        nlinarith [one_le_pow₀ (by linarith : (1 : ℝ) ≤ L_2 T) (n := 30), show 0 ≤ 1 / c by positivity]
      have hlog_c : Real.log (1 + 1 / c) ≤ |Real.log (1 / c)| + 2 := by
        have hlog2 : Real.log 2 ≤ 2 := (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
        by_cases hc1 : 1 / c ≤ 1
        · have hle2 : 1 + 1 / c ≤ 2 := by linarith only [hc1]
          exact (Real.log_le_log (by positivity) hle2).trans (by linarith only [hlog2, abs_nonneg (Real.log (1 / c))])
        · push Not at hc1
          calc Real.log (1 + 1 / c) ≤ Real.log (2 * (1 / c)) := Real.log_le_log (by positivity) (by linarith)
            _ = Real.log 2 + Real.log (1 / c) := Real.log_mul (by norm_num) (by positivity)
            _ ≤ |Real.log (1 / c)| + 2 := by linarith [le_abs_self (Real.log (1 / c))]
      have hZ_bd : Z_lam (δ * Real.log (x0 T)) ≤ |Real.log (1 / c)| + 2 + 30 * L_3 T := by
        calc Z_lam (δ * Real.log (x0 T)) ≤ Real.log ((1 + 1 / c) * (L_2 T) ^ 30) := hZ.trans (Real.log_le_log (by positivity) h1add)
          _ = Real.log (1 + 1 / c) + 30 * L_3 T := by rw [Real.log_mul (by positivity) (pow_pos hL2_pos 30).ne', Real.log_pow]; norm_num; rfl
          _ ≤ |Real.log (1 / c)| + 2 + 30 * L_3 T := by linarith
      have hM1_le : M₁ ≤ 34 * L_3 T := by
        dsimp only [M₁, C_c] at *
        have h1 : 0 ≤ 1000 * (k + 1) ^ 2 := by positivity
        linarith only [hZ_bd, hL3_big, h1, hL3_200]
      dsimp only [k']; nlinarith only [hM1_le, hk]
    have hshift_div : |dirichletPolyShift X a| ≤ 10 * L_T T * dirichletPolyDiag X a := by
      have hterm1 : k' * (Real.log (x0 T) + Real.log 4 + 4) ≤ 5 * L_T T := by
        have h4 : Real.log 4 + 4 ≤ 10 := by linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)]
        have hsum_le : Real.log (x0 T) + Real.log 4 + 4 ≤ 2 * (L_T T / (L_2 T) ^ 30) := by
          rw [hlogx0_eq] at hlogx0_ge ⊢; linarith only [h4, hlogx0_ge]
        have hkL2 : 34 * k * L_3 T ≤ (L_2 T) ^ 30 := by
          have h1 : (L_2 T) ^ 1 ≤ (L_2 T) ^ 30 := pow_le_pow_right₀ (by linarith only [hL2_ge1000]) (by norm_num)
          have h2 : 34 * k * L_3 T ≤ (L_3 T) ^ 4 := by
            have h3 : 34 * k ≤ L_3 T := by
              have : 0 ≤ C_c := by dsimp only [C_c]; linarith only [abs_nonneg (Real.log (1 / c))]
              nlinarith only [hL3_big, hk, this]
            have h4' : (L_3 T) ^ 2 ≤ (L_3 T) ^ 4 := pow_le_pow_right₀ (by linarith only [hL3_200]) (by decide)
            nlinarith only [mul_le_mul_of_nonneg_right h3 hL3_pos.le, h4']
          linarith only [h1, h2, hL2_gt_L3, pow_one (L_2 T)]
        calc k' * (Real.log (x0 T) + Real.log 4 + 4) ≤ (34 * k * L_3 T) * (2 * (L_T T / (L_2 T) ^ 30)) :=
              mul_le_mul hk'_le hsum_le (by linarith only [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 4), hlogx0_ge, hL2_pos]) (by positivity)
          _ ≤ (L_2 T) ^ 30 * (2 * (L_T T / (L_2 T) ^ 30)) := mul_le_mul_of_nonneg_right hkL2 (by positivity)
          _ = 2 * L_T T := by field_simp [(pow_pos hL2_pos 30).ne']
          _ ≤ 5 * L_T T := by linarith only [hLT_pos]
      have hterm2 : 100 * k' ^ 2 * Real.exp (k' / 2) ≤ 5 * L_T T := by
        have hexp_k : Real.exp (k' / 2) ≤ (L_2 T) ^ m_k := by
          have h17 : 17 * k ≤ (m_k : ℝ) := by dsimp only [m_k]; push_cast; linarith only [Nat.le_ceil (17 * k)]
          calc Real.exp (k' / 2) ≤ Real.exp ((m_k : ℝ) * L_3 T) := Real.exp_le_exp.mpr (by nlinarith only [hk'_le, h17, hL3_pos])
            _ = (L_2 T) ^ m_k := by rw [Real.exp_nat_mul, show Real.exp (L_3 T) = L_2 T from Real.exp_log hL2_pos]
        have hk2 : 100 * k' ^ 2 ≤ (L_2 T) ^ 2 := by
          have h1 : 100 * (34 * k) ^ 2 ≤ (L_3 T) ^ 2 := by
            have h0 : 0 ≤ C_c := by dsimp only [C_c]; linarith only [abs_nonneg (Real.log (1 / c))]
            have h34 : 340 * k ≤ L_3 T := by nlinarith only [hL3_big, hk, h0]
            have := pow_le_pow_left₀ (by positivity) h34 2; linarith only [this]
          have h2 : 100 * k' ^ 2 ≤ (L_3 T) ^ 4 := by
            have hsq := pow_le_pow_left₀ (by positivity) hk'_le 2
            have hm := mul_le_mul_of_nonneg_right h1 (sq_nonneg (L_3 T))
            nlinarith only [hsq, hm, show (L_3 T) ^ 4 = (L_3 T) ^ 2 * (L_3 T) ^ 2 by ring]
          nlinarith only [h2, hL2_gt_L3, hL2_ge1000]
        have hmk2 : (L_2 T) ^ (m_k + 2) ≤ L_T T := by
          set d : ℕ := m_k + 3
          have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
          have h2 := pow_le_pow_left₀ (by positivity) (by linarith only [Real.add_one_le_exp (L_2 T / (d : ℝ))] : L_2 T / (d : ℝ) ≤ Real.exp (L_2 T / (d : ℝ))) d
          rw [← Real.exp_nat_mul, mul_div_cancel₀ _ hd_pos.ne', show Real.exp (L_2 T) = L_T T from Real.exp_log hLT_pos,
            div_pow, div_le_iff₀ (pow_pos hd_pos d)] at h2
          have hd_le : (d : ℝ) ^ d ≤ L_2 T := by dsimp only [d]; linarith only [hL2_mk]
          have h3 : (L_2 T) ^ (m_k + 2) * (d : ℝ) ^ d ≤ (L_2 T) ^ d := by
            calc (L_2 T) ^ (m_k + 2) * (d : ℝ) ^ d
                ≤ (L_2 T) ^ (m_k + 2) * L_2 T := mul_le_mul_of_nonneg_left hd_le (pow_nonneg hL2_pos.le _)
              _ = (L_2 T) ^ ((m_k + 2) + 1) := (pow_succ (L_2 T) (m_k + 2)).symm
              _ = (L_2 T) ^ d := rfl
          exact le_of_mul_le_mul_right (h3.trans h2) (pow_pos hd_pos d)
        calc 100 * k' ^ 2 * Real.exp (k' / 2) ≤ (L_2 T) ^ 2 * (L_2 T) ^ m_k := mul_le_mul hk2 hexp_k (Real.exp_pos _).le (by positivity)
          _ = (L_2 T) ^ (m_k + 2) := by rw [← pow_add]; ring
          _ ≤ 5 * L_T T := by linarith only [hmk2, hLT_pos]
      exact hshift.trans (mul_le_mul_of_nonneg_right (by linarith only [hterm1, hterm2]) (dirichletPolyDiag_nonneg X a))
    have hTe4_simple : Real.exp 4 ≤ T := by
      have h1 : (4 : ℝ) ≤ Real.exp (Real.exp L3_req) := by
        have h200 : (200 : ℝ) ≤ L3_req := by
          have : 0 ≤ C_c := by dsimp only [C_c]; linarith only [abs_nonneg (Real.log (1 / c))]
          exact le_trans (by nlinarith only [hk, this]) ((le_max_left _ _).trans (le_max_right _ _))
        linarith only [Real.add_one_le_exp (Real.exp L3_req), Real.add_one_le_exp L3_req, h200]
      exact (Real.exp_le_exp.mpr h1).trans hTe3
    have hXlen := bfm_len_of_log_pow4 hTe4_simple hX1 hlen
    have hbfm_bd := hbfm hRH X T a hX2 (by linarith only [hT100])
    have hN_lb : T * L_T T / 20 ≤ (Zeta23.Ncount T (2 * T) : ℝ) := hTN hTN_T
    have hN_pos : 0 < (Zeta23.Ncount T (2 * T) : ℝ) := by linarith only [hN_lb, mul_pos hT_pos hLT_pos]
    simp_rw [hpoly]; unfold E_disc
    have hsum_eq_rho :
        ∑ ρ ∈ (Zeta23.zerosIn_finite T (2 * T)).toFinset, (Zeta23.zeroMult ρ : ℝ) * ‖dirichletPolyAt X a (((1 / 2 : ℝ) : ℂ) + (ρ.im : ℂ) * Complex.I)‖ ^ 2 =
        ∑ ρ ∈ (Zeta23.zerosIn_finite T (2 * T)).toFinset, (Zeta23.zeroMult ρ : ℝ) * ‖dirichletPolyAt X a ρ‖ ^ 2 := by
      refine Finset.sum_congr rfl fun ρ hρ => ?_
      have hnt := ((Zeta23.zerosIn_finite T (2 * T)).mem_toFinset.mp hρ).1
      have hre : ρ.re = 1 / 2 := hRH ρ hnt.1
        (fun ⟨n, hn⟩ => by have h := congrArg Complex.re hn; simp at h; linarith [hnt.2.1])
        (fun h1 => by have h := congrArg Complex.re h1; simp at h; linarith [hnt.2.2])
      rw [show (((1 / 2 : ℝ) : ℂ) + (ρ.im : ℂ) * Complex.I) = ρ by apply Complex.ext <;> simp [hre]]
    rw [hsum_eq_rho]
    have hsum_le : ∑ ρ ∈ (Zeta23.zerosIn_finite T (2 * T)).toFinset, (Zeta23.zeroMult ρ : ℝ) * ‖dirichletPolyAt X a ρ‖ ^ 2 ≤
        ((Zeta23.Ncount T (2 * T) : ℝ) + (10 / Real.pi + C_bfm) * (T * L_T T)) * dirichletPolyDiag X a := by
      have h1 := (abs_le.mp hbfm_bd).2
      have h2 : -(T / Real.pi * dirichletPolyShift X a) ≤ (10 / Real.pi) * (T * L_T T) * dirichletPolyDiag X a := by
        have h3 := (abs_le.mp hshift_div).1
        have h4 := mul_le_mul_of_nonneg_left (show -dirichletPolyShift X a ≤ 10 * L_T T * dirichletPolyDiag X a by linarith only [h3]) (show 0 ≤ T / Real.pi by positivity)
        have hrew1 : T / Real.pi * -dirichletPolyShift X a = -(T / Real.pi * dirichletPolyShift X a) := by ring
        have hrew2 : T / Real.pi * (10 * L_T T * dirichletPolyDiag X a) = (10 / Real.pi) * (T * L_T T) * dirichletPolyDiag X a := by ring
        linarith only [h4, hrew1, hrew2]
      have hLT1 : 1 ≤ L_T T := by linarith only [hLT_ge, Real.add_one_le_exp (Real.exp L3_req), Real.exp_pos L3_req]
      have h3 : C_bfm * (X : ℝ) * (Real.log ((X : ℝ) * T)) ^ 2 * dirichletPolyDiag X a ≤ C_bfm * (T * L_T T) * dirichletPolyDiag X a := by
        have hXT : (X : ℝ) * (Real.log ((X : ℝ) * T)) ^ 2 ≤ T * L_T T := hXlen.trans (by nlinarith only [hT_pos, hLT1])
        have h5 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hXT hCbfm.le) (dirichletPolyDiag_nonneg X a)
        linarith only [h5, show C_bfm * ((X : ℝ) * (Real.log ((X : ℝ) * T)) ^ 2) * dirichletPolyDiag X a =
          C_bfm * (X : ℝ) * (Real.log ((X : ℝ) * T)) ^ 2 * dirichletPolyDiag X a by ring]
      have hrew : ((Zeta23.Ncount T (2 * T) : ℝ) + (10 / Real.pi + C_bfm) * (T * L_T T)) * dirichletPolyDiag X a =
          (Zeta23.Ncount T (2 * T) : ℝ) * dirichletPolyDiag X a + (10 / Real.pi) * (T * L_T T) * dirichletPolyDiag X a +
          C_bfm * (T * L_T T) * dirichletPolyDiag X a := by ring
      linarith only [h1, h2, h3, hrew]
    have hdiv := div_le_div_of_nonneg_right hsum_le hN_pos.le
    have hratio : ((Zeta23.Ncount T (2 * T) : ℝ) + (10 / Real.pi + C_bfm) * (T * L_T T)) / (Zeta23.Ncount T (2 * T) : ℝ) ≤
        1 + 20 * (10 / Real.pi + C_bfm) := by
      rw [add_div, div_self hN_pos.ne']
      have : (10 / Real.pi + C_bfm) * (T * L_T T) / (Zeta23.Ncount T (2 * T) : ℝ) ≤ 20 * (10 / Real.pi + C_bfm) := by
        rw [div_le_iff₀ hN_pos]; nlinarith only [hN_lb, show (0 : ℝ) ≤ 10 / Real.pi + C_bfm by positivity]
      linarith only [this]
    have hstep1 : (((Zeta23.Ncount T (2 * T) : ℝ) + (10 / Real.pi + C_bfm) * (T * L_T T)) * dirichletPolyDiag X a) /
        (Zeta23.Ncount T (2 * T) : ℝ) ≤ (1 + 20 * (10 / Real.pi + C_bfm)) * dirichletPolyDiag X a := by
      rw [mul_div_right_comm]
      exact mul_le_mul_of_nonneg_right hratio (dirichletPolyDiag_nonneg X a)
    have hstep := hdiv.trans hstep1
    have hC_pos : 0 < 1 + 20 * (10 / Real.pi + C_bfm) := by positivity
    exact hstep.trans ((mul_le_mul_of_nonneg_left hdiag hC_pos.le).trans_eq (by ring))
  · have hXeq1 : X = 1 := by omega
    have hconst : ∀ t : ℝ, ‖dirichletPolyAt X a (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2 = dirichletPolyDiag X a := fun t => by
      rw [hXeq1]; unfold dirichletPolyAt dirichletPolyDiag; simp
    simp_rw [hpoly, hconst]; unfold E_disc
    have hN_eq : (Zeta23.Ncount T (2 * T) : ℝ) = ∑ ρ ∈ (Zeta23.zerosIn_finite T (2 * T)).toFinset, (Zeta23.zeroMult ρ : ℝ) := by
      rw [Zeta23.Ncount, finsum_mem_eq_finite_toFinset_sum _ (Zeta23.zerosIn_finite T (2 * T))]; push_cast; rfl
    have hN_pos : 0 < (Zeta23.Ncount T (2 * T) : ℝ) := by
      have hN_lb : T * L_T T / 20 ≤ (Zeta23.Ncount T (2 * T) : ℝ) := hTN hTN_T
      linarith only [hN_lb, mul_pos hT_pos hLT_pos]
    rw [← Finset.sum_mul, ← hN_eq, mul_div_cancel_left₀ _ hN_pos.ne']
    have h1 : dirichletPolyDiag X a ≤ (1 + 20 * (10 / Real.pi + C_bfm)) * dirichletPolyDiag X a := by
      have hpi_nn : (0 : ℝ) ≤ 10 / Real.pi := by positivity
      exact le_mul_of_one_le_left (dirichletPolyDiag_nonneg X a) (by linarith only [hpi_nn, hCbfm])
    exact h1.trans ((mul_le_mul_of_nonneg_left hdiag (by positivity)).trans_eq (by ring))

/-- Non-vacuity witness: `opt_seam_c_tilted_moment_k_disc` at `c = 2π, k = 1`. -/
example : ∃ C_t T_t : ℝ, 1 ≤ C_t ∧ Real.exp (Real.exp (Real.exp (Real.exp 3))) ≤ T_t := by
  obtain ⟨C_t, T_t, hCt, hTt, _⟩ := opt_seam_c_tilted_moment_k_disc (c := 2 * Real.pi) (k := 1) (by positivity) one_pos
  exact ⟨C_t, T_t, hCt, hTt⟩
end
end MultiscaleBulk.OptB2Closure
