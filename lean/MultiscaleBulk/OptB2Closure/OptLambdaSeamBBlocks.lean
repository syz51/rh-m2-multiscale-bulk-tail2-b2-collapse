/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import MultiscaleBulk.OptB2Closure.OptLambdaSeamA
import MultiscaleBulk.OptB2Closure.OptLambdaShellEngine
import MicroWindow.SeamAB.SeamBProp34

/-!
# Paper B2-5 v2.0.0 — Optimal-`λ_*` Seam (b) Block Bounds (`OptLambdaSeamBBlocks`)

Modular helper shard for `OptLambdaSeamAB` containing:
- Prime / prime-square splitting identity `P_x_add_Q_sq_sub_S_ell_x` and `alpha0_micro_window_bounds`,
- Localized `G_ell_j` block probability bounds `opt_seam_b_Esq_prob_le`, `opt_seam_b_E0_prob_le`,
  and `opt_seam_b_Er_sum_prob_le` via `prop32_G_ell_j_prime{,Sq}_block_prob_of_bound`.
-/

set_option autoImplicit false

open scoped BigOperators Classical
open Complex Real Finset MeasureTheory Set
open MultiscaleBulk.Bulk
open HardGapBarrier1
open MicroWindow
open MicroWindow.RationalMVT
open MicroWindow.SeamC
  (W_delta P_x Q_sq_x c_prime c_primeSq b_delta Z_lam Z_lam_nonneg
   primeSet primeSet_prime primeIoc primeIoc_prime abs_b_delta_prime_add_one_le
   L_delta P_disc E_disc E_cont)
open MicroWindow.Localization
open MicroWindow.SeamAB

namespace MultiscaleBulk.OptB2Closure

noncomputable section

/-! ## 1. Prime-Block Split & Canonical-Scale Helpers -/

private lemma cpow_split_half {p : ℕ} (hp : 0 < p) (t : ℝ) :
    (p : ℂ) ^ (-(((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)) =
      (((p : ℝ) : ℂ) ^ (-(1 / 2 : ℝ) : ℂ)) * (p : ℂ) ^ (-(t : ℂ) * Complex.I) := by
  have hp_ne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
  rw [show -(((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I) = (-(1 / 2 : ℝ) : ℂ) + -(t : ℂ) * Complex.I by ring,
    Complex.cpow_add _ _ hp_ne, Complex.ofReal_natCast]

private lemma cpow_sq_split_one {p : ℕ} (hp : 0 < p) (t : ℝ) :
    ((p ^ 2 : ℕ) : ℂ) ^ (-(((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)) =
      (((p : ℝ) : ℂ) ^ (-1 : ℂ)) * ((p ^ 2 : ℕ) : ℂ) ^ (-(t : ℂ) * Complex.I) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp
  have hp2_ne : ((p ^ 2 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (pow_ne_zero 2 hp.ne')
  rw [show -(((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I) = (-(1 / 2 : ℝ) : ℂ) + -(t : ℂ) * Complex.I by ring,
    Complex.cpow_add _ _ hp2_ne]
  congr 1
  have h1 : (((p : ℝ) ^ 2 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) = (p : ℝ) ^ (-1 : ℝ) := by
    rw [← Real.rpow_natCast (p : ℝ) 2, ← Real.rpow_mul hp_pos.le]; norm_num
  have h2 : ((p ^ 2 : ℕ) : ℂ) = (((p : ℝ) ^ 2 : ℝ) : ℂ) := by push_cast; rfl
  rw [h2, show (-(1 / 2 : ℝ) : ℂ) = ((-(1 / 2 : ℝ) : ℝ) : ℂ) by push_cast; rfl,
    ← Complex.ofReal_cpow (sq_nonneg (p : ℝ)), h1,
    show (-1 : ℂ) = ((-1 : ℝ) : ℂ) by push_cast; rfl,
    ← Complex.ofReal_cpow hp_pos.le]

private lemma primeSet_split_Ioc {a b : ℝ} (_ha : 0 ≤ a) (hab : a ≤ b) :
    primeSet b = primeSet a ∪ primeIoc a b ∧ Disjoint (primeSet a) (primeIoc a b) := by
  have hmono : ⌊a⌋₊ ≤ ⌊b⌋₊ := Nat.floor_mono hab
  refine ⟨?_, ?_⟩
  · ext p; simp only [primeSet, primeIoc, Finset.mem_union, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
    constructor
    · rintro ⟨⟨h2, hhi⟩, hpr⟩
      by_cases hle : p ≤ ⌊a⌋₊
      · exact Or.inl ⟨⟨h2, hle⟩, hpr⟩
      · exact Or.inr ⟨⟨by omega, hhi⟩, hpr⟩
    · rintro (⟨⟨h2, hle⟩, hpr⟩ | ⟨⟨hgt, hhi⟩, hpr⟩)
      · exact ⟨⟨h2, hle.trans hmono⟩, hpr⟩
      · exact ⟨⟨hpr.two_le, hhi⟩, hpr⟩
  · rw [Finset.disjoint_left]; intro p hp1 hp2
    have h1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp1).1).2
    have h2 := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp2).1).1
    omega

private lemma norm_c_prime_mul_cpow_half {x δ : ℝ} {p : ℕ} (hp : Nat.Prime p) :
    ‖c_prime x δ p * (((p : ℝ) : ℂ) ^ (-(1 / 2 : ℝ) : ℂ))‖ ^ 2 =
      ‖c_prime x δ p‖ ^ 2 / (p : ℝ) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  rw [norm_mul, mul_pow, show (((p : ℝ) : ℂ) ^ (-(1 / 2 : ℝ) : ℂ)) =
      (((p : ℝ) : ℂ) ^ ((-(1 / 2 : ℝ) : ℝ) : ℂ)) by push_cast; rfl,
    Complex.norm_cpow_eq_rpow_re_of_pos hp_pos, Complex.ofReal_re,
    ← Real.rpow_mul_natCast hp_pos.le,
    show -(1 / 2 : ℝ) * (2 : ℕ) = -1 by norm_num, Real.rpow_neg_one, div_eq_mul_inv]

private lemma norm_c_primeSq_mul_cpow_one {x δ : ℝ} {p : ℕ} (hp : Nat.Prime p) :
    ‖c_primeSq x δ p * (((p : ℝ) : ℂ) ^ (-1 : ℂ))‖ ^ 2 =
      ‖c_primeSq x δ p‖ ^ 2 / ((p : ℝ) ^ 2) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  rw [norm_mul, mul_pow, show (((p : ℝ) : ℂ) ^ (-1 : ℂ)) =
      (((p : ℝ) : ℂ) ^ ((-1 : ℝ) : ℂ)) by push_cast; rfl,
    Complex.norm_cpow_eq_rpow_re_of_pos hp_pos, Complex.ofReal_re,
    ← Real.rpow_mul_natCast hp_pos.le,
    show (-1 : ℝ) * (2 : ℕ) = -(2 : ℝ) by norm_num,
    Real.rpow_neg hp_pos.le, Real.rpow_two, div_eq_mul_inv]

lemma P_x_add_Q_sq_sub_S_ell_x {T δ₁ x W' : ℝ} {ℓ M : ℕ}
    (hT : 1 < T) (hW' : 0 < W') (hM1 : 1 ≤ M)
    (hx_eq : x = T ^ ((M : ℝ) / W'))
    (hTℓ_nn : 0 ≤ T_j ℓ T) (hTℓ_y1 : T_j ℓ T ≤ T ^ ((1 : ℝ) / W'))
    (hTℓ_sqrtx : T_j ℓ T ≤ Real.sqrt x) (t : ℝ) :
    let s : ℂ := ((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I
    (P_x x δ₁ s + Q_sq_x x δ₁ s).re - S_ell_x ℓ x T δ₁ t =
      (∑ p ∈ primeIoc (T_j ℓ T) (T ^ ((1 : ℝ) / W')),
        (c_prime x δ₁ p * (((p : ℝ) : ℂ) ^ (-(1 / 2 : ℝ) : ℂ))) * (p : ℂ) ^ (-(t : ℂ) * Complex.I)).re +
      (∑ r ∈ Finset.Ico 1 M, ∑ p ∈ primeIoc (T ^ ((r : ℝ) / W')) (T ^ (((r + 1 : ℕ) : ℝ) / W')),
        (c_prime x δ₁ p * (((p : ℝ) : ℂ) ^ (-(1 / 2 : ℝ) : ℂ))) * (p : ℂ) ^ (-(t : ℂ) * Complex.I)).re +
      (∑ p ∈ primeIoc (T_j ℓ T) (Real.sqrt x),
        (c_primeSq x δ₁ p * (((p : ℝ) : ℂ) ^ (-1 : ℂ))) * ((p ^ 2 : ℕ) : ℂ) ^ (-(t : ℂ) * Complex.I)).re := by
  intro s
  have hTℓ_le_x : T_j ℓ T ≤ x := by
    rw [hx_eq]
    exact hTℓ_y1.trans (Real.rpow_le_rpow_of_exponent_le hT.le
      (div_le_div_of_nonneg_right (by exact_mod_cast hM1) hW'.le))
  rw [S_ell_x_eq_primeBlockSum hTℓ_nn hTℓ_le_x t]
  have hP_dyad : P_x x δ₁ s =
      (∑ p ∈ primeSet (T_j ℓ T), c_prime x δ₁ p * (p : ℂ) ^ (-s)) +
      (∑ p ∈ primeIoc (T_j ℓ T) (T ^ ((1 : ℝ) / W')),
        (c_prime x δ₁ p * (((p : ℝ) : ℂ) ^ (-(1 / 2 : ℝ) : ℂ))) * (p : ℂ) ^ (-(t : ℂ) * Complex.I)) +
      ∑ r ∈ Finset.Ico 1 M, ∑ p ∈ primeIoc (T ^ ((r : ℝ) / W')) (T ^ (((r + 1 : ℕ) : ℝ) / W')),
        (c_prime x δ₁ p * (((p : ℝ) : ℂ) ^ (-(1 / 2 : ℝ) : ℂ))) * (p : ℂ) ^ (-(t : ℂ) * Complex.I) := by
    rw [hx_eq, P_x_split_dyadic hT hW' hM1 t, ← hx_eq]
    obtain ⟨hu, hd⟩ := primeSet_split_Ioc hTℓ_nn hTℓ_y1
    rw [hu, Finset.sum_union hd]
    refine congrArg₂ (· + ·) (congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun p hp => ?_))
      (Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun p hp => ?_)
    · rw [cpow_split_half (primeIoc_prime _ _ p hp).pos t, ← mul_assoc]
    · rw [cpow_split_half (primeIoc_prime _ _ p hp).pos t, ← mul_assoc]
  have hQ_split : Q_sq_x x δ₁ s =
      (∑ p ∈ primeSet (T_j ℓ T), c_primeSq x δ₁ p * ((p ^ 2 : ℕ) : ℂ) ^ (-s)) +
      ∑ p ∈ primeIoc (T_j ℓ T) (Real.sqrt x),
        (c_primeSq x δ₁ p * (((p : ℝ) : ℂ) ^ (-1 : ℂ))) * ((p ^ 2 : ℕ) : ℂ) ^ (-(t : ℂ) * Complex.I) := by
    unfold Q_sq_x
    obtain ⟨hu, hd⟩ := primeSet_split_Ioc hTℓ_nn hTℓ_sqrtx
    rw [hu, Finset.sum_union hd]
    refine congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun p hp => ?_)
    dsimp only [s]; rw [cpow_sq_split_one (primeIoc_prime _ _ p hp).pos t, ← mul_assoc]
  have hS_eq : primeBlockSum (primeSet (T_j ℓ T)) (v_x x δ₁) (w_x x δ₁) t =
      (∑ p ∈ primeSet (T_j ℓ T), c_prime x δ₁ p * (p : ℂ) ^ (-s)).re +
      (∑ p ∈ primeSet (T_j ℓ T), c_primeSq x δ₁ p * ((p ^ 2 : ℕ) : ℂ) ^ (-s)).re := by
    unfold primeBlockSum
    rw [Complex.re_sum, Complex.re_sum, Complex.re_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hpr := primeSet_prime _ p hp
    have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hpr.pos
    have hpsqx : (p : ℝ) ≤ Real.sqrt x :=
      (le_trans (by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2)
        (Nat.floor_le hTℓ_nn)).trans hTℓ_sqrtx
    have hv_eq : v_x x δ₁ p * (p : ℂ) ^ (-(t : ℂ) * Complex.I) = c_prime x δ₁ p * (p : ℂ) ^ (-s) := by
      rw [cpow_split_half hpr.pos t, ← mul_assoc]; congr 1
      unfold v_x; rw [show (((p : ℝ) : ℂ) ^ (-(1 / 2 : ℝ) : ℂ)) = (((Real.sqrt (p : ℝ))⁻¹ : ℝ) : ℂ) by
        rw [show (-(1 / 2 : ℝ) : ℂ) = ((-(1 / 2 : ℝ) : ℝ) : ℂ) by push_cast; rfl,
          ← Complex.ofReal_cpow hp_pos.le, Real.rpow_neg hp_pos.le, ← Real.sqrt_eq_rpow]]
    have hw_eq : w_x x δ₁ p * ((p ^ 2 : ℕ) : ℂ) ^ (-(t : ℂ) * Complex.I) =
        c_primeSq x δ₁ p * ((p ^ 2 : ℕ) : ℂ) ^ (-s) := by
      rw [cpow_sq_split_one hpr.pos t, ← mul_assoc]; congr 1
      unfold w_x; simp only [hpsqx, ↓reduceIte]
      rw [show (((p : ℝ) : ℂ) ^ (-1 : ℂ)) = ((((p : ℝ)⁻¹ : ℝ)) : ℂ) by
        rw [show (-1 : ℂ) = ((-1 : ℝ) : ℂ) by push_cast; rfl,
          ← Complex.ofReal_cpow hp_pos.le, Real.rpow_neg_one]]
    rw [hv_eq, hw_eq, Complex.add_re]
  rw [hP_dyad, hQ_split, hS_eq]
  simp only [Complex.add_re]; ring

lemma alpha0_micro_window_bounds {T : ℝ} (hT : 1000 ≤ T) (hL2 : 100 ≤ L_2 T) :
    (2 * Real.pi) / MicroWindow.SeamC.L_T T ≤ alpha0 T ∧
    alpha0 T * MicroWindow.SeamC.L_T T ≤ (L_2 T) ^ (13 : ℕ) := by
  have hT_pi : 2 * Real.pi < T := by linarith [Real.pi_lt_four]
  have hLT_pos : 0 < MultiscaleBulk.Bulk.L_T T := L_T_pos hT_pi
  have hle : MultiscaleBulk.Bulk.L_T T ≤ Real.log T := L_T_le_log (by linarith)
  have hhalf : Real.log T / 2 ≤ MultiscaleBulk.Bulk.L_T T := half_log_le_L_T (by linarith)
  refine ⟨?_, ?_⟩
  · unfold alpha0 MicroWindow.SeamC.L_T
    exact div_le_div_of_nonneg_left (by positivity) hLT_pos hle
  · unfold alpha0 MicroWindow.SeamC.L_T
    have h4pi : 2 * Real.pi / MultiscaleBulk.Bulk.L_T T * Real.log T ≤ 4 * Real.pi := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hLT_pos]; nlinarith [Real.pi_pos]
    have hL2_13 : 4 * Real.pi ≤ (L_2 T) ^ (13 : ℕ) :=
      (by linarith [Real.pi_lt_four] : 4 * Real.pi ≤ 100).trans
        (hL2.trans (le_self_pow₀ (by linarith) (by decide)))
    exact h4pi.trans hL2_13

/-! ## 2. Localized `G_ell_j` Block Bounds (`E_sq`, `E_0`, `E_r`) -/

lemma opt_seam_b_Esq_prob_le {C_32 T δ δ₁ V u W κ_H a_L : ℝ} {ℓ j M : ℕ}
    (hC32_pos : 0 < C_32) (hT_gt1 : 1 < T) (hL2_26 : (10 ^ 26 : ℝ) ≤ L_2 T)
    (hL2_pos : 0 < L_2 T) (hT1_ge2 : 2 ≤ T_j 1 T) (hℓ1 : 1 ≤ ℓ)
    (hκ_ge2 : 2 ≤ κ_H) (hW_pos : 0 < W) (hW_L2sq : W ≤ (L_2 T) ^ 2)
    (hM_eq : M = ⌊Real.log W⌋₊) (hM_ge100 : (100 : ℝ) ≤ (M : ℝ))
    (hlogM_big : 10 ^ 6 * κ_H ≤ Real.log (M : ℝ)) (hW_M3 : 1000 * (M : ℝ) ^ 3 ≤ W)
    (hδ1_pos : 0 < δ₁) (ha_half : (1 / 2 : ℝ) ≤ a_L)
    (hx2 : 2 ≤ T ^ ((M : ℝ) / (κ_H * W))) (hTℓ_sqrtx : T_j ℓ T ≤ Real.sqrt (T ^ ((M : ℝ) / (κ_H * W))))
    (hZ_2M : Z_lam (δ₁ * Real.log (T ^ ((M : ℝ) / (κ_H * W)))) ≤ 2 * (M : ℝ))
    (hE32 : ∀ {X_Q q₀ : ℕ} {S_Q : Finset ℕ} {q_c : ℕ → ℂ},
      1 ≤ X_Q → (X_Q : ℝ) ≤ T ^ a_L →
      (∀ p ∈ S_Q, Nat.Prime p ∧ T_j ℓ T < (p : ℝ)) →
      (∀ n ∈ Finset.Icc 1 X_Q, q_c n ≠ 0 → n.primeFactors ⊆ S_Q) →
      (∀ n ∈ Finset.Icc 1 X_Q, q_c n ≠ 0 → n.primeFactorsList.length = q₀) →
      E_cont T (fun t => if t ∈ G_ell_j V T δ ℓ j u then
          ‖∑ n ∈ Finset.Icc 1 X_Q, q_c n * (n : ℂ) ^ (-(t : ℂ) * Complex.I)‖ ^ 2 else 0) ≤
        C_32 * (∑ n ∈ Finset.Icc 1 X_Q, ‖q_c n‖ ^ 2) *
          (Real.sqrt (sigma_sq_ell_j ℓ j T δ))⁻¹ * Real.exp (-(u ^ 2 / (2 * sigma_sq_ell_j ℓ j T δ))) ∧
      E_disc T (fun t => if t ∈ G_ell_j V T δ ℓ j u then
          ‖∑ n ∈ Finset.Icc 1 X_Q, q_c n * (n : ℂ) ^ (-(t : ℂ) * Complex.I)‖ ^ 2 else 0) ≤
        C_32 * (∑ n ∈ Finset.Icc 1 X_Q, ‖q_c n‖ ^ 2) *
          (Real.sqrt (sigma_sq_ell_j ℓ j T δ))⁻¹ * Real.exp (-(u ^ 2 / (2 * sigma_sq_ell_j ℓ j T δ)))) :
    let x := T ^ ((M : ℝ) / (κ_H * W))
    let w := W * Real.log (M : ℝ) / (16 * (M : ℝ))
    P_disc T (G_ell_j V T δ ℓ j u ∩ {t | w / 2 < ‖∑ p ∈ primeIoc (T_j ℓ T) (Real.sqrt x),
      (c_primeSq x δ₁ p * (((p : ℝ) : ℂ) ^ (-1 : ℂ))) * ((p ^ 2 : ℕ) : ℂ) ^ (-(t : ℂ) * Complex.I)‖}) ≤
      C_32 * (Real.sqrt (sigma_sq_ell_j ℓ j T δ))⁻¹ *
        Real.exp (-(u ^ 2 / (2 * sigma_sq_ell_j ℓ j T δ)) - κ_H * W - κ_H * W / (2 * Real.log W)) := by
  intro x w
  have hT_pos : 0 < T := by linarith only [hT_gt1]
  have hLT_pos : 0 < Real.log T := Real.log_pos hT_gt1
  have hκ_pos : 0 < κ_H := by linarith only [hκ_ge2]
  have hM_pos : (0 : ℝ) < (M : ℝ) := by linarith only [hM_ge100]
  have hlogM_pos : 0 < Real.log (M : ℝ) := by linarith only [hlogM_big, hκ_ge2]
  have hw_pos : 0 < w := div_pos (mul_pos hW_pos hlogM_pos) (by positivity)
  have hM3_ge : (1000 : ℝ) ≤ (M : ℝ) ^ 3 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hM_ge100 3)
  have hM_le_M3 : (M : ℝ) ≤ (M : ℝ) ^ 3 := le_self_pow₀ (by linarith only [hM_ge100]) (by decide)
  have hlogW_geM : (M : ℝ) ≤ Real.log W := by
    rw [hM_eq]; exact Nat.floor_le (Real.log_nonneg (by linarith only [hW_M3, hM3_ge]))
  have hlogW_ge10 : 10 ≤ Real.log W := by linarith only [hlogW_geM, hM_ge100]
  have hW_expM : Real.exp (M : ℝ) ≤ W := by rw [← Real.exp_log hW_pos]; exact Real.exp_le_exp.mpr hlogW_geM
  set qsq : ℕ := ⌊κ_H * W / (2 * (M : ℝ))⌋₊
  have hqsq_ge1 : 1 ≤ qsq := Nat.le_floor ((one_le_div (by positivity)).mpr (by nlinarith only [hW_M3, hM_le_M3, hκ_ge2, hM_pos]))
  set P_sq := primeIoc (T_j ℓ T) (Real.sqrt x)
  set X_P : ℕ := max 1 ⌊Real.sqrt x⌋₊
  have hXP1 : 1 ≤ X_P := le_max_left _ _
  have hXP_le : (X_P : ℝ) ≤ Real.sqrt x := by
    have h1_sq : (1 : ℝ) ≤ Real.sqrt x := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith only [hx2])
    dsimp only [X_P]; push_cast; exact max_le h1_sq (Nat.floor_le (Real.sqrt_nonneg x))
  have hXlen : ((X_P ^ (2 * qsq) : ℕ) : ℝ) ≤ T ^ a_L := by
    push_cast
    calc (X_P : ℝ) ^ (2 * qsq) ≤ (Real.sqrt x) ^ (2 * qsq) := pow_le_pow_left₀ (Nat.cast_nonneg _) hXP_le _
      _ = x ^ qsq := by rw [pow_mul, Real.sq_sqrt (by linarith only [hx2])]
      _ = T ^ (((M : ℝ) * (qsq : ℝ)) / (κ_H * W)) := by dsimp only [x]; rw [← Real.rpow_natCast, ← Real.rpow_mul hT_pos.le]; congr 1; ring
      _ ≤ T ^ ((1 / 2 : ℝ)) := Real.rpow_le_rpow_of_exponent_le hT_gt1.le (by
            have hfl : (qsq : ℝ) ≤ κ_H * W / (2 * (M : ℝ)) := Nat.floor_le (by positivity)
            rw [div_le_div_iff₀ (by positivity) (by norm_num)]
            have hm := mul_le_mul_of_nonneg_left hfl (show 0 ≤ 2 * (M : ℝ) by positivity)
            rw [mul_div_cancel₀ _ (by positivity)] at hm; linarith only [hm])
      _ ≤ T ^ a_L := Real.rpow_le_rpow_of_exponent_le hT_gt1.le ha_half
  have hm := (prop32_G_ell_j_primeSq_block_prob_of_bound (C := C_32) (T := T) (δ := δ) (V := V) (u := u)
    (lam_th := w / 2) (ℓ := ℓ) (j := j) (X_P := X_P) (q := qsq) (P := P_sq)
    (γ := fun p => c_primeSq x δ₁ p * (((p : ℝ) : ℂ) ^ (-1 : ℂ)))
    hT_pos (by positivity) hC32_pos.le (primeIoc_prime _ _) hXP1
    (fun p hp => (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).2.trans (le_max_right _ _))
    (fun q_c hs hh => (hE32 (one_le_pow₀ hXP1) hXlen
      (fun p hp => ⟨primeIoc_prime _ _ p hp, by
        have hlt := Nat.lt_floor_add_one (T_j ℓ T)
        have hle : ((⌊T_j ℓ T⌋₊ + 1 : ℕ) : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).1
        push_cast at hle; linarith only [hlt, hle]⟩) hs hh).1)
    (fun q_c hs hh => (hE32 (one_le_pow₀ hXP1) hXlen
      (fun p hp => ⟨primeIoc_prime _ _ p hp, by
        have hlt := Nat.lt_floor_add_one (T_j ℓ T)
        have hle : ((⌊T_j ℓ T⌋₊ + 1 : ℕ) : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).1
        push_cast at hle; linarith only [hlt, hle]⟩) hs hh).2)).2
  have hTℓ_ge_W4 : W ^ 4 ≤ T_j ℓ T := by
    have hlogTℓ : (L_2 T) ^ 10 ≤ Real.log (T_j ℓ T) := by
      have h1 : β_j ℓ T * Real.log T = Real.log (T_j ℓ T) := by
        unfold T_j; simp only [show ℓ ≠ 0 by omega, ↓reduceIte]; rw [Real.log_rpow hT_pos]
      have hβ_lb : (L_2 T) ^ (-(30 : ℝ)) ≤ β_j ℓ T := by
        have := β_j_mono hℓ1 hL2_pos; rwa [β_j_one, MicroWindow.SeamC.beta0] at this
      have h40 := L2_pow40_le_LT hLT_pos hL2_26
      rw [← h1]
      calc (L_2 T) ^ 10 = (L_2 T) ^ (-(30 : ℝ)) * (L_2 T) ^ 40 := by
            rw [show -(30 : ℝ) = -((30 : ℕ) : ℝ) by norm_num, Real.rpow_neg hL2_pos.le, Real.rpow_natCast]
            field_simp [hL2_pos.ne']
        _ ≤ β_j ℓ T * Real.log T := mul_le_mul hβ_lb h40 (pow_nonneg hL2_pos.le 40) (β_j_pos _ hL2_pos).le
    have hW4_le : W ^ 4 ≤ (L_2 T) ^ 8 := by
      have := pow_le_pow_left₀ hW_pos.le hW_L2sq 4; rwa [← pow_mul] at this
    have h8_le_10 : (L_2 T) ^ 8 ≤ (L_2 T) ^ 10 := pow_le_pow_right₀ (by linarith only [hL2_26]) (by decide)
    calc W ^ 4 ≤ (L_2 T) ^ 10 := hW4_le.trans h8_le_10
      _ ≤ Real.log (T_j ℓ T) := hlogTℓ
      _ ≤ T_j ℓ T := by linarith [Real.log_le_sub_one_of_pos (T_j_pos ℓ hT_pos)]
  have hsig_sq : ∑ p ∈ P_sq, ‖c_primeSq x δ₁ p * (((p : ℝ) : ℂ) ^ (-1 : ℂ))‖ ^ 2 ≤ 18 * (M : ℝ) ^ 2 / W ^ 4 := by
    have hterm : ∀ p ∈ P_sq, ‖c_primeSq x δ₁ p * (((p : ℝ) : ℂ) ^ (-1 : ℂ))‖ ^ 2 ≤ (3 * (M : ℝ)) ^ 2 * ((1 : ℝ) / ((p : ℝ) ^ 2)) := fun p hp => by
      have hpr := primeIoc_prime _ _ p hp
      rw [norm_c_primeSq_mul_cpow_one hpr]
      have hp_le : (p : ℝ) ≤ Real.sqrt x :=
        le_trans (by exact_mod_cast (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).2) (Nat.floor_le (Real.sqrt_nonneg _))
      have hp2x : (p : ℝ) ^ 2 ≤ x := by
        have := pow_le_pow_left₀ (Nat.cast_nonneg p) hp_le 2; rwa [Real.sq_sqrt (by linarith only [hx2])] at this
      have hcsq : ‖c_primeSq x δ₁ p‖ ≤ 3 * (M : ℝ) := by
        unfold c_primeSq
        rw [Complex.norm_real, Real.norm_eq_abs,
          MicroWindow.SeamC.b_delta_prime_sq_mul_rpow hpr hp2x,
          abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
        have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith only [hx2])
        have hu_pos : 0 < 2 * Real.log (p : ℝ) / Real.log x :=
          div_pos (mul_pos (by norm_num) (Real.log_pos (by exact_mod_cast hpr.one_lt))) hlogx_pos
        have hu_le1 : 2 * Real.log (p : ℝ) / Real.log x ≤ 1 := by
          rw [div_le_one hlogx_pos, show 2 * Real.log (p : ℝ) = Real.log ((p : ℝ) ^ 2) by rw [Real.log_pow]; push_cast; ring]
          exact Real.log_le_log (sq_pos_of_pos (Nat.cast_pos.mpr hpr.pos)) hp2x
        have hlam := mul_pos hδ1_pos hlogx_pos
        have hw_nn : 0 ≤ HardGapBarrier1.w_lambda (δ₁ * Real.log x) (2 * Real.log (p : ℝ) / Real.log x) := by
          rw [← MicroWindow.SeamC.g_lambda_mul_exp_neg]
          exact mul_nonneg (MicroWindow.SeamC.g_lambda_bounds hlam hu_pos hu_le1).1 (Real.exp_pos _).le
        have hw_le := MicroWindow.SeamC.w_lambda_le_uniform hlam hu_pos hu_le1
        have h2u : 2 * (2 * Real.log (p : ℝ) / Real.log x) * (1 - 2 * Real.log (p : ℝ) / Real.log x) ≤ 1 := by
          nlinarith only [sq_nonneg (2 * Real.log (p : ℝ) / Real.log x - 1 / 2)]
        rw [abs_of_nonneg hw_nn]
        nlinarith only [hw_le, h2u, hu_le1, hZ_2M, hM_ge100, Z_lam_nonneg hlam]
      rw [mul_one_div]; exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hcsq 2) (sq_nonneg _)
    calc _ ≤ (3 * (M : ℝ)) ^ 2 * ∑ p ∈ P_sq, (1 : ℝ) / ((p : ℝ) ^ 2) := by rw [Finset.mul_sum]; exact Finset.sum_le_sum hterm
      _ ≤ (3 * (M : ℝ)) ^ 2 * (2 / T_j ℓ T) := mul_le_mul_of_nonneg_left (sum_inv_prime_sq_Ioc_le (hT1_ge2.trans (T_j_mono hℓ1 hT_gt1.le hL2_pos)) hTℓ_sqrtx) (sq_nonneg _)
      _ ≤ (3 * (M : ℝ)) ^ 2 * (2 / W ^ 4) := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by norm_num) (pow_pos hW_pos 4) hTℓ_ge_W4) (sq_nonneg _)
      _ = 18 * (M : ℝ) ^ 2 / W ^ 4 := by ring
  have hbase : (qsq : ℝ) * (∑ p ∈ P_sq, ‖c_primeSq x δ₁ p * (((p : ℝ) : ℂ) ^ (-1 : ℂ))‖ ^ 2) / (w / 2) ^ 2 ≤ Real.exp (-4 * (M : ℝ)) := by
    have hq_le : (qsq : ℝ) ≤ κ_H * W / (2 * (M : ℝ)) := Nat.floor_le (by positivity)
    have hnum := mul_le_mul hq_le hsig_sq (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
    have hrew : ((κ_H * W / (2 * (M : ℝ))) * (18 * (M : ℝ) ^ 2 / W ^ 4)) / (w / 2) ^ 2 =
        (9 * 32 ^ 2 * κ_H * (M : ℝ) ^ 3 / (Real.log (M : ℝ)) ^ 2) / W ^ 5 := by
      dsimp only [w]; field_simp [hW_pos.ne', hlogM_pos.ne', hM_pos.ne']; ring
    have hcoef : 9 * 32 ^ 2 * κ_H * (M : ℝ) ^ 3 / (Real.log (M : ℝ)) ^ 2 ≤ W := by
      have h1 : 9 * 32 ^ 2 * κ_H ≤ (Real.log (M : ℝ)) ^ 2 := by
        nlinarith only [pow_le_pow_left₀ (by positivity) hlogM_big 2, hκ_ge2]
      have h2 : 9 * 32 ^ 2 * κ_H * (M : ℝ) ^ 3 / (Real.log (M : ℝ)) ^ 2 ≤ (M : ℝ) ^ 3 := by
        rw [div_le_iff₀ (sq_pos_of_pos hlogM_pos)]; nlinarith only [h1, pow_nonneg hM_pos.le 3]
      linarith only [h2, hW_M3, pow_nonneg hM_pos.le 3]
    have hW4_inv : 1 / W ^ 4 ≤ Real.exp (-4 * (M : ℝ)) := by
      rw [show -4 * (M : ℝ) = -(((4 : ℕ) : ℝ) * (M : ℝ)) by push_cast; ring, Real.exp_neg, Real.exp_nat_mul, one_div]
      exact inv_anti₀ (pow_pos (Real.exp_pos _) 4) (pow_le_pow_left₀ (Real.exp_pos _).le hW_expM 4)
    calc _ ≤ ((κ_H * W / (2 * (M : ℝ))) * (18 * (M : ℝ) ^ 2 / W ^ 4)) / (w / 2) ^ 2 := div_le_div_of_nonneg_right hnum (sq_nonneg _)
      _ = (9 * 32 ^ 2 * κ_H * (M : ℝ) ^ 3 / (Real.log (M : ℝ)) ^ 2) / W ^ 5 := hrew
      _ ≤ W / W ^ 5 := div_le_div_of_nonneg_right hcoef (pow_nonneg hW_pos.le 5)
      _ = 1 / W ^ 4 := by field_simp [hW_pos.ne']
      _ ≤ Real.exp (-4 * (M : ℝ)) := hW4_inv
  have hfac : (Nat.factorial qsq : ℝ) * (∑ p ∈ P_sq, ‖c_primeSq x δ₁ p * (((p : ℝ) : ℂ) ^ (-1 : ℂ))‖ ^ 2) ^ qsq / (w / 2) ^ (2 * qsq) ≤
      Real.exp (-κ_H * W - κ_H * W / (2 * Real.log W)) := by
    have hqf : (Nat.factorial qsq : ℝ) ≤ (qsq : ℝ) ^ qsq := by exact_mod_cast Nat.factorial_le_pow qsq
    have h1 : (Nat.factorial qsq : ℝ) * (∑ p ∈ P_sq, ‖c_primeSq x δ₁ p * (((p : ℝ) : ℂ) ^ (-1 : ℂ))‖ ^ 2) ^ qsq / (w / 2) ^ (2 * qsq) ≤
        ((qsq : ℝ) * (∑ p ∈ P_sq, ‖c_primeSq x δ₁ p * (((p : ℝ) : ℂ) ^ (-1 : ℂ))‖ ^ 2) / (w / 2) ^ 2) ^ qsq := by
      rw [div_pow ((qsq : ℝ) * _), mul_pow, ← pow_mul]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hqf (pow_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) _)) (by positivity)
    refine h1.trans ((pow_le_pow_left₀ (by positivity) hbase qsq).trans ?_)
    rw [← Real.exp_nat_mul]; refine Real.exp_le_exp.mpr ?_
    have hfl : κ_H * W / (2 * (M : ℝ)) - 1 < (qsq : ℝ) := Nat.sub_one_lt_floor _
    have h2M : 2 * κ_H * W - 4 * (M : ℝ) ≤ (qsq : ℝ) * (4 * (M : ℝ)) := by
      have hm' := mul_le_mul_of_nonneg_right hfl.le (show (0 : ℝ) ≤ 4 * (M : ℝ) by positivity)
      rw [sub_mul, show κ_H * W / (2 * (M : ℝ)) * (4 * (M : ℝ)) = 2 * κ_H * W by field_simp [hM_pos.ne']; ring] at hm'
      linarith only [hm']
    have hκW_pos : 0 < κ_H * W := mul_pos hκ_pos hW_pos
    have hdiv : κ_H * W / (2 * Real.log W) ≤ (1 / 2 : ℝ) * (κ_H * W) := by
      rw [div_le_iff₀ (by linarith only [hlogW_ge10])]; nlinarith only [hκW_pos, hlogW_ge10]
    have h4M : 4 * (M : ℝ) ≤ (1 / 2 : ℝ) * (κ_H * W) := by nlinarith only [hW_M3, hM_le_M3, hκ_ge2, hM_pos]
    linarith only [h2M, hdiv, h4M]
  refine hm.trans ?_
  have hmul := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hfac hC32_pos.le)
    (mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg (sigma_sq_ell_j ℓ j T δ)))
      (Real.exp_pos (-(u ^ 2 / (2 * sigma_sq_ell_j ℓ j T δ)))).le)
  rw [mul_assoc (C_32 * _)]
  refine hmul.trans_eq ?_
  rw [mul_assoc C_32, mul_assoc C_32, mul_left_comm (Real.exp (-κ_H * W - κ_H * W / (2 * Real.log W))),
    ← Real.exp_add]; congr 3; ring

lemma opt_seam_b_E0_prob_le {C_32 T δ δ₁ V u W κ_H a_L : ℝ} {ℓ j M : ℕ}
    (hC32_pos : 0 < C_32) (hT_gt1 : 1 < T) (hL2_pos : 0 < L_2 T)
    (hT1_e6 : Real.exp 6 ≤ T_j 1 T) (hℓ1 : 1 ≤ ℓ) (hc_ge_1e7 : (10 ^ 7 : ℝ) ≤ c_bfh ℓ T)
    (hκ_ge2 : 2 ≤ κ_H) (hW_lb_half : (1 / 2 : ℝ) * c_bfh ℓ T ≤ W)
    (hM_eq : M = ⌊Real.log W⌋₊) (hM_ge100 : (100 : ℝ) ≤ (M : ℝ))
    (hlogM_big : 10 ^ 6 * κ_H ≤ Real.log (M : ℝ)) (hW_M3 : 1000 * (M : ℝ) ^ 3 ≤ W)
    (hδ1_pos : 0 < δ₁) (ha_half : (1 / 2 : ℝ) ≤ a_L)
    (hx2 : 2 ≤ T ^ ((M : ℝ) / (κ_H * W))) (hTℓ_y1 : T_j ℓ T ≤ T ^ ((1 : ℝ) / (κ_H * W)))
    (hZ_2M : Z_lam (δ₁ * Real.log (T ^ ((M : ℝ) / (κ_H * W)))) ≤ 2 * (M : ℝ))
    (hE32 : ∀ {X_Q q₀ : ℕ} {S_Q : Finset ℕ} {q_c : ℕ → ℂ},
      1 ≤ X_Q → (X_Q : ℝ) ≤ T ^ a_L →
      (∀ p ∈ S_Q, Nat.Prime p ∧ T_j ℓ T < (p : ℝ)) →
      (∀ n ∈ Finset.Icc 1 X_Q, q_c n ≠ 0 → n.primeFactors ⊆ S_Q) →
      (∀ n ∈ Finset.Icc 1 X_Q, q_c n ≠ 0 → n.primeFactorsList.length = q₀) →
      E_cont T (fun t => if t ∈ G_ell_j V T δ ℓ j u then
          ‖∑ n ∈ Finset.Icc 1 X_Q, q_c n * (n : ℂ) ^ (-(t : ℂ) * Complex.I)‖ ^ 2 else 0) ≤
        C_32 * (∑ n ∈ Finset.Icc 1 X_Q, ‖q_c n‖ ^ 2) *
          (Real.sqrt (sigma_sq_ell_j ℓ j T δ))⁻¹ * Real.exp (-(u ^ 2 / (2 * sigma_sq_ell_j ℓ j T δ))) ∧
      E_disc T (fun t => if t ∈ G_ell_j V T δ ℓ j u then
          ‖∑ n ∈ Finset.Icc 1 X_Q, q_c n * (n : ℂ) ^ (-(t : ℂ) * Complex.I)‖ ^ 2 else 0) ≤
        C_32 * (∑ n ∈ Finset.Icc 1 X_Q, ‖q_c n‖ ^ 2) *
          (Real.sqrt (sigma_sq_ell_j ℓ j T δ))⁻¹ * Real.exp (-(u ^ 2 / (2 * sigma_sq_ell_j ℓ j T δ)))) :
    let x := T ^ ((M : ℝ) / (κ_H * W))
    let y1 := T ^ ((1 : ℝ) / (κ_H * W))
    let w := W * Real.log (M : ℝ) / (16 * (M : ℝ))
    P_disc T (G_ell_j V T δ ℓ j u ∩ {t | w / 2 < ‖∑ p ∈ primeIoc (T_j ℓ T) y1,
      (c_prime x δ₁ p * (((p : ℝ) : ℂ) ^ (-(1 / 2 : ℝ) : ℂ))) * (p : ℂ) ^ (-(t : ℂ) * Complex.I)‖}) ≤
      C_32 * (Real.sqrt (sigma_sq_ell_j ℓ j T δ))⁻¹ *
        Real.exp (-(u ^ 2 / (2 * sigma_sq_ell_j ℓ j T δ)) - κ_H * W - κ_H * W / (2 * Real.log W)) := by
  intro x y1 w
  have hT_pos : 0 < T := by linarith only [hT_gt1]
  have hLT_pos : 0 < Real.log T := Real.log_pos hT_gt1
  have hT1_ge2 : 2 ≤ T_j 1 T := le_trans (by linarith [Real.add_one_le_exp (6 : ℝ)]) hT1_e6
  have hκ_pos : 0 < κ_H := by linarith only [hκ_ge2]
  have hW_50 : (50 : ℝ) ≤ W := by linarith only [hW_lb_half, hc_ge_1e7]
  have hW_pos : 0 < W := by linarith only [hW_50]
  have hM_pos : (0 : ℝ) < (M : ℝ) := by linarith only [hM_ge100]
  have hM1 : 1 ≤ M := by exact_mod_cast (by linarith only [hM_ge100] : (1 : ℝ) ≤ (M : ℝ))
  have hlogM_pos : 0 < Real.log (M : ℝ) := by linarith only [hlogM_big, hκ_ge2]
  have hw_pos : 0 < w := div_pos (mul_pos hW_pos hlogM_pos) (by positivity)
  have hlogW_ge10 : 10 ≤ Real.log W := by
    have : (M : ℝ) ≤ Real.log W := by rw [hM_eq]; exact Nat.floor_le (Real.log_nonneg (by linarith only [hW_50]))
    linarith only [this, hM_ge100]
  set q0 : ℕ := ⌊(1 / 2 : ℝ) * κ_H * W⌋₊
  have hq0_ge1 : 1 ≤ q0 := Nat.le_floor (by norm_num; nlinarith only [hκ_ge2, hW_50])
  set P_0 := primeIoc (T_j ℓ T) y1
  set X_0 : ℕ := max 1 ⌊y1⌋₊
  have hX0_1 : 1 ≤ X_0 := le_max_left _ _
  have hX0_le : (X_0 : ℝ) ≤ y1 := by
    have h1_y1 : (1 : ℝ) ≤ y1 := (by linarith only [hT1_ge2] : (1 : ℝ) ≤ T_j 1 T).trans
      ((T_j_mono hℓ1 hT_gt1.le hL2_pos).trans hTℓ_y1)
    dsimp only [X_0]; push_cast; exact max_le h1_y1 (Nat.floor_le (by positivity))
  have hX0_len : ((X_0 ^ q0 : ℕ) : ℝ) ≤ T ^ a_L := by
    push_cast
    calc (X_0 : ℝ) ^ q0 ≤ y1 ^ q0 := pow_le_pow_left₀ (Nat.cast_nonneg _) hX0_le _
      _ = T ^ ((q0 : ℝ) / (κ_H * W)) := by dsimp only [y1]; rw [← Real.rpow_natCast, ← Real.rpow_mul hT_pos.le]; congr 1; ring
      _ ≤ T ^ ((1 / 2 : ℝ)) := Real.rpow_le_rpow_of_exponent_le hT_gt1.le ((div_le_div_iff₀ (by positivity) (by norm_num)).mpr (by
            have hfl : (q0 : ℝ) ≤ (1 / 2 : ℝ) * κ_H * W := Nat.floor_le (by positivity)
            linarith only [hfl]))
      _ ≤ T ^ a_L := Real.rpow_le_rpow_of_exponent_le hT_gt1.le ha_half
  have hm := (prop32_G_ell_j_prime_block_prob_of_bound (C := C_32) (T := T) (δ := δ) (V := V) (u := u)
    (lam_th := w / 2) (ℓ := ℓ) (j := j) (X_P := X_0) (q := q0) (P := P_0)
    (γ := fun p => c_prime x δ₁ p * (((p : ℝ) : ℂ) ^ (-(1 / 2 : ℝ) : ℂ)))
    hT_pos (by positivity) hC32_pos.le (primeIoc_prime _ _) hX0_1
    (fun p hp => (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).2.trans (le_max_right _ _))
    (fun q_c hs hh => (hE32 (one_le_pow₀ hX0_1) hX0_len
      (fun p hp => ⟨primeIoc_prime _ _ p hp, by
        have hlt := Nat.lt_floor_add_one (T_j ℓ T)
        have hle : ((⌊T_j ℓ T⌋₊ + 1 : ℕ) : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).1
        push_cast at hle; linarith only [hlt, hle]⟩) hs hh).1)
    (fun q_c hs hh => (hE32 (one_le_pow₀ hX0_1) hX0_len
      (fun p hp => ⟨primeIoc_prime _ _ p hp, by
        have hlt := Nat.lt_floor_add_one (T_j ℓ T)
        have hle : ((⌊T_j ℓ T⌋₊ + 1 : ℕ) : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).1
        push_cast at hle; linarith only [hlt, hle]⟩) hs hh).2)).2
  have hsig0 : ∑ p ∈ P_0, ‖c_prime x δ₁ p * (((p : ℝ) : ℂ) ^ (-(1 / 2 : ℝ) : ℂ))‖ ^ 2 ≤ 51200 * Real.log W := by
    have hterm : ∀ p ∈ P_0, ‖c_prime x δ₁ p * (((p : ℝ) : ℂ) ^ (-(1 / 2 : ℝ) : ℂ))‖ ^ 2 ≤ 256 * ((1 : ℝ) / (p : ℝ)) := fun p hp => by
      have hpr := primeIoc_prime _ _ p hp
      have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hpr.pos
      rw [norm_c_prime_mul_cpow_half hpr]
      have hpy1 : (p : ℝ) ≤ y1 := le_trans (by exact_mod_cast (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).2) (Nat.floor_le (by positivity))
      have hpx : (p : ℝ) ≤ x := hpy1.trans (Real.rpow_le_rpow_of_exponent_le hT_gt1.le
        (div_le_div_of_nonneg_right (by exact_mod_cast hM1) (by positivity)))
      have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith only [hx2])
      have hu_le : Real.log (p : ℝ) / Real.log x ≤ 1 / (M : ℝ) := by
        rw [div_le_div_iff₀ hlogx_pos hM_pos]
        have hlp : Real.log (p : ℝ) ≤ Real.log y1 := Real.log_le_log hp_pos hpy1
        have hly : Real.log y1 = (1 / (κ_H * W)) * Real.log T := Real.log_rpow hT_pos _
        have hlx : Real.log x = ((M : ℝ) / (κ_H * W)) * Real.log T := Real.log_rpow hT_pos _
        rw [hly] at hlp; rw [hlx]
        have := mul_le_mul_of_nonneg_right hlp hM_pos.le
        linarith only [this, show (1 / (κ_H * W) * Real.log T) * (M : ℝ) = 1 * ((M : ℝ) / (κ_H * W) * Real.log T) by ring]
      have hb := (abs_b_delta_prime_add_one_le hpr hpx hδ1_pos).2
      have hu_nn : 0 ≤ Real.log (p : ℝ) / Real.log x := div_nonneg (Real.log_nonneg (by exact_mod_cast hpr.one_le)) hlogx_pos.le
      have hZ_nn : 0 ≤ Z_lam (δ₁ * Real.log x) := Z_lam_nonneg (mul_pos hδ1_pos hlogx_pos)
      have hb16 : |b_delta p x δ₁| ≤ 16 := by
        have h1 : 10 * (Real.log (p : ℝ) / Real.log x) ≤ 1 := by
          have : 10 / (M : ℝ) ≤ 1 := by rw [div_le_one hM_pos]; linarith only [hM_ge100]
          linarith only [hu_le, this, show 10 * (1 / (M : ℝ)) = 10 / (M : ℝ) by ring]
        have h2 : 2 * (Real.log (p : ℝ) / Real.log x) * (1 - Real.log (p : ℝ) / Real.log x) * Z_lam (δ₁ * Real.log x) ≤ 4 := by
          have ha : (Real.log (p : ℝ) / Real.log x) * (1 - Real.log (p : ℝ) / Real.log x) ≤ 1 / (M : ℝ) := by nlinarith only [hu_nn, hu_le]
          have hb' := mul_le_mul ha hZ_2M hZ_nn (by positivity)
          rw [show 1 / (M : ℝ) * (2 * (M : ℝ)) = 2 by field_simp [hM_pos.ne']] at hb'
          linarith only [hb', show 2 * (Real.log (p : ℝ) / Real.log x) * (1 - Real.log (p : ℝ) / Real.log x) * Z_lam (δ₁ * Real.log x) =
            2 * ((Real.log (p : ℝ) / Real.log x) * (1 - Real.log (p : ℝ) / Real.log x) * Z_lam (δ₁ * Real.log x)) by ring]
        linarith only [hb, h1, h2]
      have hc16 : ‖c_prime x δ₁ p‖ ≤ 16 := by
        unfold c_prime; rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hp_pos _)]
        exact (mul_le_of_le_one_right (abs_nonneg _)
          (Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hpr.one_le) (by linarith only [hδ1_pos]))).trans hb16
      rw [mul_one_div]; exact div_le_div_of_nonneg_right (by nlinarith only [hc16, norm_nonneg (c_prime x δ₁ p)]) hp_pos.le
    have hTℓ_e4 : Real.exp 4 ≤ T_j ℓ T :=
      (Real.exp_le_exp.mpr (by norm_num : (4 : ℝ) ≤ 6)).trans (hT1_e6.trans (T_j_mono hℓ1 hT_gt1.le hL2_pos))
    have hmert := HarperComb.sum_inv_prime_Ioc_le hTℓ_e4 hTℓ_y1
    have hlog_ratio : Real.log (Real.log y1 / Real.log (T_j ℓ T)) ≤ z_bfh ℓ T := by
      have hly : Real.log y1 = (1 / (κ_H * W)) * Real.log T := Real.log_rpow hT_pos _
      have hlT : Real.log (T_j ℓ T) = β_j ℓ T * Real.log T := by unfold T_j; simp only [show ℓ ≠ 0 by omega, ↓reduceIte]; rw [Real.log_rpow hT_pos]
      rw [hly, hlT, mul_div_mul_right _ _ hLT_pos.ne']
      unfold z_bfh
      refine Real.log_le_log (div_pos (by positivity) (β_j_pos ℓ hL2_pos)) ?_
      rw [div_le_div_iff₀ (β_j_pos ℓ hL2_pos) (β_j_pos ℓ hL2_pos)]
      have h1 : 1 / (κ_H * W) ≤ 1 := (div_le_one (by positivity)).mpr (by nlinarith only [hκ_ge2, hW_50])
      nlinarith only [h1, β_j_pos ℓ hL2_pos]
    have hz_100 := z_bfh_le_100_log_W hL2_pos hc_ge_1e7 hW_lb_half
    have hlogTℓ_ge6 : (6 : ℝ) ≤ Real.log (T_j ℓ T) := by
      rw [← Real.log_exp 6]; exact Real.log_le_log (Real.exp_pos 6) (hT1_e6.trans (T_j_mono hℓ1 hT_gt1.le hL2_pos))
    have h32_le10 : 32 / Real.log (T_j ℓ T) ≤ 10 := by rw [div_le_iff₀ (by linarith only [hlogTℓ_ge6])]; linarith only [hlogTℓ_ge6]
    calc _ ≤ 256 * ∑ p ∈ P_0, (1 : ℝ) / (p : ℝ) := by rw [Finset.mul_sum]; exact Finset.sum_le_sum hterm
      _ ≤ 256 * (Real.log (Real.log y1 / Real.log (T_j ℓ T)) + 10) :=
          mul_le_mul_of_nonneg_left (hmert.trans (by linarith only [h32_le10])) (by norm_num)
      _ ≤ 51200 * Real.log W := by linarith only [hlog_ratio, hz_100, hlogW_ge10]
  have hbase : (q0 : ℝ) * (∑ p ∈ P_0, ‖c_prime x δ₁ p * (((p : ℝ) : ℂ) ^ (-(1 / 2 : ℝ) : ℂ))‖ ^ 2) / (w / 2) ^ 2 ≤ Real.exp (-6) := by
    have hq_le : (q0 : ℝ) ≤ (1 / 2 : ℝ) * κ_H * W := Nat.floor_le (by positivity)
    have hnum := mul_le_mul hq_le hsig0 (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
    have hrew : (((1 / 2 : ℝ) * κ_H * W) * (51200 * Real.log W)) / (w / 2) ^ 2 =
        (25600 * 32 ^ 2 * κ_H / (Real.log (M : ℝ)) ^ 2) * ((M : ℝ) ^ 2 * Real.log W / W) := by
      dsimp only [w]; field_simp [hW_pos.ne', hlogM_pos.ne', hM_pos.ne']; ring
    have hcoef : 25600 * 32 ^ 2 * κ_H / (Real.log (M : ℝ)) ^ 2 ≤ 1 := by
      rw [div_le_one (sq_pos_of_pos hlogM_pos)]
      nlinarith only [pow_le_pow_left₀ (by positivity) hlogM_big 2, hκ_ge2]
    have hratio : (M : ℝ) ^ 2 * Real.log W / W ≤ 1 / 500 := by
      rw [div_le_div_iff₀ hW_pos (by norm_num)]
      have hlt : Real.log W ≤ 2 * (M : ℝ) := by
        have := Nat.lt_floor_add_one (Real.log W); rw [← hM_eq] at this; linarith only [this, hM_ge100]
      have hm' := mul_le_mul_of_nonneg_left hlt (sq_nonneg (M : ℝ))
      nlinarith only [hm', hW_M3, show (M : ℝ) ^ 2 * (2 * (M : ℝ)) = 2 * (M : ℝ) ^ 3 by ring]
    have he6 : (1 / 500 : ℝ) ≤ Real.exp (-6) := by
      rw [Real.exp_neg, one_div, inv_le_inv₀ (by norm_num) (Real.exp_pos _)]
      have h1 : Real.exp 6 = (Real.exp 1) ^ 6 := by rw [← Real.exp_nat_mul]; norm_num
      have h2 : (Real.exp 1) ^ 6 ≤ (2.72 : ℝ) ^ 6 := pow_le_pow_left₀ (Real.exp_pos 1).le (by linarith [Real.exp_one_lt_d9]) 6
      rw [h1]; linarith only [h2, show (2.72 : ℝ) ^ 6 ≤ 500 by norm_num]
    calc _ ≤ (((1 / 2 : ℝ) * κ_H * W) * (51200 * Real.log W)) / (w / 2) ^ 2 := div_le_div_of_nonneg_right hnum (sq_nonneg _)
      _ = (25600 * 32 ^ 2 * κ_H / (Real.log (M : ℝ)) ^ 2) * ((M : ℝ) ^ 2 * Real.log W / W) := hrew
      _ ≤ 1 * (1 / 500) := mul_le_mul hcoef hratio (by positivity) zero_le_one
      _ ≤ Real.exp (-6) := by linarith only [he6]
  have hfac : (Nat.factorial q0 : ℝ) * (∑ p ∈ P_0, ‖c_prime x δ₁ p * (((p : ℝ) : ℂ) ^ (-(1 / 2 : ℝ) : ℂ))‖ ^ 2) ^ q0 / (w / 2) ^ (2 * q0) ≤
      Real.exp (-κ_H * W - κ_H * W / (2 * Real.log W)) := by
    have hqf : (Nat.factorial q0 : ℝ) ≤ (q0 : ℝ) ^ q0 := by exact_mod_cast Nat.factorial_le_pow q0
    have h1 : (Nat.factorial q0 : ℝ) * (∑ p ∈ P_0, ‖c_prime x δ₁ p * (((p : ℝ) : ℂ) ^ (-(1 / 2 : ℝ) : ℂ))‖ ^ 2) ^ q0 / (w / 2) ^ (2 * q0) ≤
        ((q0 : ℝ) * (∑ p ∈ P_0, ‖c_prime x δ₁ p * (((p : ℝ) : ℂ) ^ (-(1 / 2 : ℝ) : ℂ))‖ ^ 2) / (w / 2) ^ 2) ^ q0 := by
      rw [div_pow ((q0 : ℝ) * _), mul_pow, ← pow_mul]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hqf (pow_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) _)) (by positivity)
    refine h1.trans ((pow_le_pow_left₀ (by positivity) hbase q0).trans ?_)
    rw [← Real.exp_nat_mul]; refine Real.exp_le_exp.mpr ?_
    have hfl : (1 / 2 : ℝ) * κ_H * W - 1 < (q0 : ℝ) := Nat.sub_one_lt_floor _
    have hκW_pos : 0 < κ_H * W := mul_pos hκ_pos hW_pos
    have hdiv : κ_H * W / (2 * Real.log W) ≤ (1 / 2 : ℝ) * (κ_H * W) := by
      rw [div_le_iff₀ (by linarith only [hlogW_ge10])]; nlinarith only [hκW_pos, hlogW_ge10]
    nlinarith only [hfl, hdiv, hκ_ge2, hW_50]
  refine hm.trans ?_
  have hmul := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hfac hC32_pos.le)
    (mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg (sigma_sq_ell_j ℓ j T δ)))
      (Real.exp_pos (-(u ^ 2 / (2 * sigma_sq_ell_j ℓ j T δ)))).le)
  rw [mul_assoc (C_32 * _)]
  refine hmul.trans_eq ?_
  rw [mul_assoc C_32, mul_assoc C_32, mul_left_comm (Real.exp (-κ_H * W - κ_H * W / (2 * Real.log W))),
    ← Real.exp_add]; congr 3; ring

set_option maxHeartbeats 600000 in
lemma opt_seam_b_Er_sum_prob_le {C_32 T δ δ₁ V u W κ_H K_sig a_L : ℝ} {ℓ j M : ℕ}
    (hC32_pos : 0 < C_32) (hT_gt1 : 1 < T) (hL2_pos : 0 < L_2 T)
    (hT1_ge2 : 2 ≤ T_j 1 T) (hℓ1 : 1 ≤ ℓ)
    (hκ_ge2 : 2 ≤ κ_H) (hKsig_ge : 900 ≤ K_sig) (hKsig_dyad : 225 * 3000 * 9 ≤ K_sig)
    (hW_pos : 0 < W) (hW_LT : κ_H * W ≤ Real.log T)
    (ha_half : (1 / 2 : ℝ) ≤ a_L) (ha_le1 : a_L ≤ 1) (ha_W : (1 - a_L) * (κ_H * W) ≤ κ_H)
    (hM_eq : M = ⌊Real.log W⌋₊) (hM_ge_exp : Real.exp (10 ^ 6 * κ_H * K_sig) ≤ (M : ℝ))
    (hδ1_pos : 0 < δ₁) (hTℓ_y1 : T_j ℓ T ≤ T ^ ((1 : ℝ) / (κ_H * W)))
    (hZ_2M : Z_lam (δ₁ * Real.log (T ^ ((M : ℝ) / (κ_H * W)))) ≤ 2 * (M : ℝ))
    (hE32 : ∀ {X_Q q₀ : ℕ} {S_Q : Finset ℕ} {q_c : ℕ → ℂ},
      1 ≤ X_Q → (X_Q : ℝ) ≤ T ^ a_L →
      (∀ p ∈ S_Q, Nat.Prime p ∧ T_j ℓ T < (p : ℝ)) →
      (∀ n ∈ Finset.Icc 1 X_Q, q_c n ≠ 0 → n.primeFactors ⊆ S_Q) →
      (∀ n ∈ Finset.Icc 1 X_Q, q_c n ≠ 0 → n.primeFactorsList.length = q₀) →
      E_cont T (fun t => if t ∈ G_ell_j V T δ ℓ j u then
          ‖∑ n ∈ Finset.Icc 1 X_Q, q_c n * (n : ℂ) ^ (-(t : ℂ) * Complex.I)‖ ^ 2 else 0) ≤
        C_32 * (∑ n ∈ Finset.Icc 1 X_Q, ‖q_c n‖ ^ 2) *
          (Real.sqrt (sigma_sq_ell_j ℓ j T δ))⁻¹ * Real.exp (-(u ^ 2 / (2 * sigma_sq_ell_j ℓ j T δ))) ∧
      E_disc T (fun t => if t ∈ G_ell_j V T δ ℓ j u then
          ‖∑ n ∈ Finset.Icc 1 X_Q, q_c n * (n : ℂ) ^ (-(t : ℂ) * Complex.I)‖ ^ 2 else 0) ≤
        C_32 * (∑ n ∈ Finset.Icc 1 X_Q, ‖q_c n‖ ^ 2) *
          (Real.sqrt (sigma_sq_ell_j ℓ j T δ))⁻¹ * Real.exp (-(u ^ 2 / (2 * sigma_sq_ell_j ℓ j T δ)))) :
    let x := T ^ ((M : ℝ) / (κ_H * W))
    let y : ℕ → ℝ := fun k => T ^ ((k : ℝ) / (κ_H * W))
    let w := W * Real.log (M : ℝ) / (16 * (M : ℝ))
    ∑ r ∈ Finset.Ico 1 M, P_disc T (G_ell_j V T δ ℓ j u ∩ {t | w / (4 * (((M - r : ℕ) : ℝ) ^ 2)) <
      ‖∑ p ∈ primeIoc (y r) (y (r + 1)),
        (c_prime x δ₁ p * (((p : ℝ) : ℂ) ^ (-(1 / 2 : ℝ) : ℂ))) * (p : ℂ) ^ (-(t : ℂ) * Complex.I)‖}) ≤
      C_32 * (Real.sqrt (sigma_sq_ell_j ℓ j T δ))⁻¹ *
        Real.exp (-(u ^ 2 / (2 * sigma_sq_ell_j ℓ j T δ)) - κ_H * W - κ_H * W / (2 * Real.log W)) := by
  intro x y w
  have hT_pos : 0 < T := by linarith only [hT_gt1]
  have hLT_pos : 0 < Real.log T := Real.log_pos hT_gt1
  have hκ_pos : 0 < κ_H := by linarith only [hκ_ge2]
  have hM_ge100 : (100 : ℝ) ≤ (M : ℝ) := by
    have : (100 : ℝ) ≤ 10 ^ 6 * κ_H * K_sig := by nlinarith only [hκ_ge2, hKsig_ge]
    linarith [Real.add_one_le_exp (10 ^ 6 * κ_H * K_sig), hM_ge_exp]
  have hM_pos : (0 : ℝ) < (M : ℝ) := by linarith only [hM_ge100]
  have hlogM_pos : 0 < Real.log (M : ℝ) := by
    have h1 : 10 ^ 6 * κ_H * K_sig ≤ Real.log (M : ℝ) := by
      rw [← Real.log_exp (10 ^ 6 * κ_H * K_sig)]; exact Real.log_le_log (Real.exp_pos _) hM_ge_exp
    nlinarith only [h1, hκ_ge2, hKsig_ge]
  have hw_pos : 0 < w := div_pos (mul_pos hW_pos hlogM_pos) (by positivity)
  set invσ : ℝ := (Real.sqrt (sigma_sq_ell_j ℓ j T δ))⁻¹
  set E_tail : ℝ := Real.exp (-(u ^ 2 / (2 * sigma_sq_ell_j ℓ j T δ)) - κ_H * W - κ_H * W / (2 * Real.log W))
  have hEr_le : ∀ r ∈ Finset.Ico 1 M,
      P_disc T (G_ell_j V T δ ℓ j u ∩ {t | w / (4 * (((M - r : ℕ) : ℝ) ^ 2)) <
        ‖∑ p ∈ primeIoc (y r) (y (r + 1)),
          (c_prime x δ₁ p * (((p : ℝ) : ℂ) ^ (-(1 / 2 : ℝ) : ℂ))) * (p : ℂ) ^ (-(t : ℂ) * Complex.I)‖}) ≤
      C_32 * (1 / (M : ℝ)) * invσ * E_tail := fun r hr => by
    obtain ⟨hr1, hrM⟩ := Finset.mem_Ico.mp hr
    have hr1_pos : (0 : ℝ) < ((r + 1 : ℕ) : ℝ) := by positivity
    have hsig_r := opt_lambda_dyadic_sigma_le (X_base := T) (W' := κ_H * W) (δ := δ₁)
      (C_star' := 1) (M := M) (j := r) hT_gt1 (by positivity) hδ1_pos le_rfl
      (by rw [div_le_iff₀ hLT_pos]; linarith only [hW_LT, hLT_pos]) hr1 hrM (by positivity) hZ_2M
    have hsig_eq : ∑ p ∈ primeIoc (y r) (y (r + 1)), ‖c_prime x δ₁ p * (((p : ℝ) : ℂ) ^ (-(1 / 2 : ℝ) : ℂ))‖ ^ 2 =
        ∑ p ∈ primeIoc (y r) (y (r + 1)), ‖c_prime x δ₁ p‖ ^ 2 / (p : ℝ) :=
      Finset.sum_congr rfl fun p hp => norm_c_prime_mul_cpow_half (primeIoc_prime _ _ p hp)
    obtain ⟨hqr_ge1, hbase_r⟩ := opt_lambda_shell_markov_base_le (κ_H := κ_H) (K_sig := K_sig) (W := W)
      (a_len := a_L)
      (σ_sq := ∑ p ∈ primeIoc (y r) (y (r + 1)), ‖c_prime x δ₁ p * (((p : ℝ) : ℂ) ^ (-(1 / 2 : ℝ) : ℂ))‖ ^ 2)
      (M := M) (r := r) hκ_ge2 hKsig_ge hW_pos ha_half ha_le1 hM_eq hM_ge_exp
      (by linarith only [ha_W, show (1 - a_L) * κ_H * W = (1 - a_L) * (κ_H * W) from by ring]) hr1 hrM
      (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      (by rw [hsig_eq]; exact hsig_r.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith only [hKsig_dyad]) (sq_nonneg _)) hr1_pos.le))
    set q_r : ℕ := ⌊a_L * κ_H * W / ((r + 1 : ℕ) : ℝ)⌋₊
    set X_r : ℕ := max 1 ⌊y (r + 1)⌋₊
    have hXr_1 : 1 ≤ X_r := le_max_left _ _
    have hXr_le : (X_r : ℝ) ≤ y (r + 1) := by
      have h1_yr : (1 : ℝ) ≤ y (r + 1) := (by linarith only [hT1_ge2] : (1 : ℝ) ≤ T_j 1 T).trans
        ((T_j_mono hℓ1 hT_gt1.le hL2_pos).trans (hTℓ_y1.trans
          (Real.rpow_le_rpow_of_exponent_le hT_gt1.le (div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_add_left 1 r) (by positivity)))))
      dsimp only [X_r]; push_cast; exact max_le h1_yr (Nat.floor_le (by positivity))
    have hXr_len : ((X_r ^ q_r : ℕ) : ℝ) ≤ T ^ a_L := by
      push_cast
      calc (X_r : ℝ) ^ q_r ≤ (y (r + 1)) ^ q_r := pow_le_pow_left₀ (Nat.cast_nonneg _) hXr_le _
        _ = T ^ ((((r + 1 : ℕ) : ℝ) * (q_r : ℝ)) / (κ_H * W)) := by dsimp only [y]; rw [← Real.rpow_natCast, ← Real.rpow_mul hT_pos.le]; congr 1; ring
        _ ≤ T ^ a_L := Real.rpow_le_rpow_of_exponent_le hT_gt1.le (by
              rw [div_le_iff₀ (by positivity)]
              have hfl : (q_r : ℝ) ≤ a_L * κ_H * W / ((r + 1 : ℕ) : ℝ) := Nat.floor_le (by positivity)
              have hm' := mul_le_mul_of_nonneg_right hfl hr1_pos.le
              rw [div_mul_cancel₀ _ hr1_pos.ne'] at hm'
              linarith only [hm', show ((r + 1 : ℕ) : ℝ) * (q_r : ℝ) = (q_r : ℝ) * ((r + 1 : ℕ) : ℝ) from by ring])
    have hlam_pos : 0 < w / (4 * (((M - r : ℕ) : ℝ) ^ 2)) := by
      have : (0 : ℝ) < ((M - r : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < M - r)
      positivity
    have hTℓ_yr : T_j ℓ T ≤ y r := hTℓ_y1.trans (Real.rpow_le_rpow_of_exponent_le hT_gt1.le
      (div_le_div_of_nonneg_right (by exact_mod_cast hr1) (by positivity)))
    have hm := (prop32_G_ell_j_prime_block_prob_of_bound (C := C_32) (T := T) (δ := δ) (V := V) (u := u)
      (lam_th := w / (4 * (((M - r : ℕ) : ℝ) ^ 2))) (ℓ := ℓ) (j := j) (X_P := X_r) (q := q_r)
      (P := primeIoc (y r) (y (r + 1)))
      (γ := fun p => c_prime x δ₁ p * (((p : ℝ) : ℂ) ^ (-(1 / 2 : ℝ) : ℂ)))
      hT_pos hlam_pos hC32_pos.le (primeIoc_prime _ _) hXr_1
      (fun p hp => (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).2.trans (le_max_right _ _))
      (fun q_c hs hh => (hE32 (one_le_pow₀ hXr_1) hXr_len
        (fun p hp => ⟨primeIoc_prime _ _ p hp, by
          have hlt := Nat.lt_floor_add_one (y r)
          have hle : ((⌊y r⌋₊ + 1 : ℕ) : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).1
          push_cast at hle; linarith only [hTℓ_yr, hlt, hle]⟩) hs hh).1)
      (fun q_c hs hh => (hE32 (one_le_pow₀ hXr_1) hXr_len
        (fun p hp => ⟨primeIoc_prime _ _ p hp, by
          have hlt := Nat.lt_floor_add_one (y r)
          have hle : ((⌊y r⌋₊ + 1 : ℕ) : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).1
          push_cast at hle; linarith only [hTℓ_yr, hlt, hle]⟩) hs hh).2)).2
    have hqf : (Nat.factorial q_r : ℝ) ≤ (q_r : ℝ) ^ q_r := by exact_mod_cast Nat.factorial_le_pow q_r
    have hfac : (Nat.factorial q_r : ℝ) * (∑ p ∈ primeIoc (y r) (y (r + 1)), ‖c_prime x δ₁ p * (((p : ℝ) : ℂ) ^ (-(1 / 2 : ℝ) : ℂ))‖ ^ 2) ^ q_r /
        (w / (4 * (((M - r : ℕ) : ℝ) ^ 2))) ^ (2 * q_r) ≤
        (1 / (M : ℝ)) * Real.exp (-κ_H * W - κ_H * W / (2 * Real.log W)) := by
      have h1 : (Nat.factorial q_r : ℝ) * (∑ p ∈ primeIoc (y r) (y (r + 1)), ‖c_prime x δ₁ p * (((p : ℝ) : ℂ) ^ (-(1 / 2 : ℝ) : ℂ))‖ ^ 2) ^ q_r /
            (w / (4 * (((M - r : ℕ) : ℝ) ^ 2))) ^ (2 * q_r) ≤
          ((q_r : ℝ) * (∑ p ∈ primeIoc (y r) (y (r + 1)), ‖c_prime x δ₁ p * (((p : ℝ) : ℂ) ^ (-(1 / 2 : ℝ) : ℂ))‖ ^ 2) /
          (w / (4 * (((M - r : ℕ) : ℝ) ^ 2))) ^ 2) ^ q_r := by
        rw [div_pow ((q_r : ℝ) * _), mul_pow, ← pow_mul]
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hqf (pow_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) _)) (by positivity)
      exact h1.trans hbase_r
    refine hm.trans ?_
    have hmul := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hfac hC32_pos.le)
      (mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg (sigma_sq_ell_j ℓ j T δ)))
        (Real.exp_pos (-(u ^ 2 / (2 * sigma_sq_ell_j ℓ j T δ)))).le)
    rw [mul_assoc (C_32 * _)]
    refine hmul.trans_eq ?_
    dsimp only [invσ, E_tail]
    have he : Real.exp (-(u ^ 2 / (2 * sigma_sq_ell_j ℓ j T δ)) - κ_H * W - κ_H * W / (2 * Real.log W)) =
        Real.exp (-κ_H * W - κ_H * W / (2 * Real.log W)) * Real.exp (-(u ^ 2 / (2 * sigma_sq_ell_j ℓ j T δ))) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [he]; ring
  calc _ ≤ ∑ _r ∈ Finset.Ico 1 M, C_32 * (1 / (M : ℝ)) * invσ * E_tail := Finset.sum_le_sum hEr_le
    _ = ((Finset.Ico 1 M).card : ℝ) * (1 / (M : ℝ)) * (C_32 * invσ * E_tail) := by
        simp only [Finset.sum_const, nsmul_eq_mul]; ring
    _ ≤ 1 * (C_32 * invσ * E_tail) := mul_le_mul_of_nonneg_right
        (by rw [Nat.card_Ico, mul_one_div, div_le_one hM_pos]; exact_mod_cast Nat.sub_le M 1) (by positivity)
    _ = C_32 * invσ * E_tail := one_mul _

/-! ## 3. Concrete Non-Vacuity Witness -/

/-- Concrete non-vacuity witness for `OptLambdaSeamBBlocks`. -/
example : (2 * Real.pi) / MicroWindow.SeamC.L_T (Real.exp (Real.exp 100)) ≤
    alpha0 (Real.exp (Real.exp 100)) := by
  have hT : (1000 : ℝ) ≤ Real.exp (Real.exp 100) := by
    have h1 : (100 : ℝ) ≤ Real.exp 100 := by linarith [Real.add_one_le_exp (100 : ℝ)]
    have h2 : (1000 : ℝ) ≤ Real.exp 10 := by
      have := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 10 by norm_num) 6
      simp [Finset.sum_range_succ, Nat.factorial] at this; linarith
    exact h2.trans (Real.exp_le_exp.mpr (by linarith))
  have hL2 : (100 : ℝ) ≤ L_2 (Real.exp (Real.exp 100)) := by
    unfold L_2; rw [Real.log_exp, Real.log_exp]
  exact (alpha0_micro_window_bounds hT hL2).1

end

end MultiscaleBulk.OptB2Closure
