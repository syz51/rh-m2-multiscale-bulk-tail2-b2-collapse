/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import MultiscaleBulk.OptB2Closure.OptLambdaShellEngine
import MultiscaleBulk.OptB2Closure.OptLambdaSeamCTilted
import MicroWindow.SeamC.SeamCCaseBRemainders

/-!
# Paper B2-5 v2.0.0 — General-`k` Optimal-`λ_*` Seam (c) Case B Blocks (`OptLambdaSeamCBlocks`)

Modular helper shard for `OptLambdaSeamC` providing the Case B prime/prime-square splits and
block probability bounds under shifted optimal-`λ_*` parameter `δ₁ = (1 + b_*) α₀(T)`:
1. `P_x_sub_P_1_shifted_eq` & `Q_sq_x_split_x0`: exact partitions at `x0 T` and `X_tilt^{r / W'}`.
2. `opt_seam_c_delta_P_shifted_prob_le`, `opt_seam_c_P2_x0_prob_le`, `opt_seam_c_Qsq_gt_x0_prob_le`:
   untilted discrete RH bounds (`≤ C_M exp(-(4 k + 18) V)`).
3. `opt_seam_c_tilted_Q0_prob_le` & `opt_seam_c_tilted_Qr_sum_prob_le`: holomorphic tilted bounds
   via `exp_two_k_re_le_four_norm_sq_E1_hol_k`, `opt_seam_c_tilted_moment_k_disc`,
   `opt_lambda_dyadic_sigma_le`, and `opt_lambda_shell_markov_base_le`.
-/

set_option autoImplicit false

open scoped BigOperators Classical
open Complex Real Finset MeasureTheory Set Filter
open MultiscaleBulk.Bulk
open HardGapBarrier1
open HardGapBarrier1.HarperComb
open MicroWindow
open MicroWindow.SeamC
  (W_delta L_delta P_disc E_disc P_x Q_sq_x P_1 c_prime c_primeSq b_delta Z_lam Z_lam_nonneg
   primeSet primeSet_prime primeIoc primeIoc_prime x0 Q_0_mid_base Q_r_base
   abs_b_delta_prime_add_one_le b_delta_prime_sq_mul_rpow sum_log_div_prime_le
   sum_inv_sq_Ico_le_two P_disc_mono P_disc_union_le finset_union_bound)

namespace MultiscaleBulk.OptB2Closure

noncomputable section

/-! ## 1. Discrete Markov & Shifted Prime/Square Partition Helpers -/

private lemma markov_disc_ge {T a : ℝ} {E : Set ℝ} {f : ℝ → ℝ}
    (ha : 0 < a) (hf_nn : ∀ t, 0 ≤ f t) (hf_ge : ∀ t ∈ E, a ≤ f t) :
    P_disc T E ≤ E_disc T f / a := by
  unfold P_disc E_disc
  by_cases hN0 : Zeta23.Ncount T (2 * T) = 0
  · simp [hN0]
  · have hNp : (0 : ℝ) < (Zeta23.Ncount T (2 * T) : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN0)
    rw [div_div, mul_comm (Zeta23.Ncount T (2 * T) : ℝ) a, ← div_div, div_le_div_iff_of_pos_right hNp, le_div_iff₀ ha, Finset.sum_mul]
    rw [Finset.sum_filter]
    refine Finset.sum_le_sum fun ρ _ => ?_
    split_ifs with hmem
    · have := hf_ge ρ.im hmem; nlinarith only [this, Nat.cast_nonneg (α := ℝ) (Zeta23.zeroMult ρ)]
    · exact mul_nonneg (Nat.cast_nonneg _) (hf_nn ρ.im)

private lemma norm_c_primeSq_le_3M_sc {x δ : ℝ} {M p : ℕ}
    (hx : 2 ≤ x) (hδ : 0 < δ) (hM : 100 ≤ (M : ℝ)) (hZ : Z_lam (δ * Real.log x) ≤ 2 * (M : ℝ))
    (hp : Nat.Prime p) (hp2x : (p : ℝ) ^ 2 ≤ x) :
    ‖c_primeSq x δ p‖ ≤ 3 * (M : ℝ) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith only [hx])
  unfold c_primeSq
  rw [Complex.norm_real, Real.norm_eq_abs, b_delta_prime_sq_mul_rpow hp hp2x,
    abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  have hu_pos : 0 < 2 * Real.log (p : ℝ) / Real.log x :=
    div_pos (mul_pos (by norm_num) (Real.log_pos (by exact_mod_cast hp.one_lt))) hlogx_pos
  have hu_le1 : 2 * Real.log (p : ℝ) / Real.log x ≤ 1 := by
    rw [div_le_one hlogx_pos, show 2 * Real.log (p : ℝ) = Real.log ((p : ℝ) ^ 2) by rw [Real.log_pow]; push_cast; ring]
    exact Real.log_le_log (pow_pos hp_pos 2) hp2x
  have hlam := mul_pos hδ hlogx_pos
  have hw_nn : 0 ≤ HardGapBarrier1.w_lambda (δ * Real.log x) (2 * Real.log (p : ℝ) / Real.log x) := by
    rw [← MicroWindow.SeamC.g_lambda_mul_exp_neg]
    exact mul_nonneg (MicroWindow.SeamC.g_lambda_bounds hlam hu_pos hu_le1).1 (Real.exp_pos _).le
  have hw_le := MicroWindow.SeamC.w_lambda_le_uniform hlam hu_pos hu_le1
  have h2u : 2 * (2 * Real.log (p : ℝ) / Real.log x) * (1 - 2 * Real.log (p : ℝ) / Real.log x) ≤ 1 := by
    nlinarith only [sq_nonneg (2 * Real.log (p : ℝ) / Real.log x - 1 / 2)]
  rw [abs_of_nonneg hw_nn]
  nlinarith only [hw_le, h2u, hu_le1, hZ, hM, Z_lam_nonneg hlam]

/-- Exact prime partition of `P_x x δ₁ s - P_1 T δ s` for `x = X_tilt^{M / W'}` (`δ₁ ≠ δ` allowed). -/
lemma P_x_sub_P_1_shifted_eq {T X_tilt W' δ δ₁ : ℝ} {M : ℕ}
    (hX : 1 < X_tilt) (hW' : 0 < W') (hM : 1 ≤ M) (hx0 : 2 ≤ x0 T)
    (hx0_le : x0 T ≤ X_tilt ^ ((1 : ℝ) / W')) (s : ℂ) :
    let x := X_tilt ^ ((M : ℝ) / W')
    P_x x δ₁ s - P_1 T δ s =
      (∑ p ∈ primeSet (x0 T), (c_prime x δ₁ p - c_prime (x0 T) δ p) * (p : ℂ) ^ (-s)) +
      Q_0_mid_base T X_tilt x W' δ₁ s +
      ∑ r ∈ Finset.Ico 1 M, Q_r_base X_tilt x W' δ₁ r s := by
  intro x
  have h1 := MicroWindow.SeamC.P_x_sub_P_1_eq_base (T := T) (X_tilt := X_tilt) (W := W') (δ := δ₁)
    (J := M) hX hW' hM hx0 hx0_le s
  have hdiff : P_1 T δ₁ s - P_1 T δ s =
      ∑ p ∈ primeSet (x0 T), (c_prime (x0 T) δ₁ p - c_prime (x0 T) δ p) * (p : ℂ) ^ (-s) := by
    unfold P_1 P_x; rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have hdelta_add : MicroWindow.SeamC.Delta_P T x δ₁ s + (P_1 T δ₁ s - P_1 T δ s) =
      ∑ p ∈ primeSet (x0 T), (c_prime x δ₁ p - c_prime (x0 T) δ p) * (p : ℂ) ^ (-s) := by
    rw [hdiff]; unfold MicroWindow.SeamC.Delta_P; rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have hmain : P_x x δ₁ s - P_1 T δ s = (P_x x δ₁ s - P_1 T δ₁ s) + (P_1 T δ₁ s - P_1 T δ s) := by ring
  rw [hmain, h1]
  change _ = _
  linear_combination hdelta_add

/-- Exact split of `Q_sq_x x δ₁ s` at `x0 T` whenever `2 ≤ x0 T ≤ Real.sqrt x`. -/
lemma Q_sq_x_split_x0 {T x δ₁ : ℝ} (hx0 : 2 ≤ x0 T) (hx0_sq : x0 T ≤ Real.sqrt x) (s : ℂ) :
    Q_sq_x x δ₁ s =
      (∑ p ∈ primeSet (x0 T), c_primeSq x δ₁ p * ((p ^ 2 : ℕ) : ℂ) ^ (-s)) +
      (∑ p ∈ primeIoc (x0 T) (Real.sqrt x), c_primeSq x δ₁ p * ((p ^ 2 : ℕ) : ℂ) ^ (-s)) := by
  unfold Q_sq_x
  have hpart : primeSet (Real.sqrt x) = primeSet (x0 T) ∪ primeIoc (x0 T) (Real.sqrt x) := by
    ext p; simp only [primeSet, primeIoc, Finset.mem_union, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
    have hfl : ⌊x0 T⌋₊ ≤ ⌊Real.sqrt x⌋₊ := Nat.floor_mono hx0_sq
    have hfl2 : 2 ≤ ⌊x0 T⌋₊ := Nat.le_floor hx0
    constructor
    · rintro ⟨⟨h2, hle⟩, hp⟩; by_cases h : p ≤ ⌊x0 T⌋₊
      · exact Or.inl ⟨⟨h2, h⟩, hp⟩
      · exact Or.inr ⟨⟨by omega, hle⟩, hp⟩
    · rintro (⟨⟨h2, hle⟩, hp⟩ | ⟨⟨hgt, hle⟩, hp⟩)
      · exact ⟨⟨h2, hle.trans hfl⟩, hp⟩
      · exact ⟨⟨by omega, hle⟩, hp⟩
  have hdisj : Disjoint (primeSet (x0 T)) (primeIoc (x0 T) (Real.sqrt x)) := by
    rw [Finset.disjoint_left]; intro p h1 h2
    have a := (Finset.mem_Icc.mp (Finset.mem_filter.mp h1).1).2
    have b := (Finset.mem_Ioc.mp (Finset.mem_filter.mp h2).1).1; omega
  rw [hpart, Finset.sum_union hdisj]

/-! ## 2. Three Untilted Case B Remainder Bounds (`Delta_P_shifted`, `P_2_x0`, `Q_sq_gt_x0`) -/

/-- Untilted Case B Remainder 1 (`Delta_P_shifted` on `p ≤ x0 T` with `δ₁ = (1 + b_*) δ`):
variance `≤ 100000 * (L_3 T)^2`, giving `≤ C_M * exp(-(4 k + 18) V)`. -/
lemma opt_seam_c_delta_P_shifted_prob_le {T δ δ₁ b_star x V w C_M k : ℝ}
    (hCM : 1 ≤ C_M) (hk : 0 < k) (hV : 10 ≤ V) (hw : 0 < w)
    (hδ : 0 < δ) (hb_nn : 0 ≤ b_star) (hδ1_eq : δ₁ = (1 + b_star) * δ)
    (hx0_ge2 : 2 ≤ x0 T) (hlogx0 : 10 ≤ Real.log (x0 T)) (hx0_le_x : x0 T ≤ x)
    (hL3_ge1 : 1 ≤ MicroWindow.SeamC.L_3 T)
    (hZx : Z_lam (δ₁ * Real.log x) ≤ 10 * MicroWindow.SeamC.L_3 T)
    (hZx0 : Z_lam (δ * Real.log (x0 T)) ≤ 40 * MicroWindow.SeamC.L_3 T)
    (hbδ_small : b_star * δ * Real.log (x0 T) ≤ 1)
    (hsmall : (2 * k + 10) * V * (100000 * (MicroWindow.SeamC.L_3 T) ^ 2) ≤ Real.exp (-2) * (w / 4) ^ 2)
    (hMomP : ∀ {S : Finset ℕ}, (∀ p ∈ S, Nat.Prime p) → ∀ {B q : ℕ}, 1 ≤ B →
      (∀ p ∈ S, p ≤ B) → ∀ coeff : ℕ → ℂ, 1 ≤ q → ((B ^ q : ℕ) : ℝ) ≤ T / (MicroWindow.SeamC.L_T T) ^ 4 →
      E_disc T (fun t => ‖∑ p ∈ S, coeff p * (p : ℂ) ^ (-(((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I))‖ ^ (2 * q)) ≤
        C_M * (Nat.factorial q : ℝ) * (∑ p ∈ S, ‖coeff p‖ ^ 2 / (p : ℝ)) ^ q)
    (hlen : (x0 T) ^ ⌊(2 * k + 10) * V⌋₊ ≤ T / (MicroWindow.SeamC.L_T T) ^ 4) :
    P_disc T {t | w / 4 < ‖∑ p ∈ primeSet (x0 T),
        (c_prime x δ₁ p - c_prime (x0 T) δ p) * (p : ℂ) ^ (-(((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I))‖} ≤
      C_M * Real.exp (-(4 * k + 18) * V) := by
  set q : ℕ := ⌊(2 * k + 10) * V⌋₊
  have hq_ge1 : 1 ≤ q := Nat.le_floor (by norm_num; nlinarith only [hk, hV])
  have hq_le : (q : ℝ) ≤ (2 * k + 10) * V := Nat.floor_le (by positivity)
  have hq_gt : (2 * k + 10) * V - 1 < (q : ℝ) := Nat.sub_one_lt_floor _
  have hδ1_pos : 0 < δ₁ := by rw [hδ1_eq]; positivity
  set B : ℕ := ⌊x0 T⌋₊
  have hB1 : 1 ≤ B := Nat.le_floor (by norm_num; linarith only [hx0_ge2])
  have hBlen : ((B ^ q : ℕ) : ℝ) ≤ T / (MicroWindow.SeamC.L_T T) ^ 4 := by
    push_cast
    exact (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le (by linarith only [hx0_ge2])) q).trans hlen
  have hmk := markov_disc_ge (T := T) (a := (w / 4) ^ (2 * q))
    (E := {t | w / 4 < ‖∑ p ∈ primeSet (x0 T), (c_prime x δ₁ p - c_prime (x0 T) δ p) *
      (p : ℂ) ^ (-(((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I))‖})
    (f := fun t => ‖∑ p ∈ primeSet (x0 T), (c_prime x δ₁ p - c_prime (x0 T) δ p) *
      (p : ℂ) ^ (-(((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I))‖ ^ (2 * q))
    (by positivity) (fun _ => by positivity) (fun t ht => pow_le_pow_left₀ (by positivity) ht.le _)
  have hmom := hMomP (primeSet_prime (x0 T)) hB1
    (fun p hp => (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2) (fun p => c_prime x δ₁ p - c_prime (x0 T) δ p) hq_ge1 hBlen
  have hsig : ∑ p ∈ primeSet (x0 T), ‖c_prime x δ₁ p - c_prime (x0 T) δ p‖ ^ 2 / (p : ℝ) ≤
      100000 * (MicroWindow.SeamC.L_3 T) ^ 2 := by
    have hlogx_ge : Real.log (x0 T) ≤ Real.log x := Real.log_le_log (by linarith only [hx0_ge2]) hx0_le_x
    have hlogx_pos : 0 < Real.log x := by linarith only [hlogx0, hlogx_ge]
    have hterm : ∀ p ∈ primeSet (x0 T),
        ‖c_prime x δ₁ p - c_prime (x0 T) δ p‖ ^ 2 / (p : ℝ) ≤
          (180 * MicroWindow.SeamC.L_3 T) ^ 2 / Real.log (x0 T) * (Real.log (p : ℝ) / (p : ℝ)) := fun p hp => by
      have hpr := primeSet_prime (x0 T) p hp
      have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hpr.pos
      have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpr.one_le
      have hp_x0 : (p : ℝ) ≤ x0 T := le_trans (by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2) (Nat.floor_le (by linarith only [hx0_ge2]))
      have hp_x : (p : ℝ) ≤ x := hp_x0.trans hx0_le_x
      have hlp_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg hp1
      have hlp_le : Real.log (p : ℝ) / Real.log (x0 T) ≤ 1 := (div_le_one (by linarith only [hlogx0])).mpr (Real.log_le_log hp_pos hp_x0)
      have hu1_le : Real.log (p : ℝ) / Real.log x ≤ Real.log (p : ℝ) / Real.log (x0 T) :=
        div_le_div_of_nonneg_left hlp_nn (by linarith only [hlogx0]) hlogx_ge
      have h1 := (abs_b_delta_prime_add_one_le hpr hp_x hδ1_pos).1
      have h2 := (abs_b_delta_prime_add_one_le hpr hp_x0 hδ).1
      have hZ1_nn : 0 ≤ Z_lam (δ₁ * Real.log x) := Z_lam_nonneg (mul_pos hδ1_pos hlogx_pos)
      have hZ0_nn : 0 ≤ Z_lam (δ * Real.log (x0 T)) := Z_lam_nonneg (mul_pos hδ (by linarith only [hlogx0]))
      have hdiff_p : |(p : ℝ) ^ (-δ) - (p : ℝ) ^ (-δ₁)| ≤ Real.log (p : ℝ) / Real.log (x0 T) := by
        have hrpow_le : (p : ℝ) ^ (-δ₁) ≤ (p : ℝ) ^ (-δ) :=
          Real.rpow_le_rpow_of_exponent_le hp1 (by rw [hδ1_eq]; nlinarith only [hb_nn, hδ])
        have hrpow_eq : (p : ℝ) ^ (-δ) - (p : ℝ) ^ (-δ₁) = (p : ℝ) ^ (-δ) * (1 - Real.exp (-(b_star * δ * Real.log (p : ℝ)))) := by
          rw [hδ1_eq, show -((1 + b_star) * δ) = -δ + -(b_star * δ) by ring, Real.rpow_add hp_pos,
            Real.rpow_def_of_pos hp_pos (-(b_star * δ)),
            show Real.log (p : ℝ) * -(b_star * δ) = -(b_star * δ * Real.log (p : ℝ)) by ring]; ring
        rw [abs_of_nonneg (by linarith only [hrpow_le]), hrpow_eq]
        have hp_le1 : (p : ℝ) ^ (-δ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hp1 (by linarith only [hδ])
        have hexp_ge : 1 - Real.exp (-(b_star * δ * Real.log (p : ℝ))) ≤ b_star * δ * Real.log (p : ℝ) := by
          have h1e := Real.add_one_le_exp (-(b_star * δ * Real.log (p : ℝ))); linarith only [h1e]
        have hnn : 0 ≤ 1 - Real.exp (-(b_star * δ * Real.log (p : ℝ))) := by
          have hprod_nn : 0 ≤ b_star * δ * Real.log (p : ℝ) := by positivity
          have hle1 : Real.exp (-(b_star * δ * Real.log (p : ℝ))) ≤ 1 :=
            Real.exp_le_one_iff.mpr (by linarith only [hprod_nn])
          linarith only [hle1]
        have hbd1 : (p : ℝ) ^ (-δ) * (1 - Real.exp (-(b_star * δ * Real.log (p : ℝ)))) ≤ b_star * δ * Real.log (p : ℝ) :=
          (mul_le_of_le_one_left hnn hp_le1).trans hexp_ge
        refine hbd1.trans ?_
        rw [le_div_iff₀ (by linarith only [hlogx0])]
        have := mul_le_mul_of_nonneg_right hbδ_small hlp_nn
        linarith only [this, show b_star * δ * Real.log (p : ℝ) * Real.log (x0 T) = b_star * δ * Real.log (x0 T) * Real.log (p : ℝ) by ring]
      have hnorm : ‖c_prime x δ₁ p - c_prime (x0 T) δ p‖ ≤ (180 * MicroWindow.SeamC.L_3 T) * (Real.log (p : ℝ) / Real.log (x0 T)) := by
        unfold c_prime
        rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
        have hsplit : b_delta p x δ₁ * (p : ℝ) ^ (-δ₁) - b_delta p (x0 T) δ * (p : ℝ) ^ (-δ) =
            (b_delta p x δ₁ + 1) * (p : ℝ) ^ (-δ₁) - (b_delta p (x0 T) δ + 1) * (p : ℝ) ^ (-δ) + ((p : ℝ) ^ (-δ) - (p : ℝ) ^ (-δ₁)) := by ring
        rw [hsplit]
        have ht1 : |(b_delta p x δ₁ + 1) * (p : ℝ) ^ (-δ₁)| ≤ (10 + 2 * Z_lam (δ₁ * Real.log x)) * (Real.log (p : ℝ) / Real.log (x0 T)) := by
          rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hp_pos _)]
          have hrp : (p : ℝ) ^ (-δ₁) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hp1 (by linarith only [hδ1_pos])
          have hmul1 : (10 + 2 * Z_lam (δ₁ * Real.log x)) * (Real.log (p : ℝ) / Real.log x) ≤
              (10 + 2 * Z_lam (δ₁ * Real.log x)) * (Real.log (p : ℝ) / Real.log (x0 T)) :=
            mul_le_mul_of_nonneg_left hu1_le (by linarith only [hZ1_nn])
          have hcomm : Real.log (p : ℝ) / Real.log x * (10 + 2 * Z_lam (δ₁ * Real.log x)) =
              (10 + 2 * Z_lam (δ₁ * Real.log x)) * (Real.log (p : ℝ) / Real.log x) := by ring
          exact (mul_le_of_le_one_right (abs_nonneg _) hrp).trans (h1.trans (by linarith only [hmul1, hcomm]))
        have ht2 : |(b_delta p (x0 T) δ + 1) * (p : ℝ) ^ (-δ)| ≤ (10 + 2 * Z_lam (δ * Real.log (x0 T))) * (Real.log (p : ℝ) / Real.log (x0 T)) := by
          rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hp_pos _)]
          have hrp : (p : ℝ) ^ (-δ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hp1 (by linarith only [hδ])
          exact (mul_le_of_le_one_right (abs_nonneg _) hrp).trans (h2.trans_eq (by ring))
        have htri : |(b_delta p x δ₁ + 1) * (p : ℝ) ^ (-δ₁) - (b_delta p (x0 T) δ + 1) * (p : ℝ) ^ (-δ) + ((p : ℝ) ^ (-δ) - (p : ℝ) ^ (-δ₁))| ≤
            |(b_delta p x δ₁ + 1) * (p : ℝ) ^ (-δ₁)| + |(b_delta p (x0 T) δ + 1) * (p : ℝ) ^ (-δ)| + |(p : ℝ) ^ (-δ) - (p : ℝ) ^ (-δ₁)| :=
          (abs_add_le _ _).trans (add_le_add (abs_sub _ _) le_rfl)
        have hcoef : (10 + 2 * Z_lam (δ₁ * Real.log x)) + (10 + 2 * Z_lam (δ * Real.log (x0 T))) + 1 ≤ 180 * MicroWindow.SeamC.L_3 T := by
          linarith only [hZx, hZx0, hL3_ge1]
        have hcomb := mul_le_mul_of_nonneg_right hcoef (div_nonneg hlp_nn (by linarith only [hlogx0]))
        linarith only [htri, ht1, ht2, hdiff_p, hcomb]
      have hsq : ‖c_prime x δ₁ p - c_prime (x0 T) δ p‖ ^ 2 ≤ (180 * MicroWindow.SeamC.L_3 T) ^ 2 * (Real.log (p : ℝ) / Real.log (x0 T)) := by
        have h0 := pow_le_pow_left₀ (norm_nonneg _) hnorm 2; rw [mul_pow] at h0
        have h2 : (Real.log (p : ℝ) / Real.log (x0 T)) ^ 2 ≤ Real.log (p : ℝ) / Real.log (x0 T) := by
          nlinarith only [hlp_le, div_nonneg hlp_nn (by linarith only [hlogx0])]
        exact h0.trans (mul_le_mul_of_nonneg_left h2 (sq_nonneg _))
      calc ‖c_prime x δ₁ p - c_prime (x0 T) δ p‖ ^ 2 / (p : ℝ)
          ≤ ((180 * MicroWindow.SeamC.L_3 T) ^ 2 * (Real.log (p : ℝ) / Real.log (x0 T))) / (p : ℝ) := div_le_div_of_nonneg_right hsq hp_pos.le
        _ = (180 * MicroWindow.SeamC.L_3 T) ^ 2 / Real.log (x0 T) * (Real.log (p : ℝ) / (p : ℝ)) := by ring
    have hlogsum := sum_log_div_prime_le hx0_ge2
    have hrat : (Real.log (x0 T) + 6) / Real.log (x0 T) ≤ 3 := by rw [div_le_iff₀ (by linarith only [hlogx0])]; linarith only [hlogx0]
    calc _ ≤ (180 * MicroWindow.SeamC.L_3 T) ^ 2 / Real.log (x0 T) * ∑ p ∈ primeSet (x0 T), Real.log (p : ℝ) / (p : ℝ) := by
          rw [Finset.mul_sum]; exact Finset.sum_le_sum hterm
      _ ≤ (180 * MicroWindow.SeamC.L_3 T) ^ 2 / Real.log (x0 T) * (Real.log (x0 T) + 6) := mul_le_mul_of_nonneg_left hlogsum (by positivity)
      _ = (180 * MicroWindow.SeamC.L_3 T) ^ 2 * ((Real.log (x0 T) + 6) / Real.log (x0 T)) := by ring
      _ ≤ (180 * MicroWindow.SeamC.L_3 T) ^ 2 * 3 := mul_le_mul_of_nonneg_left hrat (sq_nonneg _)
      _ ≤ 100000 * (MicroWindow.SeamC.L_3 T) ^ 2 := by nlinarith only [sq_nonneg (MicroWindow.SeamC.L_3 T)]
  have hbase : (q : ℝ) * (∑ p ∈ primeSet (x0 T), ‖c_prime x δ₁ p - c_prime (x0 T) δ p‖ ^ 2 / (p : ℝ)) / (w / 4) ^ 2 ≤ Real.exp (-2) := by
    rw [div_le_iff₀ (sq_pos_of_pos (by positivity))]
    exact (mul_le_mul hq_le hsig (Finset.sum_nonneg fun _ _ => div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)) (by positivity)).trans hsmall
  have hqf : (Nat.factorial q : ℝ) ≤ (q : ℝ) ^ q := by exact_mod_cast Nat.factorial_le_pow q
  have hfac : C_M * (Nat.factorial q : ℝ) * (∑ p ∈ primeSet (x0 T), ‖c_prime x δ₁ p - c_prime (x0 T) δ p‖ ^ 2 / (p : ℝ)) ^ q / (w / 4) ^ (2 * q) ≤
      C_M * Real.exp (-(4 * k + 18) * V) := by
    have h1 : (Nat.factorial q : ℝ) * (∑ p ∈ primeSet (x0 T), ‖c_prime x δ₁ p - c_prime (x0 T) δ p‖ ^ 2 / (p : ℝ)) ^ q / (w / 4) ^ (2 * q) ≤
        ((q : ℝ) * (∑ p ∈ primeSet (x0 T), ‖c_prime x δ₁ p - c_prime (x0 T) δ p‖ ^ 2 / (p : ℝ)) / (w / 4) ^ 2) ^ q := by
      rw [div_pow ((q : ℝ) * _), mul_pow, ← pow_mul]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hqf (by positivity)) (by positivity)
    have h2 : ((q : ℝ) * (∑ p ∈ primeSet (x0 T), ‖c_prime x δ₁ p - c_prime (x0 T) δ p‖ ^ 2 / (p : ℝ)) / (w / 4) ^ 2) ^ q ≤ Real.exp (-(4 * k + 18) * V) := by
      refine (pow_le_pow_left₀ (by positivity) hbase q).trans ?_
      rw [← Real.exp_nat_mul]; exact Real.exp_le_exp.mpr (by linarith only [hq_gt, hV])
    calc _ = C_M * ((Nat.factorial q : ℝ) * (∑ p ∈ primeSet (x0 T), ‖c_prime x δ₁ p - c_prime (x0 T) δ p‖ ^ 2 / (p : ℝ)) ^ q / (w / 4) ^ (2 * q)) := by ring
      _ ≤ C_M * Real.exp (-(4 * k + 18) * V) := mul_le_mul_of_nonneg_left (h1.trans h2) (by linarith only [hCM])
  exact hmk.trans ((div_le_div_of_nonneg_right hmom (by positivity)).trans hfac)

/-- Untilted Case B Remainder 2 (`P_2_x0` on `p ≤ x0 T`, `p²` terms):
variance `≤ 18 M²`, giving `≤ C_M * exp(-(4 k + 18) V)`. -/
lemma opt_seam_c_P2_x0_prob_le {T δ₁ x V w C_M k : ℝ} {M : ℕ}
    (hCM : 1 ≤ C_M) (hk : 0 < k) (hV : 10 ≤ V) (hw : 0 < w) (hx : 2 ≤ x) (hδ1 : 0 < δ₁)
    (hM100 : (100 : ℝ) ≤ (M : ℝ)) (hZ : Z_lam (δ₁ * Real.log x) ≤ 2 * (M : ℝ))
    (hx0_ge2 : 2 ≤ x0 T) (hx0_sq : x0 T ≤ Real.sqrt x)
    (hsmall : (2 * k + 10) * V * (18 * (M : ℝ) ^ 2) ≤ Real.exp (-2) * (w / 4) ^ 2)
    (hMomSq : ∀ {S : Finset ℕ}, (∀ p ∈ S, Nat.Prime p) → ∀ {B q : ℕ}, 1 ≤ B →
      (∀ p ∈ S, p ≤ B) → ∀ coeff : ℕ → ℂ, 1 ≤ q → ((B ^ (2 * q) : ℕ) : ℝ) ≤ T / (MicroWindow.SeamC.L_T T) ^ 4 →
      E_disc T (fun t => ‖∑ p ∈ S, coeff p * ((p ^ 2 : ℕ) : ℂ) ^ (-(((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I))‖ ^ (2 * q)) ≤
        C_M * (Nat.factorial q : ℝ) * (∑ p ∈ S, ‖coeff p‖ ^ 2 / ((p : ℝ) ^ 2)) ^ q)
    (hlen : (x0 T) ^ (2 * ⌊(2 * k + 10) * V⌋₊) ≤ T / (MicroWindow.SeamC.L_T T) ^ 4) :
    P_disc T {t | w / 4 < ‖∑ p ∈ primeSet (x0 T),
        c_primeSq x δ₁ p * ((p ^ 2 : ℕ) : ℂ) ^ (-(((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I))‖} ≤
      C_M * Real.exp (-(4 * k + 18) * V) := by
  set q : ℕ := ⌊(2 * k + 10) * V⌋₊
  have hq_ge1 : 1 ≤ q := Nat.le_floor (by norm_num; nlinarith only [hk, hV])
  have hq_le : (q : ℝ) ≤ (2 * k + 10) * V := Nat.floor_le (by positivity)
  have hq_gt : (2 * k + 10) * V - 1 < (q : ℝ) := Nat.sub_one_lt_floor _
  set B : ℕ := ⌊x0 T⌋₊
  have hB1 : 1 ≤ B := Nat.le_floor (by norm_num; linarith only [hx0_ge2])
  have hBlen : ((B ^ (2 * q) : ℕ) : ℝ) ≤ T / (MicroWindow.SeamC.L_T T) ^ 4 := by
    push_cast
    exact (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le (by linarith only [hx0_ge2])) (2 * q)).trans hlen
  have hmk := markov_disc_ge (T := T) (a := (w / 4) ^ (2 * q))
    (E := {t | w / 4 < ‖∑ p ∈ primeSet (x0 T), c_primeSq x δ₁ p * ((p ^ 2 : ℕ) : ℂ) ^ (-(((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I))‖})
    (f := fun t => ‖∑ p ∈ primeSet (x0 T), c_primeSq x δ₁ p * ((p ^ 2 : ℕ) : ℂ) ^ (-(((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I))‖ ^ (2 * q))
    (by positivity) (fun _ => by positivity) (fun t ht => pow_le_pow_left₀ (by positivity) ht.le _)
  have hmom := hMomSq (primeSet_prime (x0 T)) hB1 (fun p hp => (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2) (c_primeSq x δ₁) hq_ge1 hBlen
  have hsig : ∑ p ∈ primeSet (x0 T), ‖c_primeSq x δ₁ p‖ ^ 2 / ((p : ℝ) ^ 2) ≤ 18 * (M : ℝ) ^ 2 := by
    have hterm : ∀ p ∈ primeSet (x0 T), ‖c_primeSq x δ₁ p‖ ^ 2 / ((p : ℝ) ^ 2) ≤ (3 * (M : ℝ)) ^ 2 * ((1 : ℝ) / ((p : ℝ) ^ 2)) := fun p hp => by
      have hpr := primeSet_prime (x0 T) p hp
      have hp_le : (p : ℝ) ≤ Real.sqrt x := (le_trans (by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2) (Nat.floor_le (by linarith only [hx0_ge2]))).trans hx0_sq
      have hp2x : (p : ℝ) ^ 2 ≤ x := by have := pow_le_pow_left₀ (Nat.cast_nonneg p) hp_le 2; rwa [Real.sq_sqrt (by linarith only [hx])] at this
      have hc := norm_c_primeSq_le_3M_sc hx hδ1 hM100 hZ hpr hp2x
      rw [mul_one_div]; exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hc 2) (sq_nonneg _)
    have hsum2 : ∑ p ∈ primeSet (x0 T), (1 : ℝ) / ((p : ℝ) ^ 2) ≤ 2 := by
      have hsub : primeSet (x0 T) ⊆ Finset.Ioc 1 ⌊x0 T⌋₊ := fun p hp =>
        Finset.mem_Ioc.mpr ⟨by have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1; omega, (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2⟩
      have h1 := (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity).trans (sum_inv_sq_Ioc_le (a := 1) (b := ⌊x0 T⌋₊) le_rfl)
      exact h1.trans (by norm_num)
    calc _ ≤ (3 * (M : ℝ)) ^ 2 * ∑ p ∈ primeSet (x0 T), (1 : ℝ) / ((p : ℝ) ^ 2) := by rw [Finset.mul_sum]; exact Finset.sum_le_sum hterm
      _ ≤ (3 * (M : ℝ)) ^ 2 * 2 := mul_le_mul_of_nonneg_left hsum2 (sq_nonneg _)
      _ = 18 * (M : ℝ) ^ 2 := by ring
  have hbase : (q : ℝ) * (∑ p ∈ primeSet (x0 T), ‖c_primeSq x δ₁ p‖ ^ 2 / ((p : ℝ) ^ 2)) / (w / 4) ^ 2 ≤ Real.exp (-2) := by
    rw [div_le_iff₀ (sq_pos_of_pos (by positivity))]
    exact (mul_le_mul hq_le hsig (Finset.sum_nonneg fun _ _ => div_nonneg (sq_nonneg _) (sq_nonneg _)) (by positivity)).trans hsmall
  have hqf : (Nat.factorial q : ℝ) ≤ (q : ℝ) ^ q := by exact_mod_cast Nat.factorial_le_pow q
  have hfac : C_M * (Nat.factorial q : ℝ) * (∑ p ∈ primeSet (x0 T), ‖c_primeSq x δ₁ p‖ ^ 2 / ((p : ℝ) ^ 2)) ^ q / (w / 4) ^ (2 * q) ≤
      C_M * Real.exp (-(4 * k + 18) * V) := by
    have h1 : (Nat.factorial q : ℝ) * (∑ p ∈ primeSet (x0 T), ‖c_primeSq x δ₁ p‖ ^ 2 / ((p : ℝ) ^ 2)) ^ q / (w / 4) ^ (2 * q) ≤
        ((q : ℝ) * (∑ p ∈ primeSet (x0 T), ‖c_primeSq x δ₁ p‖ ^ 2 / ((p : ℝ) ^ 2)) / (w / 4) ^ 2) ^ q := by
      rw [div_pow ((q : ℝ) * _), mul_pow, ← pow_mul]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hqf (by positivity)) (by positivity)
    have h2 : ((q : ℝ) * (∑ p ∈ primeSet (x0 T), ‖c_primeSq x δ₁ p‖ ^ 2 / ((p : ℝ) ^ 2)) / (w / 4) ^ 2) ^ q ≤ Real.exp (-(4 * k + 18) * V) := by
      refine (pow_le_pow_left₀ (by positivity) hbase q).trans ?_
      rw [← Real.exp_nat_mul]; exact Real.exp_le_exp.mpr (by linarith only [hq_gt, hV])
    calc _ = C_M * ((Nat.factorial q : ℝ) * (∑ p ∈ primeSet (x0 T), ‖c_primeSq x δ₁ p‖ ^ 2 / ((p : ℝ) ^ 2)) ^ q / (w / 4) ^ (2 * q)) := by ring
      _ ≤ C_M * Real.exp (-(4 * k + 18) * V) := mul_le_mul_of_nonneg_left (h1.trans h2) (by linarith only [hCM])
  exact hmk.trans ((div_le_div_of_nonneg_right hmom (by positivity)).trans hfac)

/-- Untilted Case B Remainder 3 (`Q_sq_gt_x0` on `x0 T < p ≤ √x`): single `q = 1` moment crushes it
because `x0 T = exp(L_T / L_2^{30}) ≫ exp((4 k + 18) V)`! -/
lemma opt_seam_c_Qsq_gt_x0_prob_le {T δ₁ x V w C_M k : ℝ} {M : ℕ}
    (hCM : 1 ≤ C_M) (hw : 1 ≤ w) (hx : 2 ≤ x) (hδ1 : 0 < δ₁)
    (hM100 : (100 : ℝ) ≤ (M : ℝ)) (hZ : Z_lam (δ₁ * Real.log x) ≤ 2 * (M : ℝ))
    (hx0_ge2 : 2 ≤ x0 T) (hx_len : x ≤ T / (MicroWindow.SeamC.L_T T) ^ 4)
    (hcrush : 288 * (M : ℝ) ^ 2 / x0 T ≤ Real.exp (-(4 * k + 18) * V))
    (hMomSq : ∀ {S : Finset ℕ}, (∀ p ∈ S, Nat.Prime p) → ∀ {B q : ℕ}, 1 ≤ B →
      (∀ p ∈ S, p ≤ B) → ∀ coeff : ℕ → ℂ, 1 ≤ q → ((B ^ (2 * q) : ℕ) : ℝ) ≤ T / (MicroWindow.SeamC.L_T T) ^ 4 →
      E_disc T (fun t => ‖∑ p ∈ S, coeff p * ((p ^ 2 : ℕ) : ℂ) ^ (-(((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I))‖ ^ (2 * q)) ≤
        C_M * (Nat.factorial q : ℝ) * (∑ p ∈ S, ‖coeff p‖ ^ 2 / ((p : ℝ) ^ 2)) ^ q) :
    P_disc T {t | w / 4 < ‖∑ p ∈ primeIoc (x0 T) (Real.sqrt x),
        c_primeSq x δ₁ p * ((p ^ 2 : ℕ) : ℂ) ^ (-(((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I))‖} ≤
      C_M * Real.exp (-(4 * k + 18) * V) := by
  set B : ℕ := max 1 ⌊Real.sqrt x⌋₊
  have hB1 : 1 ≤ B := le_max_left _ _
  have hBlen : ((B ^ (2 * 1) : ℕ) : ℝ) ≤ T / (MicroWindow.SeamC.L_T T) ^ 4 := by
    have h1_sq : (1 : ℝ) ≤ Real.sqrt x := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith only [hx])
    have hB_le : (B : ℝ) ≤ Real.sqrt x := by
      dsimp only [B]; push_cast; exact max_le h1_sq (Nat.floor_le (Real.sqrt_nonneg _))
    push_cast
    calc (B : ℝ) ^ (2 * 1) = (B : ℝ) ^ 2 := by ring
      _ ≤ (Real.sqrt x) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hB_le 2
      _ = x := Real.sq_sqrt (by linarith only [hx])
      _ ≤ T / (MicroWindow.SeamC.L_T T) ^ 4 := hx_len
  have hmk := markov_disc_ge (T := T) (a := (w / 4) ^ (2 * 1))
    (E := {t | w / 4 < ‖∑ p ∈ primeIoc (x0 T) (Real.sqrt x), c_primeSq x δ₁ p * ((p ^ 2 : ℕ) : ℂ) ^ (-(((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I))‖})
    (f := fun t => ‖∑ p ∈ primeIoc (x0 T) (Real.sqrt x), c_primeSq x δ₁ p * ((p ^ 2 : ℕ) : ℂ) ^ (-(((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I))‖ ^ (2 * 1))
    (by positivity) (fun _ => by positivity) (fun t ht => pow_le_pow_left₀ (by positivity) ht.le _)
  have hmom := hMomSq (S := primeIoc (x0 T) (Real.sqrt x)) (primeIoc_prime _ _) (B := B) (q := 1) hB1
    (fun p hp => (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).2.trans (le_max_right _ _)) (c_primeSq x δ₁) le_rfl hBlen
  have hsig : ∑ p ∈ primeIoc (x0 T) (Real.sqrt x), ‖c_primeSq x δ₁ p‖ ^ 2 / ((p : ℝ) ^ 2) ≤ 18 * (M : ℝ) ^ 2 / x0 T := by
    have hterm : ∀ p ∈ primeIoc (x0 T) (Real.sqrt x), ‖c_primeSq x δ₁ p‖ ^ 2 / ((p : ℝ) ^ 2) ≤ (3 * (M : ℝ)) ^ 2 * ((1 : ℝ) / ((p : ℝ) ^ 2)) := fun p hp => by
      have hpr := primeIoc_prime _ _ p hp
      have hp_le : (p : ℝ) ≤ Real.sqrt x := le_trans (by exact_mod_cast (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).2) (Nat.floor_le (Real.sqrt_nonneg _))
      have hp2x : (p : ℝ) ^ 2 ≤ x := by have := pow_le_pow_left₀ (Nat.cast_nonneg p) hp_le 2; rwa [Real.sq_sqrt (by linarith only [hx])] at this
      rw [mul_one_div]; exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (norm_c_primeSq_le_3M_sc hx hδ1 hM100 hZ hpr hp2x) 2) (sq_nonneg _)
    have hsum2 : ∑ p ∈ primeIoc (x0 T) (Real.sqrt x), (1 : ℝ) / ((p : ℝ) ^ 2) ≤ 2 / x0 T := by
      by_cases hle : x0 T ≤ Real.sqrt x
      · have hsub : primeIoc (x0 T) (Real.sqrt x) ⊆ Finset.Ioc ⌊x0 T⌋₊ ⌊Real.sqrt x⌋₊ := fun p hp =>
          (Finset.mem_filter.mp hp).1
        have hfl1 : 1 ≤ ⌊x0 T⌋₊ := Nat.le_floor (by norm_num; linarith only [hx0_ge2])
        have h1 := (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity).trans
          (sum_inv_sq_Ioc_le (a := ⌊x0 T⌋₊) (b := ⌊Real.sqrt x⌋₊) hfl1)
        have hfl_half : x0 T / 2 ≤ (⌊x0 T⌋₊ : ℝ) := by linarith only [Nat.sub_one_lt_floor (x0 T), hx0_ge2]
        exact h1.trans (by rw [div_le_div_iff₀ (by positivity) (by linarith only [hx0_ge2])]; linarith only [hfl_half])
      · push Not at hle
        have hemp : primeIoc (x0 T) (Real.sqrt x) = ∅ := by
          ext p; simp only [primeIoc, Finset.mem_filter, Finset.mem_Ioc, Finset.notMem_empty, iff_false, not_and]
          intro ⟨h1, h2⟩ _; have := Nat.floor_mono hle.le; omega
        rw [hemp, Finset.sum_empty]; positivity
    calc _ ≤ (3 * (M : ℝ)) ^ 2 * ∑ p ∈ primeIoc (x0 T) (Real.sqrt x), (1 : ℝ) / ((p : ℝ) ^ 2) := by rw [Finset.mul_sum]; exact Finset.sum_le_sum hterm
      _ ≤ (3 * (M : ℝ)) ^ 2 * (2 / x0 T) := mul_le_mul_of_nonneg_left hsum2 (sq_nonneg _)
      _ = 18 * (M : ℝ) ^ 2 / x0 T := by ring
  refine hmk.trans ((div_le_div_of_nonneg_right hmom (by positivity)).trans ?_)
  simp only [Nat.factorial_one, Nat.cast_one, mul_one, pow_one]
  have hw4 : (1 / 16 : ℝ) ≤ (w / 4) ^ 2 := by nlinarith only [hw]
  have hdiv : (∑ p ∈ primeIoc (x0 T) (Real.sqrt x), ‖c_primeSq x δ₁ p‖ ^ 2 / ((p : ℝ) ^ 2)) / (w / 4) ^ 2 ≤ 288 * (M : ℝ) ^ 2 / x0 T := by
    rw [div_le_iff₀ (by positivity)]
    refine hsig.trans ?_
    have hnn : 0 ≤ 18 * (M : ℝ) ^ 2 / x0 T := by positivity
    nlinarith only [hw4, hnn, show 288 * (M : ℝ) ^ 2 / x0 T * (1 / 16 : ℝ) = 18 * (M : ℝ) ^ 2 / x0 T by ring]
  calc C_M * (∑ p ∈ primeIoc (x0 T) (Real.sqrt x), ‖c_primeSq x δ₁ p‖ ^ 2 / ((p : ℝ) ^ 2)) / (w / 4) ^ 2
      = C_M * ((∑ p ∈ primeIoc (x0 T) (Real.sqrt x), ‖c_primeSq x δ₁ p‖ ^ 2 / ((p : ℝ) ^ 2)) / (w / 4) ^ 2) := by ring
    _ ≤ C_M * Real.exp (-(4 * k + 18) * V) := mul_le_mul_of_nonneg_left (hdiv.trans hcrush) (by linarith only [hCM])

/-! ## 3. Holomorphic Tilted Case B Blocks (`Q_0_mid_base` & `∑_{r=1}^{M-1} Q_r_base`) -/

private lemma tilted_markov_k_disc {T δ V u k C_t lam : ℝ} {Q : Finset ℕ} {q : ℕ} {coeff : ℕ → ℂ}
    (hk : 0 < k) (h2kV : 1 ≤ 2 * k * V) (hlam : 0 < lam)
    (hTilt : E_disc T (fun t => ‖E1_hol_k k ⌊4 * k * V⌋₊ T δ (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2 *
        ‖∑ p ∈ Q, coeff p * (p : ℂ) ^ (-(((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I))‖ ^ (2 * q)) ≤
      C_t * Real.exp (k ^ 2 * ∑ p ∈ primeSet (x0 T), ‖c_prime (x0 T) δ p‖ ^ 2 / (p : ℝ)) *
        (Nat.factorial q : ℝ) * (∑ p ∈ Q, ‖coeff p‖ ^ 2 / (p : ℝ)) ^ q) :
    P_disc T {t | u - 1 ≤ (P_1 T δ (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)).re ∧
        ‖P_1 T δ (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ≤ V / 2 ∧
        lam < ‖∑ p ∈ Q, coeff p * (p : ℂ) ^ (-(((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I))‖} ≤
      4 * C_t * Real.exp (2 * k * (1 - u)) *
        Real.exp (k ^ 2 * ∑ p ∈ primeSet (x0 T), ‖c_prime (x0 T) δ p‖ ^ 2 / (p : ℝ)) *
        ((Nat.factorial q : ℝ) * (∑ p ∈ Q, ‖coeff p‖ ^ 2 / (p : ℝ)) ^ q / lam ^ (2 * q)) := by
  have hmk := markov_disc_ge (T := T) (a := (Real.exp (2 * k * (u - 1)) / 4) * lam ^ (2 * q))
    (E := {t | u - 1 ≤ (P_1 T δ (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)).re ∧
        ‖P_1 T δ (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ≤ V / 2 ∧
        lam < ‖∑ p ∈ Q, coeff p * (p : ℂ) ^ (-(((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I))‖})
    (f := fun t => ‖E1_hol_k k ⌊4 * k * V⌋₊ T δ (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2 *
        ‖∑ p ∈ Q, coeff p * (p : ℂ) ^ (-(((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I))‖ ^ (2 * q))
    (by positivity) (fun _ => by positivity) (fun t ⟨hu, hP, hQ⟩ => by
      have h1 : Real.exp (2 * k * (u - 1)) / 4 ≤ ‖E1_hol_k k ⌊4 * k * V⌋₊ T δ (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2 := by
        have ha := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ 2 * k))
        linarith only [ha.trans (exp_two_k_re_le_four_norm_sq_E1_hol_k hk h2kV hP)]
      exact mul_le_mul h1 (pow_le_pow_left₀ hlam.le hQ.le (2 * q)) (by positivity) (by positivity))
  refine hmk.trans ((div_le_div_of_nonneg_right hTilt (by positivity)).trans_eq ?_)
  have hexp : (Real.exp (2 * k * (u - 1)))⁻¹ = Real.exp (2 * k * (1 - u)) := by
    rw [← Real.exp_neg]; congr 1; ring
  rw [div_eq_mul_inv, mul_inv, div_eq_mul_inv, mul_inv, inv_inv, hexp]; ring

/-- Tilted Case B Block 1 (`Q_0_mid_base` on `(x0 T, X_tilt^{1 / (κ_H W)}]`). -/
lemma opt_seam_c_tilted_Q0_prob_le {T δ δ₁ V u W κ_H X_tilt C_t k : ℝ} {M : ℕ}
    (hk : 0 < k) (h2kV : 1 ≤ 2 * k * V) (hCt : 1 ≤ C_t) (hκ : 2 ≤ κ_H) (hW : 10 ≤ W)
    (hδ1 : 0 < δ₁) (hX_gt1 : 1 < X_tilt) (hM100 : (100 : ℝ) ≤ (M : ℝ)) (hlogM : 1 ≤ Real.log (M : ℝ))
    (hL3_ge1 : 1 ≤ MicroWindow.SeamC.L_3 T)
    (hx0_e4 : Real.exp 4 ≤ x0 T) (hlogx0 : 10 ≤ Real.log (x0 T))
    (hx0_y1 : x0 T ≤ X_tilt ^ ((1 : ℝ) / (κ_H * W)))
    (hlog_rat : Real.log (X_tilt ^ ((1 : ℝ) / (κ_H * W))) / Real.log (x0 T) ≤ (MicroWindow.SeamC.L_2 T) ^ 30)
    (hZ_2M : Z_lam (δ₁ * Real.log (X_tilt ^ ((M : ℝ) / (κ_H * W)))) ≤ 2 * (M : ℝ))
    (hlen : ((⌊x0 T⌋₊ ^ ⌊4 * k * V⌋₊ : ℕ) : ℝ) * X_tilt ≤ T / (MicroWindow.SeamC.L_T T) ^ 4)
    (hsmall : κ_H * W * (1300 * MicroWindow.SeamC.L_3 T) ≤
      Real.exp (-2) * ((W * Real.log (M : ℝ) / (16 * (M : ℝ))) / 4) ^ 2)
    (hTilt : ∀ {Q : Finset ℕ}, (∀ p ∈ Q, Nat.Prime p) → Disjoint (primeSet (x0 T)) Q →
      ∀ {B_Q q : ℕ}, 1 ≤ B_Q → (∀ p ∈ Q, p ≤ B_Q) → ∀ coeff : ℕ → ℂ,
      ((⌊x0 T⌋₊ ^ ⌊4 * k * V⌋₊ * B_Q ^ q : ℕ) : ℝ) ≤ T / (MicroWindow.SeamC.L_T T) ^ 4 →
      E_disc T (fun t => ‖E1_hol_k k ⌊4 * k * V⌋₊ T δ (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2 *
          ‖∑ p ∈ Q, coeff p * (p : ℂ) ^ (-(((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I))‖ ^ (2 * q)) ≤
        C_t * Real.exp (k ^ 2 * ∑ p ∈ primeSet (x0 T), ‖c_prime (x0 T) δ p‖ ^ 2 / (p : ℝ)) *
          (Nat.factorial q : ℝ) * (∑ p ∈ Q, ‖coeff p‖ ^ 2 / (p : ℝ)) ^ q) :
    let x := X_tilt ^ ((M : ℝ) / (κ_H * W))
    let w := W * Real.log (M : ℝ) / (16 * (M : ℝ))
    P_disc T {t | u - 1 ≤ (P_1 T δ (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)).re ∧
        ‖P_1 T δ (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ≤ V / 2 ∧
        w / 4 < ‖Q_0_mid_base T X_tilt x (κ_H * W) δ₁ (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖} ≤
      4 * C_t * Real.exp (2 * k * (1 - u)) *
        Real.exp (k ^ 2 * ∑ p ∈ primeSet (x0 T), ‖c_prime (x0 T) δ p‖ ^ 2 / (p : ℝ)) *
        Real.exp 2 * Real.exp (-2 * κ_H * W) := by
  intro x w
  set W' : ℝ := κ_H * W
  set y1 : ℝ := X_tilt ^ ((1 : ℝ) / W')
  set Q := primeIoc (x0 T) y1
  set B_Q : ℕ := ⌊y1⌋₊
  set q0 : ℕ := ⌊W'⌋₊
  have hX_pos : 0 < X_tilt := lt_trans zero_lt_one hX_gt1
  have hW'_pos : 0 < W' := by dsimp only [W']; positivity
  have hM_pos : (0 : ℝ) < (M : ℝ) := by linarith only [hM100]
  have hM1 : 1 ≤ M := by exact_mod_cast (by linarith only [hM100] : (1 : ℝ) ≤ (M : ℝ))
  have hw_pos : 0 < w := div_pos (mul_pos (by linarith only [hW]) (by linarith only [hlogM])) (by positivity)
  have hBQ : 1 ≤ B_Q := Nat.le_floor (by norm_num; exact Real.one_le_rpow hX_gt1.le (by positivity))
  have hdisj : Disjoint (primeSet (x0 T)) Q := by
    rw [Finset.disjoint_left]; intro p h1 h2
    have a := (Finset.mem_Icc.mp (Finset.mem_filter.mp h1).1).2
    have b := (Finset.mem_Ioc.mp (Finset.mem_filter.mp h2).1).1; omega
  have hlen_Q : ((⌊x0 T⌋₊ ^ ⌊4 * k * V⌋₊ * B_Q ^ q0 : ℕ) : ℝ) ≤ T / (MicroWindow.SeamC.L_T T) ^ 4 := by
    have hBq : ((B_Q ^ q0 : ℕ) : ℝ) ≤ X_tilt := by
      push_cast
      calc (B_Q : ℝ) ^ q0 ≤ y1 ^ q0 := pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le (by positivity)) q0
        _ = X_tilt ^ ((q0 : ℝ) / W') := by dsimp only [y1]; rw [← Real.rpow_natCast, ← Real.rpow_mul hX_pos.le]; congr 1; ring
        _ ≤ X_tilt ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hX_gt1.le ((div_le_one hW'_pos).mpr (Nat.floor_le hW'_pos.le))
        _ = X_tilt := Real.rpow_one _
    rw [Nat.cast_mul]; exact (mul_le_mul_of_nonneg_left hBq (Nat.cast_nonneg _)).trans hlen
  have hmk := tilted_markov_k_disc (u := u) hk h2kV (by positivity : 0 < w / 4)
    (hTilt (primeIoc_prime _ _) hdisj hBQ (fun p hp => (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).2) (c_prime x δ₁) hlen_Q)
  have hlogx_eq : Real.log x = ((M : ℝ) / W') * Real.log X_tilt := Real.log_rpow hX_pos _
  have hlogx_pos : 0 < Real.log x := by rw [hlogx_eq]; exact mul_pos (div_pos hM_pos hW'_pos) (Real.log_pos hX_gt1)
  have hsig : ∑ p ∈ Q, ‖c_prime x δ₁ p‖ ^ 2 / (p : ℝ) ≤ 1300 * MicroWindow.SeamC.L_3 T := by
    have hterm : ∀ p ∈ Q, ‖c_prime x δ₁ p‖ ^ 2 / (p : ℝ) ≤ 36 * ((1 : ℝ) / (p : ℝ)) := fun p hp => by
      have hpr := primeIoc_prime _ _ p hp
      have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hpr.pos
      have hpy1 : (p : ℝ) ≤ y1 := le_trans (by exact_mod_cast (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).2) (Nat.floor_le (by positivity))
      have hpx : (p : ℝ) ≤ x := hpy1.trans (Real.rpow_le_rpow_of_exponent_le hX_gt1.le (div_le_div_of_nonneg_right (by exact_mod_cast hM1) hW'_pos.le))
      have hu_le : Real.log (p : ℝ) / Real.log x ≤ 1 / (M : ℝ) := by
        rw [div_le_div_iff₀ hlogx_pos hM_pos, hlogx_eq]
        have hlp := Real.log_le_log hp_pos hpy1; rw [Real.log_rpow hX_pos] at hlp
        have h1 := mul_le_mul_of_nonneg_right hlp hM_pos.le
        linarith only [h1, show (1 / W' * Real.log X_tilt) * (M : ℝ) = 1 * ((M : ℝ) / W' * Real.log X_tilt) by ring]
      have hu_nn : 0 ≤ Real.log (p : ℝ) / Real.log x := div_nonneg (Real.log_nonneg (by exact_mod_cast hpr.one_le)) hlogx_pos.le
      have hZ_nn : 0 ≤ Z_lam (δ₁ * Real.log x) := Z_lam_nonneg (mul_pos hδ1 hlogx_pos)
      have hb := (abs_b_delta_prime_add_one_le hpr hpx hδ1).2
      have hnorm : ‖c_prime x δ₁ p‖ ≤ 6 := by
        unfold c_prime; rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hp_pos _)]
        have hrp : (p : ℝ) ^ (-δ₁) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hpr.one_le) (by linarith only [hδ1])
        have h10 : 10 * (Real.log (p : ℝ) / Real.log x) ≤ 1 := by
          have : 10 * (1 / (M : ℝ)) ≤ 1 := by rw [show 10 * (1 / (M : ℝ)) = 10 / (M : ℝ) by ring, div_le_one hM_pos]; linarith only [hM100]
          linarith only [hu_le, this]
        have h2u : 2 * (Real.log (p : ℝ) / Real.log x) * (1 - Real.log (p : ℝ) / Real.log x) * Z_lam (δ₁ * Real.log x) ≤ 4 := by
          have ha : (Real.log (p : ℝ) / Real.log x) * (1 - Real.log (p : ℝ) / Real.log x) ≤ 1 / (M : ℝ) := by nlinarith only [hu_le, hu_nn]
          have hb' := mul_le_mul ha hZ_2M hZ_nn (by positivity)
          rw [show 1 / (M : ℝ) * (2 * (M : ℝ)) = 2 by field_simp [hM_pos.ne']] at hb'
          linarith only [hb', show 2 * (Real.log (p : ℝ) / Real.log x) * (1 - Real.log (p : ℝ) / Real.log x) * Z_lam (δ₁ * Real.log x) =
            2 * ((Real.log (p : ℝ) / Real.log x) * (1 - Real.log (p : ℝ) / Real.log x) * Z_lam (δ₁ * Real.log x)) by ring]
        exact (mul_le_of_le_one_right (abs_nonneg _) hrp).trans (by linarith only [hb, h10, h2u])
      calc ‖c_prime x δ₁ p‖ ^ 2 / (p : ℝ) ≤ 6 ^ 2 / (p : ℝ) := div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hnorm 2) hp_pos.le
        _ = 36 * ((1 : ℝ) / (p : ℝ)) := by ring
    have hmert := sum_inv_prime_Ioc_le hx0_e4 hx0_y1
    have hlog_le : Real.log (Real.log y1 / Real.log (x0 T)) ≤ 30 * MicroWindow.SeamC.L_3 T := by
      have hpos : 0 < Real.log y1 / Real.log (x0 T) :=
        div_pos (lt_of_lt_of_le (by linarith only [hlogx0]) (Real.log_le_log ((Real.exp_pos 4).trans_le hx0_e4) hx0_y1)) (by linarith only [hlogx0])
      calc Real.log (Real.log y1 / Real.log (x0 T)) ≤ Real.log ((MicroWindow.SeamC.L_2 T) ^ 30) := Real.log_le_log hpos hlog_rat
        _ = 30 * MicroWindow.SeamC.L_3 T := by rw [Real.log_pow]; norm_num; rfl
    have h32 : 32 / Real.log (x0 T) ≤ 4 := by rw [div_le_iff₀ (by linarith only [hlogx0])]; linarith only [hlogx0]
    calc _ ≤ 36 * ∑ p ∈ Q, (1 : ℝ) / (p : ℝ) := by rw [Finset.mul_sum]; exact Finset.sum_le_sum hterm
      _ ≤ 36 * (30 * MicroWindow.SeamC.L_3 T + 4) := mul_le_mul_of_nonneg_left (hmert.trans (by linarith only [hlog_le, h32])) (by norm_num)
      _ ≤ 1300 * MicroWindow.SeamC.L_3 T := by linarith only [hL3_ge1]
  have hbase : (q0 : ℝ) * (∑ p ∈ Q, ‖c_prime x δ₁ p‖ ^ 2 / (p : ℝ)) / (w / 4) ^ 2 ≤ Real.exp (-2) := by
    rw [div_le_iff₀ (sq_pos_of_pos (by positivity))]
    exact (mul_le_mul (Nat.floor_le hW'_pos.le) hsig (Finset.sum_nonneg fun _ _ => div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)) hW'_pos.le).trans hsmall
  have hqf : (Nat.factorial q0 : ℝ) ≤ (q0 : ℝ) ^ q0 := by exact_mod_cast Nat.factorial_le_pow q0
  have hpow : (Nat.factorial q0 : ℝ) * (∑ p ∈ Q, ‖c_prime x δ₁ p‖ ^ 2 / (p : ℝ)) ^ q0 / (w / 4) ^ (2 * q0) ≤
      Real.exp 2 * Real.exp (-2 * κ_H * W) := by
    have h1 : (Nat.factorial q0 : ℝ) * (∑ p ∈ Q, ‖c_prime x δ₁ p‖ ^ 2 / (p : ℝ)) ^ q0 / (w / 4) ^ (2 * q0) ≤
        ((q0 : ℝ) * (∑ p ∈ Q, ‖c_prime x δ₁ p‖ ^ 2 / (p : ℝ)) / (w / 4) ^ 2) ^ q0 := by
      rw [div_pow ((q0 : ℝ) * _), mul_pow, ← pow_mul]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hqf (by positivity)) (by positivity)
    refine h1.trans ((pow_le_pow_left₀ (by positivity) hbase q0).trans ?_)
    rw [← Real.exp_nat_mul, ← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith only [Nat.sub_one_lt_floor W'])
  unfold Q_0_mid_base
  exact hmk.trans ((mul_le_mul_of_nonneg_left hpow (by positivity)).trans_eq (by ring))

/-- Tilted Case B Block 2 (`⋃_{1 ≤ r < M} Q_r_base`): uses `opt_lambda_dyadic_sigma_le` and
`opt_lambda_shell_markov_base_le` with `a_len = 1` to yield `exp(-κ_H W - κ_H W / (2 log W))`. -/
lemma opt_seam_c_tilted_Qr_sum_prob_le {T δ δ₁ V u W κ_H X_tilt C_t k : ℝ} {M : ℕ}
    (hk : 0 < k) (h2kV : 1 ≤ 2 * k * V) (hCt : 1 ≤ C_t) (hκ : 2 ≤ κ_H) (hW : 10 ≤ W)
    (hδ1 : 0 < δ₁) (hX_gt1 : 1 < X_tilt) (hM_eq : M = ⌊Real.log W⌋₊)
    (hM_big : Real.exp (10 ^ 6 * κ_H * (225 * 3000 * (8 * (κ_H + 1) + 1))) ≤ (M : ℝ))
    (hx0_y1 : x0 T ≤ X_tilt ^ ((1 : ℝ) / (κ_H * W)))
    (hW_div : κ_H * W / Real.log X_tilt ≤ 2 * (κ_H + 1))
    (hZ_2M : Z_lam (δ₁ * Real.log (X_tilt ^ ((M : ℝ) / (κ_H * W)))) ≤ 2 * (M : ℝ))
    (hlen : ((⌊x0 T⌋₊ ^ ⌊4 * k * V⌋₊ : ℕ) : ℝ) * X_tilt ≤ T / (MicroWindow.SeamC.L_T T) ^ 4)
    (hTilt : ∀ {Q : Finset ℕ}, (∀ p ∈ Q, Nat.Prime p) → Disjoint (primeSet (x0 T)) Q →
      ∀ {B_Q q : ℕ}, 1 ≤ B_Q → (∀ p ∈ Q, p ≤ B_Q) → ∀ coeff : ℕ → ℂ,
      ((⌊x0 T⌋₊ ^ ⌊4 * k * V⌋₊ * B_Q ^ q : ℕ) : ℝ) ≤ T / (MicroWindow.SeamC.L_T T) ^ 4 →
      E_disc T (fun t => ‖E1_hol_k k ⌊4 * k * V⌋₊ T δ (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2 *
          ‖∑ p ∈ Q, coeff p * (p : ℂ) ^ (-(((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I))‖ ^ (2 * q)) ≤
        C_t * Real.exp (k ^ 2 * ∑ p ∈ primeSet (x0 T), ‖c_prime (x0 T) δ p‖ ^ 2 / (p : ℝ)) *
          (Nat.factorial q : ℝ) * (∑ p ∈ Q, ‖coeff p‖ ^ 2 / (p : ℝ)) ^ q) :
    let x := X_tilt ^ ((M : ℝ) / (κ_H * W))
    let w := W * Real.log (M : ℝ) / (16 * (M : ℝ))
    P_disc T {t | u - 1 ≤ (P_1 T δ (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)).re ∧
        ‖P_1 T δ (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ≤ V / 2 ∧
        ∃ r ∈ Finset.Ico 1 M, w / (4 * (((M - r : ℕ) : ℝ) ^ 2)) <
          ‖Q_r_base X_tilt x (κ_H * W) δ₁ r (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖} ≤
      4 * C_t * Real.exp (2 * k * (1 - u)) *
        Real.exp (k ^ 2 * ∑ p ∈ primeSet (x0 T), ‖c_prime (x0 T) δ p‖ ^ 2 / (p : ℝ)) *
        Real.exp (-κ_H * W - κ_H * W / (2 * Real.log W)) := by
  intro x w
  set W' : ℝ := κ_H * W
  set K_sig : ℝ := 225 * 3000 * (8 * (κ_H + 1) + 1)
  have hKsig : 900 ≤ K_sig := by dsimp only [K_sig]; nlinarith only [hκ]
  have hX_pos : 0 < X_tilt := lt_trans zero_lt_one hX_gt1
  have hW'_pos : 0 < W' := by dsimp only [W']; positivity
  have hM_ge100 : (100 : ℝ) ≤ (M : ℝ) := by
    have h0 : (100 : ℝ) ≤ 10 ^ 6 * κ_H * K_sig := by nlinarith only [hκ, hKsig]
    linarith only [Real.add_one_le_exp (10 ^ 6 * κ_H * K_sig), hM_big, h0]
  have hM_pos : (0 : ℝ) < (M : ℝ) := by linarith only [hM_ge100]
  have hlogM_pos : 0 < Real.log (M : ℝ) := Real.log_pos (by linarith only [hM_ge100])
  have hw_pos : 0 < w := div_pos (mul_pos (by linarith only [hW]) hlogM_pos) (by positivity)
  have hsub : {t : ℝ | u - 1 ≤ (P_1 T δ (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)).re ∧
        ‖P_1 T δ (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ≤ V / 2 ∧
        ∃ r ∈ Finset.Ico 1 M, w / (4 * (((M - r : ℕ) : ℝ) ^ 2)) <
          ‖Q_r_base X_tilt x W' δ₁ r (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖} ⊆
      ⋃ r ∈ Finset.Ico 1 M,
        {t : ℝ | u - 1 ≤ (P_1 T δ (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)).re ∧
          ‖P_1 T δ (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ≤ V / 2 ∧
          w / (4 * (((M - r : ℕ) : ℝ) ^ 2)) <
            ‖Q_r_base X_tilt x W' δ₁ r (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖} := by
    intro t ⟨hu, hP, r, hr, hgt⟩; exact Set.mem_biUnion hr ⟨hu, hP, hgt⟩
  refine (P_disc_mono T hsub).trans ((finset_union_bound (P := P_disc T)
    (fun h => P_disc_mono T h) (P_disc_union_le T) (by unfold P_disc; simp) (Finset.Ico 1 M) _).trans ?_)
  have hterm : ∀ r ∈ Finset.Ico 1 M,
      P_disc T {t | u - 1 ≤ (P_1 T δ (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)).re ∧
          ‖P_1 T δ (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ≤ V / 2 ∧
          w / (4 * (((M - r : ℕ) : ℝ) ^ 2)) <
            ‖Q_r_base X_tilt x W' δ₁ r (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖} ≤
        (1 / (M : ℝ)) * (4 * C_t * Real.exp (2 * k * (1 - u)) *
          Real.exp (k ^ 2 * ∑ p ∈ primeSet (x0 T), ‖c_prime (x0 T) δ p‖ ^ 2 / (p : ℝ)) *
          Real.exp (-κ_H * W - κ_H * W / (2 * Real.log W))) := fun r hr => by
    have hr1 : 1 ≤ r := (Finset.mem_Ico.mp hr).1
    have hrM : r < M := (Finset.mem_Ico.mp hr).2
    set Q := primeIoc (X_tilt ^ ((r : ℝ) / W')) (X_tilt ^ (((r + 1 : ℕ) : ℝ) / W'))
    set B_Q : ℕ := ⌊X_tilt ^ (((r + 1 : ℕ) : ℝ) / W')⌋₊
    set q_r : ℕ := ⌊1 * κ_H * W / ((r + 1 : ℕ) : ℝ)⌋₊
    have hBQ : 1 ≤ B_Q := Nat.le_floor (by norm_num; exact Real.one_le_rpow hX_gt1.le (by positivity))
    have hdisj : Disjoint (primeSet (x0 T)) Q := by
      have hx0_yr : x0 T ≤ X_tilt ^ ((r : ℝ) / W') := hx0_y1.trans
        (Real.rpow_le_rpow_of_exponent_le hX_gt1.le (div_le_div_of_nonneg_right (by exact_mod_cast hr1) hW'_pos.le))
      rw [Finset.disjoint_left]; intro p h1 h2
      have a := (Finset.mem_Icc.mp (Finset.mem_filter.mp h1).1).2
      have b := (Finset.mem_Ioc.mp (Finset.mem_filter.mp h2).1).1
      have hfl := Nat.floor_mono hx0_yr; omega
    have hlen_Q : ((⌊x0 T⌋₊ ^ ⌊4 * k * V⌋₊ * B_Q ^ q_r : ℕ) : ℝ) ≤ T / (MicroWindow.SeamC.L_T T) ^ 4 := by
      have hBq : ((B_Q ^ q_r : ℕ) : ℝ) ≤ X_tilt := by
        push_cast
        have hfl : (q_r : ℝ) ≤ W' / ((r + 1 : ℕ) : ℝ) := by
          dsimp only [q_r, W']; rw [one_mul]; exact Nat.floor_le (by positivity)
        calc (B_Q : ℝ) ^ q_r ≤ (X_tilt ^ (((r + 1 : ℕ) : ℝ) / W')) ^ q_r :=
              pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le (by positivity)) q_r
          _ = X_tilt ^ (((q_r : ℝ) * ((r + 1 : ℕ) : ℝ)) / W') := by rw [← Real.rpow_natCast, ← Real.rpow_mul hX_pos.le]; congr 1; ring
          _ ≤ X_tilt ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hX_gt1.le ((div_le_one hW'_pos).mpr (by
                have := mul_le_mul_of_nonneg_right hfl (show (0 : ℝ) ≤ ((r + 1 : ℕ) : ℝ) by positivity)
                rwa [div_mul_cancel₀ _ (by positivity)] at this))
          _ = X_tilt := Real.rpow_one _
      rw [Nat.cast_mul]; exact (mul_le_mul_of_nonneg_left hBq (Nat.cast_nonneg _)).trans hlen
    have hmr_pos : (0 : ℝ) < ((M - r : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < M - r)
    have hmk := tilted_markov_k_disc (u := u) hk h2kV (by positivity : 0 < w / (4 * (((M - r : ℕ) : ℝ) ^ 2)))
      (hTilt (primeIoc_prime _ _) hdisj hBQ (fun p hp => (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).2) (c_prime x δ₁) hlen_Q)
    have hsig := opt_lambda_dyadic_sigma_le (X_base := X_tilt) (W' := W') (δ := δ₁) (C_star' := κ_H + 1)
      hX_gt1 hW'_pos hδ1 (by linarith only [hκ]) hW_div hr1 hrM
      (mul_pos (div_pos hM_pos hW'_pos) (Real.log_pos hX_gt1)) hZ_2M
    have hsh := (opt_lambda_shell_markov_base_le (κ_H := κ_H) (K_sig := K_sig) (W := W) (a_len := 1)
      (σ_sq := ∑ p ∈ Q, ‖c_prime x δ₁ p‖ ^ 2 / (p : ℝ)) hκ hKsig (by linarith only [hW]) (by norm_num) le_rfl
      hM_eq hM_big (by norm_num; linarith only [hκ]) hr1 hrM
      (Finset.sum_nonneg fun _ _ => div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)) hsig).2
    have hqf : (Nat.factorial q_r : ℝ) ≤ (q_r : ℝ) ^ q_r := by exact_mod_cast Nat.factorial_le_pow q_r
    have hfac : (Nat.factorial q_r : ℝ) * (∑ p ∈ Q, ‖c_prime x δ₁ p‖ ^ 2 / (p : ℝ)) ^ q_r /
          (w / (4 * (((M - r : ℕ) : ℝ) ^ 2))) ^ (2 * q_r) ≤
        (1 / (M : ℝ)) * Real.exp (-κ_H * W - κ_H * W / (2 * Real.log W)) := by
      have h1 : (Nat.factorial q_r : ℝ) * (∑ p ∈ Q, ‖c_prime x δ₁ p‖ ^ 2 / (p : ℝ)) ^ q_r /
            (w / (4 * (((M - r : ℕ) : ℝ) ^ 2))) ^ (2 * q_r) ≤
          ((q_r : ℝ) * (∑ p ∈ Q, ‖c_prime x δ₁ p‖ ^ 2 / (p : ℝ)) / (w / (4 * (((M - r : ℕ) : ℝ) ^ 2))) ^ 2) ^ q_r := by
        rw [div_pow ((q_r : ℝ) * _), mul_pow, ← pow_mul]
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hqf (by positivity)) (by positivity)
      exact h1.trans hsh
    unfold Q_r_base
    exact hmk.trans ((mul_le_mul_of_nonneg_left hfac (by positivity)).trans_eq (by ring))
  refine (Finset.sum_le_sum hterm).trans ?_
  simp only [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
  have hcard : (((M - 1 : ℕ) : ℝ) * (1 / (M : ℝ))) ≤ 1 := by
    rw [mul_one_div, div_le_one hM_pos]; exact_mod_cast Nat.sub_le M 1
  calc ((M - 1 : ℕ) : ℝ) * ((1 / (M : ℝ)) * (4 * C_t * Real.exp (2 * k * (1 - u)) *
        Real.exp (k ^ 2 * ∑ p ∈ primeSet (x0 T), ‖c_prime (x0 T) δ p‖ ^ 2 / (p : ℝ)) *
        Real.exp (-κ_H * W - κ_H * W / (2 * Real.log W))))
      = (((M - 1 : ℕ) : ℝ) * (1 / (M : ℝ))) * (4 * C_t * Real.exp (2 * k * (1 - u)) *
        Real.exp (k ^ 2 * ∑ p ∈ primeSet (x0 T), ‖c_prime (x0 T) δ p‖ ^ 2 / (p : ℝ)) *
        Real.exp (-κ_H * W - κ_H * W / (2 * Real.log W))) := by ring
    _ ≤ 1 * _ := mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = _ := one_mul _

/-! ## 4. Concrete Non-Vacuity Witness -/

/-- Concrete non-vacuity witness for `OptLambdaSeamCBlocks`:
`Q_sq_x_split_x0` at `T = 1000, x = (x0 1000)^2` (`2 ≤ x0 1000`). -/
example {x δ₁ : ℝ} (hx0 : 2 ≤ x0 1000) (hsq : x0 1000 ≤ Real.sqrt x) (s : ℂ) :
    Q_sq_x x δ₁ s =
      (∑ p ∈ primeSet (x0 1000), c_primeSq x δ₁ p * ((p ^ 2 : ℕ) : ℂ) ^ (-s)) +
      (∑ p ∈ primeIoc (x0 1000) (Real.sqrt x), c_primeSq x δ₁ p * ((p ^ 2 : ℕ) : ℂ) ^ (-s)) :=
  Q_sq_x_split_x0 hx0 hsq s

end

end MultiscaleBulk.OptB2Closure
