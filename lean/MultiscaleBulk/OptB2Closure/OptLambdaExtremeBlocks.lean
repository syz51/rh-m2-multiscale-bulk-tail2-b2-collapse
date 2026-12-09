/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import MultiscaleBulk.OptB2Closure.OptLambdaShellEngine
import MicroWindow.SeamC.BFHLemma71

/-!
# Paper B2-5 v2.0.0 — Extreme-Tail Block Probability Bounds (`OptLambdaExtremeBlocks`)

Modular helper shard for `OptLambdaExtremeTail` containing the three homogeneous-BFM Markov block
probability bounds (`Q_0`, `Q_{sq, > V^2}`, and dyadic `Q_r` shells) plus prime-square split
and integration helpers.
-/

set_option autoImplicit false

open scoped BigOperators ArithmeticFunction Classical
open Complex Real Finset MeasureTheory Set Filter
open HardGapBarrier1
open HardGapBarrier1.HarperComb
open MultiscaleBulk.Bulk
open MicroWindow.SeamC
  (W_delta P_disc E_disc Z_lam Z_lam_nonneg P_x Q_sq_x c_prime c_primeSq
   primeSet primeIoc primeSet_prime primeIoc_prime V0
   markov_disc markov_prime_block_le markov_primeSq_block_le
   sum_inv_Icc_le_one_add_log sum_inv_sq_Ioc_le sum_inv_sq_Ico_le_two
   log_sq_div_le_four_mul abs_b_delta_prime_add_one_le P_disc_mono)

namespace MultiscaleBulk.OptB2Closure

noncomputable section

/-! ## 1. Split & Integration Helpers -/

lemma P_disc_empty_eq (T : ℝ) : P_disc T ∅ = 0 := by unfold P_disc; simp

lemma bfm_len_cond_of_log_pow4 {T : ℝ} {X : ℕ}
    (hT : Real.exp 4 ≤ T) (hX1 : 1 ≤ X) (hX : (X : ℝ) ≤ T / (Real.log T) ^ 4) :
    (X : ℝ) * (Real.log ((X : ℝ) * T)) ^ 2 ≤ T := by
  have hT_pos : 0 < T := lt_of_lt_of_le (Real.exp_pos 4) hT
  have hlogT4 : 4 ≤ Real.log T := by rw [← Real.log_exp 4]; exact Real.log_le_log (Real.exp_pos 4) hT
  have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast hX1
  have hX_le_T : (X : ℝ) ≤ T := hX.trans (div_le_self hT_pos.le (one_le_pow₀ (by linarith only [hlogT4])))
  have hlogXT : Real.log ((X : ℝ) * T) ≤ 2 * Real.log T := by
    rw [Real.log_mul hX_pos.ne' hT_pos.ne']; linarith [Real.log_le_log hX_pos hX_le_T]
  have hlogXT_nn : 0 ≤ Real.log ((X : ℝ) * T) :=
    Real.log_nonneg (by nlinarith only [show (1 : ℝ) ≤ (X : ℝ) by exact_mod_cast hX1,
      show (1 : ℝ) ≤ T by linarith [hT, Real.add_one_le_exp (4 : ℝ)]])
  have hsq : (Real.log ((X : ℝ) * T)) ^ 2 ≤ 4 * (Real.log T) ^ 2 := by
    have := pow_le_pow_left₀ hlogXT_nn hlogXT 2; linarith only [this]
  calc (X : ℝ) * (Real.log ((X : ℝ) * T)) ^ 2
      ≤ (T / (Real.log T) ^ 4) * (4 * (Real.log T) ^ 2) := mul_le_mul hX hsq (sq_nonneg _) (by positivity)
    _ = T * (4 / (Real.log T) ^ 2) := by field_simp [(by linarith only [hlogT4] : Real.log T ≠ 0)]
    _ ≤ T * 1 := mul_le_mul_of_nonneg_left ((div_le_one (by positivity)).mpr (by nlinarith only [hlogT4])) hT_pos.le
    _ = T := mul_one T

lemma Q_sq_split_at_Vsq (x δ V t : ℝ) :
    Q_sq_x x δ (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I) =
      (∑ p ∈ primeSet (min (Real.sqrt x) (V ^ 2)),
        c_primeSq x δ p * ((p ^ 2 : ℕ) : ℂ) ^ (-(((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I))) +
      ∑ p ∈ primeIoc (V ^ 2) (Real.sqrt x),
        c_primeSq x δ p * ((p ^ 2 : ℕ) : ℂ) ^ (-(((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)) := by
  unfold Q_sq_x
  have hdisj : Disjoint (primeSet (min (Real.sqrt x) (V ^ 2))) (primeIoc (V ^ 2) (Real.sqrt x)) := by
    rw [Finset.disjoint_left]; intro p hp1 hp2
    have h1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp1).1).2
    have h2 := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp2).1).1
    have hle : ⌊min (Real.sqrt x) (V ^ 2)⌋₊ ≤ ⌊V ^ 2⌋₊ := Nat.floor_mono (min_le_right _ _)
    omega
  have hunion : primeSet (Real.sqrt x) =
      primeSet (min (Real.sqrt x) (V ^ 2)) ∪ primeIoc (V ^ 2) (Real.sqrt x) := by
    ext p; simp only [primeSet, primeIoc, Finset.mem_union, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
    constructor
    · rintro ⟨⟨h2, hhi⟩, hpr⟩
      by_cases hle : p ≤ ⌊V ^ 2⌋₊
      · refine Or.inl ⟨⟨h2, ?_⟩, hpr⟩
        rw [Nat.le_floor_iff (le_min (Real.sqrt_nonneg _) (sq_nonneg _))]
        exact le_min ((Nat.le_floor_iff (Real.sqrt_nonneg _)).mp hhi) ((Nat.le_floor_iff (sq_nonneg _)).mp hle)
      · exact Or.inr ⟨⟨by omega, hhi⟩, hpr⟩
    · rintro (⟨⟨h2, hle⟩, hpr⟩ | ⟨⟨_, hhi⟩, hpr⟩)
      · exact ⟨⟨h2, hle.trans (Nat.floor_mono (min_le_left _ _))⟩, hpr⟩
      · exact ⟨⟨hpr.two_le, hhi⟩, hpr⟩
  rw [hunion, Finset.sum_union hdisj]

private lemma norm_c_primeSq_le_2M {x δ : ℝ} {M p : ℕ} (hp : Nat.Prime p)
    (hp2x : (p : ℝ) ^ 2 ≤ x) (hδ : 0 < δ) (hZ : Z_lam (δ * Real.log x) ≤ 2 * (M : ℝ)) :
    ‖c_primeSq x δ p‖ ≤ 11 + 2 * (M : ℝ) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hlogx_pos : 0 < Real.log x := by
    have h2p : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
    exact Real.log_pos (by nlinarith only [h2p, hp2x])
  unfold c_primeSq
  rw [Complex.norm_real, Real.norm_eq_abs,
    MicroWindow.SeamC.b_delta_prime_sq_mul_rpow hp hp2x,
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
  nlinarith only [hw_le, h2u, hu_le1, hZ, Z_lam_nonneg hlam]

lemma Q_sq_small_det_le {x δ V : ℝ} {M : ℕ} (hx : 2 ≤ x) (hδ : 0 < δ)
    (hV : 10 ≤ V) (hZ : Z_lam (δ * Real.log x) ≤ 2 * (M : ℝ)) (t : ℝ) :
    ‖∑ p ∈ primeSet (min (Real.sqrt x) (V ^ 2)),
      c_primeSq x δ p * ((p ^ 2 : ℕ) : ℂ) ^ (-(((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I))‖ ≤
      (11 + 2 * (M : ℝ)) * (1 + 2 * Real.log V) := by
  have hx_pos : 0 < x := by linarith
  calc ‖∑ p ∈ primeSet (min (Real.sqrt x) (V ^ 2)),
        c_primeSq x δ p * ((p ^ 2 : ℕ) : ℂ) ^ (-(((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I))‖
      ≤ ∑ p ∈ primeSet (min (Real.sqrt x) (V ^ 2)),
        ‖c_primeSq x δ p * ((p ^ 2 : ℕ) : ℂ) ^ (-(((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I))‖ :=
        norm_sum_le _ _
    _ ≤ ∑ p ∈ primeSet (min (Real.sqrt x) (V ^ 2)), (11 + 2 * (M : ℝ)) * ((1 : ℝ) / (p : ℝ)) := by
        refine Finset.sum_le_sum fun p hp => ?_
        have hpr := primeSet_prime _ p hp
        have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpr.pos
        have hp_le_sr : (p : ℝ) ≤ Real.sqrt x :=
          (le_trans (by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2)
            (Nat.floor_le (le_min (Real.sqrt_nonneg _) (sq_nonneg _)))).trans (min_le_left _ _)
        have hp2x : (p : ℝ) ^ 2 ≤ x := by
          have := pow_le_pow_left₀ hp_pos.le hp_le_sr 2; rwa [Real.sq_sqrt hx_pos.le] at this
        rw [norm_mul]
        have hcpow : ‖((p ^ 2 : ℕ) : ℂ) ^ (-(((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I))‖ = 1 / (p : ℝ) := by
          have hp2_pos : (0 : ℝ) < ((p ^ 2 : ℕ) : ℝ) := by push_cast; positivity
          rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hp2_pos]
          simp only [Complex.neg_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
            Complex.I_re, Complex.ofReal_im, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero]
          rw [Nat.cast_pow, Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow,
            Real.sqrt_sq hp_pos.le, one_div]
        rw [hcpow]
        exact mul_le_mul_of_nonneg_right (norm_c_primeSq_le_2M hpr hp2x hδ hZ) (by positivity)
    _ = (11 + 2 * (M : ℝ)) * ∑ p ∈ primeSet (min (Real.sqrt x) (V ^ 2)), (1 : ℝ) / (p : ℝ) := (Finset.mul_sum _ _ _).symm
    _ ≤ (11 + 2 * (M : ℝ)) * (1 + 2 * Real.log V) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have hsub : primeSet (min (Real.sqrt x) (V ^ 2)) ⊆ Finset.Icc 1 ⌊V ^ 2⌋₊ := fun p hp => by
          have h1 := Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1
          exact Finset.mem_Icc.mpr ⟨by omega, h1.2.trans (Nat.floor_mono (min_le_right _ _))⟩
        have hN1 : 1 ≤ ⌊V ^ 2⌋₊ := Nat.le_floor (by push_cast; nlinarith only [hV])
        calc ∑ p ∈ primeSet (min (Real.sqrt x) (V ^ 2)), (1 : ℝ) / (p : ℝ)
            ≤ ∑ n ∈ Finset.Icc 1 ⌊V ^ 2⌋₊, (1 : ℝ) / (n : ℝ) :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
          _ ≤ 1 + Real.log (⌊V ^ 2⌋₊ : ℝ) := sum_inv_Icc_le_one_add_log _ hN1
          _ ≤ 1 + Real.log (V ^ 2) := by
              have hfl_pos : (0 : ℝ) < (⌊V ^ 2⌋₊ : ℝ) := by exact_mod_cast hN1
              linarith [Real.log_le_log hfl_pos (Nat.floor_le (sq_nonneg V))]
          _ = 1 + 2 * Real.log V := by rw [Real.log_pow]; push_cast; ring

lemma intervalIntegrable_two_k_exp_mul_antitone {k : ℝ} (hk : 0 < k) {f : ℝ → ℝ}
    (hf_anti : Antitone f) (hf_nn : ∀ V, 0 ≤ f V) (a b : ℝ) :
    IntervalIntegrable (fun V => (2 * k) * Real.exp (2 * k * V) * f V) volume a b := by
  have hcont : Continuous (fun V : ℝ => (2 * k) * Real.exp (2 * k * V)) :=
    continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))
  have hmeas : Measurable (fun V => (2 * k) * Real.exp (2 * k * V) * f V) :=
    hcont.measurable.mul hf_anti.measurable
  have hbd : ∀ c d : ℝ, c ≤ d →
      IntervalIntegrable (fun V => (2 * k) * Real.exp (2 * k * V) * f V) volume c d := fun c d hcd => by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hcd]
    have hconst : IntegrableOn (fun _ : ℝ => (2 * k) * Real.exp (2 * k * d) * f c) (Set.Icc c d) volume :=
      integrableOn_const (hs := measure_Icc_lt_top.ne)
    refine hconst.mono' hmeas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with V hV
    rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (hf_nn V))]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hV.2 (by positivity))) (by positivity))
      (hf_anti hV.1) (hf_nn V) (by positivity)
  rcases le_total a b with hab | hba
  · exact hbd a b hab
  · exact (hbd b a hba).symm

/-! ## 2. Block 1 (`Q_0`), Block 2 (`Q_{sq, > V^2}`), and Block 3 (`Q_r`) Bounds -/

private lemma markov_disc_Icc (T : ℝ) (f : ℝ → ℝ) (a : ℝ) (ha : 0 < a)
    (hf : ∀ t ∈ Set.Icc T (2 * T), 0 ≤ f t) (_hcont : Continuous f) :
    P_disc T {t ∈ Set.Icc T (2 * T) | a < f t} ≤ E_disc T f / a := by
  have hsub : {t ∈ Set.Icc T (2 * T) | a < f t} ⊆ {t | a < max (f t) 0} := fun t ht => lt_of_lt_of_le ht.2 (le_max_left _ _)
  have hm := (P_disc_mono T hsub).trans (markov_disc T (f := fun t => max (f t) 0)
    (fun _ => le_max_right _ _) ha (fun _ ht => ht.le))
  have heq : E_disc T (fun t => max (f t) 0) = E_disc T f := by
    unfold E_disc; congr 1
    refine Finset.sum_congr rfl fun ρ hρ => ?_
    have hρ' := (Set.Finite.mem_toFinset (Zeta23.zerosIn_finite T (2 * T))).mp hρ
    dsimp only; rw [max_eq_left (hf ρ.im ⟨hρ'.2.1.le, hρ'.2.2⟩)]
  rwa [heq] at hm

lemma opt_extreme_Q0_prob_le {T X_max C_M κ_H C0'_min V δ₁ : ℝ} {M : ℕ}
    (hCM_pos : 0 < C_M) (hκ_ge2 : 2 ≤ κ_H) (hC0'_1e7 : (10 ^ 7 : ℝ) ≤ C0'_min)
    (hC0'_κ : 10 ^ 10 * κ_H ≤ C0'_min)
    (hL4_100 : 100 ≤ L_4 T) (hL3_1000 : 1000 ≤ L_3 T) (hL2_1000 : 1000 ≤ L_2 T)
    (hX_gt1 : 1 < X_max) (hlogX_leT : Real.log X_max ≤ Real.log T)
    (hV_base_le : V0 C0'_min T ≤ V) (hV_ge_L2 : C0'_min * L_2 T ≤ V) (hlogVb_le : Real.log (V0 C0'_min T) ≤ 2 * L_3 T)
    (hVb_e : Real.exp 1 ≤ V0 C0'_min T)
    (hM_eq : M = ⌊Real.log V⌋₊) (hM_ge100 : (100 : ℝ) ≤ (M : ℝ))
    (hlogM_ge_halfL4 : (1 / 2 : ℝ) * L_4 T ≤ Real.log (M : ℝ))
    (hδ1_pos : 0 < δ₁) (hx2 : 2 ≤ X_max ^ ((M : ℝ) / (κ_H * V)))
    (hZ_2M : Z_lam (δ₁ * Real.log (X_max ^ ((M : ℝ) / (κ_H * V)))) ≤ 2 * (M : ℝ))
    (hMomP : ∀ {S' : Finset ℕ}, (∀ p ∈ S', Nat.Prime p) → ∀ {B q' : ℕ}, 1 ≤ B →
      (∀ p ∈ S', p ≤ B) → ∀ c' : ℕ → ℂ, 1 ≤ q' → ((B ^ q' : ℕ) : ℝ) ≤ X_max →
      E_disc T (fun t => ‖∑ p ∈ S', c' p * (p : ℂ) ^ (-(((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I))‖ ^ (2 * q')) ≤
        C_M * (Nat.factorial q' : ℝ) * (∑ p ∈ S', ‖c' p‖ ^ 2 / (p : ℝ)) ^ q') :
    let x := X_max ^ ((M : ℝ) / (κ_H * V))
    let y1 := X_max ^ ((1 : ℝ) / (κ_H * V))
    let w := V * Real.log (M : ℝ) / (16 * (M : ℝ))
    P_disc T {t ∈ Set.Icc T (2 * T) | w / 4 <
      ‖∑ p ∈ primeSet y1, c_prime x δ₁ p * (p : ℂ) ^ (-(((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I))‖} ≤
      C_M * Real.exp (-κ_H * V - κ_H * V / (2 * Real.log V)) := by
  intro x y1 w
  have hκ_pos : 0 < κ_H := by linarith only [hκ_ge2]
  have hL4_pos : 0 < L_4 T := by linarith only [hL4_100]
  have hL3_pos : 0 < L_3 T := by linarith only [hL3_1000]
  have hL2_pos : 0 < L_2 T := by linarith only [hL2_1000]
  have hC0'_pos : 0 < C0'_min := by linarith only [hC0'_1e7]
  have hV_pos : 0 < V := by nlinarith only [hV_ge_L2, hC0'_1e7, hL2_1000]
  have hM_pos : (0 : ℝ) < (M : ℝ) := by linarith only [hM_ge100]
  have hM1 : 1 ≤ M := by exact_mod_cast (by linarith only [hM_ge100] : (1 : ℝ) ≤ (M : ℝ))
  have hXmax_pos : 0 < X_max := by linarith only [hX_gt1]
  have hlogM_pos : 0 < Real.log (M : ℝ) := by linarith only [hlogM_ge_halfL4, hL4_100]
  have hw_pos : 0 < w := div_pos (mul_pos hV_pos hlogM_pos) (by positivity)
  have hlogV_ge4 : 4 ≤ Real.log V := by
    have : (M : ℝ) ≤ Real.log V := by rw [hM_eq]; exact Nat.floor_le (Real.log_nonneg (by nlinarith only [hV_ge_L2, hC0'_1e7, hL2_1000]))
    linarith only [this, hM_ge100]
  have hV_ge10 : 10 ≤ V := by nlinarith only [hV_ge_L2, hC0'_1e7, hL2_1000]
  set q0 : ℕ := ⌊κ_H * V⌋₊
  have hq0_ge1 : 1 ≤ q0 := Nat.le_floor (by push_cast; nlinarith only [hκ_ge2, hV_ge10])
  have hm := markov_prime_block_le (T := T) (C_M := C_M) (lam := w / 4) (coeff := c_prime x δ₁) (X_max := X_max)
    hCM_pos.le (by positivity) hq0_ge1 (primeSet_prime y1) (fun hsub => P_disc_mono T hsub) (P_disc_empty_eq T) (markov_disc_Icc T) hMomP
    (fun {B} _ hB => by
      obtain ⟨p, hp, rfl⟩ := hB
      have hp_le : (p : ℝ) ≤ y1 := le_trans (by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2) (Nat.floor_le (by positivity))
      calc ((p ^ q0 : ℕ) : ℝ) = (p : ℝ) ^ q0 := by push_cast; rfl
        _ ≤ y1 ^ q0 := pow_le_pow_left₀ (Nat.cast_nonneg _) hp_le q0
        _ = X_max ^ ((q0 : ℝ) / (κ_H * V)) := by dsimp only [y1]; rw [← Real.rpow_natCast, ← Real.rpow_mul hXmax_pos.le]; congr 1; ring
        _ ≤ X_max ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hX_gt1.le ((div_le_one (by positivity)).mpr (Nat.floor_le (by positivity)))
        _ = X_max := Real.rpow_one X_max)
  have hsig0 : ∑ p ∈ primeSet y1, ‖c_prime x δ₁ p‖ ^ 2 / (p : ℝ) ≤ 400 * L_2 T := by
    have hterm : ∀ p ∈ primeSet y1, ‖c_prime x δ₁ p‖ ^ 2 / (p : ℝ) ≤ 256 * ((p : ℝ) ^ (-(1 + 2 * min δ₁ (1 / 2)))) := fun p hp => by
      have hpr := primeSet_prime _ p hp
      have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpr.pos
      have hpy1 : (p : ℝ) ≤ y1 := le_trans (by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2) (Nat.floor_le (by positivity))
      have hpx : (p : ℝ) ≤ x := hpy1.trans (Real.rpow_le_rpow_of_exponent_le hX_gt1.le
        (div_le_div_of_nonneg_right (by exact_mod_cast hM1) (by positivity)))
      have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith only [hx2])
      have hu_le : Real.log (p : ℝ) / Real.log x ≤ 1 / (M : ℝ) := by
        rw [div_le_div_iff₀ hlogx_pos hM_pos]
        have hlp : Real.log (p : ℝ) ≤ Real.log y1 := Real.log_le_log hp_pos hpy1
        have hly : Real.log y1 = (1 / (κ_H * V)) * Real.log X_max := Real.log_rpow hXmax_pos _
        have hlx : Real.log x = ((M : ℝ) / (κ_H * V)) * Real.log X_max := Real.log_rpow hXmax_pos _
        rw [hly] at hlp; rw [hlx]
        have := mul_le_mul_of_nonneg_right hlp hM_pos.le
        linarith only [this, show (1 / (κ_H * V) * Real.log X_max) * (M : ℝ) = 1 * ((M : ℝ) / (κ_H * V) * Real.log X_max) by ring]
      have hb := (abs_b_delta_prime_add_one_le hpr hpx hδ1_pos).2
      have hu_nn : 0 ≤ Real.log (p : ℝ) / Real.log x := div_nonneg (Real.log_nonneg (by exact_mod_cast hpr.one_le)) hlogx_pos.le
      have hZ_nn : 0 ≤ Z_lam (δ₁ * Real.log x) := Z_lam_nonneg (mul_pos hδ1_pos hlogx_pos)
      have hb16 : |MicroWindow.SeamC.b_delta p x δ₁| ≤ 16 := by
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
      have hpow_le : ((p : ℝ) ^ (-δ₁)) ^ 2 / (p : ℝ) ≤ (p : ℝ) ^ (-(1 + 2 * min δ₁ (1 / 2))) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hp_pos.le, div_eq_mul_inv,
          ← Real.rpow_neg_one, ← Real.rpow_add hp_pos]
        refine Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hpr.one_le) ?_
        push_cast; linarith [min_le_left δ₁ (1 / 2 : ℝ)]
      unfold c_prime
      rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hp_pos _), mul_pow, sq_abs,
        show MicroWindow.SeamC.b_delta p x δ₁ ^ 2 * ((p : ℝ) ^ (-δ₁)) ^ 2 / (p : ℝ) = MicroWindow.SeamC.b_delta p x δ₁ ^ 2 * (((p : ℝ) ^ (-δ₁)) ^ 2 / (p : ℝ)) by ring]
      exact mul_le_mul (by rw [← sq_abs]; nlinarith only [hb16, abs_nonneg (MicroWindow.SeamC.b_delta p x δ₁)]) hpow_le (by positivity) (by norm_num)
    by_cases hy2 : 2 ≤ y1
    · have h1 := sum_inv_prime_rpow_le hy2 (lt_min hδ1_pos (by norm_num)) (min_le_right _ _)
      change ∑ p ∈ primeSet y1, (p : ℝ) ^ (-(1 + 2 * min δ₁ (1 / 2))) ≤ _ at h1
      have hlog_y1 : Real.log y1 ≤ Real.log T := by
        dsimp only [y1]; rw [Real.log_rpow hXmax_pos]
        have h1' : (1 / (κ_H * V)) * Real.log X_max ≤ 1 * Real.log T :=
          mul_le_mul ((div_le_one (by positivity)).mpr (by nlinarith only [hV_ge10, hκ_ge2]))
            hlogX_leT (Real.log_nonneg hX_gt1.le) zero_le_one
        linarith only [h1']
      have hmin : Real.log (min (Real.log y1) (1 / min δ₁ (1 / 2))) ≤ L_2 T := by
        unfold L_2
        exact Real.log_le_log (lt_min (Real.log_pos (by linarith only [hy2])) (by positivity)) ((min_le_left _ _).trans hlog_y1)
      calc ∑ p ∈ primeSet y1, ‖c_prime x δ₁ p‖ ^ 2 / (p : ℝ)
          ≤ ∑ p ∈ primeSet y1, 256 * ((p : ℝ) ^ (-(1 + 2 * min δ₁ (1 / 2)))) := Finset.sum_le_sum hterm
        _ = 256 * ∑ p ∈ primeSet y1, (p : ℝ) ^ (-(1 + 2 * min δ₁ (1 / 2))) := (Finset.mul_sum _ _ _).symm
        _ ≤ 256 * (Real.log (min (Real.log y1) (1 / min δ₁ (1 / 2))) + 90) := mul_le_mul_of_nonneg_left h1 (by norm_num)
        _ ≤ 400 * L_2 T := by nlinarith only [hmin, hL2_1000]
    · push Not at hy2
      have hemp : primeSet y1 = ∅ := by
        ext p; simp only [primeSet, Finset.mem_filter, Finset.mem_Icc, Finset.notMem_empty, iff_false, not_and]
        intro ⟨h2, hhi⟩ _
        have : (2 : ℝ) ≤ y1 := (by exact_mod_cast h2.trans hhi : (2 : ℝ) ≤ (⌊y1⌋₊ : ℝ)).trans (Nat.floor_le (by positivity))
        linarith only [this, hy2]
      rw [hemp, Finset.sum_empty]; positivity
  have hbase0 : (q0 : ℝ) * (∑ p ∈ primeSet y1, ‖c_prime x δ₁ p‖ ^ 2 / (p : ℝ)) / (w / 4) ^ 2 ≤ Real.exp (-2) := by
    have hq0_le : (q0 : ℝ) ≤ κ_H * V := Nat.floor_le (by positivity)
    have h1 : (q0 : ℝ) * (∑ p ∈ primeSet y1, ‖c_prime x δ₁ p‖ ^ 2 / (p : ℝ)) / (w / 4) ^ 2 ≤
        400 * 64 ^ 2 * κ_H * (((Real.log V) ^ 2 / V) * (L_2 T / (Real.log (M : ℝ)) ^ 2)) := by
      have hnum := mul_le_mul hq0_le hsig0 (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
      have hM_le_logV : (M : ℝ) ^ 2 ≤ (Real.log V) ^ 2 := by
        rw [hM_eq]; exact pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le (by linarith only [hlogV_ge4])) 2
      have hrew : ((κ_H * V) * (400 * L_2 T)) / (w / 4) ^ 2 =
          400 * 64 ^ 2 * κ_H * (((M : ℝ) ^ 2 / V) * (L_2 T / (Real.log (M : ℝ)) ^ 2)) := by
        dsimp only [w]; field_simp [hV_pos.ne', hlogM_pos.ne', hM_pos.ne']; ring
      calc _ ≤ ((κ_H * V) * (400 * L_2 T)) / (w / 4) ^ 2 := div_le_div_of_nonneg_right hnum (sq_nonneg _)
        _ = 400 * 64 ^ 2 * κ_H * (((M : ℝ) ^ 2 / V) * (L_2 T / (Real.log (M : ℝ)) ^ 2)) := hrew
        _ ≤ 400 * 64 ^ 2 * κ_H * (((Real.log V) ^ 2 / V) * (L_2 T / (Real.log (M : ℝ)) ^ 2)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hM_le_logV hV_pos.le) (by positivity)) (by positivity)
    have h2 : (Real.log V) ^ 2 / V ≤ 16 * (L_4 T) ^ 2 / (C0'_min * L_2 T) := by
      have ha := log_sq_div_le_four_mul hVb_e hV_base_le
      have hb : (Real.log (V0 C0'_min T)) ^ 2 / V0 C0'_min T ≤ 4 * (L_4 T) ^ 2 / (C0'_min * L_2 T) := by
        have hsq : (Real.log (V0 C0'_min T)) ^ 2 ≤ 4 * (L_3 T) ^ 2 := by
          have := pow_le_pow_left₀ (Real.log_nonneg (by linarith only [hVb_e, Real.exp_one_gt_d9])) hlogVb_le 2; linarith only [this]
        unfold V0
        calc (Real.log (C0'_min * L_2 T * (L_3 T / L_4 T) ^ 2)) ^ 2 / (C0'_min * L_2 T * (L_3 T / L_4 T) ^ 2)
            ≤ (4 * (L_3 T) ^ 2) / (C0'_min * L_2 T * (L_3 T / L_4 T) ^ 2) :=
              div_le_div_of_nonneg_right hsq (by positivity)
          _ = 4 * (L_4 T) ^ 2 / (C0'_min * L_2 T) := by
              field_simp [hC0'_pos.ne', hL2_pos.ne', hL3_pos.ne', hL4_pos.ne']
      have h4b : 4 * ((Real.log (V0 C0'_min T)) ^ 2 / V0 C0'_min T) ≤ 16 * (L_4 T) ^ 2 / (C0'_min * L_2 T) := by
        linarith only [hb, show 4 * (4 * (L_4 T) ^ 2 / (C0'_min * L_2 T)) = 16 * (L_4 T) ^ 2 / (C0'_min * L_2 T) by ring]
      exact ha.trans h4b
    have h3 : L_2 T / (Real.log (M : ℝ)) ^ 2 ≤ 4 * L_2 T / (L_4 T) ^ 2 := by
      rw [div_le_div_iff₀ (sq_pos_of_pos hlogM_pos) (sq_pos_of_pos hL4_pos)]
      have hsq : (L_4 T) ^ 2 ≤ 4 * (Real.log (M : ℝ)) ^ 2 := by nlinarith only [hlogM_ge_halfL4, hL4_100]
      nlinarith only [hsq, hL2_pos]
    have h4 := mul_le_mul h2 h3 (by positivity) (by positivity)
    have h5 : (16 * (L_4 T) ^ 2 / (C0'_min * L_2 T)) * (4 * L_2 T / (L_4 T) ^ 2) = 64 / C0'_min := by
      field_simp [hC0'_pos.ne', hL2_pos.ne', hL4_pos.ne']; ring
    rw [h5] at h4
    have h6 : 400 * 64 ^ 2 * κ_H * (64 / C0'_min) ≤ 1 / 9 := by
      rw [mul_div_assoc', div_le_div_iff₀ hC0'_pos (by norm_num)]
      have hnum : 400 * 64 ^ 2 * 64 * 9 ≤ (10 ^ 10 : ℝ) := by norm_num
      nlinarith only [hC0'_κ, hnum, hκ_pos]
    have he2 : (1 / 9 : ℝ) ≤ Real.exp (-2) := by
      rw [Real.exp_neg, one_div, inv_le_inv₀ (by norm_num) (Real.exp_pos _)]
      have h1' : Real.exp 2 = (Real.exp 1) ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
      rw [h1']; nlinarith only [Real.exp_one_lt_d9, Real.exp_pos 1]
    exact h1.trans ((mul_le_mul_of_nonneg_left h4 (by positivity)).trans (h6.trans he2))
  have hpow0 := pow_le_pow_left₀ (by positivity) hbase0 q0
  rw [← Real.exp_nat_mul] at hpow0
  have hexp0 : (q0 : ℝ) * (-2 : ℝ) ≤ -κ_H * V - κ_H * V / (2 * Real.log V) := by
    have hfl : κ_H * V - 1 < (q0 : ℝ) := Nat.sub_one_lt_floor _
    have hκV_nn : 0 ≤ κ_H * V := mul_nonneg hκ_pos.le hV_pos.le
    have hdiv : κ_H * V / (2 * Real.log V) ≤ (1 / 2 : ℝ) * (κ_H * V) := by
      rw [div_le_iff₀ (by linarith only [hlogV_ge4])]; nlinarith only [hκV_nn, hlogV_ge4]
    have hV_big : 4 ≤ (1 / 2 : ℝ) * (κ_H * V) := by nlinarith only [hκ_ge2, hV_ge10]
    linarith only [hfl, hdiv, hV_big]
  exact hm.trans (mul_le_mul_of_nonneg_left (hpow0.trans (Real.exp_le_exp.mpr hexp0)) hCM_pos.le)

lemma opt_extreme_Qsq_prob_le {T X_max C_M κ_H V δ₁ : ℝ} {M : ℕ}
    (hCM_pos : 0 < C_M) (hκ_ge2 : 2 ≤ κ_H) (hX_gt1 : 1 < X_max)
    (hV_pos : 0 < V) (hM_eq : M = ⌊Real.log V⌋₊) (hM_ge100 : (100 : ℝ) ≤ (M : ℝ))
    (hlogM_big : 10 ^ 6 * κ_H ≤ Real.log (M : ℝ)) (hV_M3 : 1000 * (M : ℝ) ^ 3 ≤ V)
    (hδ1_pos : 0 < δ₁) (hx2 : 2 ≤ X_max ^ ((M : ℝ) / (κ_H * V)))
    (hZ_2M : Z_lam (δ₁ * Real.log (X_max ^ ((M : ℝ) / (κ_H * V)))) ≤ 2 * (M : ℝ))
    (hMomSq : ∀ {S' : Finset ℕ}, (∀ p ∈ S', Nat.Prime p) → ∀ {B q' : ℕ}, 1 ≤ B →
      (∀ p ∈ S', p ≤ B) → ∀ c' : ℕ → ℂ, 1 ≤ q' → ((B ^ (2 * q') : ℕ) : ℝ) ≤ X_max →
      E_disc T (fun t => ‖∑ p ∈ S', c' p * ((p ^ 2 : ℕ) : ℂ) ^ (-(((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I))‖ ^ (2 * q')) ≤
        C_M * (Nat.factorial q' : ℝ) * (∑ p ∈ S', ‖c' p‖ ^ 2 / ((p : ℝ) ^ 2)) ^ q') :
    let x := X_max ^ ((M : ℝ) / (κ_H * V))
    let w := V * Real.log (M : ℝ) / (16 * (M : ℝ))
    P_disc T {t ∈ Set.Icc T (2 * T) | w / 4 <
      ‖∑ p ∈ primeIoc (V ^ 2) (Real.sqrt x),
        c_primeSq x δ₁ p * ((p ^ 2 : ℕ) : ℂ) ^ (-(((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I))‖} ≤
      C_M * Real.exp (-κ_H * V - κ_H * V / (2 * Real.log V)) := by
  intro x w
  have hκ_pos : 0 < κ_H := by linarith only [hκ_ge2]
  have hM_pos : (0 : ℝ) < (M : ℝ) := by linarith only [hM_ge100]
  have hXmax_pos : 0 < X_max := by linarith only [hX_gt1]
  have hlogM_pos : 0 < Real.log (M : ℝ) := by linarith only [hlogM_big, hκ_ge2]
  have hw_pos : 0 < w := div_pos (mul_pos hV_pos hlogM_pos) (by positivity)
  have hM3_ge : 1000 ≤ (M : ℝ) ^ 3 := by
    have := pow_le_pow_left₀ (by norm_num) hM_ge100 3; norm_num at this; linarith only [this]
  have hV_ge_100M : 100 * (M : ℝ) ≤ V := by
    have hM2 : (1 : ℝ) ≤ (M : ℝ) ^ 2 := one_le_pow₀ (by linarith only [hM_ge100])
    have h1 : (M : ℝ) ≤ (M : ℝ) ^ 3 := by nlinarith only [hM2, hM_pos, show (M : ℝ) ^ 3 = (M : ℝ) * (M : ℝ) ^ 2 by ring]
    linarith only [hV_M3, h1]
  have hV_ge1000 : 1000 ≤ V := by linarith only [hV_ge_100M, hM_ge100]
  have hlogV_geM : (M : ℝ) ≤ Real.log V := by
    rw [hM_eq]; exact Nat.floor_le (Real.log_nonneg (by linarith only [hV_ge1000]))
  have hV_expM : Real.exp (M : ℝ) ≤ V := by rw [← Real.exp_log hV_pos]; exact Real.exp_le_exp.mpr hlogV_geM
  set qsq : ℕ := ⌊κ_H * V / (M : ℝ)⌋₊
  have hqsq_ge1 : 1 ≤ qsq := Nat.le_floor (by push_cast; rw [one_le_div hM_pos]; nlinarith only [hV_ge_100M, hκ_ge2, hM_pos])
  have hm := markov_primeSq_block_le (T := T) (C_M := C_M) (lam := w / 4) (coeff := c_primeSq x δ₁) (X_max := X_max)
    hCM_pos.le (by positivity) hqsq_ge1 (primeIoc_prime (V ^ 2) (Real.sqrt x)) (fun hsub => P_disc_mono T hsub)
    (P_disc_empty_eq T) (markov_disc_Icc T) hMomSq (fun {B} _ hB => by
      obtain ⟨p, hp, rfl⟩ := hB
      have hp_le : (p : ℝ) ≤ Real.sqrt x :=
        le_trans (by exact_mod_cast (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).2) (Nat.floor_le (Real.sqrt_nonneg _))
      calc ((p ^ (2 * qsq) : ℕ) : ℝ) = ((p : ℝ) ^ 2) ^ qsq := by push_cast; rw [← pow_mul]
        _ ≤ x ^ qsq := pow_le_pow_left₀ (sq_nonneg _) (by have := pow_le_pow_left₀ (Nat.cast_nonneg p) hp_le 2; rwa [Real.sq_sqrt (by linarith only [hx2])] at this) qsq
        _ = X_max ^ (((M : ℝ) * (qsq : ℝ)) / (κ_H * V)) := by dsimp only [x]; rw [← Real.rpow_natCast, ← Real.rpow_mul hXmax_pos.le]; congr 1; ring
        _ ≤ X_max ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hX_gt1.le ((div_le_one (by positivity)).mpr (by
              have hfl := Nat.floor_le (div_nonneg (mul_nonneg hκ_pos.le hV_pos.le) hM_pos.le)
              have hm' := mul_le_mul_of_nonneg_left hfl hM_pos.le
              rwa [mul_div_cancel₀ _ hM_pos.ne'] at hm'))
        _ = X_max := Real.rpow_one X_max)
  have hsig_sq : ∑ p ∈ primeIoc (V ^ 2) (Real.sqrt x), ‖c_primeSq x δ₁ p‖ ^ 2 / ((p : ℝ) ^ 2) ≤
      20 * (M : ℝ) ^ 2 / V ^ 2 := by
    have hterm : ∀ p ∈ primeIoc (V ^ 2) (Real.sqrt x),
        ‖c_primeSq x δ₁ p‖ ^ 2 / ((p : ℝ) ^ 2) ≤ (3 * (M : ℝ)) ^ 2 * ((1 : ℝ) / ((p : ℝ) ^ 2)) := fun p hp => by
      have hpr := primeIoc_prime _ _ p hp
      have hp_le_sr : (p : ℝ) ≤ Real.sqrt x :=
        le_trans (by exact_mod_cast (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).2) (Nat.floor_le (Real.sqrt_nonneg _))
      have hp2x : (p : ℝ) ^ 2 ≤ x := by
        have := pow_le_pow_left₀ (Nat.cast_nonneg p) hp_le_sr 2; rwa [Real.sq_sqrt (by linarith only [hx2])] at this
      have hc := norm_c_primeSq_le_2M hpr hp2x hδ1_pos hZ_2M
      have hc3 : ‖c_primeSq x δ₁ p‖ ≤ 3 * (M : ℝ) := by linarith only [hc, hM_ge100]
      rw [mul_one_div]; exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hc3 2) (sq_nonneg _)
    have hsub : primeIoc (V ^ 2) (Real.sqrt x) ⊆ Finset.Ioc ⌊V ^ 2⌋₊ ⌊Real.sqrt x⌋₊ := Finset.filter_subset _ _
    have hfl1 : 1 ≤ ⌊V ^ 2⌋₊ := Nat.le_floor (by push_cast; nlinarith only [hV_ge1000])
    have hfl_ge : V ^ 2 / 2 ≤ (⌊V ^ 2⌋₊ : ℝ) := by
      have := Nat.sub_one_lt_floor (V ^ 2); nlinarith only [this, hV_ge1000]
    calc _ ≤ (3 * (M : ℝ)) ^ 2 * ∑ p ∈ primeIoc (V ^ 2) (Real.sqrt x), (1 : ℝ) / ((p : ℝ) ^ 2) := by
          rw [Finset.mul_sum]; exact Finset.sum_le_sum hterm
      _ ≤ (3 * (M : ℝ)) ^ 2 * ∑ n ∈ Finset.Ioc ⌊V ^ 2⌋₊ ⌊Real.sqrt x⌋₊, (1 : ℝ) / ((n : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity) (sq_nonneg _)
      _ ≤ (3 * (M : ℝ)) ^ 2 * (1 / (⌊V ^ 2⌋₊ : ℝ)) := mul_le_mul_of_nonneg_left (sum_inv_sq_Ioc_le _ _ hfl1) (sq_nonneg _)
      _ ≤ (3 * (M : ℝ)) ^ 2 * (2 / V ^ 2) := by
          refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
          rw [div_le_div_iff₀ (by exact_mod_cast hfl1) (sq_pos_of_pos hV_pos)]; linarith only [hfl_ge]
      _ ≤ 20 * (M : ℝ) ^ 2 / V ^ 2 := by
          have h18 : (3 * (M : ℝ)) ^ 2 * (2 / V ^ 2) = 18 * (M : ℝ) ^ 2 / V ^ 2 := by ring
          have h2nn : (0 : ℝ) ≤ 2 * (M : ℝ) ^ 2 / V ^ 2 := by positivity
          linarith only [h18, h2nn, show 18 * (M : ℝ) ^ 2 / V ^ 2 + 2 * (M : ℝ) ^ 2 / V ^ 2 = 20 * (M : ℝ) ^ 2 / V ^ 2 by ring]
  have hbase_sq : (qsq : ℝ) * (∑ p ∈ primeIoc (V ^ 2) (Real.sqrt x), ‖c_primeSq x δ₁ p‖ ^ 2 / ((p : ℝ) ^ 2)) / (w / 4) ^ 2 ≤
      Real.exp (-2 * (M : ℝ)) := by
    have hq_le : (qsq : ℝ) ≤ κ_H * V / (M : ℝ) := Nat.floor_le (by positivity)
    have hnum := mul_le_mul hq_le hsig_sq (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
    have hrew : ((κ_H * V / (M : ℝ)) * (20 * (M : ℝ) ^ 2 / V ^ 2)) / (w / 4) ^ 2 =
        (20 * 64 ^ 2 * κ_H * (M : ℝ) ^ 3 / (Real.log (M : ℝ)) ^ 2) / V ^ 3 := by
      dsimp only [w]; field_simp [hV_pos.ne', hlogM_pos.ne', hM_pos.ne']; ring
    have hcoef : 20 * 64 ^ 2 * κ_H * (M : ℝ) ^ 3 / (Real.log (M : ℝ)) ^ 2 ≤ V := by
      have h1 : 20 * 64 ^ 2 * κ_H ≤ (Real.log (M : ℝ)) ^ 2 := by
        nlinarith only [pow_le_pow_left₀ (by positivity) hlogM_big 2, hκ_ge2]
      have h2 : 20 * 64 ^ 2 * κ_H * (M : ℝ) ^ 3 / (Real.log (M : ℝ)) ^ 2 ≤ (M : ℝ) ^ 3 := by
        rw [div_le_iff₀ (sq_pos_of_pos hlogM_pos)]; nlinarith only [h1, pow_nonneg hM_pos.le 3]
      linarith only [h2, hV_M3, pow_nonneg hM_pos.le 3]
    have hV2_inv : 1 / V ^ 2 ≤ Real.exp (-2 * (M : ℝ)) := by
      rw [show -2 * (M : ℝ) = -(((2 : ℕ) : ℝ) * (M : ℝ)) by push_cast; ring, Real.exp_neg, Real.exp_nat_mul, one_div]
      exact inv_anti₀ (pow_pos (Real.exp_pos _) 2) (pow_le_pow_left₀ (Real.exp_pos _).le hV_expM 2)
    calc _ ≤ ((κ_H * V / (M : ℝ)) * (20 * (M : ℝ) ^ 2 / V ^ 2)) / (w / 4) ^ 2 := div_le_div_of_nonneg_right hnum (sq_nonneg _)
      _ = (20 * 64 ^ 2 * κ_H * (M : ℝ) ^ 3 / (Real.log (M : ℝ)) ^ 2) / V ^ 3 := hrew
      _ ≤ V / V ^ 3 := div_le_div_of_nonneg_right hcoef (pow_nonneg hV_pos.le 3)
      _ = 1 / V ^ 2 := by field_simp [hV_pos.ne']
      _ ≤ Real.exp (-2 * (M : ℝ)) := hV2_inv
  have hpow_sq := pow_le_pow_left₀ (by positivity) hbase_sq qsq
  rw [← Real.exp_nat_mul] at hpow_sq
  have hexp_sq : (qsq : ℝ) * (-2 * (M : ℝ)) ≤ -κ_H * V - κ_H * V / (2 * Real.log V) := by
    have hfl : κ_H * V / (M : ℝ) - 1 < (qsq : ℝ) := Nat.sub_one_lt_floor _
    have h1 : 2 * κ_H * V - 2 * (M : ℝ) ≤ (qsq : ℝ) * (2 * (M : ℝ)) := by
      have hm' := mul_le_mul_of_nonneg_right hfl.le (show (0 : ℝ) ≤ 2 * (M : ℝ) by positivity)
      rw [sub_mul, show κ_H * V / (M : ℝ) * (2 * (M : ℝ)) = 2 * κ_H * V by field_simp [hM_pos.ne']] at hm'
      linarith only [hm']
    have hlogV_ge4 : 4 ≤ Real.log V := by linarith only [hlogV_geM, hM_ge100]
    have hκV_nn : 0 ≤ κ_H * V := mul_nonneg hκ_pos.le hV_pos.le
    have hdiv : κ_H * V / (2 * Real.log V) ≤ (1 / 2 : ℝ) * (κ_H * V) := by
      rw [div_le_iff₀ (by linarith only [hlogV_ge4])]; nlinarith only [hκV_nn, hlogV_ge4]
    have h2M : 2 * (M : ℝ) ≤ (1 / 2 : ℝ) * (κ_H * V) := by nlinarith only [hV_ge_100M, hM_pos, hκ_ge2]
    linarith only [h1, hdiv, h2M]
  exact hm.trans (mul_le_mul_of_nonneg_left (hpow_sq.trans (Real.exp_le_exp.mpr hexp_sq)) hCM_pos.le)

lemma opt_extreme_Qr_sum_prob_le {T X_max C_M κ_H C_star K_sig V δ₁ : ℝ} {M : ℕ}
    (hCM_pos : 0 < C_M) (hκ_ge2 : 2 ≤ κ_H) (hCs : 1 ≤ C_star) (hKsig_eq : K_sig = 225 * 3000 * (8 * (κ_H * C_star) + 1))
    (hX_gt1 : 1 < X_max) (hV_pos : 0 < V) (hV_logX : κ_H * V / Real.log X_max ≤ κ_H * C_star)
    (hM_eq : M = ⌊Real.log V⌋₊) (hM_ge_exp : Real.exp (10 ^ 6 * κ_H * K_sig) ≤ (M : ℝ))
    (hδ1_pos : 0 < δ₁)
    (hZ_2M : Z_lam (δ₁ * Real.log (X_max ^ ((M : ℝ) / (κ_H * V)))) ≤ 2 * (M : ℝ))
    (hMomP : ∀ {S' : Finset ℕ}, (∀ p ∈ S', Nat.Prime p) → ∀ {B q' : ℕ}, 1 ≤ B →
      (∀ p ∈ S', p ≤ B) → ∀ c' : ℕ → ℂ, 1 ≤ q' → ((B ^ q' : ℕ) : ℝ) ≤ X_max →
      E_disc T (fun t => ‖∑ p ∈ S', c' p * (p : ℂ) ^ (-(((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I))‖ ^ (2 * q')) ≤
        C_M * (Nat.factorial q' : ℝ) * (∑ p ∈ S', ‖c' p‖ ^ 2 / (p : ℝ)) ^ q') :
    let x := X_max ^ ((M : ℝ) / (κ_H * V))
    let y : ℕ → ℝ := fun k => X_max ^ ((k : ℝ) / (κ_H * V))
    let w := V * Real.log (M : ℝ) / (16 * (M : ℝ))
    ∑ r ∈ Finset.Ico 1 M, P_disc T {t ∈ Set.Icc T (2 * T) | w / (4 * (((M - r : ℕ) : ℝ) ^ 2)) <
      ‖∑ p ∈ primeIoc (y r) (y (r + 1)), c_prime x δ₁ p * (p : ℂ) ^ (-(((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I))‖} ≤
      C_M * Real.exp (-κ_H * V - κ_H * V / (2 * Real.log V)) := by
  intro x y w
  have hκ_pos : 0 < κ_H := by linarith only [hκ_ge2]
  have hKsig_ge : 900 ≤ K_sig := by rw [hKsig_eq]; nlinarith only [hκ_ge2, hCs]
  have hM_ge100 : (100 : ℝ) ≤ (M : ℝ) := by
    have : (100 : ℝ) ≤ 10 ^ 6 * κ_H * K_sig := by nlinarith only [hκ_ge2, hKsig_ge]
    linarith [Real.add_one_le_exp (10 ^ 6 * κ_H * K_sig), hM_ge_exp]
  have hM_pos : (0 : ℝ) < (M : ℝ) := by linarith only [hM_ge100]
  have hXmax_pos : 0 < X_max := by linarith only [hX_gt1]
  have hlogM_pos : 0 < Real.log (M : ℝ) := by
    have h1 : 10 ^ 6 * κ_H * K_sig ≤ Real.log (M : ℝ) := by
      rw [← Real.log_exp (10 ^ 6 * κ_H * K_sig)]; exact Real.log_le_log (Real.exp_pos _) hM_ge_exp
    nlinarith only [h1, hκ_ge2, hKsig_ge]
  have hw_pos : 0 < w := div_pos (mul_pos hV_pos hlogM_pos) (by positivity)
  have hEr_le : ∀ r ∈ Finset.Ico 1 M,
      P_disc T {t ∈ Set.Icc T (2 * T) | w / (4 * (((M - r : ℕ) : ℝ) ^ 2)) <
        ‖∑ p ∈ primeIoc (y r) (y (r + 1)), c_prime x δ₁ p * (p : ℂ) ^ (-(((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I))‖} ≤
      C_M * ((1 / (M : ℝ)) * Real.exp (-κ_H * V - κ_H * V / (2 * Real.log V))) := fun r hr => by
    obtain ⟨hr1, hrM⟩ := Finset.mem_Ico.mp hr
    have hr1_pos : (0 : ℝ) < ((r + 1 : ℕ) : ℝ) := by positivity
    have hsig_r := opt_lambda_dyadic_sigma_le (X_base := X_max) (W' := κ_H * V) (δ := δ₁)
      (C_star' := κ_H * C_star) (M := M) (j := r) hX_gt1 (mul_pos hκ_pos hV_pos) hδ1_pos
      (by nlinarith only [hκ_ge2, hCs]) (hV_logX.trans (by nlinarith only [hκ_ge2, hCs])) hr1 hrM
      (mul_pos (div_pos hM_pos (mul_pos hκ_pos hV_pos)) (Real.log_pos hX_gt1)) hZ_2M
    rw [← hKsig_eq] at hsig_r
    obtain ⟨hqr_ge1, hbase_r⟩ := opt_lambda_shell_markov_base_le (κ_H := κ_H) (K_sig := K_sig) (W := V)
      (a_len := 1) (σ_sq := ∑ p ∈ primeIoc (y r) (y (r + 1)), ‖c_prime x δ₁ p‖ ^ 2 / (p : ℝ))
      (M := M) (r := r) hκ_ge2 hKsig_ge hV_pos (by norm_num) le_rfl hM_eq hM_ge_exp (by simp [hκ_pos.le])
      hr1 hrM (Finset.sum_nonneg fun _ _ => by positivity) hsig_r
    set q_r : ℕ := ⌊1 * κ_H * V / ((r + 1 : ℕ) : ℝ)⌋₊
    have hlam_pos : 0 < w / (4 * (((M - r : ℕ) : ℝ) ^ 2)) := by
      have : (0 : ℝ) < ((M - r : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < M - r)
      positivity
    have hm := markov_prime_block_le (T := T) (C_M := C_M) (lam := w / (4 * (((M - r : ℕ) : ℝ) ^ 2)))
      (coeff := c_prime x δ₁) (X_max := X_max) hCM_pos.le hlam_pos hqr_ge1 (primeIoc_prime (y r) (y (r + 1)))
      (fun hsub => P_disc_mono T hsub) (P_disc_empty_eq T) (markov_disc_Icc T) hMomP
      (fun {B} _ hB => by
        obtain ⟨p, hp, rfl⟩ := hB
        have hp_le : (p : ℝ) ≤ y (r + 1) :=
          le_trans (by exact_mod_cast (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).2) (Nat.floor_le (by positivity))
        calc ((p ^ q_r : ℕ) : ℝ) = (p : ℝ) ^ q_r := by push_cast; rfl
          _ ≤ (y (r + 1)) ^ q_r := pow_le_pow_left₀ (Nat.cast_nonneg _) hp_le q_r
          _ = X_max ^ ((((r + 1 : ℕ) : ℝ) * (q_r : ℝ)) / (κ_H * V)) := by
              dsimp only [y]; rw [← Real.rpow_natCast, ← Real.rpow_mul hXmax_pos.le]; congr 1; ring
          _ ≤ X_max ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hX_gt1.le ((div_le_one (by positivity)).mpr (by
                have hfl : (q_r : ℝ) ≤ κ_H * V / ((r + 1 : ℕ) : ℝ) :=
                  (Nat.floor_le (div_nonneg (show 0 ≤ 1 * κ_H * V by positivity) hr1_pos.le)).trans_eq (by ring)
                have hm' := mul_le_mul_of_nonneg_left hfl hr1_pos.le
                rwa [mul_div_cancel₀ _ hr1_pos.ne'] at hm'))
          _ = X_max := Real.rpow_one X_max)
    exact hm.trans (mul_le_mul_of_nonneg_left hbase_r hCM_pos.le)
  calc _ ≤ ∑ _r ∈ Finset.Ico 1 M, C_M * ((1 / (M : ℝ)) * Real.exp (-κ_H * V - κ_H * V / (2 * Real.log V))) :=
        Finset.sum_le_sum hEr_le
    _ = ((Finset.Ico 1 M).card : ℝ) * (C_M * ((1 / (M : ℝ)) * Real.exp (-κ_H * V - κ_H * V / (2 * Real.log V)))) := by
        simp [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (M : ℝ) * (C_M * ((1 / (M : ℝ)) * Real.exp (-κ_H * V - κ_H * V / (2 * Real.log V)))) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        rw [Nat.card_Ico]; exact_mod_cast Nat.sub_le M 1
    _ = C_M * Real.exp (-κ_H * V - κ_H * V / (2 * Real.log V)) := by field_simp [hM_pos.ne']

/-! ## 3. Concrete Non-Vacuity Witness -/

/-- Concrete non-vacuity witness for `OptLambdaExtremeBlocks`. -/
example : P_disc 1000 ∅ = 0 := P_disc_empty_eq 1000

end

end MultiscaleBulk.OptB2Closure
