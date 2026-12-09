/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import MicroWindow.SeamC.SeamCCaseA
import MicroWindow.SeamC.SeamCTiltedMoments
import Mathlib.Tactic

/-!
# Paper B2-5 v2 — General-`k` Holomorphic Indicator `E1_hol_k` & Seam (c) Case A (`OptLambdaSeamCCaseA`)

100% pure-Mathlib (`Bucket B = 0`, zero `sorry`, zero proxies) generalizations of `F141SeamC`
Case A from `k = 1/2` to arbitrary `k > 0`:
1. `E1_hol_k`: truncated holomorphic exponential `truncExp N ((k : ℂ) * P_1 T δ s)` and
   `exp_two_k_re_le_four_norm_sq_E1_hol_k` (`exp(2 k Re P_1) ≤ 4 ‖E1_hol_k k ⌊4 k V⌋₊‖²` on `‖P_1‖ ≤ V/2`).
2. `opt_seam_c_case_a_k_disc`: for arbitrary `k > 0` and `B_k ≥ max 60 (12 * (2 k + 3))`,
   `∫ V in (B_k L_2 T)..(V0 C0' T), (2 k) * exp(2 k V) * P_disc T {V / 2 < ‖P_1‖} ≤ ε`.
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

/-! ## 1. General-`k` Holomorphic Indicator `E1_hol_k` -/

/-- General-`k` truncated holomorphic exponential `E_N(k P_1)` on `primeSet (x0 T)`. -/
def E1_hol_k (k : ℝ) (N : ℕ) (T δ : ℝ) (s : ℂ) : ℂ :=
  truncExp N ((k : ℂ) * P_1 T δ s)

/-- On `‖P_1 T δ s‖ ≤ V / 2` with `1 ≤ 2 k V`, `exp(2 k Re P_1) ≤ 4 ‖E1_hol_k k ⌊4 k V⌋₊‖²`. -/
lemma exp_two_k_re_le_four_norm_sq_E1_hol_k {k V T δ : ℝ} {s : ℂ}
    (hk : 0 < k) (h2kV : 1 ≤ 2 * k * V) (hP : ‖P_1 T δ s‖ ≤ V / 2) :
    Real.exp (2 * k * (P_1 T δ s).re) ≤ 4 * ‖E1_hol_k k ⌊4 * k * V⌋₊ T δ s‖ ^ 2 := by
  set z : ℂ := (k : ℂ) * P_1 T δ s
  have hz_norm : ‖z‖ ≤ (2 * k * V) / 4 := by
    dsimp only [z]; rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hk]
    nlinarith [hP, hk]
  have hN_eq : ⌊2 * (2 * k * V)⌋₊ = ⌊4 * k * V⌋₊ := by congr 1; ring
  have hrem : ‖Complex.exp z - truncExp ⌊4 * k * V⌋₊ z‖ ≤ (1 / 2 : ℝ) * ‖Complex.exp z‖ := by
    rw [← hN_eq]
    have h1 := (truncExp_sub_exp_norm_le h2kV hz_norm).trans (seam_c_case_a_slope_and_taylor.2 (2 * k * V) h2kV)
    have h2 : -(2 * k * V) / 4 ≤ z.re := by
      have habs := Complex.abs_re_le_norm z
      linarith only [hz_norm, (abs_le.mp habs).1]
    rw [Complex.norm_exp]
    exact h1.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h2) (by norm_num))
  have htri : (1 / 2 : ℝ) * ‖Complex.exp z‖ ≤ ‖truncExp ⌊4 * k * V⌋₊ z‖ := by
    have hsub := norm_sub_norm_le (Complex.exp z) (truncExp ⌊4 * k * V⌋₊ z)
    linarith
  have hsq : Real.exp (2 * z.re) ≤ 4 * ‖truncExp ⌊4 * k * V⌋₊ z‖ ^ 2 := by
    have h1 := pow_le_pow_left₀ (by positivity) htri 2
    rw [mul_pow, Complex.norm_exp, ← Real.exp_nat_mul] at h1
    push_cast at h1; linarith
  have hz_re : 2 * z.re = 2 * k * (P_1 T δ s).re := by
    dsimp only [z]; simp [Complex.mul_re]; ring
  rwa [hz_re] at hsq

/-! ## 2. General-`k` Seam (c) Case A (`|P_1| > V / 2`) -/

private lemma bfm_len_of_log_pow4_case_a {T : ℝ} {X : ℕ}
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

set_option maxHeartbeats 600000 in
/-- **General-`k` Seam (c) Case A (`|P_1| > V / 2`) Integrated Bound (Discrete RH):**
For ANY `c > 0`, `C0' ≥ 1`, `k > 0`, `B_k ≥ max 60 (12 * (2 k + 3))`, `ε > 0`:
`∫ V in (B_k * L_2 T)..(V0 C0' T), (2 k) * exp(2 k V) * P_disc T {V / 2 < ‖P_1‖} ≤ ε`. -/
lemma opt_seam_c_case_a_k_disc {c C0' k B_k ε : ℝ}
    (hc : 0 < c) (hC0' : 1 ≤ C0') (hk : 0 < k)
    (hBk60 : 60 ≤ B_k) (hBk_k : 12 * (2 * k + 3) ≤ B_k) (hε : 0 < ε) :
    ∃ T_A : ℝ, Real.exp (Real.exp (Real.exp (Real.exp 3))) ≤ T_A ∧
      (RiemannHypothesis → ∀ {T δ : ℝ}, T_A ≤ T → c / L_T T ≤ δ → δ ≤ 1 / 2 →
        ∫ V in (B_k * L_2 T)..(V0 C0' T),
          (2 * k) * Real.exp (2 * k * V) *
            P_disc T {t | V / 2 < ‖P_1 T δ (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖} ≤ ε) := by
  obtain ⟨C_v, T_v, hCv, _, hv⟩ := bfh_lemma23_variance_P1 hc
  obtain ⟨C_d, T_d, hCd, _, hdisc⟩ := bfh_lemma24_disc_moment
  set C_M : ℝ := max 1 C_d
  have hCM1 : 1 ≤ C_M := le_max_left _ _
  have hCM_pos : 0 < C_M := by linarith
  set L3_req : ℝ := max (Real.exp 3) (max (1000 * C_v + 1000 * C0' + 1000 * (2 * k + 1) + 1000)
    (max 100 (Real.log (2 * k * C_M * Real.exp 1 / ε + 10) + 10)))
  set T_A : ℝ := max (max T_v T_d) (Real.exp (Real.exp (Real.exp L3_req)))
  have hTe4 : Real.exp (Real.exp (Real.exp (Real.exp 3))) ≤ T_A :=
    (Real.exp_le_exp.mpr (Real.exp_le_exp.mpr (Real.exp_le_exp.mpr (le_max_left _ _)))).trans (le_max_right _ _)
  refine ⟨T_A, hTe4, fun hRH {T δ} hT hδ_lb hδ_ub => ?_⟩
  have hTv : T_v ≤ T := ((le_max_left T_v T_d).trans (le_max_left _ _)).trans hT
  have hTd : T_d ≤ T := ((le_max_right T_v T_d).trans (le_max_left _ _)).trans hT
  have hTe3 : Real.exp (Real.exp (Real.exp L3_req)) ≤ T := (le_max_right _ _).trans hT
  have hT_pos : 0 < T := lt_of_lt_of_le (Real.exp_pos _) hTe3
  have hLT_ge : Real.exp (Real.exp L3_req) ≤ L_T T := by
    unfold L_T; rw [← Real.log_exp (Real.exp (Real.exp L3_req))]; exact Real.log_le_log (Real.exp_pos _) hTe3
  have hL2_ge : Real.exp L3_req ≤ L_2 T := by
    unfold L_2 L_T at *; rw [← Real.log_exp (Real.exp L3_req)]; exact Real.log_le_log (Real.exp_pos _) hLT_ge
  have hL3_ge : L3_req ≤ L_3 T := by
    unfold L_3 L_2 at *; rw [← Real.log_exp L3_req]; exact Real.log_le_log (Real.exp_pos _) hL2_ge
  have hL3_100 : 100 ≤ L_3 T := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_trans (le_max_right _ _) hL3_ge)
  have hL3_pos : 0 < L_3 T := by linarith
  have hL2_pos : 0 < L_2 T := lt_of_lt_of_le (Real.exp_pos _) hL2_ge
  have hLT_pos : 0 < L_T T := lt_of_lt_of_le (Real.exp_pos _) hLT_ge
  have hL3_Cv : 1000 * C_v + 1000 * C0' + 1000 * (2 * k + 1) + 1000 ≤ L_3 T :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hL3_ge
  have hL4_ge3 : 3 ≤ L_4 T := by
    unfold L_4 L_3 at *; rw [← Real.log_exp 3]; exact Real.log_le_log (Real.exp_pos _) ((le_max_left _ _).trans hL3_ge)
  have hL2_gt_L3 : (L_3 T) ^ 4 ≤ L_2 T := by
    have hsum := Real.sum_le_exp_of_nonneg hL3_pos.le 6
    simp [Finset.sum_range_succ, Nat.factorial] at hsum
    rw [show Real.exp (L_3 T) = L_2 T from Real.exp_log hL2_pos] at hsum
    have h1 : (L_3 T) ^ 4 ≤ (L_3 T) ^ 5 / 120 := by
      have : (120 : ℝ) ≤ L_3 T := by linarith
      nlinarith [pow_nonneg hL3_pos.le 4, show (L_3 T) ^ 5 = L_3 T * (L_3 T) ^ 4 by ring]
    nlinarith [hsum, h1, hL3_pos, pow_nonneg hL3_pos.le 2, pow_nonneg hL3_pos.le 3, pow_nonneg hL3_pos.le 4]
  have hL2_1000 : 1000 ≤ L_2 T := by
    have h4 : (100 : ℝ) ^ 4 ≤ (L_3 T) ^ 4 := pow_le_pow_left₀ (by norm_num) hL3_100 4
    norm_num at h4; linarith
  have hLT_gt_L2 : 100 * L_2 T ≤ L_T T := by
    have hsum := Real.sum_le_exp_of_nonneg hL2_pos.le 3
    simp [Finset.sum_range_succ, Nat.factorial] at hsum
    rw [show Real.exp (L_2 T) = L_T T from Real.exp_log hLT_pos] at hsum
    nlinarith [hsum, hL2_1000, hL2_pos]
  have hTe4_simple : Real.exp 4 ≤ T := by
    have h1 : (4 : ℝ) ≤ Real.exp (Real.exp L3_req) := by
      linarith [Real.add_one_le_exp (Real.exp L3_req), Real.add_one_le_exp L3_req,
        show (100 : ℝ) ≤ L3_req by exact le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)]
    exact (Real.exp_le_exp.mpr h1).trans hTe3
  have hsig_le : ∑ p ∈ primeSet (x0 T), ‖c_prime (x0 T) δ p‖ ^ 2 / (p : ℝ) ≤ (1.01 : ℝ) * L_2 T := by
    have h1 := hv hTv hδ_lb hδ_ub
    have h2 : min (L_delta δ) (L_2 T) ≤ L_2 T := min_le_right _ _
    have h3 : C_v * (1 + (L_3 T) ^ 2) ≤ (0.01 : ℝ) * L_2 T := by
      have h3a : C_v * (1 + (L_3 T) ^ 2) ≤ (L_3 T) ^ 3 := by
        have hCv_le : C_v ≤ L_3 T / 1000 := by linarith
        have h1sq : 1 + (L_3 T) ^ 2 ≤ 2 * (L_3 T) ^ 2 := by nlinarith
        nlinarith [hCv_le, h1sq, hCv, hL3_pos, pow_nonneg hL3_pos.le 2,
          show (L_3 T) ^ 3 = L_3 T * (L_3 T) ^ 2 by ring]
      have h3b : 100 * (L_3 T) ^ 3 ≤ (L_3 T) ^ 4 := by
        nlinarith [hL3_100, pow_nonneg hL3_pos.le 3, show (L_3 T) ^ 4 = L_3 T * (L_3 T) ^ 3 by ring]
      linarith
    linarith
  have hA_anti : Antitone (fun V : ℝ => P_disc T {t | V / 2 < ‖P_1 T δ (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖}) :=
    fun V₁ V₂ hV => P_disc_mono T fun t (ht : V₂ / 2 < ‖P_1 T δ (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖) =>
      show V₁ / 2 < ‖P_1 T δ (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ by linarith only [hV, ht]
  have hA_nn : ∀ V : ℝ, 0 ≤ P_disc T {t | V / 2 < ‖P_1 T δ (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖} :=
    fun _ => P_disc_nonneg T _
  by_cases hord : B_k * L_2 T ≤ V0 C0' T
  · have hpt : ∀ V ∈ Set.Icc (B_k * L_2 T) (V0 C0' T),
        (2 * k) * Real.exp (2 * k * V) *
            P_disc T {t | V / 2 < ‖P_1 T δ (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖} ≤
          (2 * k) * C_M * Real.exp 1 * Real.exp (-3 * V) := fun V hV => by
      have hV_pos : 0 < V := by nlinarith only [hV.1, hBk60, hL2_pos]
      set q : ℕ := ⌊V ^ 2 / ((4.04 : ℝ) * Real.exp 1 * L_2 T)⌋₊
      have h404e : (4.04 : ℝ) * Real.exp 1 ≤ 12 := by linarith only [Real.exp_one_lt_d9]
      have hq_real_ge : (2 * k + 3) * V ≤ V ^ 2 / ((4.04 : ℝ) * Real.exp 1 * L_2 T) := by
        rw [le_div_iff₀ (by positivity)]
        have h1 : (2 * k + 3) * (12 * L_2 T) ≤ B_k * L_2 T := by nlinarith only [hBk_k, hL2_pos]
        have h2k3 : 0 < 2 * k + 3 := by linarith only [hk]
        have h2 : (2 * k + 3) * ((4.04 : ℝ) * Real.exp 1 * L_2 T) ≤ (2 * k + 3) * (12 * L_2 T) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h404e hL2_pos.le) h2k3.le
        have h3 : (2 * k + 3) * ((4.04 : ℝ) * Real.exp 1 * L_2 T) ≤ V := by linarith only [h1, h2, hV.1]
        have hm := mul_le_mul_of_nonneg_left h3 hV_pos.le
        linarith only [hm, show V * ((2 * k + 3) * ((4.04 : ℝ) * Real.exp 1 * L_2 T)) =
          (2 * k + 3) * V * ((4.04 : ℝ) * Real.exp 1 * L_2 T) by ring, show V * V = V ^ 2 by ring]
      have hq_ge1 : 1 ≤ q := Nat.le_floor (by
        have hV_ge1 : 1 ≤ V := by nlinarith only [hV.1, hBk60, hL2_1000]
        push_cast; nlinarith only [hq_real_ge, hV_ge1, hk])
      have hq_le : (q : ℝ) ≤ V ^ 2 / ((4.04 : ℝ) * Real.exp 1 * L_2 T) := Nat.floor_le (by positivity)
      have hq_lt : V ^ 2 / ((4.04 : ℝ) * Real.exp 1 * L_2 T) - 1 < (q : ℝ) := Nat.sub_one_lt_floor _
      have hP_le : P_disc T {t | V / 2 < ‖P_1 T δ (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖} ≤
          C_M * Real.exp 1 * Real.exp (-(2 * k + 3) * V) := by
        have hEq_Icc : P_disc T {t | V / 2 < ‖P_1 T δ (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖} =
            P_disc T {t ∈ Set.Icc T (2 * T) | V / 2 < ‖P_1 T δ (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖} := by
          unfold P_disc; congr 1
          refine Finset.sum_congr ?_ (fun _ _ => rfl)
          ext ρ; simp only [Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Set.mem_Icc]
          exact ⟨fun ⟨hZ, hE⟩ => ⟨hZ, ⟨⟨hZ.2.1.le, hZ.2.2⟩, hE⟩⟩, fun ⟨hZ, ⟨_, hE⟩⟩ => ⟨hZ, hE⟩⟩
        rw [hEq_Icc]
        have hm := markov_prime_block_le (T := T) (C_M := C_M) (lam := V / 2) (coeff := c_prime (x0 T) δ)
          (X_max := T / (L_T T) ^ 4) hCM_pos.le (by positivity) hq_ge1 (primeSet_prime (x0 T))
          (fun hsub => P_disc_mono T hsub) (by unfold P_disc; simp)
          (fun f a ha hf _ => by
            have hsub : {t ∈ Set.Icc T (2 * T) | a < f t} ⊆ {t | a < max (f t) 0} := fun t ht => lt_of_lt_of_le ht.2 (le_max_left _ _)
            have hmk := (P_disc_mono T hsub).trans (markov_disc T (f := fun t => max (f t) 0)
              (fun _ => le_max_right _ _) ha (fun _ ht => ht.le))
            have heq : E_disc T (fun t => max (f t) 0) = E_disc T f := by
              unfold E_disc; congr 1
              refine Finset.sum_congr rfl fun ρ hρ => ?_
              have hρ' := (Set.Finite.mem_toFinset (Zeta23.zerosIn_finite T (2 * T))).mp hρ
              dsimp only; rw [max_eq_left (hf ρ.im ⟨hρ'.2.1.le, hρ'.2.2⟩)]
            rwa [heq] at hmk)
          (fun {S'} hS' {B q'} hB hSB c' hq' hBq => by
            by_cases hB2 : 2 ≤ B
            · have h2Bq : 2 ≤ B ^ q' := le_trans hB2 (Nat.le_self_pow (by omega) B)
              exact (hdisc hRH hS' hB hSB c' hTd h2Bq (bfm_len_of_log_pow4_case_a hTe4_simple (one_le_pow₀ hB) hBq)).trans
                (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right 1 C_d) (Nat.cast_nonneg _))
                  (pow_nonneg (Finset.sum_nonneg fun _ _ => by positivity) _))
            · have hS'_emp : S' = ∅ := by
                ext p; simp only [Finset.notMem_empty, iff_false]
                intro hp; have := (hS' p hp).two_le; have := hSB p hp; omega
              subst hS'_emp
              have hE0 : E_disc T (fun t => ‖∑ p ∈ (∅ : Finset ℕ), c' p * (p : ℂ) ^ (-(((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I))‖ ^ (2 * q')) = 0 := by
                unfold E_disc; simp [show 2 * q' ≠ 0 by omega]
              rw [hE0]; positivity)
          (fun {B} _ hB => by
            obtain ⟨p, hp, rfl⟩ := hB
            have hp_le : (p : ℝ) ≤ x0 T :=
              le_trans (by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2)
                (Nat.floor_le (Real.rpow_pos_of_pos hT_pos _).le)
            have hqβ : (q : ℝ) * beta0 T ≤ 1 / 2 := by
              have hV_le : V ≤ (L_2 T) ^ 2 := by
                have h1 : C0' * (L_3 T / L_4 T) ^ 2 ≤ L_2 T := by
                  have hdiv : (L_3 T / L_4 T) ^ 2 ≤ (L_3 T) ^ 2 := by rw [div_pow]; exact div_le_self (sq_nonneg _) (one_le_pow₀ (by linarith only [hL4_ge3]))
                  have hC0_L3 : C0' ≤ L_3 T := by linarith only [hL3_Cv, hCv, hC0', hk]
                  have h3 := mul_le_mul hC0_L3 hdiv (sq_nonneg _) hL3_pos.le
                  nlinarith only [h3, hL2_gt_L3, hL3_100, pow_nonneg hL3_pos.le 3, show (L_3 T) ^ 4 = L_3 T * (L_3 T) ^ 3 by ring, show L_3 T * (L_3 T) ^ 2 = (L_3 T) ^ 3 by ring]
                calc V ≤ C0' * L_2 T * (L_3 T / L_4 T) ^ 2 := hV.2
                  _ = L_2 T * (C0' * (L_3 T / L_4 T) ^ 2) := by ring
                  _ ≤ L_2 T * L_2 T := mul_le_mul_of_nonneg_left h1 hL2_pos.le
                  _ = (L_2 T) ^ 2 := by ring
              have hq_bd : (q : ℝ) ≤ (L_2 T) ^ 3 := by
                refine hq_le.trans ?_
                rw [div_le_iff₀ (by positivity)]
                have hsq : V ^ 2 ≤ (L_2 T) ^ 4 := by have := pow_le_pow_left₀ hV_pos.le hV_le 2; rwa [← pow_mul] at this
                have h4e : (1 : ℝ) ≤ (4.04 : ℝ) * Real.exp 1 := by linarith only [Real.exp_one_gt_d9]
                nlinarith only [hsq, h4e, pow_nonneg hL2_pos.le 4, show (L_2 T) ^ 3 * (L_2 T) = (L_2 T) ^ 4 by ring]
              unfold beta0
              rw [show -(30 : ℝ) = -((30 : ℕ) : ℝ) by norm_num, Real.rpow_neg hL2_pos.le, Real.rpow_natCast,
                ← div_eq_mul_inv, div_le_div_iff₀ (pow_pos hL2_pos 30) (by norm_num)]
              have h27 : (2 : ℝ) ≤ (L_2 T) ^ 27 := (by linarith only [hL2_1000] : (2 : ℝ) ≤ L_2 T).trans (le_self_pow₀ (by linarith only [hL2_1000]) (by decide))
              have hm := mul_le_mul_of_nonneg_left h27 (pow_nonneg hL2_pos.le 3)
              rw [← pow_add] at hm; norm_num at hm
              have hq2 : (q : ℝ) * 2 ≤ (L_2 T) ^ 3 * 2 := by nlinarith only [hq_bd]
              linarith only [hq2, hm]
            have hT_half : T ^ ((1 : ℝ) / 2) ≤ T / (L_T T) ^ 4 := by
              rw [le_div_iff₀ (pow_pos hLT_pos 4)]
              have hrew : T ^ (1 / 2 : ℝ) * (L_T T) ^ 4 ≤ T ^ (1 / 2 : ℝ) * T ^ (1 / 2 : ℝ) := by
                refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hT_pos.le _)
                have hlog_eq : Real.exp (L_T T / 2) = T ^ (1 / 2 : ℝ) := by
                  rw [Real.rpow_def_of_pos hT_pos]; unfold L_T; congr 1; ring
                rw [← hlog_eq]
                have hs := Real.sum_le_exp_of_nonneg (show 0 ≤ L_T T / 2 by positivity) 6
                simp [Finset.sum_range_succ, Nat.factorial] at hs
                have hLT_big : 3840 ≤ L_T T := by linarith only [hLT_gt_L2, hL2_1000]
                have h1 : (L_T T) ^ 4 ≤ (L_T T / 2) ^ 5 / 120 := by
                  have : (L_T T / 2) ^ 5 / 120 = L_T T / 3840 * (L_T T) ^ 4 := by ring
                  rw [this]; nlinarith only [hLT_big, pow_nonneg hLT_pos.le 4]
                nlinarith only [hs, h1, hLT_pos, pow_nonneg hLT_pos.le 2, pow_nonneg hLT_pos.le 3, pow_nonneg hLT_pos.le 4]
              rwa [← Real.rpow_add hT_pos, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, Real.rpow_one] at hrew
            calc ((p ^ q : ℕ) : ℝ) = (p : ℝ) ^ q := by push_cast; rfl
              _ ≤ (x0 T) ^ q := pow_le_pow_left₀ (Nat.cast_nonneg _) hp_le q
              _ = T ^ ((q : ℝ) * beta0 T) := by unfold x0; rw [← Real.rpow_natCast, ← Real.rpow_mul hT_pos.le]; congr 1; ring
              _ ≤ T ^ ((1 : ℝ) / 2) := Real.rpow_le_rpow_of_exponent_le (by linarith [hTe4_simple, Real.add_one_le_exp (4 : ℝ)]) hqβ
              _ ≤ T / (L_T T) ^ 4 := hT_half)
        have hbase : (q : ℝ) * (∑ p ∈ primeSet (x0 T), ‖c_prime (x0 T) δ p‖ ^ 2 / (p : ℝ)) / (V / 2) ^ 2 ≤ Real.exp (-1) := by
          have h1 := mul_le_mul hq_le hsig_le (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
          have hrew : (V ^ 2 / ((4.04 : ℝ) * Real.exp 1 * L_2 T) * ((1.01 : ℝ) * L_2 T)) / (V / 2) ^ 2 = (Real.exp 1)⁻¹ := by
            field_simp [hV_pos.ne', hL2_pos.ne', (Real.exp_pos 1).ne']; ring
          rw [Real.exp_neg, ← hrew]
          exact div_le_div_of_nonneg_right h1 (sq_nonneg _)
        have hpow : ((q : ℝ) * (∑ p ∈ primeSet (x0 T), ‖c_prime (x0 T) δ p‖ ^ 2 / (p : ℝ)) / (V / 2) ^ 2) ^ q ≤
            Real.exp 1 * Real.exp (-(2 * k + 3) * V) := by
          have h1 := pow_le_pow_left₀ (by positivity) hbase q
          rw [← Real.exp_nat_mul] at h1
          refine h1.trans ?_; rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
          linarith [hq_lt, hq_real_ge]
        exact hm.trans ((mul_le_mul_of_nonneg_left hpow hCM_pos.le).trans_eq (by ring))
      have hmul := mul_le_mul_of_nonneg_left hP_le (show 0 ≤ (2 * k) * Real.exp (2 * k * V) by positivity)
      refine hmul.trans_eq ?_
      have hexp : Real.exp (2 * k * V) * Real.exp (-(2 * k + 3) * V) = Real.exp (-3 * V) := by
        rw [← Real.exp_add]; congr 1; ring
      calc (2 * k) * Real.exp (2 * k * V) * (C_M * Real.exp 1 * Real.exp (-(2 * k + 3) * V))
          = (2 * k) * C_M * Real.exp 1 * (Real.exp (2 * k * V) * Real.exp (-(2 * k + 3) * V)) := by ring
        _ = (2 * k) * C_M * Real.exp 1 * Real.exp (-3 * V) := by rw [hexp]
    have hint1 : IntervalIntegrable (fun V : ℝ => (2 * k) * Real.exp (2 * k * V) *
          P_disc T {t | V / 2 < ‖P_1 T δ (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖}) volume (B_k * L_2 T) (V0 C0' T) := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hord]
      have hmeas : AEStronglyMeasurable (fun V : ℝ => (2 * k) * Real.exp (2 * k * V) *
          P_disc T {t | V / 2 < ‖P_1 T δ (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖})
          (volume.restrict (Set.Ioc (B_k * L_2 T) (V0 C0' T))) :=
        ((continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))).aestronglyMeasurable).mul
          hA_anti.measurable.aestronglyMeasurable
      have hbound : IntegrableOn (fun V : ℝ => (2 * k) * Real.exp (2 * k * V) * (1 : ℝ)) (Set.Ioc (B_k * L_2 T) (V0 C0' T)) volume :=
        ((continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))).mul continuous_const).integrableOn_Ioc
      exact hbound.mono' hmeas (Filter.Eventually.of_forall fun V => by
        rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (hA_nn V))]
        have hP1 : P_disc T {t | V / 2 < ‖P_1 T δ (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖} ≤ 1 := by
          unfold P_disc; by_cases hN0 : Zeta23.Ncount T (2 * T) = 0
          · simp [hN0]
          · rw [div_le_one (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN0))]
            have hN_eq : (Zeta23.Ncount T (2 * T) : ℝ) = ∑ ρ ∈ (Zeta23.zerosIn_finite T (2 * T)).toFinset, (Zeta23.zeroMult ρ : ℝ) := by
              rw [Zeta23.Ncount, finsum_mem_eq_finite_toFinset_sum _ (Zeta23.zerosIn_finite T (2 * T))]; push_cast; rfl
            rw [hN_eq]; exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => Nat.cast_nonneg _
        exact mul_le_mul_of_nonneg_left hP1 (by positivity))
    have hint2 : IntervalIntegrable (fun V : ℝ => (2 * k) * C_M * Real.exp 1 * Real.exp (-3 * V)) volume (B_k * L_2 T) (V0 C0' T) :=
      (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))).intervalIntegrable _ _
    have hmono_int := intervalIntegral.integral_mono_on hord hint1 hint2 hpt
    have hftc : ∫ V in (B_k * L_2 T)..(V0 C0' T), Real.exp (-3 * V) =
        (Real.exp (-3 * (B_k * L_2 T)) - Real.exp (-3 * V0 C0' T)) / 3 := by
      have hd : ∀ x ∈ Set.uIcc (B_k * L_2 T) (V0 C0' T),
          HasDerivAt (fun V : ℝ => -(Real.exp (-3 * V) / 3)) (Real.exp (-3 * x)) x := fun x _ => by
        have h1 : HasDerivAt (fun V : ℝ => -3 * V) (-3) x := by simpa using (hasDerivAt_id x).const_mul (-3 : ℝ)
        have h2 := (Real.hasDerivAt_exp (-3 * x)).comp x h1
        exact (h2.div_const 3).neg.congr_deriv (by ring)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _)]
      ring
    rw [intervalIntegral.integral_const_mul, hftc] at hmono_int
    have hkill : (2 * k) * C_M * Real.exp 1 * ((Real.exp (-3 * (B_k * L_2 T)) - Real.exp (-3 * V0 C0' T)) / 3) ≤ ε := by
      have h1 : (Real.exp (-3 * (B_k * L_2 T)) - Real.exp (-3 * V0 C0' T)) / 3 ≤ Real.exp (-L_2 T) := by
        have hsub : Real.exp (-3 * (B_k * L_2 T)) - Real.exp (-3 * V0 C0' T) ≤ Real.exp (-3 * (B_k * L_2 T)) := by
          linarith [Real.exp_pos (-3 * V0 C0' T)]
        have hexp : Real.exp (-3 * (B_k * L_2 T)) ≤ Real.exp (-L_2 T) :=
          Real.exp_le_exp.mpr (by nlinarith [hBk60, hL2_pos])
        linarith [Real.exp_pos (-L_2 T)]
      have h2 : (2 * k) * C_M * Real.exp 1 / ε ≤ Real.exp (L_2 T) := by
        have hlog : Real.log (2 * k * C_M * Real.exp 1 / ε + 10) ≤ L_3 T := by
          have := (le_max_right (100 : ℝ) _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hL3_ge))
          linarith
        have h3 : 2 * k * C_M * Real.exp 1 / ε + 10 ≤ L_2 T := by
          have := Real.exp_le_exp.mpr hlog
          rwa [Real.exp_log (by positivity), show Real.exp (L_3 T) = L_2 T from Real.exp_log hL2_pos] at this
        linarith [Real.add_one_le_exp (L_2 T)]
      have h3 : (2 * k) * C_M * Real.exp 1 * Real.exp (-L_2 T) ≤ ε := by
        rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
        have := (div_le_iff₀ hε).mp h2; linarith
      exact (mul_le_mul_of_nonneg_left h1 (by positivity)).trans h3
    exact hmono_int.trans hkill
  · push Not at hord
    rw [intervalIntegral.integral_symm]
    have hnn : 0 ≤ ∫ V in (V0 C0' T)..(B_k * L_2 T), (2 * k) * Real.exp (2 * k * V) *
        P_disc T {t | V / 2 < ‖P_1 T δ (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖} :=
      intervalIntegral.integral_nonneg hord.le fun V _ => mul_nonneg (by positivity) (hA_nn V)
    linarith

/-- Concrete non-vacuity witness for `OptLambdaSeamCCaseA`: `opt_seam_c_case_a_k_disc` at `k = 1`. -/
example : ∃ T_A : ℝ, Real.exp (Real.exp (Real.exp (Real.exp 3))) ≤ T_A := by
  obtain ⟨T_A, hT, _⟩ := opt_seam_c_case_a_k_disc (c := 2 * Real.pi) (C0' := 10 ^ 7) (k := 1)
    (B_k := 60) (ε := 1) (by positivity) (by norm_num) one_pos (by norm_num) (by norm_num) one_pos
  exact ⟨T_A, hT⟩

end
end MultiscaleBulk.OptB2Closure
