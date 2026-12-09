/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import MultiscaleBulk.Bulk.B2ShiftTransfer
import MultiscaleBulk.TargetCAux.AdaptiveShellsAndClosePair

/-!
# Paper B2-5 v2.0.0 — All-`b ≥ 0` Shift Domination, `B_2^{(r)}`, `B_{2q}` & Adaptive Invariance

100% pure-Mathlib (`Bucket B = 0`, zero `sorry`, standard axioms only) raw-Mathlib shift-domination
foundations wired directly to `B25MultiscaleBulk` observables (`L_T`, `alpha0`, `logC1`, `C1`,
`H_shift`, `B_2`, `unfoldedGap`, `Zeta23.zetaZeroConfig.carrier`, `Zeta23.zeroMult`):

1. `H_shift_le_universal_B2_nonneg`: lifts `MultiscaleBulk.Bulk.H_shift_le_universal_B2` from `b ≥ 1`
   to ALL `b ≥ 0` on genuine `B_2 T C₀` via `MultiscaleBulk.TargetCAux.b2_universal_shift_kernel_nonneg`.
2. `B_2_peeled` & `H_shift_le_peeled_B2r_nonneg`: genuine raw-Mathlib peeled bulk `B_2^{(r)}(C₀)`
   (peeling a finite neighborhood `N` of total multiplicity `≤ r`) and all-`b ≥ 0` shift bound
   `H_shift T b ρ₀ ≤ (r + 1) log(1 + b) + (1/2) (b² + 2b) log C₀ - π b`.
3. `B_2q`, `B_2q_subset_B_2`, `H_shift_le_B2q_nonneg`, `H_shift_le_B2q_ge_one`: genuine raw-Mathlib
   `2q`-moment bulk `B_{2q}(C₀)` (`q ∈ (1/2, 1]`) and shift domination via `log_one_add_le_rpow_div_q`.
4. `HasPolyShiftDom`: unified polynomial shift-domination predicate instantiated for `B_2`,
   `B_2_peeled`, and `B_2q`.
5. `adaptive_invariance_zeta_zeros`: exact raw-Mathlib Adaptive Invariance identity on finite
   truncations of nontrivial zeros of `riemannZeta`.
-/

set_option autoImplicit false

open scoped BigOperators Classical
open Complex Real Finset Set
open HardGapBarrier1
open MultiscaleBulk.Bulk
open MultiscaleBulk.TargetCAux

namespace MultiscaleBulk.OptB2Closure

noncomputable section

/-! ## 1. Private Helpers for `H_shift` at `b = 0` and Zero Gaps -/

private lemma H_shift_zero (T : ℝ) (ρ₀ : ℂ) : H_shift T 0 ρ₀ = 0 := by
  unfold H_shift
  have hterm : ∀ ρ : Zeta23.zetaZeroConfig.carrier,
      (Zeta23.zeroMult (ρ : ℂ) : ℝ) *
        ((1 / 2 : ℝ) * Real.log ((((1 + (0 : ℝ)) * alpha0 T) ^ 2 + (ρ₀.im - (ρ : ℂ).im) ^ 2) /
          ((alpha0 T) ^ 2 + (ρ₀.im - (ρ : ℂ).im) ^ 2))) = 0 := fun ρ => by
    have h1 : ((1 + (0 : ℝ)) * alpha0 T) ^ 2 + (ρ₀.im - (ρ : ℂ).im) ^ 2 =
        (alpha0 T) ^ 2 + (ρ₀.im - (ρ : ℂ).im) ^ 2 := by ring
    rw [h1]
    by_cases h0 : (alpha0 T) ^ 2 + (ρ₀.im - (ρ : ℂ).im) ^ 2 = 0
    · simp [h0]
    · rw [div_self h0, Real.log_one]; ring
  simp only [hterm, tsum_zero, mul_zero, sub_zero]

private lemma unfoldedGap_ne_zero_of_ne_RH (hRH : RiemannHypothesis) {T : ℝ}
    (hT_pi : 2 * Real.pi < T) {ρ₀ : ℂ} (hnt₀ : Zeta23.IsNontrivialZero ρ₀)
    {ρ : Zeta23.zetaZeroConfig.carrier} (hne : (ρ : ℂ) ≠ ρ₀) :
    unfoldedGap T ρ₀.im (ρ : ℂ).im ≠ 0 := by
  have hα : 0 < alpha0 T := alpha0_pos hT_pi
  have him_ne : ρ₀.im - (ρ : ℂ).im ≠ 0 := by
    intro h0
    apply hne
    apply Complex.ext
    · rw [riemannHypothesis_imp_nontrivialZero_re_half hRH ρ ρ.2,
          riemannHypothesis_imp_nontrivialZero_re_half hRH ρ₀ hnt₀]
    · linarith
  rw [unfoldedGap_eq_div_alpha0 hT_pi]
  exact div_ne_zero him_ne hα.ne'

private lemma shift_ratio_eq_unfolded {T b : ℝ} (hT_pi : 2 * Real.pi < T) (γ₀ γ : ℝ) :
    (((1 + b) * alpha0 T) ^ 2 + (γ₀ - γ) ^ 2) / ((alpha0 T) ^ 2 + (γ₀ - γ) ^ 2) =
      ((1 + b) ^ 2 + (unfoldedGap T γ₀ γ) ^ 2) / (1 + (unfoldedGap T γ₀ γ) ^ 2) := by
  have hα : alpha0 T ≠ 0 := (alpha0_pos hT_pi).ne'
  rw [unfoldedGap_eq_div_alpha0 hT_pi]
  field_simp [hα]

private lemma b2q_kernel_le {q b u : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1) (hb : 0 ≤ b) (hu : u ≠ 0) :
    Real.log (((1 + b) ^ 2 + u ^ 2) / (1 + u ^ 2)) ≤
      ((b ^ 2 + 2 * b) ^ q / q) * |u| ^ (-(2 * q)) := by
  have hu2 : 0 < u ^ 2 := sq_pos_of_ne_zero hu
  have hden : 0 < 1 + u ^ 2 := by positivity
  have hrew : ((1 + b) ^ 2 + u ^ 2) / (1 + u ^ 2) = 1 + (b ^ 2 + 2 * b) / (1 + u ^ 2) := by
    field_simp [hden.ne']; ring
  rw [hrew]
  have hx_nn : 0 ≤ (b ^ 2 + 2 * b) / (1 + u ^ 2) := by positivity
  have h1 := log_one_add_le_rpow_div_q hq0 hq1 hx_nn
  have h2 : (b ^ 2 + 2 * b) / (1 + u ^ 2) ≤ (b ^ 2 + 2 * b) / u ^ 2 :=
    div_le_div_of_nonneg_left (by positivity) hu2 (by linarith)
  have h3 : ((b ^ 2 + 2 * b) / (1 + u ^ 2)) ^ q ≤ ((b ^ 2 + 2 * b) / u ^ 2) ^ q :=
    Real.rpow_le_rpow hx_nn h2 hq0.le
  have h4 : ((b ^ 2 + 2 * b) / u ^ 2) ^ q = (b ^ 2 + 2 * b) ^ q * |u| ^ (-(2 * q)) := by
    rw [Real.div_rpow (by positivity) hu2.le, ← sq_abs u,
      ← Real.rpow_natCast |u| 2, ← Real.rpow_mul (abs_nonneg u),
      div_eq_mul_inv, ← Real.rpow_neg (abs_nonneg u), Nat.cast_ofNat]
  calc Real.log (1 + (b ^ 2 + 2 * b) / (1 + u ^ 2))
      ≤ ((b ^ 2 + 2 * b) / (1 + u ^ 2)) ^ q / q := h1
    _ ≤ ((b ^ 2 + 2 * b) / u ^ 2) ^ q / q := div_le_div_of_nonneg_right h3 hq0.le
    _ = ((b ^ 2 + 2 * b) ^ q / q) * |u| ^ (-(2 * q)) := by rw [h4]; ring

/-! ## 2. All-`b ≥ 0` Universal `B_2(C₀)` Shift Domination -/

/-- **All-`b ≥ 0` Universal `B_2(C₀)` Shift-Kernel Bound:**
Lifts `MultiscaleBulk.Bulk.H_shift_le_universal_B2` from `b ≥ 1` down to ALL `b ≥ 0` on genuine
`B_2 T C₀` via `MultiscaleBulk.TargetCAux.b2_universal_shift_kernel_nonneg` summed over
`Zeta23.zetaZeroConfig.carrier`. -/
theorem H_shift_le_universal_B2_nonneg (hRH : RiemannHypothesis) {T C₀ b : ℝ}
    (hT : 1000 ≤ T) (hC₀ : 1 ≤ C₀) (hb : 0 ≤ b) (hsum : (1 + b) * alpha0 T ≤ 3 / 2)
    {ρ₀ : ℂ} (hB2 : ρ₀ ∈ B_2 T C₀) (hγ1 : T ≤ ρ₀.im) :
    H_shift T b ρ₀ ≤
      (1 / 2 : ℝ) * (b ^ 2 + 2 * b) * Real.log C₀ + Real.log (1 + b) - Real.pi * b := by
  rcases eq_or_lt_of_le hb with rfl | hb_pos
  · rw [H_shift_zero]; simp
  · have hT_pi : 2 * Real.pi < T := by linarith [Real.pi_lt_four]
    have hα : 0 < alpha0 T := alpha0_pos hT_pi
    have hC₀_pos : 0 < C₀ := by linarith
    have hsumm_C1 := (hadamard_star_pointwise_log hRH hT hB2.1 hγ1).1
    have hsumm_H := (hadamard_shift_ratio_exact hRH hT hb_pos hsum hγ1).1
    set ρ₀_sub : Zeta23.zetaZeroConfig.carrier := ⟨ρ₀, hB2.1.1⟩
    let f : Zeta23.zetaZeroConfig.carrier → ℝ := fun ρ =>
      (Zeta23.zeroMult (ρ : ℂ) : ℝ) *
        ((1 / 2 : ℝ) * Real.log ((((1 + b) * alpha0 T) ^ 2 + (ρ₀.im - (ρ : ℂ).im) ^ 2) /
          ((alpha0 T) ^ 2 + (ρ₀.im - (ρ : ℂ).im) ^ 2)))
    let g : Zeta23.zetaZeroConfig.carrier → ℝ := fun ρ =>
      if (ρ : ℂ) = ρ₀ then (0 : ℝ)
      else (Zeta23.zeroMult (ρ : ℂ) : ℝ) *
        Real.log (1 + (alpha0 T) ^ 2 / (ρ₀.im - (ρ : ℂ).im) ^ 2)
    have hpeel : ∑' ρ, f ρ = f ρ₀_sub + ∑' ρ, if ρ = ρ₀_sub then (0 : ℝ) else f ρ :=
      hsumm_H.tsum_eq_add_tsum_ite ρ₀_sub
    have hf_self : f ρ₀_sub = Real.log (1 + b) := by
      dsimp only [f, ρ₀_sub]
      have hm : (Zeta23.zeroMult ρ₀ : ℝ) = 1 := by exact_mod_cast hB2.1.2
      rw [hm, sub_self, zero_pow two_ne_zero, add_zero, add_zero, one_mul]
      have hdiv : ((1 + b) * alpha0 T) ^ 2 / (alpha0 T) ^ 2 = (1 + b) ^ 2 := by field_simp [hα.ne']
      rw [hdiv, Real.log_pow, Nat.cast_ofNat]; ring
    have hf_nn : ∀ ρ, 0 ≤ f ρ := fun ρ => by
      have hsq : alpha0 T ^ 2 ≤ ((1 + b) * alpha0 T) ^ 2 :=
        pow_le_pow_left₀ hα.le (by nlinarith) 2
      exact mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (by norm_num)
        (Real.log_nonneg ((one_le_div (by positivity)).mpr (by linarith))))
    have hsumm_rest : Summable (fun ρ => if ρ = ρ₀_sub then (0 : ℝ) else f ρ) :=
      Summable.of_nonneg_of_le (fun ρ => by split_ifs; exact le_rfl; exact hf_nn ρ)
        (fun ρ => by split_ifs; exact hf_nn ρ; exact le_rfl) hsumm_H
    have hpt : ∀ ρ : Zeta23.zetaZeroConfig.carrier,
        (if ρ = ρ₀_sub then (0 : ℝ) else f ρ) ≤ ((1 / 2 : ℝ) * (b ^ 2 + 2 * b)) * g ρ := fun ρ => by
      by_cases heq : ρ = ρ₀_sub
      · subst heq; simp [g, ρ₀_sub]
      · have hcoe : (ρ : ℂ) ≠ ρ₀ := fun h => heq (Subtype.ext h)
        have hu_ne := unfoldedGap_ne_zero_of_ne_RH hRH hT_pi hB2.1.1 hcoe
        have hkern := b2_universal_shift_kernel_nonneg hb_pos.le hu_ne
        simp only [heq, ite_false, f, g, hcoe]
        rw [shift_ratio_eq_unfolded hT_pi, alpha0_div_gap_eq_inv_unfolded hT_pi]
        have hmul := mul_le_mul_of_nonneg_left hkern (by positivity : 0 ≤ (Zeta23.zeroMult (ρ : ℂ) : ℝ) * (1 / 2 : ℝ))
        linarith
    have htsum_le : (∑' ρ, if ρ = ρ₀_sub then (0 : ℝ) else f ρ) ≤
        ((1 / 2 : ℝ) * (b ^ 2 + 2 * b)) * logC1 T ρ₀ := by
      calc ∑' ρ, (if ρ = ρ₀_sub then (0 : ℝ) else f ρ)
          ≤ ∑' ρ, ((1 / 2 : ℝ) * (b ^ 2 + 2 * b)) * g ρ :=
            hsumm_rest.tsum_le_tsum hpt (hsumm_C1.mul_left _)
        _ = ((1 / 2 : ℝ) * (b ^ 2 + 2 * b)) * ∑' ρ, g ρ := tsum_mul_left
        _ = ((1 / 2 : ℝ) * (b ^ 2 + 2 * b)) * logC1 T ρ₀ := rfl
    have hlogC : logC1 T ρ₀ ≤ Real.log C₀ := (C1_le_iff_logC1_le hC₀_pos).mp hB2.2
    have hscale : ((1 / 2 : ℝ) * (b ^ 2 + 2 * b)) * logC1 T ρ₀ ≤
        ((1 / 2 : ℝ) * (b ^ 2 + 2 * b)) * Real.log C₀ :=
      mul_le_mul_of_nonneg_left hlogC (by positivity)
    have hH_eq : H_shift T b ρ₀ = (∑' ρ, f ρ) - Real.pi * b := rfl
    linarith

/-! ## 3. Peeled Bulk `B_2^{(r)}(C₀)` & All-`b ≥ 0` Shift Domination -/

/-- Genuine raw-Mathlib peeled local repulsion bulk `B_2^{(r)}(C₀)`:
simple nontrivial zeros `ρ₀` for which removing a finite neighbor set `N` of total multiplicity
`∑_{ρ ∈ N} m_ρ ≤ r` (in particular `N.card ≤ r`) reduces the outer repulsion log-sum below `log C₀`. -/
def B_2_peeled (T : ℝ) (r : ℕ) (C₀ : ℝ) : Set ℂ :=
  {ρ₀ | IsSimpleZero ρ₀ ∧
    ∃ N : Finset Zeta23.zetaZeroConfig.carrier,
      (∑ ρ ∈ N, Zeta23.zeroMult (ρ : ℂ)) ≤ r ∧
      (∑' ρ : Zeta23.zetaZeroConfig.carrier,
        if (ρ : ℂ) = ρ₀ ∨ ρ ∈ N then (0 : ℝ)
        else (Zeta23.zeroMult (ρ : ℂ) : ℝ) *
          Real.log (1 + (alpha0 T) ^ 2 / (ρ₀.im - (ρ : ℂ).im) ^ 2)) ≤ Real.log C₀}

/-- Embedding `B_2 T C₀ ⊆ B_2_peeled T r C₀` for every `r : ℕ` and `C₀ > 0` (taking `N = ∅`). -/
theorem B_2_subset_B_2_peeled {T C₀ : ℝ} (hC₀ : 0 < C₀) (r : ℕ) :
    B_2 T C₀ ⊆ B_2_peeled T r C₀ := fun ρ₀ hB2 => by
  refine ⟨hB2.1, ∅, by simp only [Finset.sum_empty, Nat.zero_le], ?_⟩
  have hlog := (C1_le_iff_logC1_le hC₀).mp hB2.2
  simpa only [logC1, Finset.notMem_empty, or_false] using hlog

/-- **All-`b ≥ 0` Peeled Bulk `B_2^{(r)}(C₀)` Shift Domination:**
Under `RiemannHypothesis`, for `T ≥ 1000`, `C₀ ≥ 1`, `r : ℕ`, ALL `b ≥ 0` with
`(1 + b) * alpha0 T ≤ 3/2`, and any `ρ₀ ∈ B_2_peeled T r C₀` with `T ≤ ρ₀.im`:
`H_shift T b ρ₀ ≤ (r + 1) * log(1 + b) + (1/2) * (b² + 2b) * log C₀ - π * b`. -/
theorem H_shift_le_peeled_B2r_nonneg (hRH : RiemannHypothesis) {T C₀ b : ℝ} {r : ℕ}
    (hT : 1000 ≤ T) (_hC₀ : 1 ≤ C₀) (hb : 0 ≤ b) (hsum : (1 + b) * alpha0 T ≤ 3 / 2)
    {ρ₀ : ℂ} (hBr : ρ₀ ∈ B_2_peeled T r C₀) (hγ1 : T ≤ ρ₀.im) :
    H_shift T b ρ₀ ≤
      ((r : ℝ) + 1) * Real.log (1 + b) + (1 / 2 : ℝ) * (b ^ 2 + 2 * b) * Real.log C₀ - Real.pi * b := by
  rcases eq_or_lt_of_le hb with rfl | hb_pos
  · rw [H_shift_zero]; simp
  · have hT_pi : 2 * Real.pi < T := by linarith [Real.pi_lt_four]
    have hα : 0 < alpha0 T := alpha0_pos hT_pi
    obtain ⟨hsimp, N, hN_mult, houter_le⟩ := hBr
    have hsumm_C1 := (hadamard_star_pointwise_log hRH hT hsimp hγ1).1
    have hsumm_H := (hadamard_shift_ratio_exact hRH hT hb_pos hsum hγ1).1
    set ρ₀_sub : Zeta23.zetaZeroConfig.carrier := ⟨ρ₀, hsimp.1⟩
    set S_peel : Finset Zeta23.zetaZeroConfig.carrier := insert ρ₀_sub N
    let f : Zeta23.zetaZeroConfig.carrier → ℝ := fun ρ =>
      (Zeta23.zeroMult (ρ : ℂ) : ℝ) *
        ((1 / 2 : ℝ) * Real.log ((((1 + b) * alpha0 T) ^ 2 + (ρ₀.im - (ρ : ℂ).im) ^ 2) /
          ((alpha0 T) ^ 2 + (ρ₀.im - (ρ : ℂ).im) ^ 2)))
    let g_out : Zeta23.zetaZeroConfig.carrier → ℝ := fun ρ =>
      if (ρ : ℂ) = ρ₀ ∨ ρ ∈ N then (0 : ℝ)
      else (Zeta23.zeroMult (ρ : ℂ) : ℝ) *
        Real.log (1 + (alpha0 T) ^ 2 / (ρ₀.im - (ρ : ℂ).im) ^ 2)
    have hf_nn : ∀ ρ, 0 ≤ f ρ := fun ρ => by
      have hsq : alpha0 T ^ 2 ≤ ((1 + b) * alpha0 T) ^ 2 :=
        pow_le_pow_left₀ hα.le (by nlinarith) 2
      exact mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (by norm_num)
        (Real.log_nonneg ((one_le_div (by positivity)).mpr (by linarith))))
    have hsplit : ∑' ρ, f ρ =
        (∑ ρ ∈ S_peel, f ρ) + ∑' ρ, if ρ ∈ S_peel then (0 : ℝ) else f ρ := by
      have h1 := hsumm_H.sum_add_tsum_compl (s := S_peel)
      have h2 : (∑' x : {ρ : Zeta23.zetaZeroConfig.carrier // ρ ∉ S_peel}, f x) =
          ∑' ρ : Zeta23.zetaZeroConfig.carrier, if ρ ∈ S_peel then (0 : ℝ) else f ρ := by
        symm
        rw [← tsum_subtype_eq_of_support_subset (s := {ρ : Zeta23.zetaZeroConfig.carrier | ρ ∉ S_peel})]
        · refine tsum_congr fun x => ?_
          have hx : (x : Zeta23.zetaZeroConfig.carrier) ∉ S_peel := x.2
          simp only [hx, ite_false]
        · intro ρ hρ
          simp only [Function.mem_support, ne_eq, ite_eq_left_iff, not_forall] at hρ
          exact hρ.1
      change (∑ ρ ∈ S_peel, f ρ) + ∑' x : {ρ : Zeta23.zetaZeroConfig.carrier // ρ ∉ S_peel}, f x = ∑' ρ, f ρ at h1
      linarith
    have hf_le_log1b : ∀ ρ : Zeta23.zetaZeroConfig.carrier,
        f ρ ≤ (Zeta23.zeroMult (ρ : ℂ) : ℝ) * Real.log (1 + b) := fun ρ => by
      dsimp only [f]
      rw [shift_ratio_eq_unfolded hT_pi]
      have hkern := peeled_neighbor_kernel_bound hb_pos.le (unfoldedGap T ρ₀.im (ρ : ℂ).im)
      have hm := mul_le_mul_of_nonneg_left hkern (by positivity : 0 ≤ (Zeta23.zeroMult (ρ : ℂ) : ℝ) * (1 / 2 : ℝ))
      linarith
    have hpeel_sum : ∑ ρ ∈ S_peel, f ρ ≤ ((r : ℝ) + 1) * Real.log (1 + b) := by
      have h1 : ∑ ρ ∈ S_peel, f ρ ≤ (∑ ρ ∈ S_peel, (Zeta23.zeroMult (ρ : ℂ) : ℝ)) * Real.log (1 + b) := by
        rw [Finset.sum_mul]; exact Finset.sum_le_sum fun ρ _ => hf_le_log1b ρ
      have hmult_le : ∑ ρ ∈ S_peel, Zeta23.zeroMult (ρ : ℂ) ≤ r + 1 := by
        dsimp only [S_peel]
        by_cases hmem : ρ₀_sub ∈ N
        · rw [Finset.insert_eq_of_mem hmem]; omega
        · rw [Finset.sum_insert hmem]
          have h0 : Zeta23.zeroMult (ρ₀_sub : ℂ) = 1 := hsimp.2
          omega
      have hmult_cast : (∑ ρ ∈ S_peel, (Zeta23.zeroMult (ρ : ℂ) : ℝ)) ≤ (r : ℝ) + 1 := by
        have h : ((∑ ρ ∈ S_peel, Zeta23.zeroMult (ρ : ℂ) : ℕ) : ℝ) ≤ ((r + 1 : ℕ) : ℝ) := by
          exact_mod_cast hmult_le
        push_cast at h
        exact h
      exact h1.trans (mul_le_mul_of_nonneg_right hmult_cast (Real.log_nonneg (by linarith)))
    have hsumm_out_f : Summable (fun ρ => if ρ ∈ S_peel then (0 : ℝ) else f ρ) :=
      Summable.of_nonneg_of_le (fun ρ => by split_ifs; exact le_rfl; exact hf_nn ρ)
        (fun ρ => by split_ifs; exact hf_nn ρ; exact le_rfl) hsumm_H
    have hsumm_out_g : Summable g_out :=
      Summable.of_nonneg_of_le
        (fun ρ => by
          dsimp only [g_out]; split_ifs
          · exact le_rfl
          · exact mul_nonneg (Nat.cast_nonneg _)
              (Real.log_nonneg (by linarith [div_nonneg (sq_nonneg (alpha0 T)) (sq_nonneg (ρ₀.im - (ρ : ℂ).im))])))
        (fun ρ => by
          dsimp only [g_out]
          by_cases h1 : (ρ : ℂ) = ρ₀ ∨ ρ ∈ N
          · simp only [h1, ite_true]
            split_ifs
            · exact le_rfl
            · exact mul_nonneg (Nat.cast_nonneg _)
                (Real.log_nonneg (by linarith [div_nonneg (sq_nonneg (alpha0 T)) (sq_nonneg (ρ₀.im - (ρ : ℂ).im))]))
          · have hne : (ρ : ℂ) ≠ ρ₀ := fun h => h1 (Or.inl h)
            simp only [h1, ite_false]
            simp only [hne, ite_false, le_rfl])
        hsumm_C1
    have hpt : ∀ ρ : Zeta23.zetaZeroConfig.carrier,
        (if ρ ∈ S_peel then (0 : ℝ) else f ρ) ≤ ((1 / 2 : ℝ) * (b ^ 2 + 2 * b)) * g_out ρ := fun ρ => by
      by_cases hmem : ρ ∈ S_peel
      · have hdisj : (ρ : ℂ) = ρ₀ ∨ ρ ∈ N := by
          rcases Finset.mem_insert.mp hmem with rfl | hN
          · exact Or.inl rfl
          · exact Or.inr hN
        simp only [hmem, ite_true, g_out, hdisj, mul_zero, le_rfl]
      · have hnot : ¬((ρ : ℂ) = ρ₀ ∨ ρ ∈ N) := fun h => by
          rcases h with h1 | h2
          · exact hmem (Finset.mem_insert.mpr (Or.inl (Subtype.ext h1)))
          · exact hmem (Finset.mem_insert.mpr (Or.inr h2))
        have hcoe : (ρ : ℂ) ≠ ρ₀ := fun h => hnot (Or.inl h)
        have hu_ne := unfoldedGap_ne_zero_of_ne_RH hRH hT_pi hsimp.1 hcoe
        have hkern := b2_universal_shift_kernel_nonneg hb_pos.le hu_ne
        simp only [hmem, ite_false, f, g_out, hnot]
        rw [shift_ratio_eq_unfolded hT_pi, alpha0_div_gap_eq_inv_unfolded hT_pi]
        have hmul := mul_le_mul_of_nonneg_left hkern (by positivity : 0 ≤ (Zeta23.zeroMult (ρ : ℂ) : ℝ) * (1 / 2 : ℝ))
        linarith
    have htsum_out : (∑' ρ, if ρ ∈ S_peel then (0 : ℝ) else f ρ) ≤
        ((1 / 2 : ℝ) * (b ^ 2 + 2 * b)) * Real.log C₀ := by
      calc ∑' ρ, (if ρ ∈ S_peel then (0 : ℝ) else f ρ)
          ≤ ∑' ρ, ((1 / 2 : ℝ) * (b ^ 2 + 2 * b)) * g_out ρ :=
            hsumm_out_f.tsum_le_tsum hpt (hsumm_out_g.mul_left _)
        _ = ((1 / 2 : ℝ) * (b ^ 2 + 2 * b)) * ∑' ρ, g_out ρ := tsum_mul_left
        _ ≤ ((1 / 2 : ℝ) * (b ^ 2 + 2 * b)) * Real.log C₀ :=
            mul_le_mul_of_nonneg_left houter_le (by positivity)
    have hH_eq : H_shift T b ρ₀ = (∑' ρ, f ρ) - Real.pi * b := rfl
    linarith

/-! ## 4. General `2q`-Moment Bulk `B_{2q}(C₀)` (`q ∈ (1/2, 1]`) & Shift Domination -/

/-- Genuine raw-Mathlib `2q`-moment bulk `B_{2q}(C₀)` (`q ∈ (1/2, 1]`):
simple nontrivial zeros `ρ₀` whose `2q`-moment sum `∑'_{ρ ≠ ρ₀} m_ρ |u_{ρ, ρ₀}|^{-2q}` is
summable and bounded by `C₀`. -/
def B_2q (T q C₀ : ℝ) : Set ℂ :=
  {ρ₀ | IsSimpleZero ρ₀ ∧
    Summable (fun ρ : Zeta23.zetaZeroConfig.carrier =>
      if (ρ : ℂ) = ρ₀ then (0 : ℝ)
      else (Zeta23.zeroMult (ρ : ℂ) : ℝ) * |unfoldedGap T ρ₀.im (ρ : ℂ).im| ^ (-(2 * q))) ∧
    (∑' ρ : Zeta23.zetaZeroConfig.carrier,
      if (ρ : ℂ) = ρ₀ then (0 : ℝ)
      else (Zeta23.zeroMult (ρ : ℂ) : ℝ) * |unfoldedGap T ρ₀.im (ρ : ℂ).im| ^ (-(2 * q))) ≤ C₀}

/-- Embedding `B_{2q}(C₀) ⊆ B_2(exp(C₀ / q))` under `RiemannHypothesis` for all `q ∈ (0, 1]`. -/
theorem B_2q_subset_B_2 (hRH : RiemannHypothesis) {T q C₀ : ℝ}
    (hT : 1000 ≤ T) (hq0 : 0 < q) (hq1 : q ≤ 1) :
    {ρ₀ ∈ B_2q T q C₀ | T ≤ ρ₀.im} ⊆ B_2 T (Real.exp (C₀ / q)) := by
  intro ρ₀ ⟨⟨hsimp, hsumm_q, hsum_q⟩, hγ1⟩
  have hT_pi : 2 * Real.pi < T := by linarith [Real.pi_lt_four]
  have hsumm_C1 := (hadamard_star_pointwise_log hRH hT hsimp hγ1).1
  refine ⟨hsimp, (C1_le_iff_logC1_le (Real.exp_pos _)).mpr ?_⟩
  rw [Real.log_exp]
  rw [logC1_eq_unfolded hT_pi]
  let g_q : Zeta23.zetaZeroConfig.carrier → ℝ := fun ρ =>
    if (ρ : ℂ) = ρ₀ then (0 : ℝ)
    else (Zeta23.zeroMult (ρ : ℂ) : ℝ) * |unfoldedGap T ρ₀.im (ρ : ℂ).im| ^ (-(2 * q))
  have hpt : ∀ ρ : Zeta23.zetaZeroConfig.carrier,
      (if (ρ : ℂ) = ρ₀ then (0 : ℝ)
       else (Zeta23.zeroMult (ρ : ℂ) : ℝ) *
         Real.log (1 + 1 / (unfoldedGap T ρ₀.im (ρ : ℂ).im) ^ 2)) ≤
      (1 / q) * g_q ρ := fun ρ => by
    by_cases hcoe : (ρ : ℂ) = ρ₀
    · simp [g_q, hcoe]
    · simp only [hcoe, ite_false, g_q]
      set u := unfoldedGap T ρ₀.im (ρ : ℂ).im
      have hu_ne := unfoldedGap_ne_zero_of_ne_RH hRH hT_pi hsimp.1 hcoe
      have h1 := log_one_add_le_rpow_div_q hq0 hq1 (show 0 ≤ 1 / u ^ 2 by positivity)
      have h2 : (1 / u ^ 2) ^ q = |u| ^ (-(2 * q)) := by
        rw [one_div, Real.inv_rpow (sq_nonneg u), ← sq_abs u,
          ← Real.rpow_natCast |u| 2, ← Real.rpow_mul (abs_nonneg u),
          ← Real.rpow_neg (abs_nonneg u), Nat.cast_ofNat]
      rw [h2] at h1
      have hmul := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (Zeta23.zeroMult (ρ : ℂ)))
      linarith [show (1 / q) * ((Zeta23.zeroMult (ρ : ℂ) : ℝ) * |u| ^ (-(2 * q))) =
        (Zeta23.zeroMult (ρ : ℂ) : ℝ) * (|u| ^ (-(2 * q)) / q) by ring]
  have hsumm_unfolded : Summable (fun ρ : Zeta23.zetaZeroConfig.carrier =>
      if (ρ : ℂ) = ρ₀ then (0 : ℝ)
      else (Zeta23.zeroMult (ρ : ℂ) : ℝ) *
        Real.log (1 + 1 / (unfoldedGap T ρ₀.im (ρ : ℂ).im) ^ 2)) := by
    refine hsumm_C1.congr fun ρ => ?_
    split_ifs
    · rfl
    · rw [alpha0_div_gap_eq_inv_unfolded hT_pi]
  calc ∑' ρ : Zeta23.zetaZeroConfig.carrier, (if (ρ : ℂ) = ρ₀ then (0 : ℝ)
        else (Zeta23.zeroMult (ρ : ℂ) : ℝ) *
          Real.log (1 + 1 / (unfoldedGap T ρ₀.im (ρ : ℂ).im) ^ 2))
      ≤ ∑' ρ : Zeta23.zetaZeroConfig.carrier, (1 / q) * g_q ρ := hsumm_unfolded.tsum_le_tsum hpt (hsumm_q.mul_left _)
    _ = (1 / q) * ∑' ρ : Zeta23.zetaZeroConfig.carrier, g_q ρ := tsum_mul_left
    _ ≤ (1 / q) * C₀ := mul_le_mul_of_nonneg_left hsum_q (by positivity)
    _ = C₀ / q := by ring

/-- **All-`b ≥ 0` `B_{2q}(C₀)` Shift Domination:**
Under `RiemannHypothesis`, for `T ≥ 1000`, `q ∈ (0, 1]`, `C₀ ≥ 0`, ALL `b ≥ 0` with
`(1 + b) * alpha0 T ≤ 3/2`, and any `ρ₀ ∈ B_2q T q C₀` with `T ≤ ρ₀.im`:
`H_shift T b ρ₀ ≤ (1 / (2 q)) * C₀ * (b² + 2 b)^q + log(1 + b) - π * b`. -/
theorem H_shift_le_B2q_nonneg (hRH : RiemannHypothesis) {T q C₀ b : ℝ}
    (hT : 1000 ≤ T) (hq0 : 0 < q) (hq1 : q ≤ 1) (hb : 0 ≤ b)
    (hsum : (1 + b) * alpha0 T ≤ 3 / 2)
    {ρ₀ : ℂ} (hBq : ρ₀ ∈ B_2q T q C₀) (hγ1 : T ≤ ρ₀.im) :
    H_shift T b ρ₀ ≤
      (1 / (2 * q)) * C₀ * (b ^ 2 + 2 * b) ^ q + Real.log (1 + b) - Real.pi * b := by
  rcases eq_or_lt_of_le hb with rfl | hb_pos
  · rw [H_shift_zero]
    simp [Real.zero_rpow hq0.ne']
  · have hT_pi : 2 * Real.pi < T := by linarith [Real.pi_lt_four]
    have hα : 0 < alpha0 T := alpha0_pos hT_pi
    obtain ⟨hsimp, hsumm_q, hsum_q⟩ := hBq
    have hsumm_H := (hadamard_shift_ratio_exact hRH hT hb_pos hsum hγ1).1
    set ρ₀_sub : Zeta23.zetaZeroConfig.carrier := ⟨ρ₀, hsimp.1⟩
    let f : Zeta23.zetaZeroConfig.carrier → ℝ := fun ρ =>
      (Zeta23.zeroMult (ρ : ℂ) : ℝ) *
        ((1 / 2 : ℝ) * Real.log ((((1 + b) * alpha0 T) ^ 2 + (ρ₀.im - (ρ : ℂ).im) ^ 2) /
          ((alpha0 T) ^ 2 + (ρ₀.im - (ρ : ℂ).im) ^ 2)))
    let g_q : Zeta23.zetaZeroConfig.carrier → ℝ := fun ρ =>
      if (ρ : ℂ) = ρ₀ then (0 : ℝ)
      else (Zeta23.zeroMult (ρ : ℂ) : ℝ) * |unfoldedGap T ρ₀.im (ρ : ℂ).im| ^ (-(2 * q))
    have hpeel : ∑' ρ, f ρ = f ρ₀_sub + ∑' ρ, if ρ = ρ₀_sub then (0 : ℝ) else f ρ :=
      hsumm_H.tsum_eq_add_tsum_ite ρ₀_sub
    have hf_self : f ρ₀_sub = Real.log (1 + b) := by
      dsimp only [f, ρ₀_sub]
      have hm : (Zeta23.zeroMult ρ₀ : ℝ) = 1 := by exact_mod_cast hsimp.2
      rw [hm, sub_self, zero_pow two_ne_zero, add_zero, add_zero, one_mul]
      have hdiv : ((1 + b) * alpha0 T) ^ 2 / (alpha0 T) ^ 2 = (1 + b) ^ 2 := by field_simp [hα.ne']
      rw [hdiv, Real.log_pow, Nat.cast_ofNat]; ring
    have hf_nn : ∀ ρ, 0 ≤ f ρ := fun ρ => by
      have hsq : alpha0 T ^ 2 ≤ ((1 + b) * alpha0 T) ^ 2 :=
        pow_le_pow_left₀ hα.le (by nlinarith) 2
      exact mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (by norm_num)
        (Real.log_nonneg ((one_le_div (by positivity)).mpr (by linarith))))
    have hsumm_rest : Summable (fun ρ => if ρ = ρ₀_sub then (0 : ℝ) else f ρ) :=
      Summable.of_nonneg_of_le (fun ρ => by split_ifs; exact le_rfl; exact hf_nn ρ)
        (fun ρ => by split_ifs; exact hf_nn ρ; exact le_rfl) hsumm_H
    set coeff : ℝ := (1 / (2 * q)) * (b ^ 2 + 2 * b) ^ q
    have hpt : ∀ ρ : Zeta23.zetaZeroConfig.carrier,
        (if ρ = ρ₀_sub then (0 : ℝ) else f ρ) ≤ coeff * g_q ρ := fun ρ => by
      by_cases heq : ρ = ρ₀_sub
      · subst heq; simp [g_q, ρ₀_sub]
      · have hcoe : (ρ : ℂ) ≠ ρ₀ := fun h => heq (Subtype.ext h)
        have hu_ne := unfoldedGap_ne_zero_of_ne_RH hRH hT_pi hsimp.1 hcoe
        have hkern := b2q_kernel_le hq0 hq1 hb_pos.le hu_ne
        simp only [heq, ite_false, f, g_q, hcoe]
        rw [shift_ratio_eq_unfolded hT_pi]
        have hmul := mul_le_mul_of_nonneg_left hkern (by positivity : 0 ≤ (Zeta23.zeroMult (ρ : ℂ) : ℝ) * (1 / 2 : ℝ))
        have hrew : (Zeta23.zeroMult (ρ : ℂ) : ℝ) * (1 / 2 : ℝ) *
            (((b ^ 2 + 2 * b) ^ q / q) * |unfoldedGap T ρ₀.im (ρ : ℂ).im| ^ (-(2 * q))) =
            coeff * ((Zeta23.zeroMult (ρ : ℂ) : ℝ) * |unfoldedGap T ρ₀.im (ρ : ℂ).im| ^ (-(2 * q))) := by
          dsimp only [coeff]; ring
        linarith
    have htsum_le : (∑' ρ, if ρ = ρ₀_sub then (0 : ℝ) else f ρ) ≤ coeff * C₀ := by
      calc ∑' ρ, (if ρ = ρ₀_sub then (0 : ℝ) else f ρ)
          ≤ ∑' ρ, coeff * g_q ρ := hsumm_rest.tsum_le_tsum hpt (hsumm_q.mul_left _)
        _ = coeff * ∑' ρ, g_q ρ := tsum_mul_left
        _ ≤ coeff * C₀ := mul_le_mul_of_nonneg_left hsum_q (by dsimp only [coeff]; positivity)
    have hH_eq : H_shift T b ρ₀ = (∑' ρ, f ρ) - Real.pi * b := rfl
    have hrew : coeff * C₀ = (1 / (2 * q)) * C₀ * (b ^ 2 + 2 * b) ^ q := by dsimp only [coeff]; ring
    linarith

/-- **Pure-Power `b ≥ 1` `B_{2q}(C₀)` Shift Domination:**
For `b ≥ 1`, `(b² + 2 b)^q ≤ 3^q * b^{2 q}`, yielding
`H_shift T b ρ₀ ≤ (3^q / (2 q)) * C₀ * b^{2 q} + log(1 + b) - π * b`. -/
theorem H_shift_le_B2q_ge_one (hRH : RiemannHypothesis) {T q C₀ b : ℝ}
    (hT : 1000 ≤ T) (hq0 : 0 < q) (hq1 : q ≤ 1) (hC₀ : 0 ≤ C₀) (hb : 1 ≤ b)
    (hsum : (1 + b) * alpha0 T ≤ 3 / 2)
    {ρ₀ : ℂ} (hBq : ρ₀ ∈ B_2q T q C₀) (hγ1 : T ≤ ρ₀.im) :
    H_shift T b ρ₀ ≤
      (3 ^ q / (2 * q)) * C₀ * b ^ (2 * q) + Real.log (1 + b) - Real.pi * b := by
  have h1 := H_shift_le_B2q_nonneg hRH hT hq0 hq1 (by linarith) hsum hBq hγ1
  have h2 : b ^ 2 + 2 * b ≤ 3 * b ^ 2 := by nlinarith
  have h3 : (b ^ 2 + 2 * b) ^ q ≤ (3 * b ^ 2) ^ q :=
    Real.rpow_le_rpow (by positivity) h2 hq0.le
  have h4 : (3 * b ^ 2) ^ q = 3 ^ q * b ^ (2 * q) := by
    rw [Real.mul_rpow (by norm_num) (sq_nonneg b), ← Real.rpow_natCast b 2,
      ← Real.rpow_mul (by linarith)]
    norm_cast
  have h5 : (1 / (2 * q)) * C₀ * (b ^ 2 + 2 * b) ^ q ≤ (3 ^ q / (2 * q)) * C₀ * b ^ (2 * q) := by
    have hmul := mul_le_mul_of_nonneg_left (h3.trans_eq h4) (by positivity : 0 ≤ (1 / (2 * q)) * C₀)
    linarith [show (1 / (2 * q)) * C₀ * (3 ^ q * b ^ (2 * q)) =
      (3 ^ q / (2 * q)) * C₀ * b ^ (2 * q) by ring]
  linarith

/-! ## 5. Unified Polynomial Shift-Domination Predicate -/

/-- Unified polynomial shift domination on a zero subset `S ⊆ ℂ`:
for all `b ≥ 1` with `(1 + b) * α₀(T) ≤ 3/2` and all `ρ₀ ∈ S` with `T ≤ ρ₀.im`,
`H_shift T b ρ₀ ≤ A_H * b^{α_H} + D_H * log(1 + b) - π * b`. -/
def HasPolyShiftDom (T : ℝ) (S : Set ℂ) (α_H A_H D_H : ℝ) : Prop :=
  ∀ {b : ℝ} {ρ₀ : ℂ}, 1 ≤ b → (1 + b) * alpha0 T ≤ 3 / 2 → ρ₀ ∈ S → T ≤ ρ₀.im →
    H_shift T b ρ₀ ≤ A_H * b ^ α_H + D_H * Real.log (1 + b) - Real.pi * b

theorem hasPolyShiftDom_B2 (hRH : RiemannHypothesis) {T C₀ : ℝ}
    (hT : 1000 ≤ T) (hC₀ : 2 ≤ C₀) :
    HasPolyShiftDom T (B_2 T C₀) 2 ((3 / 2 : ℝ) * Real.log C₀) 1 := by
  intro b ρ₀ hb hsum hB2 hγ1
  have h1 := H_shift_le_universal_B2_nonneg hRH hT (by linarith) (by linarith) hsum hB2 hγ1
  have hlog_nn : 0 ≤ Real.log C₀ := Real.log_nonneg (by linarith)
  have h2 : (1 / 2 : ℝ) * (b ^ 2 + 2 * b) ≤ (3 / 2 : ℝ) * b ^ 2 := by nlinarith
  have h3 : (1 / 2 : ℝ) * (b ^ 2 + 2 * b) * Real.log C₀ ≤ ((3 / 2 : ℝ) * Real.log C₀) * b ^ (2 : ℝ) := by
    rw [show b ^ (2 : ℝ) = b ^ (2 : ℕ) by norm_cast]
    have hmul := mul_le_mul_of_nonneg_right h2 hlog_nn
    linarith
  linarith

theorem hasPolyShiftDom_B2_peeled (hRH : RiemannHypothesis) {T C₀ : ℝ} {r : ℕ}
    (hT : 1000 ≤ T) (hC₀ : 2 ≤ C₀) :
    HasPolyShiftDom T (B_2_peeled T r C₀) 2 ((3 / 2 : ℝ) * Real.log C₀) ((r : ℝ) + 1) := by
  intro b ρ₀ hb hsum hBr hγ1
  have h1 := H_shift_le_peeled_B2r_nonneg hRH hT (by linarith) (by linarith) hsum hBr hγ1
  have hlog_nn : 0 ≤ Real.log C₀ := Real.log_nonneg (by linarith)
  have h2 : (1 / 2 : ℝ) * (b ^ 2 + 2 * b) ≤ (3 / 2 : ℝ) * b ^ 2 := by nlinarith
  have h3 : (1 / 2 : ℝ) * (b ^ 2 + 2 * b) * Real.log C₀ ≤ ((3 / 2 : ℝ) * Real.log C₀) * b ^ (2 : ℝ) := by
    rw [show b ^ (2 : ℝ) = b ^ (2 : ℕ) by norm_cast]
    have hmul := mul_le_mul_of_nonneg_right h2 hlog_nn
    linarith
  linarith

theorem hasPolyShiftDom_B2q (hRH : RiemannHypothesis) {T q C₀ : ℝ}
    (hT : 1000 ≤ T) (hq0 : 0 < q) (hq1 : q ≤ 1) (hC₀ : 1 ≤ C₀) :
    HasPolyShiftDom T (B_2q T q C₀) (2 * q) ((3 ^ q / (2 * q)) * C₀) 1 := by
  intro b ρ₀ hb hsum hBq hγ1
  have h1 := H_shift_le_B2q_ge_one hRH hT hq0 hq1 (by linarith) hb hsum hBq hγ1
  linarith

/-! ## 6. Genuine Raw-Mathlib Adaptive Invariance on `riemannZeta` Zero Truncations -/

/-- Finite-truncation adaptive repulsion product `C_s(Δ) = ∏_{ρ ∈ s} (1 + Δ² / u_{ρ, ρ₀}²)^{m_ρ}`
on genuine nontrivial zeros of `riemannZeta`. -/
def zetaAdaptiveC (T : ℝ) (ρ₀ : ℂ) (s : Finset Zeta23.zetaZeroConfig.carrier) (Δ : ℝ) : ℝ :=
  ∏ ρ ∈ s, (1 + Δ ^ 2 / (unfoldedGap T ρ₀.im (ρ : ℂ).im) ^ 2) ^ (Zeta23.zeroMult (ρ : ℂ))

/-- Finite-truncation adaptive Hadamard shift
`H_s^{(Δ)}(1 - Δ) = (1/2) ∑_{ρ ∈ s} m_ρ log((1 + u²)/(Δ² + u²)) + log(1/Δ) - π(1 - Δ)`
on genuine nontrivial zeros of `riemannZeta`. -/
def zetaAdaptiveH (T : ℝ) (ρ₀ : ℂ) (s : Finset Zeta23.zetaZeroConfig.carrier) (Δ : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (∑ ρ ∈ s, (Zeta23.zeroMult (ρ : ℂ) : ℝ) *
      Real.log ((1 + (unfoldedGap T ρ₀.im (ρ : ℂ).im) ^ 2) /
        (Δ ^ 2 + (unfoldedGap T ρ₀.im (ρ : ℂ).im) ^ 2))) +
    Real.log (1 / Δ) - Real.pi * (1 - Δ)

/-- **Genuine Raw-Mathlib Adaptive Invariance on `riemannZeta` Zeros (`optimal-lambda closure` Thm. 2(1)):**
Under `RiemannHypothesis`, for any `T > 2π`, nontrivial zero `ρ₀`, finite set `s` of other
nontrivial zeros of `riemannZeta`, `Δ > 0`, and `k : ℝ`:
`Δ^{2k} * C_s(Δ)^k * exp(2k * H_s^{(Δ)}(1 - Δ)) = C_s(1)^k * exp(2π k (Δ - 1))`. -/
theorem adaptive_invariance_zeta_zeros (hRH : RiemannHypothesis) {T Δ k : ℝ}
    (hT_pi : 2 * Real.pi < T) (hΔ : 0 < Δ)
    {ρ₀ : ℂ} (hnt₀ : Zeta23.IsNontrivialZero ρ₀)
    (s : Finset Zeta23.zetaZeroConfig.carrier) (hs : ∀ ρ ∈ s, (ρ : ℂ) ≠ ρ₀) :
    Δ ^ (2 * k) * (zetaAdaptiveC T ρ₀ s Δ) ^ k * Real.exp (2 * k * zetaAdaptiveH T ρ₀ s Δ) =
      (zetaAdaptiveC T ρ₀ s 1) ^ k * Real.exp (2 * Real.pi * k * (Δ - 1)) := by
  have hterm : ∀ ρ ∈ s,
      (Zeta23.zeroMult (ρ : ℂ) : ℝ) * Real.log (1 + Δ ^ 2 / (unfoldedGap T ρ₀.im (ρ : ℂ).im) ^ 2) +
      (Zeta23.zeroMult (ρ : ℂ) : ℝ) * Real.log ((1 + (unfoldedGap T ρ₀.im (ρ : ℂ).im) ^ 2) /
        (Δ ^ 2 + (unfoldedGap T ρ₀.im (ρ : ℂ).im) ^ 2)) =
      (Zeta23.zeroMult (ρ : ℂ) : ℝ) * Real.log (1 + 1 / (unfoldedGap T ρ₀.im (ρ : ℂ).im) ^ 2) := fun ρ hρ => by
    set u := unfoldedGap T ρ₀.im (ρ : ℂ).im
    have hu := unfoldedGap_ne_zero_of_ne_RH hRH hT_pi hnt₀ (hs ρ hρ)
    have hu2 : 0 < u ^ 2 := sq_pos_of_ne_zero hu
    have hpos1 : 0 < 1 + Δ ^ 2 / u ^ 2 := by positivity
    have hpos2 : 0 < (1 + u ^ 2) / (Δ ^ 2 + u ^ 2) := by positivity
    rw [← mul_add, ← Real.log_mul hpos1.ne' hpos2.ne']
    congr 2
    have hden : Δ ^ 2 + u ^ 2 ≠ 0 := by positivity
    have hu_ne : u ≠ 0 := hu
    field_simp [hu_ne, hden]
    ring
  have hlog_eq :
      2 * k * Real.log Δ +
        k * (∑ ρ ∈ s, (Zeta23.zeroMult (ρ : ℂ) : ℝ) *
          Real.log (1 + Δ ^ 2 / (unfoldedGap T ρ₀.im (ρ : ℂ).im) ^ 2)) +
        2 * k * zetaAdaptiveH T ρ₀ s Δ =
      k * (∑ ρ ∈ s, (Zeta23.zeroMult (ρ : ℂ) : ℝ) *
          Real.log (1 + 1 / (unfoldedGap T ρ₀.im (ρ : ℂ).im) ^ 2)) +
        2 * Real.pi * k * (Δ - 1) := by
    unfold zetaAdaptiveH
    have hsum : (∑ ρ ∈ s, (Zeta23.zeroMult (ρ : ℂ) : ℝ) *
          Real.log (1 + Δ ^ 2 / (unfoldedGap T ρ₀.im (ρ : ℂ).im) ^ 2)) +
        (∑ ρ ∈ s, (Zeta23.zeroMult (ρ : ℂ) : ℝ) *
          Real.log ((1 + (unfoldedGap T ρ₀.im (ρ : ℂ).im) ^ 2) /
            (Δ ^ 2 + (unfoldedGap T ρ₀.im (ρ : ℂ).im) ^ 2))) =
        ∑ ρ ∈ s, (Zeta23.zeroMult (ρ : ℂ) : ℝ) *
          Real.log (1 + 1 / (unfoldedGap T ρ₀.im (ρ : ℂ).im) ^ 2) := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl hterm
    have hlog_inv : Real.log (1 / Δ) = -Real.log Δ := by rw [one_div, Real.log_inv]
    rw [hlog_inv, ← hsum]; ring
  have hpos_C : ∀ δ : ℝ, 0 < δ → 0 < zetaAdaptiveC T ρ₀ s δ := fun δ _ =>
    Finset.prod_pos fun ρ _ => pow_pos (by positivity) _
  have hlog_C : ∀ δ : ℝ, 0 < δ →
      Real.log (zetaAdaptiveC T ρ₀ s δ) =
        ∑ ρ ∈ s, (Zeta23.zeroMult (ρ : ℂ) : ℝ) *
          Real.log (1 + δ ^ 2 / (unfoldedGap T ρ₀.im (ρ : ℂ).im) ^ 2) := fun δ _ => by
    unfold zetaAdaptiveC
    rw [Real.log_prod (f := fun ρ : Zeta23.zetaZeroConfig.carrier =>
        (1 + δ ^ 2 / (unfoldedGap T ρ₀.im (ρ : ℂ).im) ^ 2) ^ (Zeta23.zeroMult (ρ : ℂ)))
      fun ρ _ => (pow_pos (by positivity : 0 < 1 + δ ^ 2 / (unfoldedGap T ρ₀.im (ρ : ℂ).im) ^ 2) _).ne']
    exact Finset.sum_congr rfl fun ρ _ => Real.log_pow _ _
  have hlog_C1 : Real.log (zetaAdaptiveC T ρ₀ s 1) =
      ∑ ρ ∈ s, (Zeta23.zeroMult (ρ : ℂ) : ℝ) *
        Real.log (1 + 1 / (unfoldedGap T ρ₀.im (ρ : ℂ).im) ^ 2) := by
    simpa [one_pow] using hlog_C 1 one_pos
  have hexp := congrArg Real.exp hlog_eq
  rw [← hlog_C Δ hΔ, ← hlog_C1] at hexp
  rw [Real.exp_add, Real.exp_add, Real.exp_add] at hexp
  rw [show Real.exp (2 * k * Real.log Δ) = Δ ^ (2 * k) by rw [Real.rpow_def_of_pos hΔ, mul_comm],
    show Real.exp (k * Real.log (zetaAdaptiveC T ρ₀ s Δ)) = (zetaAdaptiveC T ρ₀ s Δ) ^ k by
      rw [Real.rpow_def_of_pos (hpos_C Δ hΔ), mul_comm],
    show Real.exp (k * Real.log (zetaAdaptiveC T ρ₀ s 1)) = (zetaAdaptiveC T ρ₀ s 1) ^ k by
      rw [Real.rpow_def_of_pos (hpos_C 1 one_pos), mul_comm]] at hexp
  exact hexp

/-! ## 7. Concrete Non-Vacuity Witness -/

/-- Concrete non-vacuity witness for `ShiftDominationAndDefs`:
all-`b ≥ 0` `B_2` and `B_2^{(r)}` shift domination at `T = 1000`, `C₀ = 2`, `r = 1`,
plus `B_{2q}` polynomial shift domination at `q = 3/4, C₀ = 2`. -/
example (hRH : RiemannHypothesis) :
    (B_2 1000 2 ⊆ B_2_peeled 1000 1 2) ∧
    HasPolyShiftDom 1000 (B_2 1000 2) 2 ((3 / 2 : ℝ) * Real.log 2) 1 ∧
    HasPolyShiftDom 1000 (B_2_peeled 1000 1 2) 2 ((3 / 2 : ℝ) * Real.log 2) 2 ∧
    HasPolyShiftDom 1000 (B_2q 1000 (3 / 4) 2) (3 / 2) ((3 ^ (3 / 4 : ℝ) / (3 / 2 : ℝ)) * 2) 1 := by
  refine ⟨B_2_subset_B_2_peeled (by norm_num) 1,
    hasPolyShiftDom_B2 hRH (T := 1000) (C₀ := 2) le_rfl le_rfl, ?_, ?_⟩
  · intro b ρ₀ hb hsum hmem hγ
    have h := hasPolyShiftDom_B2_peeled hRH (T := 1000) (C₀ := 2) (r := 1) le_rfl le_rfl hb hsum hmem hγ
    have h11 : ((1 : ℕ) : ℝ) + 1 = 2 := by norm_num
    rw [h11] at h
    exact h
  · intro b ρ₀ hb hsum hmem hγ
    have h := hasPolyShiftDom_B2q hRH (T := 1000) (q := 3 / 4) (C₀ := 2) le_rfl
      (by norm_num) (by norm_num) (by norm_num) hb hsum hmem hγ
    have h32 : (2 : ℝ) * (3 / 4 : ℝ) = 3 / 2 := by norm_num
    rw [h32] at h
    exact h

end

end MultiscaleBulk.OptB2Closure
