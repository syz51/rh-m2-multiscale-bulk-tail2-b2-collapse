/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Complex.ExponentialBounds
import MultiscaleBulk.Obstructions.SpreadClumpIntegral

set_option autoImplicit false

/-!
# Spread-Clump Extremal Configuration & Sharp Exponent `2` (`OptLambdaHarper` Thm. 1(4))

Pure-Mathlib (`Bucket B = 0`, explicit finite-sum configuration) formalization of Paper B2-5
Theorem 2(1) (`OptLambdaHarper` Thm. 1(4), Wave 38C `775` Thm. 3), building on `SpreadClumpIntegral`:

1. Explicit `M`-point symmetric spread-clump in `±[u₀, 2 u₀]` (`u₀ = √M`):
   - `spreadClump_C1_le_exp_one`: `C_*(1) ≤ exp 1` for all `M ≥ 1` (`B₂(e)` membership);
   - `spreadClump_H_div_b_le_psiMax_sqrt`: `sup_{b > 0} H_cl(b) / b ≤ ψ_max √M` (`B_L` membership);
   - `spreadClump_C1_and_H_bounds`: combined bundle of both bounds;
2. `spreadClump_deltaW0_asymptotics`: exact finite-sum Hadamard log-amplitude
   `ΔW(0) = M log M - (4 log 2) M + O(√M log M)` (`M ≥ 2`);
3. `spreadClump_embedded_Jminus1_lower_bound`: embedded ensemble lower bound
   `log(J_{-1}^L / T) ≥ c * C₁² * log C₁` (`c = 1 / (16 ψ_max²)`), pinning the sharp RH-only
   exponent `2` and the `O(T)` `B₂` barrier.
-/

namespace MultiscaleBulk.Obstructions

open scoped BigOperators
open MeasureTheory Set MultiscaleBulk.OptAux

/-- Positive-side moved spread-clump coordinate `u_j^{new} = √M · (1 + (j + 1) / M) ∈ (√M, 2 √M]`. -/
noncomputable def spreadNewPos (M j : ℕ) : ℝ :=
  Real.sqrt (M : ℝ) * (1 + ((j + 1 : ℕ) : ℝ) / (M : ℝ))

/-- Positive-side original lattice coordinate `u_j^{old} = √M + (j + 1) ∈ (√M, √M + M]`. -/
noncomputable def spreadOldPos (M j : ℕ) : ℝ :=
  Real.sqrt (M : ℝ) + ((j + 1 : ℕ) : ℝ)

/-- Symmetric `2 M`-point spread-clump local repulsion product
`C_*(1) = ∏_{j=0}^{M-1} (1 + (u_j^{new})^{-2})²`. -/
noncomputable def spreadClumpC1 (M : ℕ) : ℝ :=
  ∏ j ∈ Finset.range M, (1 + 1 / (spreadNewPos M j) ^ 2) ^ 2

/-- Symmetric `2 M`-point spread-clump shift functional
`H_cl(b) = ∑_{j=0}^{M-1} log(1 + b² / (u_j^{new})²)`. -/
noncomputable def spreadClumpH (M : ℕ) (b : ℝ) : ℝ :=
  ∑ j ∈ Finset.range M, Real.log (1 + b ^ 2 / (spreadNewPos M j) ^ 2)

/-- Symmetric `2 M`-point spread-clump Hadamard log-amplitude at `u = 0`:
`ΔW(0) = ∑_{j=0}^{M-1} log((1 + (u_j^{old})²) / (1 + (u_j^{new})²))`. -/
noncomputable def spreadClumpDeltaW0 (M : ℕ) : ℝ :=
  ∑ j ∈ Finset.range M, Real.log ((1 + (spreadOldPos M j) ^ 2) / (1 + (spreadNewPos M j) ^ 2))

/-- **Spread-Clump `B₂(e)` Bound:** `C_*(1) ≤ exp 1` for every `M ≥ 1`. -/
theorem spreadClump_C1_le_exp_one {M : ℕ} (hM : 0 < M) :
    spreadClumpC1 M ≤ Real.exp 1 := by
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hsrM_sq : (Real.sqrt (M : ℝ)) ^ 2 = (M : ℝ) := Real.sq_sqrt hMpos.le
  have hC1_pos : 0 < spreadClumpC1 M := Finset.prod_pos fun j _ => by positivity
  rw [← Real.log_le_iff_le_exp hC1_pos]
  unfold spreadClumpC1
  rw [Real.log_prod fun j _ => by positivity]
  have hterm : ∀ j ∈ Finset.range M,
      Real.log ((1 + 1 / (spreadNewPos M j) ^ 2) ^ 2) ≤
        2 * ((1 / (M : ℝ)) * (1 + ((j + 1 : ℕ) : ℝ) / (M : ℝ)) ^ (-2 : ℤ)) := by
    intro j _
    rw [Real.log_pow]
    have hlog := Real.log_le_sub_one_of_pos (show 0 < 1 + 1 / (spreadNewPos M j) ^ 2 by positivity)
    have hrew : 1 / (spreadNewPos M j) ^ 2 =
        (1 / (M : ℝ)) * (1 + ((j + 1 : ℕ) : ℝ) / (M : ℝ)) ^ (-2 : ℤ) := by
      unfold spreadNewPos
      rw [mul_pow, hsrM_sq, zpow_neg, zpow_two, one_div, one_div, mul_inv]; ring
    have h2eq : ((2 : ℕ) : ℝ) = 2 := by norm_num
    rw [h2eq]; linarith
  have hsum1 := Finset.sum_le_sum hterm
  rw [← Finset.mul_sum, ← Finset.mul_sum] at hsum1
  have hriem : (1 / (M : ℝ)) * ∑ j ∈ Finset.range M,
      (1 + ((j + 1 : ℕ) : ℝ) / (M : ℝ)) ^ (-2 : ℤ) ≤
      ∫ t in (1 : ℝ)..2, t ^ (-2 : ℤ) := by
    refine right_riemann_sum_le_integral_Icc_1_2 hM ?_ ?_
    · intro a ha b hb hab
      dsimp only
      have ha0 : 0 < a := by linarith [ha.1]
      have hb0 : 0 < b := by linarith [hb.1]
      rw [zpow_neg, zpow_neg, zpow_two, zpow_two]
      exact inv_anti₀ (mul_pos ha0 ha0) (by nlinarith)
    · refine ContinuousOn.zpow₀ continuousOn_id (-2) fun t ht => Or.inl ?_
      change t ≠ 0; linarith [ht.1]
  have hint : ∫ t in (1 : ℝ)..2, t ^ (-2 : ℤ) = 1 / 2 := by
    have hderiv : ∀ t ∈ uIcc (1 : ℝ) 2, HasDerivAt (fun s : ℝ => -s⁻¹) (t ^ (-2 : ℤ)) t := by
      intro t ht
      rw [uIcc_of_le (by norm_num : (1 : ℝ) ≤ 2)] at ht
      have ht0 : t ≠ 0 := (by linarith [ht.1] : 0 < t).ne'
      convert (hasDerivAt_inv ht0).neg using 1
      rw [zpow_neg, zpow_two]; ring
    have hcont : ContinuousOn (fun t : ℝ => t ^ (-2 : ℤ)) (uIcc 1 2) := by
      rw [uIcc_of_le (by norm_num : (1 : ℝ) ≤ 2)]
      refine ContinuousOn.zpow₀ continuousOn_id (-2) fun t ht => Or.inl ?_
      change t ≠ 0; linarith [ht.1]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
    norm_num
  linarith

/-- **Spread-Clump `B_L` Bound:** `H_cl(b) / b ≤ ψ_max * √M` for all `M ≥ 1` and `b > 0`. -/
theorem spreadClump_H_div_b_le_psiMax_sqrt {M : ℕ} (hM : 0 < M) {b : ℝ} (hb : 0 < b) :
    spreadClumpH M b / b ≤ psiMaxSpread * Real.sqrt (M : ℝ) := by
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hsrM_pos : 0 < Real.sqrt (M : ℝ) := Real.sqrt_pos.mpr hMpos
  have hsrM_sq : (Real.sqrt (M : ℝ)) ^ 2 = (M : ℝ) := Real.sq_sqrt hMpos.le
  set c : ℝ := b / Real.sqrt (M : ℝ)
  have hc : 0 < c := div_pos hb hsrM_pos
  have hrew : ∀ j : ℕ, b ^ 2 / (spreadNewPos M j) ^ 2 =
      c ^ 2 / (1 + ((j + 1 : ℕ) : ℝ) / (M : ℝ)) ^ 2 := by
    intro j; unfold spreadNewPos; dsimp [c]
    rw [mul_pow, div_pow]; field_simp [hsrM_pos.ne']
  unfold spreadClumpH
  simp_rw [hrew]
  have hriem : (1 / (M : ℝ)) * ∑ j ∈ Finset.range M,
      Real.log (1 + c ^ 2 / (1 + ((j + 1 : ℕ) : ℝ) / (M : ℝ)) ^ 2) ≤
      ∫ t in (1 : ℝ)..2, Real.log (1 + c ^ 2 / t ^ 2) := by
    refine right_riemann_sum_le_integral_Icc_1_2
      (f := fun t => Real.log (1 + c ^ 2 / t ^ 2)) hM ?_ ?_
    · intro x hx y hy hxy
      dsimp only
      have hx0 : 0 < x := by linarith [hx.1]
      have hy0 : 0 < y := by linarith [hy.1]
      apply Real.log_le_log (by positivity)
      have hsq : x ^ 2 ≤ y ^ 2 := by nlinarith
      have := div_le_div_of_nonneg_left (sq_nonneg c) (sq_pos_of_pos hx0) hsq
      linarith
    · refine ContinuousOn.log ?_ fun t ht => ?_
      · exact continuousOn_const.add (continuousOn_const.div (continuousOn_id.pow 2)
          fun t ht => (sq_pos_of_pos (by linarith [ht.1] : 0 < t)).ne')
      · have : 0 < t := by linarith [ht.1]
        positivity
  have hpsi : (1 / c) * ∫ t in (1 : ℝ)..2, Real.log (1 + c ^ 2 / t ^ 2) = psiSpread c :=
    intervalIntegral_psiSpread_eq hc
  have hmax : psiSpread c ≤ psiMaxSpread := psiSpread_unique_global_max.1 c hc
  set S_val : ℝ := ∑ j ∈ Finset.range M,
    Real.log (1 + c ^ 2 / (1 + ((j + 1 : ℕ) : ℝ) / (M : ℝ)) ^ 2)
  have hcoeff : Real.sqrt (M : ℝ) * ((1 / c) * (1 / (M : ℝ))) = 1 / b := by
    dsimp [c]
    have h1 : (1 : ℝ) / (b / Real.sqrt (M : ℝ)) = Real.sqrt (M : ℝ) / b := by
      rw [one_div, inv_div]
    rw [h1]
    calc Real.sqrt (M : ℝ) * (Real.sqrt (M : ℝ) / b * (1 / (M : ℝ)))
        = ((Real.sqrt (M : ℝ)) ^ 2 / (M : ℝ)) * (1 / b) := by ring
      _ = ((M : ℝ) / (M : ℝ)) * (1 / b) := by rw [hsrM_sq]
      _ = 1 * (1 / b) := by rw [div_self hMpos.ne']
      _ = 1 / b := one_mul _
  have hscale : S_val / b = Real.sqrt (M : ℝ) * ((1 / c) * ((1 / (M : ℝ)) * S_val)) := by
    calc S_val / b = (1 / b) * S_val := by ring
      _ = (Real.sqrt (M : ℝ) * ((1 / c) * (1 / (M : ℝ)))) * S_val := by rw [hcoeff]
      _ = Real.sqrt (M : ℝ) * ((1 / c) * ((1 / (M : ℝ)) * S_val)) := by ring
  change S_val / b ≤ psiMaxSpread * Real.sqrt (M : ℝ)
  rw [hscale]
  have h1 := mul_le_mul_of_nonneg_left hriem (div_pos zero_lt_one hc).le
  rw [hpsi] at h1
  have h2 := mul_le_mul_of_nonneg_left (le_trans h1 hmax) hsrM_pos.le
  rw [mul_comm (Real.sqrt (M : ℝ)) psiMaxSpread] at h2
  exact h2

/-- **Theorem 2C (Combined Spread-Clump `B₂(e)` & `B_L(e, ψ_max √M)` Membership):** -/
theorem spreadClump_C1_and_H_bounds {M : ℕ} (hM : 0 < M) :
    spreadClumpC1 M ≤ Real.exp 1
    ∧ ∀ b : ℝ, 0 < b → spreadClumpH M b / b ≤ psiMaxSpread * Real.sqrt (M : ℝ) :=
  ⟨spreadClump_C1_le_exp_one hM, fun _ hb => spreadClump_H_div_b_le_psiMax_sqrt hM hb⟩

/-- **Theorem 2D (Exact `ΔW(0)` Asymptotics `M log M - (4 log 2) M + O(√M log M)`):**
For every `M ≥ 2`:
`M log M - (4 log 2) M - 3 ≤ ΔW(0) ≤ M log M - (4 log 2) M + 8 √M log M + 4`. -/
theorem spreadClump_deltaW0_asymptotics {M : ℕ} (hM : 2 ≤ M) :
    (M : ℝ) * Real.log (M : ℝ) - (4 * Real.log 2) * (M : ℝ) - 3 ≤ spreadClumpDeltaW0 M
    ∧ spreadClumpDeltaW0 M ≤
      (M : ℝ) * Real.log (M : ℝ) - (4 * Real.log 2) * (M : ℝ) +
        8 * Real.sqrt (M : ℝ) * Real.log (M : ℝ) + 4 := by
  have hMpos_nat : 0 < M := by omega
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hMpos_nat
  have hMge2 : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hsrM_pos : 0 < Real.sqrt (M : ℝ) := Real.sqrt_pos.mpr hMpos
  have hsrM_sq : (Real.sqrt (M : ℝ)) ^ 2 = (M : ℝ) := Real.sq_sqrt hMpos.le
  have hlogM_pos : 0 < Real.log (M : ℝ) := Real.log_pos (by linarith)
  have hlog2_le1 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num); linarith
  have hnat := sum_log_nat_bounds hMpos_nat
  have hdiv := sum_log_one_add_div_bounds hMpos_nat
  have hsplit : spreadClumpDeltaW0 M =
      (∑ j ∈ Finset.range M, Real.log (1 + (spreadOldPos M j) ^ 2)) -
      (∑ j ∈ Finset.range M, Real.log (1 + (spreadNewPos M j) ^ 2)) := by
    unfold spreadClumpDeltaW0
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => Real.log_div (by positivity) (by positivity)
  rw [hsplit]
  have hden_lo : (M : ℝ) * Real.log (M : ℝ) + 2 * ((M : ℝ) * (2 * Real.log 2 - 1)) ≤
      ∑ j ∈ Finset.range M, Real.log (1 + (spreadNewPos M j) ^ 2) := by
    have h1 : ∀ j ∈ Finset.range M,
        Real.log (M : ℝ) + 2 * Real.log (1 + ((j + 1 : ℕ) : ℝ) / (M : ℝ)) ≤
          Real.log (1 + (spreadNewPos M j) ^ 2) := by
      intro j _
      have ht_pos : 0 < 1 + ((j + 1 : ℕ) : ℝ) / (M : ℝ) := by positivity
      have heq : (spreadNewPos M j) ^ 2 = (M : ℝ) * (1 + ((j + 1 : ℕ) : ℝ) / (M : ℝ)) ^ 2 := by
        unfold spreadNewPos; rw [mul_pow, hsrM_sq]
      rw [show (2 : ℝ) * Real.log (1 + ((j + 1 : ℕ) : ℝ) / (M : ℝ)) =
          ((2 : ℕ) : ℝ) * Real.log (1 + ((j + 1 : ℕ) : ℝ) / (M : ℝ)) by norm_num,
        ← Real.log_pow, ← Real.log_mul hMpos.ne' (pow_pos ht_pos 2).ne', ← heq]
      exact Real.log_le_log (by rw [heq]; positivity) (by linarith)
    have hs := Finset.sum_le_sum h1
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      ← Finset.mul_sum] at hs
    linarith [hdiv.1]
  have hden_hi : ∑ j ∈ Finset.range M, Real.log (1 + (spreadNewPos M j) ^ 2) ≤
      (M : ℝ) * Real.log (M : ℝ) + 2 * ((M : ℝ) * (2 * Real.log 2 - 1) + Real.log 2) + 1 := by
    have h1 : ∀ j ∈ Finset.range M,
        Real.log (1 + (spreadNewPos M j) ^ 2) ≤
          Real.log (M : ℝ) + 2 * Real.log (1 + ((j + 1 : ℕ) : ℝ) / (M : ℝ)) + 1 / (M : ℝ) := by
      intro j _
      have ht_ge1 : 1 ≤ 1 + ((j + 1 : ℕ) : ℝ) / (M : ℝ) := by linarith [div_nonneg (Nat.cast_nonneg (j + 1)) hMpos.le]
      have ht_pos : 0 < 1 + ((j + 1 : ℕ) : ℝ) / (M : ℝ) := by linarith
      have heq : (spreadNewPos M j) ^ 2 = (M : ℝ) * (1 + ((j + 1 : ℕ) : ℝ) / (M : ℝ)) ^ 2 := by
        unfold spreadNewPos; rw [mul_pow, hsrM_sq]
      have hratio : 1 + (spreadNewPos M j) ^ 2 =
          (spreadNewPos M j) ^ 2 * (1 + 1 / (spreadNewPos M j) ^ 2) := by
        have hne : (spreadNewPos M j) ^ 2 ≠ 0 := by rw [heq]; positivity
        rw [mul_add, mul_one, mul_one_div_cancel hne, add_comm]
      rw [hratio, Real.log_mul (by rw [heq]; positivity) (by positivity), heq,
        Real.log_mul hMpos.ne' (pow_pos ht_pos 2).ne', Real.log_pow]
      have hrem : Real.log (1 + 1 / ((M : ℝ) * (1 + ((j + 1 : ℕ) : ℝ) / (M : ℝ)) ^ 2)) ≤ 1 / (M : ℝ) := by
        have hle1 := Real.log_le_sub_one_of_pos
          (show 0 < 1 + 1 / ((M : ℝ) * (1 + ((j + 1 : ℕ) : ℝ) / (M : ℝ)) ^ 2) by positivity)
        have hsq1 : 1 ≤ (1 + ((j + 1 : ℕ) : ℝ) / (M : ℝ)) ^ 2 := by nlinarith
        have hle2 : 1 / ((M : ℝ) * (1 + ((j + 1 : ℕ) : ℝ) / (M : ℝ)) ^ 2) ≤ 1 / (M : ℝ) :=
          one_div_le_one_div_of_le hMpos (by nlinarith)
        linarith
      have h2eq : ((2 : ℕ) : ℝ) = 2 := by norm_num
      rw [h2eq]; linarith
    have hs := Finset.sum_le_sum h1
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul, nsmul_eq_mul, ← Finset.mul_sum,
      mul_one_div_cancel hMpos.ne'] at hs
    linarith [hdiv.2]
  have hnum_lo : 2 * ((M : ℝ) * Real.log (M : ℝ) - (M : ℝ) + 1) ≤
      ∑ j ∈ Finset.range M, Real.log (1 + (spreadOldPos M j) ^ 2) := by
    have h1 : ∀ j ∈ Finset.range M,
        2 * Real.log ((j + 1 : ℕ) : ℝ) ≤ Real.log (1 + (spreadOldPos M j) ^ 2) := by
      intro j _
      have hj_pos : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos j)
      rw [show (2 : ℝ) * Real.log ((j + 1 : ℕ) : ℝ) = ((2 : ℕ) : ℝ) * Real.log ((j + 1 : ℕ) : ℝ) by norm_num,
        ← Real.log_pow]
      apply Real.log_le_log (pow_pos hj_pos 2)
      unfold spreadOldPos; nlinarith [hsrM_pos]
    have hs := Finset.sum_le_sum h1
    rw [← Finset.mul_sum] at hs
    linarith [hnat.1]
  have hnum_hi : ∑ j ∈ Finset.range M, Real.log (1 + (spreadOldPos M j) ^ 2) ≤
      2 * ((M : ℝ) * Real.log (M : ℝ) - (M : ℝ) + 1 + Real.log (M : ℝ)) +
        2 * Real.sqrt (M : ℝ) * (1 + Real.log (M : ℝ)) + 1 := by
    have hharm : ∑ j ∈ Finset.range M, (1 : ℝ) / ((j + 1 : ℕ) : ℝ) ≤ 1 + Real.log (M : ℝ) := by
      have h1 : ∑ j ∈ Finset.range M, (1 : ℝ) / ((j + 1 : ℕ) : ℝ) =
          1 + ∑ j ∈ Finset.range (M - 1), (1 : ℝ) / ((j + 2 : ℕ) : ℝ) := by
        obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hMpos_nat.ne'
        rw [Finset.sum_range_succ']
        simp only [zero_add, Nat.cast_one, div_one]
        rw [add_comm]; rfl
      rw [h1]
      have hstep : ∀ j ∈ Finset.range (M - 1),
          (1 : ℝ) / ((j + 2 : ℕ) : ℝ) ≤ ∫ t in ((j + 1 : ℕ) : ℝ)..((j + 2 : ℕ) : ℝ), t⁻¹ := by
        intro j _
        have hle : ((j + 1 : ℕ) : ℝ) ≤ ((j + 2 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ (j + 1)
        have hcont : ContinuousOn (fun t : ℝ => t⁻¹) (uIcc ((j + 1 : ℕ) : ℝ) ((j + 2 : ℕ) : ℝ)) := by
          rw [uIcc_of_le hle]
          exact continuousOn_inv₀.mono fun t ht => (by linarith [ht.1, (Nat.cast_pos.mpr (Nat.succ_pos j) : (0 : ℝ) < (j + 1 : ℕ))] : 0 < t).ne'
        have hm := intervalIntegral.integral_mono_on hle (intervalIntegrable_const (μ := volume))
          hcont.intervalIntegrable
          fun t ht => inv_anti₀ (by linarith [ht.1, (Nat.cast_pos.mpr (Nat.succ_pos j) : (0 : ℝ) < (j + 1 : ℕ))]) ht.2
        rw [intervalIntegral.integral_const, smul_eq_mul] at hm
        have hlen : ((j + 2 : ℕ) : ℝ) - ((j + 1 : ℕ) : ℝ) = 1 := by push_cast; ring
        rw [hlen, one_mul] at hm
        rw [one_div]; exact hm
      have hsum := Finset.sum_le_sum hstep
      have htele : ∑ j ∈ Finset.range (M - 1), ∫ t in ((j + 1 : ℕ) : ℝ)..((j + 2 : ℕ) : ℝ), t⁻¹ =
          ∫ t in (1 : ℝ)..(M : ℝ), t⁻¹ := by
        rw [intervalIntegral.sum_integral_adjacent_intervals (μ := volume) fun j _ => ?_]
        · have hM1 : ((M - 1 + 1 : ℕ) : ℝ) = (M : ℝ) := by
            have : M - 1 + 1 = M := Nat.sub_add_cancel hMpos_nat; exact_mod_cast this
          simp [hM1]
        · have hle : ((j + 1 : ℕ) : ℝ) ≤ ((j + 2 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ (j + 1)
          exact (continuousOn_inv₀.mono (by
            rw [uIcc_of_le hle]
            exact fun t ht => (by linarith [ht.1, (Nat.cast_pos.mpr (Nat.succ_pos j) : (0 : ℝ) < (j + 1 : ℕ))] : 0 < t).ne')).intervalIntegrable
      rw [htele, integral_inv_of_pos zero_lt_one hMpos, div_one] at hsum
      linarith
    have hpt : ∀ j ∈ Finset.range M,
        Real.log (1 + (spreadOldPos M j) ^ 2) ≤
          2 * Real.log ((j + 1 : ℕ) : ℝ) +
            2 * Real.sqrt (M : ℝ) * (1 / ((j + 1 : ℕ) : ℝ)) + 1 / (M : ℝ) := by
      intro j _
      have hj_pos : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos j)
      have hold_ge : Real.sqrt (M : ℝ) ≤ spreadOldPos M j := by unfold spreadOldPos; linarith
      have hold_sq_ge : (M : ℝ) ≤ (spreadOldPos M j) ^ 2 := by
        rw [← hsrM_sq]; nlinarith [hsrM_pos]
      have hratio : 1 + (spreadOldPos M j) ^ 2 =
          (spreadOldPos M j) ^ 2 * (1 + 1 / (spreadOldPos M j) ^ 2) := by
        have hne : (spreadOldPos M j) ^ 2 ≠ 0 := by linarith
        rw [mul_add, mul_one, mul_one_div_cancel hne, add_comm]
      rw [hratio, Real.log_mul (by linarith) (by positivity), Real.log_pow]
      have hrem : Real.log (1 + 1 / (spreadOldPos M j) ^ 2) ≤ 1 / (M : ℝ) := by
        have h1 := Real.log_le_sub_one_of_pos (show 0 < 1 + 1 / (spreadOldPos M j) ^ 2 by positivity)
        have h2 : 1 / (spreadOldPos M j) ^ 2 ≤ 1 / (M : ℝ) := one_div_le_one_div_of_le hMpos hold_sq_ge
        linarith
      have hlog_old : Real.log (spreadOldPos M j) ≤
          Real.log ((j + 1 : ℕ) : ℝ) + Real.sqrt (M : ℝ) * (1 / ((j + 1 : ℕ) : ℝ)) := by
        have hsp : spreadOldPos M j =
            ((j + 1 : ℕ) : ℝ) * (1 + Real.sqrt (M : ℝ) / ((j + 1 : ℕ) : ℝ)) := by
          unfold spreadOldPos; field_simp [hj_pos.ne']; ring
        rw [hsp, Real.log_mul hj_pos.ne' (by positivity)]
        have hlog1 := Real.log_le_sub_one_of_pos
          (show 0 < 1 + Real.sqrt (M : ℝ) / ((j + 1 : ℕ) : ℝ) by positivity)
        have hdiv_eq : Real.sqrt (M : ℝ) / ((j + 1 : ℕ) : ℝ) =
            Real.sqrt (M : ℝ) * (1 / ((j + 1 : ℕ) : ℝ)) := by ring
        linarith
      have h2eq : ((2 : ℕ) : ℝ) = 2 := by norm_num
      rw [h2eq]; linarith
    have hs := Finset.sum_le_sum hpt
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one_div_cancel hMpos.ne'] at hs
    have hmul_harm := mul_le_mul_of_nonneg_left hharm (by positivity : 0 ≤ 2 * Real.sqrt (M : ℝ))
    linarith [hnat.2]
  constructor
  · linarith
  · have hsrM_ge1 : 1 ≤ Real.sqrt (M : ℝ) := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith)
    have hlogM_ge : (1 / 2 : ℝ) ≤ Real.log (M : ℝ) := by
      have h1 : Real.exp (1 / 2 : ℝ) ≤ 2 := by
        have h := Real.exp_one_lt_d9
        have hsq : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by
          rw [← Real.exp_nat_mul]; norm_num
        nlinarith [Real.exp_pos (1 / 2 : ℝ)]
      have h2 : Real.log (Real.exp (1 / 2 : ℝ)) ≤ Real.log (M : ℝ) :=
        Real.log_le_log (Real.exp_pos _) (le_trans h1 hMge2)
      rwa [Real.log_exp] at h2
    have hlogM_le_sr : 2 * Real.log (M : ℝ) ≤ 2 * Real.sqrt (M : ℝ) * Real.log (M : ℝ) := by nlinarith
    have hsr_le : 2 * Real.sqrt (M : ℝ) ≤ 4 * Real.sqrt (M : ℝ) * Real.log (M : ℝ) := by nlinarith
    linarith [hlogM_le_sr, hsr_le]

/-- **Theorem 2E (Embedded Spread-Clump Lower Bound — Sharp Exponent `2` & `O(T)` `B₂` Barrier):**
Embedding fraction `p = exp(-(1 + ε) ΔW_max)` of spread-clump blocks with `M = ⌊(C₁ / ψ_max)²⌋`
into a `B_L(e, C₁)` ensemble forces `log(J_{-1}^L / T) ≥ (1 / (16 ψ_max²)) C₁² log C₁`,
pinning the sharp RH-only exponent `2` and the `O(T)` `B₂` barrier! -/
theorem spreadClump_embedded_Jminus1_lower_bound {C₁ ε ΔW_max : ℝ} {M : ℕ}
    (hM : 2 ≤ M) (hC1 : 1 < C₁) (hε0 : 0 < ε) (hε : ε ≤ 1 / 4)
    (hM_lo : (1 / 2 : ℝ) * (C₁ / psiMaxSpread) ^ 2 ≤ (M : ℝ))
    (hM_hi : (M : ℝ) ≤ (C₁ / psiMaxSpread) ^ 2)
    (hWmax : ΔW_max ≤ (6 / 5 : ℝ) * ((M : ℝ) * Real.log (M : ℝ)))
    (hbig : (4 * Real.log 2) * (M : ℝ) + 3 ≤ (1 / 8 : ℝ) * ((M : ℝ) * Real.log (M : ℝ)))
    (hlog_cmp : (1 / 2 : ℝ) * Real.log C₁ ≤ Real.log (M : ℝ)) :
    let log_J1_ratio : ℝ := 2 * spreadClumpDeltaW0 M - (1 + ε) * ΔW_max
    (1 / (16 * psiMaxSpread ^ 2)) * C₁ ^ 2 * Real.log C₁ ≤ log_J1_ratio
    ∧ spreadClumpC1 M ≤ Real.exp 1
    ∧ ∀ b : ℝ, 0 < b → spreadClumpH M b / b ≤ C₁ := by
  dsimp only
  have hMpos_nat : 0 < M := by omega
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hMpos_nat
  have hpsi_pos : 0 < psiMaxSpread := psiSpread_unique_global_max.2.2
  have hcl := spreadClump_C1_and_H_bounds hMpos_nat
  have hW0 := (spreadClump_deltaW0_asymptotics hM).1
  have hW0_ge : (7 / 8 : ℝ) * ((M : ℝ) * Real.log (M : ℝ)) ≤ spreadClumpDeltaW0 M := by linarith
  have h1eps : (1 + ε) * ΔW_max ≤ (3 / 2 : ℝ) * ((M : ℝ) * Real.log (M : ℝ)) := by
    have hlogM_nn : 0 ≤ Real.log (M : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ M))
    have hprod_nn : 0 ≤ (M : ℝ) * Real.log (M : ℝ) := mul_nonneg hMpos.le hlogM_nn
    have h1 := mul_le_mul_of_nonneg_left hWmax (by linarith : 0 ≤ 1 + ε)
    have h2 := mul_le_mul_of_nonneg_right (by linarith : 1 + ε ≤ 5 / 4)
      (by positivity : 0 ≤ (6 / 5 : ℝ) * ((M : ℝ) * Real.log (M : ℝ)))
    linarith
  have hnet : (1 / 4 : ℝ) * ((M : ℝ) * Real.log (M : ℝ)) ≤
      2 * spreadClumpDeltaW0 M - (1 + ε) * ΔW_max := by linarith
  have hC1_bound : (1 / (16 * psiMaxSpread ^ 2)) * C₁ ^ 2 * Real.log C₁ ≤
      (1 / 4 : ℝ) * ((M : ℝ) * Real.log (M : ℝ)) := by
    have hlogC1_pos : 0 < Real.log C₁ := Real.log_pos hC1
    have hprod := mul_le_mul hM_lo hlog_cmp (by positivity) hMpos.le
    have hrew : (1 / 2 : ℝ) * (C₁ / psiMaxSpread) ^ 2 * ((1 / 2 : ℝ) * Real.log C₁) =
        (1 / (4 * psiMaxSpread ^ 2)) * C₁ ^ 2 * Real.log C₁ := by
      rw [div_pow]; ring
    rw [hrew] at hprod
    have h4 := mul_le_mul_of_nonneg_left hprod (show (0 : ℝ) ≤ 1 / 4 by norm_num)
    have h16 : (1 / 4 : ℝ) * ((1 / (4 * psiMaxSpread ^ 2)) * C₁ ^ 2 * Real.log C₁) =
        (1 / (16 * psiMaxSpread ^ 2)) * C₁ ^ 2 * Real.log C₁ := by ring
    linarith
  refine ⟨le_trans hC1_bound hnet, hcl.1, fun b hb => ?_⟩
  have hsr : Real.sqrt (M : ℝ) ≤ C₁ / psiMaxSpread := by
    have h1 : Real.sqrt (M : ℝ) ≤ Real.sqrt ((C₁ / psiMaxSpread) ^ 2) := Real.sqrt_le_sqrt hM_hi
    rwa [Real.sqrt_sq (div_pos (by linarith) hpsi_pos).le] at h1
  have hmul := mul_le_mul_of_nonneg_left hsr hpsi_pos.le
  rw [mul_div_cancel₀ _ hpsi_pos.ne'] at hmul
  exact le_trans (hcl.2 b hb) hmul

/-- Concrete non-vacuity witness for `SpreadClumpExtremal`:
`M = 4` spread-clump `C_*(1) ≤ exp 1` and `H_cl(2) / 2 ≤ ψ_max * √4`. -/
example :
    spreadClumpC1 4 ≤ Real.exp 1
    ∧ spreadClumpH 4 2 / 2 ≤ psiMaxSpread * Real.sqrt (4 : ℝ) :=
  ⟨spreadClump_C1_le_exp_one (by norm_num),
    spreadClump_H_div_b_le_psiMax_sqrt (by norm_num) (by norm_num)⟩

end MultiscaleBulk.Obstructions
