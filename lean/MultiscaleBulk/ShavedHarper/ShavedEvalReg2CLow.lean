/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import MultiscaleBulk.ShavedHarper.ShavedEvalReg2B

/-!
# Shaved Unweighted-Partition Harper — Region-2C-low Evaluator (`ShavedEvalReg2CLow`)

100% pure-Mathlib (`Bucket B = 0`, zero `sorry`, zero custom axioms) Mode-II evaluator for
Region 2C-low (`shLowPrimes j n`), proving exact `(2^n)^2 / 4^n` cancellation via
`sh_eval_reg2_modeII_le`.
-/

set_option autoImplicit false

open scoped BigOperators ArithmeticFunction Classical
open Complex Real Finset
open MultiscaleBulk.Bulk
open MultiscaleBulk.OptLambdaHarper
open HardGapBarrier1
open HardGapBarrier1.HadamardBFH
open HardGapBarrier1.LandauGonek
open HardGapBarrier1.HarperComb
open MicroWindow.SeamC (Z_lam)

namespace MultiscaleBulk.ShavedHarper

noncomputable section

/-! ## 1. Peeling-Cost Bounds for Lower Shells -/

private lemma shPeelCost_low_le {k β_K r A_step : ℝ} {K j n : ℕ}
    (hk : 1 < k) (hβ : 0 < β_K) (hr1 : 1 < r) (hr2 : r ≤ 2) (hA1 : 1 ≤ A_step)
    (hjK : j ≤ K) (hn1 : 1 ≤ n)
    (hPeel_low : 16 * k * A_step / (r - 1) * Real.sqrt β_K ≤ 1) :
    shPeelCost k β_K r A_step K (j - 1) (shLowIdx β_K r K j n) ≤
      (2 : ℝ) ^ (n - 1) / genBeta β_K r K j := by
  have hβj : 0 < genBeta β_K r K j := genBeta_pos hβ hr1 K j
  have hβj_le : genBeta β_K r K j ≤ β_K := genBeta_le_top hβ hr1 K j
  by_cases hne : ((Finset.range (j - 1 + 1)).filter (· ∈ shLowIdx β_K r K j n)).Nonempty
  · set Fset := (Finset.range (j - 1 + 1)).filter (· ∈ shLowIdx β_K r K j n)
    have hcard : (Fset.card : ℝ) ≤ 2 / (r - 1) := by
      set imin := Fset.min' hne
      set imax := Fset.max' hne
      have hmin_mem : imin ∈ shLowIdx β_K r K j n := (Finset.mem_filter.mp (Finset.min'_mem Fset hne)).2
      have hmax_mem : imax ∈ shLowIdx β_K r K j n := (Finset.mem_filter.mp (Finset.max'_mem Fset hne)).2
      have hle_mm : imin ≤ imax := Finset.min'_le Fset imax (Finset.max'_mem Fset hne)
      have hmax_leK : imax ≤ K := (Finset.mem_Icc.mp (Finset.mem_filter.mp hmax_mem).1).2.trans hjK
      have hβmin_gt : genBeta β_K r K j / (2 : ℝ) ^ (n + 1) < genBeta β_K r K imin := (Finset.mem_filter.mp hmin_mem).2.2.1
      have hβmax_le : genBeta β_K r K imax ≤ genBeta β_K r K j / (2 : ℝ) ^ n := (Finset.mem_filter.mp hmax_mem).2.2.2
      have hrat2 : r ^ (imax - imin) ≤ 2 := by
        have h1 : genBeta β_K r K imin = genBeta β_K r K imax * r ^ (-((imax - imin : ℕ) : ℝ)) :=
          genBeta_ratio hr1 hle_mm hmax_leK
        rw [Real.rpow_neg (by linarith), Real.rpow_natCast] at h1
        have h2 : genBeta β_K r K imax ≤ 2 * genBeta β_K r K imin := by
          have : genBeta β_K r K j / (2 : ℝ) ^ n = 2 * (genBeta β_K r K j / (2 : ℝ) ^ (n + 1)) := by
            rw [pow_succ]; field_simp [pow_ne_zero n (by norm_num : (2 : ℝ) ≠ 0)]
          linarith
        have hβmin_pos : 0 < genBeta β_K r K imin := genBeta_pos hβ hr1 K imin
        have h3 : genBeta β_K r K imax = genBeta β_K r K imin * r ^ (imax - imin) := by
          field_simp [pow_ne_zero (imax - imin) (by linarith : r ≠ 0)] at h1; linarith
        nlinarith
      have hdiff_le : ((imax - imin : ℕ) : ℝ) ≤ 1 / (r - 1) := by
        have h1 : 1 + ((imax - imin : ℕ) : ℝ) * (r - 1) ≤ r ^ (imax - imin) := by
          simpa [add_sub_cancel] using one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ r - 1) (imax - imin)
        rw [le_div_iff₀ (by linarith)]; linarith
      have hsub : Fset ⊆ Finset.Icc imin imax := fun i hi =>
        Finset.mem_Icc.mpr ⟨Finset.min'_le Fset i hi, Finset.le_max' Fset i hi⟩
      have hc : Fset.card ≤ imax - imin + 1 := (Finset.card_le_card hsub).trans (by rw [Nat.card_Icc]; omega)
      have h1_le : (1 : ℝ) ≤ 1 / (r - 1) := (one_le_div (by linarith)).mpr (by linarith)
      calc (Fset.card : ℝ) ≤ ((imax - imin : ℕ) : ℝ) + 1 := by exact_mod_cast hc
        _ ≤ 1 / (r - 1) + 1 / (r - 1) := add_le_add hdiff_le h1_le
        _ = 2 / (r - 1) := by ring
    have hterm : ∀ i ∈ Fset, 2 * k * genA β_K r A_step 1 K i ≤
        2 * k * A_step * ((2 : ℝ) ^ (((n : ℝ) + 1) / 2)) * (genBeta β_K r K j) ^ (-(1 / 2 : ℝ)) := by
      intro i hi
      have hlow := (Finset.mem_filter.mp hi).2
      have hi1 : 1 ≤ i := (Finset.mem_Icc.mp (Finset.mem_filter.mp hlow).1).1
      have hβi_gt : genBeta β_K r K j / (2 : ℝ) ^ (n + 1) < genBeta β_K r K i := (Finset.mem_filter.mp hlow).2.2.1
      obtain ⟨i', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
      dsimp only [genA]
      have hpow_le : (genBeta β_K r K (i' + 1)) ^ (-(1 / 2 : ℝ)) ≤
          (2 : ℝ) ^ (((n : ℝ) + 1) / 2) * (genBeta β_K r K j) ^ (-(1 / 2 : ℝ)) := by
        rw [Real.rpow_neg (genBeta_pos hβ hr1 K _).le, Real.rpow_neg hβj.le, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]
        have h1 : Real.sqrt (genBeta β_K r K j / (2 : ℝ) ^ (n + 1)) ≤ Real.sqrt (genBeta β_K r K (i' + 1)) :=
          Real.sqrt_le_sqrt hβi_gt.le
        rw [Real.sqrt_div hβj.le] at h1
        have hsr2 : Real.sqrt ((2 : ℝ) ^ (n + 1)) = (2 : ℝ) ^ (((n : ℝ) + 1) / 2) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (2 : ℝ) (n + 1), ← Real.rpow_mul (by norm_num)]
          congr 1; push_cast; ring
        rw [hsr2] at h1
        have hinv := inv_anti₀ (div_pos (Real.sqrt_pos.mpr hβj) (by positivity)) h1
        rw [inv_div] at hinv; simpa [div_eq_mul_inv, mul_comm] using hinv
      have := mul_le_mul_of_nonneg_left hpow_le (by positivity : 0 ≤ 2 * k * A_step)
      linarith
    have hsr_mul : (genBeta β_K r K j) ^ (-(1 / 2 : ℝ)) = Real.sqrt (genBeta β_K r K j) / genBeta β_K r K j := by
      rw [Real.rpow_neg hβj.le, ← Real.sqrt_eq_rpow]
      have hsq := Real.mul_self_sqrt hβj.le
      field_simp [(Real.sqrt_pos.mpr hβj).ne', hβj.ne']; linarith
    have h2n_le : (2 : ℝ) ^ (((n : ℝ) + 1) / 2) ≤ 4 * (2 : ℝ) ^ (n - 1) := by
      have h1 : ((n : ℝ) + 1) / 2 ≤ ((n - 1 : ℕ) : ℝ) + 2 := by
        have hnR : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by simpa using Nat.cast_sub (R := ℝ) hn1
        have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
        linarith
      calc (2 : ℝ) ^ (((n : ℝ) + 1) / 2) ≤ (2 : ℝ) ^ (((n - 1 : ℕ) : ℝ) + 2) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) h1
        _ = (2 : ℝ) ^ ((n - 1 : ℕ) : ℝ) * (2 : ℝ) ^ (2 : ℝ) := Real.rpow_add (by norm_num) _ _
        _ = 4 * (2 : ℝ) ^ (n - 1) := by rw [Real.rpow_natCast]; norm_num; ring
    unfold shPeelCost
    calc ∑ i ∈ Fset, 2 * k * genA β_K r A_step 1 K i
        ≤ (Fset.card : ℝ) * (2 * k * A_step * (2 : ℝ) ^ (((n : ℝ) + 1) / 2) * (genBeta β_K r K j) ^ (-(1 / 2 : ℝ))) :=
          (Finset.sum_le_sum hterm).trans_eq (by simp)
      _ ≤ (2 / (r - 1)) * (2 * k * A_step * (4 * (2 : ℝ) ^ (n - 1)) * (Real.sqrt (genBeta β_K r K j) / genBeta β_K r K j)) := by
          rw [hsr_mul]
          refine mul_le_mul hcard (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2n_le (by positivity))
            (by positivity)) (by positivity) (by positivity)
      _ = (16 * k * A_step / (r - 1) * Real.sqrt (genBeta β_K r K j)) * ((2 : ℝ) ^ (n - 1) / genBeta β_K r K j) := by ring
      _ ≤ 1 * ((2 : ℝ) ^ (n - 1) / genBeta β_K r K j) :=
          mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hβj_le) (by positivity)).trans hPeel_low)
            (by positivity)
      _ = (2 : ℝ) ^ (n - 1) / genBeta β_K r K j := one_mul _
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    unfold shPeelCost; rw [hne, Finset.sum_empty]; positivity

/-! ## 2. Per-Shell Decay Helper for Region 2C-low -/

private lemma sh_reg2C_low_decay_le {k C₂_grid β_K r A_step lam ε T : ℝ} {K j n q Xf : ℕ}
    (hk : 1 < k) (hC2 : 100 ≤ C₂_grid) (hβ : 0 < β_K) (hβ64 : β_K ≤ 1 / 64)
    (hr1 : 1 < r) (hr2 : r ≤ 2) (hr_eq : r - 1 = 1 / (2 * k * C₂_grid))
    (hA1 : 1 ≤ A_step) (hε_eq : ε = 1 / (4 * k * C₂_grid))
    (hβ_hi : β_K ≤ ε / 16) (hPeel_low : 16 * k * A_step / (r - 1) * Real.sqrt β_K ≤ 1)
    (hj1 : 1 ≤ j) (hjK : j ≤ K) (hn1 : 1 ≤ n)
    (hq_eq : q = shLowQ β_K r ε K j n)
    (hP_pr : ∀ p ∈ shLowPrimes β_K r K T j n, Nat.Prime p)
    (hXf_tr : ∀ m, isSmoothOn (shLowPrimes β_K r K T j n) m → m.primeFactorsList.length ≤ q → m ≤ Xf)
    (hXf2_tr : ∀ m, isSmoothOn (shLowPrimes β_K r K T j n) m → m.primeFactorsList.length ≤ 2 * q → m ≤ Xf ^ 2)
    (hvar : ∑ p ∈ shLowPrimes β_K r K T j n,
        ‖shDiffCoeff (genCutoff β_K r K T j) (shiftDelta T lam (genBeta β_K r K j)) p‖ ^ 2 / (p : ℝ) ≤
      1200 * C₂_grid ^ 2 / (4 : ℝ) ^ n) :
    let βj := genBeta β_K r K j
    let βp := genBeta β_K r K (j - 1)
    let E_pre := Real.exp (2 * k * C₂_grid / βp + 1 / (50 * βp) + shPeelCost k β_K r A_step K (j - 1) (shLowIdx β_K r K j n))
    E_pre * (dirichletPolyDiag Xf (blockHomCoeff (shLowPrimes β_K r K T j n) q
        (shDiffCoeff (genCutoff β_K r K T j) (shiftDelta T lam βj))) / (shLowB k C₂_grid β_K r K j n) ^ (2 * q)) ≤
      Real.exp (-4 / βj - (n : ℝ)) ∧
    E_pre * (Real.sqrt (dirichletPolyDiag (Xf ^ 2) (blockHomCoeff (shLowPrimes β_K r K T j n) (2 * q)
        (shDiffCoeff (genCutoff β_K r K T j) (shiftDelta T lam βj)))) / (shLowB k C₂_grid β_K r K j n) ^ (2 * q)) ≤
      Real.exp (-4 / βj - (n : ℝ)) := by
  intro βj βp E_pre
  set β_n := βj / (2 : ℝ) ^ n
  have hε0 : 0 < ε := by rw [hε_eq]; positivity
  have hε4 : ε ≤ 1 / 4 := by rw [hε_eq, div_le_iff₀ (by positivity)]; nlinarith
  have h80ε : 80 * ε ≤ 1 := by
    rw [hε_eq, show 80 * (1 / (4 * k * C₂_grid)) = 20 / (k * C₂_grid) by ring, div_le_one (by positivity)]; nlinarith
  have h2ε : 2 * ε * (2 * k * C₂_grid) = 1 := by
    rw [hε_eq]; field_simp [(show k ≠ 0 by linarith), (show C₂_grid ≠ 0 by linarith)]; ring
  have hβj : 0 < βj := genBeta_pos hβ hr1 K j
  have hβj_le : βj ≤ β_K := genBeta_le_top hβ hr1 K j
  have hβp : 0 < βp := genBeta_pos hβ hr1 K (j - 1)
  have hβp_eq : βj = βp * r := by
    have h1 := genBeta_succ (β_K := β_K) hr1 (by omega : j - 1 < K)
    rw [Nat.sub_add_cancel hj1] at h1; dsimp only [βj, βp]; linarith
  have hβn_pos : 0 < β_n := by positivity
  have h2βn_le : 2 * β_n ≤ βj := by
    have h2n : (2 : ℝ) ≤ (2 : ℝ) ^ n := by
      calc (2 : ℝ) = (2 : ℝ) ^ 1 := (pow_one _).symm
        _ ≤ (2 : ℝ) ^ n := pow_le_pow_right₀ (by norm_num) hn1
    dsimp only [β_n]; rw [mul_div_assoc', div_le_iff₀ (by positivity), mul_comm 2 βj]
    exact mul_le_mul_of_nonneg_left h2n hβj.le
  have hq_hi : (q : ℝ) ≤ (1 - ε) / (2 * β_n) := by
    rw [hq_eq]; exact Nat.floor_le (div_nonneg (by linarith) (by positivity))
  have hq_lo : (1 - 2 * ε) / (2 * β_n) ≤ (q : ℝ) := by
    have h1 : (1 - ε) / (2 * β_n) - 1 ≤ (q : ℝ) := by rw [hq_eq]; exact (Nat.sub_one_lt_floor _).le
    have h2 : 1 ≤ ε / (2 * β_n) := (one_le_div (by positivity)).mpr (by linarith [h2βn_le.trans (hβj_le.trans hβ_hi)])
    have h3 : (1 - 2 * ε) / (2 * β_n) = (1 - ε) / (2 * β_n) - ε / (2 * β_n) := by ring
    linarith
  have hB_pos : 0 < shLowB k C₂_grid β_K r K j n := by unfold shLowB; positivity
  have hB_sq : (shLowB k C₂_grid β_K r K j n) ^ 2 =
      2500 * C₂_grid ^ 2 / ((2 : ℝ) ^ n * βj) * Real.exp (2 * k * C₂_grid + 40) := by
    unfold shLowB
    rw [mul_pow, mul_pow, mul_pow, mul_pow, ← Real.rpow_natCast ((2 : ℝ) ^ (-(n : ℝ) / 2)) 2,
      ← Real.rpow_mul (by norm_num), Real.rpow_neg hβj.le, inv_pow, ← Real.sqrt_eq_rpow,
      Real.sq_sqrt hβj.le, ← Real.exp_nat_mul]
    have h1 : -(n : ℝ) / 2 * (2 : ℕ) = -(n : ℝ) := by push_cast; ring
    have h2 : ((2 : ℕ) : ℝ) * (k * C₂_grid + 20) = 2 * k * C₂_grid + 40 := by push_cast; ring
    rw [h1, h2, Real.rpow_neg (by norm_num), Real.rpow_natCast]
    field_simp [pow_ne_zero n (by norm_num : (2 : ℝ) ≠ 0), hβj.ne']; ring
  have hbase2_le : (2 * (q : ℝ)) * (1200 * C₂_grid ^ 2 / (4 : ℝ) ^ n) / (shLowB k C₂_grid β_K r K j n) ^ 2 ≤
      Real.exp (-(2 * k * C₂_grid + 40)) := by
    rw [hB_sq, Real.exp_neg, ← one_div]
    have h2qβ : (2 * (q : ℝ)) * β_n ≤ 1 := by
      have := (le_div_iff₀ (by positivity)).mp hq_hi; linarith
    have h4n : (4 : ℝ) ^ n = (2 : ℝ) ^ n * (2 : ℝ) ^ n := by rw [← mul_pow]; norm_num
    rw [div_le_div_iff₀ (by positivity) (Real.exp_pos _)]
    have hrew : 2 * (q : ℝ) * (1200 * C₂_grid ^ 2 / (4 : ℝ) ^ n) * Real.exp (2 * k * C₂_grid + 40) =
        1200 * ((2 * (q : ℝ)) * β_n) * (C₂_grid ^ 2 / ((2 : ℝ) ^ n * βj) * Real.exp (2 * k * C₂_grid + 40)) := by
      dsimp only [β_n]; rw [h4n]; field_simp [pow_ne_zero n (by norm_num : (2 : ℝ) ≠ 0), hβj.ne']
    have hrew2 : 1 * (2500 * C₂_grid ^ 2 / ((2 : ℝ) ^ n * βj) * Real.exp (2 * k * C₂_grid + 40)) =
        2500 * (C₂_grid ^ 2 / ((2 : ℝ) ^ n * βj) * Real.exp (2 * k * C₂_grid + 40)) := by ring
    rw [hrew, hrew2]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have hbase1_le : (q : ℝ) * (1200 * C₂_grid ^ 2 / (4 : ℝ) ^ n) / (shLowB k C₂_grid β_K r K j n) ^ 2 ≤
      Real.exp (-(2 * k * C₂_grid + 40)) :=
    le_trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith [Nat.cast_nonneg (α := ℝ) q]) (by positivity)) (sq_nonneg _)) hbase2_le
  have h2n1_eq : 1 / (2 * β_n) = (2 : ℝ) ^ (n - 1) / βj := by
    dsimp only [β_n]
    have h2n : (2 : ℝ) ^ n = 2 * (2 : ℝ) ^ (n - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hn1, pow_succ']
    rw [h2n]; field_simp [pow_ne_zero (n - 1) (by norm_num : (2 : ℝ) ≠ 0), hβj.ne']
  have hpow_exp : (Real.exp (-(2 * k * C₂_grid + 40))) ^ q ≤
      Real.exp (-(2 * k * C₂_grid + 38) * (2 : ℝ) ^ (n - 1) / βj) := by
    rw [← Real.exp_nat_mul]; refine Real.exp_le_exp.mpr ?_
    have h1 := mul_le_mul_of_nonneg_right hq_lo (by positivity : 0 ≤ 2 * k * C₂_grid + 40)
    have h2 : (1 - 2 * ε) / (2 * β_n) = (1 - 2 * ε) * ((2 : ℝ) ^ (n - 1) / βj) := by rw [← h2n1_eq]; ring
    rw [h2] at h1
    have h3 : (2 * k * C₂_grid + 38) * (2 : ℝ) ^ (n - 1) / βj ≤
        (1 - 2 * ε) * ((2 : ℝ) ^ (n - 1) / βj) * (2 * k * C₂_grid + 40) := by
      have hrew : (1 - 2 * ε) * ((2 : ℝ) ^ (n - 1) / βj) * (2 * k * C₂_grid + 40) =
          ((1 - 2 * ε) * (2 * k * C₂_grid + 40)) * ((2 : ℝ) ^ (n - 1) / βj) := by ring
      rw [hrew, mul_div_assoc]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      have hexp : (1 - 2 * ε) * (2 * k * C₂_grid + 40) =
          (2 * k * C₂_grid + 40) - (2 * ε * (2 * k * C₂_grid)) - 80 * ε := by ring
      linarith
    have hneg : -(2 * k * C₂_grid + 38) * (2 : ℝ) ^ (n - 1) / βj =
        -((2 * k * C₂_grid + 38) * (2 : ℝ) ^ (n - 1) / βj) := by ring
    rw [hneg, mul_neg, neg_le_neg_iff]; linarith
  have hpre_le : 2 * k * C₂_grid / βp + 1 / (50 * βp) + shPeelCost k β_K r A_step K (j - 1) (shLowIdx β_K r K j n) ≤
      (2 * k * C₂_grid + 3) * (2 : ℝ) ^ (n - 1) / βj := by
    have h1 : 2 * k * C₂_grid / βp = (2 * k * C₂_grid * r) / βj := by
      rw [hβp_eq, mul_div_mul_right _ _ (by linarith : r ≠ 0)]
    have h2 : 2 * k * C₂_grid * r = 2 * k * C₂_grid + 1 := by
      rw [show r = 1 + (r - 1) by ring, hr_eq, mul_add, mul_one, mul_one_div_cancel (by positivity)]
    have h3 : 1 / (50 * βp) ≤ 1 / βj := by
      rw [hβp_eq, div_le_div_iff₀ (by positivity) (by positivity)]
      have : βp * r ≤ 2 * βp := by have := mul_le_mul_of_nonneg_left hr2 hβp.le; linarith
      linarith
    have h4 := shPeelCost_low_le hk hβ hr1 hr2 hA1 hjK hn1 hPeel_low
    have h2ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ (n - 1) := one_le_pow₀ (by norm_num)
    have h5 : (2 * k * C₂_grid + 2) / βj ≤ (2 * k * C₂_grid + 2) * (2 : ℝ) ^ (n - 1) / βj :=
      div_le_div_of_nonneg_right (le_mul_of_one_le_right (by positivity) h2ge1) hβj.le
    rw [h1, h2] at *
    have hadd : (2 * k * C₂_grid + 2) * (2 : ℝ) ^ (n - 1) / βj + (2 : ℝ) ^ (n - 1) / βj =
        (2 * k * C₂_grid + 3) * (2 : ℝ) ^ (n - 1) / βj := by ring
    have hsplit : (2 * k * C₂_grid + 2) / βj = (2 * k * C₂_grid + 1) / βj + 1 / βj := by ring
    linarith
  have hnet : E_pre * Real.exp (-(2 * k * C₂_grid + 38) * (2 : ℝ) ^ (n - 1) / βj) ≤ Real.exp (-4 / βj - (n : ℝ)) := by
    dsimp only [E_pre]; rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
    have h2ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ (n - 1) := one_le_pow₀ (by norm_num)
    have hn_le : (n : ℝ) ≤ 31 * (2 : ℝ) ^ (n - 1) / βj := by
      have hnat : n ≤ 2 * 2 ^ (n - 1) := by
        have h1 : n - 1 < 2 ^ (n - 1) := Nat.lt_two_pow_self
        have h2 : 1 ≤ 2 ^ (n - 1) := Nat.one_le_pow _ _ (by norm_num)
        omega
      have hR : (n : ℝ) ≤ 2 * (2 : ℝ) ^ (n - 1) := by exact_mod_cast hnat
      have hβ1 : βj ≤ 1 := (hβj_le.trans hβ64).trans (by norm_num)
      rw [le_div_iff₀ hβj]
      have hprod := mul_le_mul hR hβ1 hβj.le (by positivity)
      have h2nn : (0 : ℝ) ≤ (2 : ℝ) ^ (n - 1) := by positivity
      linarith
    have hstep : (2 * k * C₂_grid + 3) * (2 : ℝ) ^ (n - 1) / βj + -(2 * k * C₂_grid + 38) * (2 : ℝ) ^ (n - 1) / βj =
        -4 * (2 : ℝ) ^ (n - 1) / βj - 31 * (2 : ℝ) ^ (n - 1) / βj := by ring
    have h4 : -4 * (2 : ℝ) ^ (n - 1) / βj ≤ -4 / βj := div_le_div_of_nonneg_right (by linarith) hβj.le
    linarith
  refine ⟨?_, ?_⟩
  · have hbd := (blockHom_diag_div_le hP_pr hXf_tr hvar (by positivity) hB_pos).trans
      ((pow_le_pow_left₀ (by positivity) hbase1_le q).trans hpow_exp)
    exact (mul_le_mul_of_nonneg_left hbd (Real.exp_pos _).le).trans hnet
  · have hbd := (blockHom_sqrt_diag2_div_le hP_pr hXf2_tr hvar (by positivity) hB_pos).trans
      ((pow_le_pow_left₀ (by positivity) hbase2_le q).trans hpow_exp)
    exact (mul_le_mul_of_nonneg_left hbd (Real.exp_pos _).le).trans hnet

/-! ## 3. Region-2C-low Evaluator (`sh_eval_reg2C_low_le`, Lower Shells `shLowPrimes j n`) -/

private lemma sum_exp_neg_range_le_two_priv (M : ℕ) :
    ∑ m ∈ Finset.range (M + 1), Real.exp (-(m : ℝ)) ≤ 2 := by
  have heq : ∑ m ∈ Finset.range (M + 1), Real.exp (-(m : ℝ)) =
      ∑ m ∈ Finset.range (M + 1), (Real.exp (-1)) ^ m :=
    Finset.sum_congr rfl fun m _ => by rw [← Real.exp_nat_mul]; congr 1; ring
  rw [heq, geom_sum_eq (ne_of_lt (Real.exp_lt_one_iff.mpr (by norm_num)))]
  have he1 : Real.exp (-1) ≤ 1 / 2 := by
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos 1) (by norm_num)]; linarith [Real.exp_one_gt_d9]
  have hnn : 0 ≤ Real.exp (-1) ^ (M + 1) := by positivity
  have hrew : (Real.exp (-1) ^ (M + 1) - 1) / (Real.exp (-1) - 1) =
      (1 - Real.exp (-1) ^ (M + 1)) / (1 - Real.exp (-1)) := by
    field_simp [(show Real.exp (-1) - 1 ≠ 0 by linarith), (show 1 - Real.exp (-1) ≠ 0 by linarith)]; ring
  rw [hrew]
  exact (div_le_div₀ zero_le_one (by linarith) (by norm_num : (0 : ℝ) < 1 / 2) (by linarith)).trans (by norm_num)

/-- **Region-2C-low Evaluator (`sh_eval_reg2C_low_le`):**
Evaluates the double sum over `j ∈ Icc 1 K`, `n ∈ Icc 1 (shLowMaxN j)` via `sh_eval_reg2_modeII_le`. -/
theorem sh_eval_reg2C_low_le
    {C_bfm k C₂_grid C_const β_K r A_step M_w lam ε T : ℝ} {K : ℕ}
    (hCbfm : 0 < C_bfm) (hk : 1 < k) (hC2 : 100 ≤ C₂_grid) (hβ : 0 < β_K) (hβ64 : β_K ≤ 1 / 64)
    (hr1 : 1 < r) (hr2 : r ≤ 2) (hr_eq : r - 1 = 1 / (2 * k * C₂_grid))
    (hA1 : 1 ≤ A_step) (hMw1 : 1 ≤ M_w) (hlam0 : 0 < lam) (hlam4 : lam ≤ 1 / 4) (hZ : Z_lam lam ≤ C₂_grid)
    (hε0 : 0 < ε) (hε_eq : ε = 1 / (4 * k * C₂_grid))
    (hβ_hi : β_K ≤ ε / 16) (hβ_small : β_K ≤ (r - 1) ^ 2 / 4)
    (hPeel_low : 16 * k * A_step / (r - 1) * Real.sqrt β_K ≤ 1)
    (hT : 1000 ≤ T) (hL_ratio : (2 / 3 : ℝ) * Real.log T ≤ L_T T)
    (hL2_big : max 1024 ((41 * (k ^ 2 + k + 10) * M_w ^ 3) ^ 5) ≤ L_2 T)
    (hx0 : Real.exp 4 ≤ genCutoff β_K r K T 0) (hx0_sp : 2 * (L_2 T) ^ 2 ≤ genCutoff β_K r K T 0)
    (hlog_x0 : 32 / Real.log (genCutoff β_K r K T 0) ≤ r - 1)
    (hsmall_sp : (2 * Real.log (2 * (L_2 T) ^ 2) / Real.log (genCutoff β_K r K T 0)) * (10 + 2 * Z_lam lam) ≤ 1)
    (hElen_k : ∀ ℓ ≤ K, (genExpLen k β_K r A_step 1 K T ℓ : ℝ) ≤ T ^ (ε / 4))
    (hElen_2k : ∀ ℓ ≤ K, (genExpLen (2 * k) β_K r A_step 1 K T ℓ : ℝ) ≤ T ^ (ε / 4))
    (hSmallLen : 8 * (L_2 T) ^ 2 * Real.log (2 * (L_2 T) ^ 2) ≤ (ε / 4) * Real.log T)
    (hlogT_big : 640 * (20 * (k ^ 2 + k + 10) * M_w * L_2 T + L_2 T + 2) ≤ ε * Real.log T)
    (hXlen_T : 2 * L_2 T + 4 ≤ (ε / 2) * Real.log T)
    (hkeff_2k : (2 * k) * (Real.log (T ^ β_K) + Real.log 4 + 4) +
      100 * (2 * k) ^ 2 * Real.exp ((2 * k) / 2) ≤ Real.log T)
    (hMw : ∀ lam_eff u, lam ≤ lam_eff → 0 < u → u ≤ 1 → |w_lambda lam_eff u| ≤ M_w)
    (hBFM : ∀ (X : ℕ) (B k_eff : ℝ) (a : ℕ → ℂ),
      2 ≤ X → 1 ≤ B → B ≤ T → 0 ≤ k_eff → (X : ℝ) * (Real.log ((X : ℝ) * T)) ^ 2 ≤ T →
      k_eff * (Real.log B + Real.log 4 + 4) + 100 * k_eff ^ 2 * Real.exp (k_eff / 2) ≤ Real.log T →
      (∀ n : ℕ, (∃ p : ℕ, Nat.Prime p ∧ p ∣ n ∧ B < (p : ℝ)) → a n = 0) →
      (∀ p r n : ℕ, Nat.Prime p → 1 ≤ r → 1 ≤ n → a n ≠ 0 →
        ‖a (p ^ r * n)‖ ≤ k_eff ^ r / (Nat.factorial r : ℝ) * ‖a n‖) →
      ∑ ρ ∈ zerosFinset T, (Zeta23.zeroMult ρ : ℝ) * ‖dirichletPolyAt X a ρ‖ ^ 2 ≤
        C_bfm * T * L_T T * dirichletPolyDiag X a)
    (hHom : ∀ (X m : ℕ) (a : ℕ → ℂ),
      2 ≤ X → (X : ℝ) * (Real.log ((X : ℝ) * T)) ^ 2 ≤ T →
      (∀ n : ℕ, n.primeFactorsList.length ≠ m → a n = 0) →
      ∑ ρ ∈ zerosFinset T, (Zeta23.zeroMult ρ : ℝ) * ‖dirichletPolyAt X a ρ‖ ^ 2 ≤
        C_bfm * T * L_T T * dirichletPolyDiag X a) :
    let C_k := Real.exp (2 * k * ((sqStart (3 * k) : ℝ) + 80) + 2)
    ∑ ρ ∈ zerosFinset T, (Zeta23.zeroMult ρ : ℝ) *
      (∑ j ∈ Finset.Icc 1 K, ∑ n ∈ Finset.Icc 1 (shLowMaxN β_K r K j),
        Real.exp (2 * k * (C₂_grid / genBeta β_K r K (j - 1) + C_const) +
            1 / (50 * genBeta β_K r K (j - 1)) + shPeelCost k β_K r A_step K (j - 1) (shLowIdx β_K r K j n)) *
          shSqMajorantAt k β_K r A_step M_w lam ε K T (j - 1) (shLowIdx β_K r K j n) ρ *
          (‖shDPoly (shLowPrimes β_K r K T j n) (genCutoff β_K r K T j)
              (shiftDelta T lam (genBeta β_K r K j)) ρ‖ / shLowB k C₂_grid β_K r K j n) ^
            (2 * shLowQ β_K r ε K j n)) ≤
      16 * C_bfm * C_k * Real.exp (2 * k * C_const) * T * L_T T *
        Real.exp (k ^ 2 * (Real.log (Real.log (T ^ β_K)) + 64)) := by
  intro C_k
  have hT1 : (1 : ℝ) ≤ T := by linarith
  have hTpos : 0 < T := by linarith
  have hε4 : ε ≤ 1 / 4 := by rw [hε_eq, div_le_iff₀ (by positivity)]; nlinarith
  have hx0_4 : 4 ≤ genCutoff β_K r K T 0 := (by linarith [Real.add_one_le_exp (4 : ℝ)] : (4 : ℝ) ≤ Real.exp 4).trans hx0
  have hL2 : 1024 ≤ L_2 T := (le_max_left _ _).trans hL2_big
  have hLT_nn : 0 ≤ L_T T := (L_T_pos (by linarith [Real.pi_lt_four])).le
  have hswap : ∑ ρ ∈ zerosFinset T, (Zeta23.zeroMult ρ : ℝ) *
        (∑ j ∈ Finset.Icc 1 K, ∑ n ∈ Finset.Icc 1 (shLowMaxN β_K r K j),
          Real.exp (2 * k * (C₂_grid / genBeta β_K r K (j - 1) + C_const) +
              1 / (50 * genBeta β_K r K (j - 1)) + shPeelCost k β_K r A_step K (j - 1) (shLowIdx β_K r K j n)) *
            shSqMajorantAt k β_K r A_step M_w lam ε K T (j - 1) (shLowIdx β_K r K j n) ρ *
            (‖shDPoly (shLowPrimes β_K r K T j n) (genCutoff β_K r K T j)
                (shiftDelta T lam (genBeta β_K r K j)) ρ‖ / shLowB k C₂_grid β_K r K j n) ^
              (2 * shLowQ β_K r ε K j n)) =
      Real.exp (2 * k * C_const) *
        ∑ j ∈ Finset.Icc 1 K, ∑ n ∈ Finset.Icc 1 (shLowMaxN β_K r K j),
          Real.exp (2 * k * C₂_grid / genBeta β_K r K (j - 1) + 1 / (50 * genBeta β_K r K (j - 1)) +
              shPeelCost k β_K r A_step K (j - 1) (shLowIdx β_K r K j n)) *
            ∑ ρ ∈ zerosFinset T, (Zeta23.zeroMult ρ : ℝ) *
              (shSqMajorantAt k β_K r A_step M_w lam ε K T (j - 1) (shLowIdx β_K r K j n) ρ *
                (‖shDPoly (shLowPrimes β_K r K T j n) (genCutoff β_K r K T j)
                    (shiftDelta T lam (genBeta β_K r K j)) ρ‖ / shLowB k C₂_grid β_K r K j n) ^
                  (2 * shLowQ β_K r ε K j n)) := by
    simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun ρ _ => ?_
    rw [show 2 * k * (C₂_grid / genBeta β_K r K (j - 1) + C_const) + 1 / (50 * genBeta β_K r K (j - 1)) +
          shPeelCost k β_K r A_step K (j - 1) (shLowIdx β_K r K j n) =
        2 * k * C_const + (2 * k * C₂_grid / genBeta β_K r K (j - 1) + 1 / (50 * genBeta β_K r K (j - 1)) +
          shPeelCost k β_K r A_step K (j - 1) (shLowIdx β_K r K j n)) by ring, Real.exp_add]; ring
  rw [hswap]
  have hterm : ∀ j ∈ Finset.Icc 1 K, ∀ n ∈ Finset.Icc 1 (shLowMaxN β_K r K j),
      Real.exp (2 * k * C₂_grid / genBeta β_K r K (j - 1) + 1 / (50 * genBeta β_K r K (j - 1)) +
          shPeelCost k β_K r A_step K (j - 1) (shLowIdx β_K r K j n)) *
        ∑ ρ ∈ zerosFinset T, (Zeta23.zeroMult ρ : ℝ) *
          (shSqMajorantAt k β_K r A_step M_w lam ε K T (j - 1) (shLowIdx β_K r K j n) ρ *
            (‖shDPoly (shLowPrimes β_K r K T j n) (genCutoff β_K r K T j)
                (shiftDelta T lam (genBeta β_K r K j)) ρ‖ / shLowB k C₂_grid β_K r K j n) ^
              (2 * shLowQ β_K r ε K j n)) ≤
      4 * C_bfm * C_k * T * L_T T * Real.exp (k ^ 2 * (Real.log (Real.log (T ^ β_K)) + 64)) *
        Real.exp (-4 / genBeta β_K r K j - (n : ℝ)) := by
    intro j hj n hn
    obtain ⟨hj1, hjK⟩ := Finset.mem_Icc.mp hj
    obtain ⟨hn1, _⟩ := Finset.mem_Icc.mp hn
    set βj := genBeta β_K r K j
    set βp := genBeta β_K r K (j - 1)
    set β_n := βj / (2 : ℝ) ^ n
    set q := shLowQ β_K r ε K j n
    have hβj : 0 < βj := genBeta_pos hβ hr1 K j
    have hβj_le : βj ≤ β_K := genBeta_le_top hβ hr1 K j
    have hβn_pos : 0 < β_n := by positivity
    have h2βn_le : 2 * β_n ≤ βj := by
      have h2n : (2 : ℝ) ≤ (2 : ℝ) ^ n := by
        calc (2 : ℝ) = (2 : ℝ) ^ 1 := (pow_one _).symm
          _ ≤ (2 : ℝ) ^ n := pow_le_pow_right₀ (by norm_num) hn1
      dsimp only [β_n]; rw [mul_div_assoc', div_le_iff₀ (by positivity), mul_comm 2 βj]
      exact mul_le_mul_of_nonneg_left h2n hβj.le
    have hq_hi : (q : ℝ) ≤ (1 - ε) / (2 * β_n) := Nat.floor_le (div_nonneg (by linarith) (by positivity))
    by_cases hne : (shLowIdx β_K r K j n).Nonempty
    · set Xf := ⌊T ^ β_n⌋₊ ^ q
      obtain ⟨hbounds, hvar⟩ := shLowPrimes_disjoint_and_diag_le hβ hβ64 hr1 hr2 hlam0 hlam4
        (by linarith) hZ hT hL_ratio hx0 hlog_x0 hjK hn1
      have hP_pr : ∀ p ∈ shLowPrimes β_K r K T j n, Nat.Prime p ∧ (p : ℝ) ≤ T ^ β_K := fun p hp => by
        obtain ⟨i, _, hpBi⟩ := Finset.mem_biUnion.mp hp
        exact ⟨genBlock_prime β_K r K T i p hpBi,
          (hbounds p hp).2.trans (Real.rpow_le_rpow_of_exponent_le hT1 (by linarith [h2βn_le, hβj_le]))⟩
      have hP_djE : Disjoint ((Finset.range (j - 1 + 1)).biUnion (shBlockFilt β_K r K T (shLowIdx β_K r K j n) 0))
          (shLowPrimes β_K r K T j n) := by
        rw [Finset.disjoint_biUnion_left]; intro i _
        unfold shLowPrimes; rw [Finset.disjoint_biUnion_right]; intro i' hi'
        by_cases heq : i = i'
        · subst heq; simp [shBlockFilt, hi']
        · exact (genBlock_disjoint hβ hr1 hT1 K i i' heq).mono_left (shBlockFilt_subset _ _ _ _ _ _ _)
      have hP_djSq : ∀ m ≤ Nat.log 2 ⌊(L_2 T) ^ 2⌋₊,
          Disjoint (sqShell (genCutoff β_K r K T (j - 1)) m) (shLowPrimes β_K r K T j n) := fun m hm => by
        rw [Finset.disjoint_left]; intro p hp1 hp2
        have hnz : ⌊(L_2 T) ^ 2⌋₊ ≠ 0 := by
          have : 1 ≤ ⌊(L_2 T) ^ 2⌋₊ := Nat.le_floor (by push_cast; nlinarith); omega
        have h2m : ((2 ^ (m + 1) : ℕ) : ℝ) ≤ 2 * (L_2 T) ^ 2 := by
          have h1 : ((2 ^ m : ℕ) : ℝ) ≤ (L_2 T) ^ 2 :=
            (by exact_mod_cast (Nat.pow_le_pow_right (by norm_num) hm).trans (Nat.pow_log_le_self 2 hnz) :
              ((2 ^ m : ℕ) : ℝ) ≤ (⌊(L_2 T) ^ 2⌋₊ : ℝ)).trans (Nat.floor_le (sq_nonneg _))
          rw [pow_succ, Nat.cast_mul, Nat.cast_ofNat]; linarith
        have hple : (p : ℝ) ≤ ((2 ^ (m + 1) : ℕ) : ℝ) := by
          exact_mod_cast ((Finset.mem_Ioc.mp (Finset.mem_filter.mp hp1).1).2.trans (min_le_left _ _))
        linarith [(hbounds p hp2).1, hx0_sp]
      have hfl1 : 1 ≤ ⌊T ^ β_n⌋₊ := by
        obtain ⟨i, hi⟩ := hne
        have h0le : genBeta β_K r K 0 ≤ β_n :=
          (genBeta_mono hβ hr1 K (Nat.zero_le i)).trans (Finset.mem_filter.mp hi).2.2.2
        exact Nat.le_floor (by have := hx0_4.trans (Real.rpow_le_rpow_of_exponent_le hT1 h0le); norm_num; linarith)
      have hXf1 : 1 ≤ Xf := Nat.one_le_pow q _ hfl1
      have hXf2_le : ((Xf ^ 2 : ℕ) : ℝ) ≤ T ^ (1 - ε) := by
        calc ((Xf ^ 2 : ℕ) : ℝ) = ((⌊T ^ β_n⌋₊ : ℝ) ^ q) ^ 2 := by rw [Nat.cast_pow, Nat.cast_pow]
          _ ≤ ((T ^ β_n) ^ q) ^ 2 := pow_le_pow_left₀ (by positivity)
              (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le (Real.rpow_nonneg hTpos.le _)) q) 2
          _ = T ^ ((q : ℝ) * (2 * β_n)) := by
              rw [← pow_mul, ← Real.rpow_natCast, ← Real.rpow_mul hTpos.le]; congr 1; push_cast; ring
          _ ≤ T ^ (1 - ε) := Real.rpow_le_rpow_of_exponent_le hT1 ((le_div_iff₀ (by positivity)).mp hq_hi)
      have hP_le_fl : ∀ p ∈ shLowPrimes β_K r K T j n, p ≤ ⌊T ^ β_n⌋₊ := fun p hp => Nat.le_floor (hbounds p hp).2
      have hXf_tr : ∀ m, isSmoothOn (shLowPrimes β_K r K T j n) m → m.primeFactorsList.length ≤ q → m ≤ Xf :=
        fun m hsm hlen => genSmooth_le_pow hP_le_fl hfl1 hsm hlen
      have hXf2_tr : ∀ m, isSmoothOn (shLowPrimes β_K r K T j n) m → m.primeFactorsList.length ≤ 2 * q → m ≤ Xf ^ 2 :=
        fun m hsm hlen => (genSmooth_le_pow hP_le_fl hfl1 hsm hlen).trans_eq (by dsimp only [Xf]; rw [← pow_mul, mul_comm])
      have hB_pos : 0 < shLowB k C₂_grid β_K r K j n := by unfold shLowB; positivity
      obtain ⟨hdec_F1, hdec_F2⟩ := sh_reg2C_low_decay_le hk hC2 hβ hβ64 hr1 hr2 hr_eq hA1 hε_eq
        hβ_hi hPeel_low hj1 hjK hn1 rfl (fun p hp => (hP_pr p hp).1) hXf_tr hXf2_tr hvar
      have hev := sh_eval_reg2_modeII_le (ℓ := j - 1) (S := shLowIdx β_K r K j n) (P_fail := shLowPrimes β_K r K T j n)
        (c_fail := shDiffCoeff (genCutoff β_K r K T j) (shiftDelta T lam βj))
        (q_fail := q) (X_fail := Xf) (B_fail := shLowB k C₂_grid β_K r K j n)
        (E_pre := Real.exp (2 * k * C₂_grid / βp + 1 / (50 * βp) + shPeelCost k β_K r A_step K (j - 1) (shLowIdx β_K r K j n)))
        (δ_dec := Real.exp (-4 / βj - (n : ℝ)))
        hCbfm (by linarith) hβ (by linarith) hr1 hMw1 hlam0 hε0 hε4 hβ_hi hT hL2_big hx0_4 hsmall_sp
        (hElen_k (j - 1) (by omega)) (hElen_2k (j - 1) (by omega)) hSmallLen hlogT_big hXlen_T hkeff_2k hMw
        hP_pr hP_djE hP_djSq hXf1 hXf2_le hXf_tr hXf2_tr hB_pos (Real.exp_pos _).le hdec_F1 hdec_F2 hBFM hHom
      have hll_le : Real.log (Real.log (genCutoff β_K r K T (j - 1))) ≤ Real.log (Real.log (T ^ β_K)) :=
        Real.log_le_log (Real.log_pos (by linarith [hx0_4.trans (genCutoff_mono hβ hr1 hT1 K (Nat.zero_le (j - 1)))]))
          (Real.log_le_log (by linarith [hx0_4.trans (genCutoff_mono hβ hr1 hT1 K (Nat.zero_le (j - 1)))])
            (Real.rpow_le_rpow_of_exponent_le hT1 (genBeta_le_top hβ hr1 K (j - 1))))
      have hEd_le : Real.exp (k ^ 2 * (Real.log (Real.log (genCutoff β_K r K T (j - 1))) + 64)) ≤
          Real.exp (k ^ 2 * (Real.log (Real.log (T ^ β_K)) + 64)) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg k))
      exact hev.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hEd_le (by positivity)) (Real.exp_pos _).le)
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      have hq1 : 1 ≤ q := Nat.le_floor (by rw [Nat.cast_one, one_le_div (by positivity)]; linarith [h2βn_le.trans (hβj_le.trans hβ64)])
      have hzero : ∑ ρ ∈ zerosFinset T, (Zeta23.zeroMult ρ : ℝ) *
            (shSqMajorantAt k β_K r A_step M_w lam ε K T (j - 1) (shLowIdx β_K r K j n) ρ *
              (‖shDPoly (shLowPrimes β_K r K T j n) (genCutoff β_K r K T j) (shiftDelta T lam βj) ρ‖ /
                shLowB k C₂_grid β_K r K j n) ^ (2 * q)) = 0 := by
        refine Finset.sum_eq_zero fun ρ _ => ?_
        have hP0 : shLowPrimes β_K r K T j n = ∅ := by unfold shLowPrimes; rw [hne, Finset.biUnion_empty]
        rw [hP0]; simp [shDPoly, zero_pow (by omega : 2 * q ≠ 0)]
      rw [hzero, mul_zero]; positivity
  calc Real.exp (2 * k * C_const) * ∑ j ∈ Finset.Icc 1 K, ∑ n ∈ Finset.Icc 1 (shLowMaxN β_K r K j), _
      ≤ Real.exp (2 * k * C_const) * ∑ j ∈ Finset.Icc 1 K, ∑ n ∈ Finset.Icc 1 (shLowMaxN β_K r K j),
          (4 * C_bfm * C_k * T * L_T T * Real.exp (k ^ 2 * (Real.log (Real.log (T ^ β_K)) + 64)) *
            Real.exp (-4 / genBeta β_K r K j - (n : ℝ))) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j hj => Finset.sum_le_sum fun n hn => hterm j hj n hn)
          (Real.exp_pos _).le
    _ ≤ (4 * C_bfm * C_k * Real.exp (2 * k * C_const) * T * L_T T *
          Real.exp (k ^ 2 * (Real.log (Real.log (T ^ β_K)) + 64))) *
        ∑ j ∈ Finset.Icc 1 K, Real.exp (-4 / genBeta β_K r K j) *
          (∑ n ∈ Finset.range (shLowMaxN β_K r K j + 1), Real.exp (-(n : ℝ))) := by
        simp_rw [sub_eq_add_neg, Real.exp_add, ← mul_assoc, ← Finset.mul_sum]
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_le_sum fun j _ => ?_
        have hrew : Real.exp (2 * k * C_const) *
              (4 * C_bfm * C_k * T * L_T T * Real.exp (k ^ 2 * (Real.log (Real.log (T ^ β_K)) + 64)) *
                Real.exp (-4 / genBeta β_K r K j) * ∑ n ∈ Finset.Icc 1 (shLowMaxN β_K r K j), Real.exp (-(n : ℝ))) =
            (4 * C_bfm * C_k * Real.exp (2 * k * C_const) * T * L_T T *
                Real.exp (k ^ 2 * (Real.log (Real.log (T ^ β_K)) + 64)) * Real.exp (-4 / genBeta β_K r K j)) *
              ∑ n ∈ Finset.Icc 1 (shLowMaxN β_K r K j), Real.exp (-(n : ℝ)) := by ring
        rw [hrew, ← mul_assoc]
        exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg (fun n hn =>
          Finset.mem_range.mpr (by have := (Finset.mem_Icc.mp hn).2; omega)) fun _ _ _ => (Real.exp_pos _).le) (by positivity)
    _ ≤ (4 * C_bfm * C_k * Real.exp (2 * k * C_const) * T * L_T T *
          Real.exp (k ^ 2 * (Real.log (Real.log (T ^ β_K)) + 64))) *
        ((∑ j ∈ Finset.Icc 1 K, Real.exp (-4 / genBeta β_K r K j)) * 2) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [Finset.sum_mul]
        exact Finset.sum_le_sum fun j _ =>
          mul_le_mul_of_nonneg_left (sum_exp_neg_range_le_two_priv _) (Real.exp_pos _).le
    _ ≤ (4 * C_bfm * C_k * Real.exp (2 * k * C_const) * T * L_T T *
          Real.exp (k ^ 2 * (Real.log (Real.log (T ^ β_K)) + 64))) * (2 * 2) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (sum_exp_neg4_div_beta_le hβ hr1 hr2 hβ_small K) (by norm_num))
          (by positivity)
    _ = _ := by ring

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Non-vacuity witness: `shPeelCost_low_le` bounds `shPeelCost` on `shLowIdx` at concrete `k = 2, β_K = 1/250000`. -/
example : shPeelCost 2 (1 / 250000) 2 1 0 0 (shLowIdx (1 / 250000) 2 0 0 1) ≤
    (2 : ℝ) ^ (1 - 1) / genBeta (1 / 250000) 2 0 0 :=
  shPeelCost_low_le (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl le_rfl (by
    rw [show (1 / 250000 : ℝ) = (1 / 500 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; norm_num)

end MultiscaleBulk.ShavedHarper
