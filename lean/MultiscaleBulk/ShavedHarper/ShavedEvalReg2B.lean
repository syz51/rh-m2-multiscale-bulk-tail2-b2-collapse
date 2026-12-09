/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import MultiscaleBulk.ShavedHarper.ShavedEvalReg2A
import MultiscaleBulk.ShavedHarper.ShavedSqSetup

/-!
# Shaved Unweighted-Partition Harper — Region-2B Evaluator (`ShavedEvalReg2B`)

100% pure-Mathlib (`Bucket B = 0`, zero `sorry`, zero custom axioms) Region-2B (`shTopPrimes j m`,
super-geometric `exp(-(k/8) 2^m)` cancellation) evaluator via `sh_eval_reg2_modeI_le`.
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

private lemma twenty_four_mul_le_pow_add_88 (m : ℕ) : 24 * m ≤ 2 ^ m + 88 := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    by_cases hm : m < 6
    · interval_cases m <;> norm_num
    · have h6 : 64 ≤ 2 ^ m := by calc 64 = 2 ^ 6 := by norm_num
        _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) (by omega)
      have hsucc : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [pow_succ']
      omega

private lemma shPeelCost_top_le {k β_K r A_step : ℝ} {K j m : ℕ}
    (hk : 1 < k) (hβ : 0 < β_K) (hr1 : 1 < r) (hA1 : 1 ≤ A_step) (_hj1 : 1 ≤ j) (hjK : j ≤ K)
    (hPeel_top : 10 * k ^ 2 * A_step * Real.sqrt β_K ≤ 1 / 100) :
    shPeelCost k β_K r A_step K (j - 1) (shTopIdx k r j m) ≤ (1 / 100 : ℝ) * (2 : ℝ) ^ m / genBeta β_K r K j := by
  have hβj : 0 < genBeta β_K r K j := genBeta_pos hβ hr1 K j
  have hβj_le : genBeta β_K r K j ≤ β_K := genBeta_le_top hβ hr1 K j
  have hidx_b : ∀ i ∈ shTopIdx k r j m, 1 ≤ i ∧ i ≤ j ∧ j - i ≤ shHalfSteps r ∧ j - i < 2 ^ m * shTopWidth k := by
    intro i hi; cases m with
    | zero => simp only [shTopIdx, Finset.mem_filter, Finset.mem_Icc] at hi
              exact ⟨hi.1.1, hi.1.2, by omega, by simpa using lt_of_lt_of_le hi.2 (min_le_left _ _)⟩
    | succ m => simp only [shTopIdx, Finset.mem_filter, Finset.mem_Icc] at hi
                exact ⟨hi.1.1, hi.1.2, by omega, lt_of_lt_of_le hi.2.2 (min_le_left _ _)⟩
  have hterm : ∀ i ∈ (Finset.range (j - 1 + 1)).filter (· ∈ shTopIdx k r j m),
      2 * k * genA β_K r A_step 1 K i ≤ 2 * k * (Real.sqrt 2 * A_step * (genBeta β_K r K j) ^ (-(1 / 2 : ℝ))) := by
    intro i hi
    obtain ⟨hi1, hij, hdh, _⟩ := hidx_b i (Finset.mem_filter.mp hi).2
    obtain ⟨i', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
    dsimp only [genA]
    have hβi_ge : genBeta β_K r K j / 2 ≤ genBeta β_K r K (i' + 1) := by
      rw [genBeta_ratio hr1 hij hjK, Real.rpow_neg (by linarith), Real.rpow_natCast]
      have hpow2 : r ^ (j - (i' + 1)) ≤ 2 := (pow_le_pow_right₀ hr1.le hdh).trans (r_pow_shHalfSteps_bounds hr1).1
      have hinv : (1 / 2 : ℝ) ≤ (r ^ (j - (i' + 1)))⁻¹ := by rw [one_div]; exact inv_anti₀ (pow_pos (by linarith) _) hpow2
      nlinarith
    have hpow_le : (genBeta β_K r K (i' + 1)) ^ (-(1 / 2 : ℝ)) ≤ Real.sqrt 2 * (genBeta β_K r K j) ^ (-(1 / 2 : ℝ)) := by
      rw [Real.rpow_neg (genBeta_pos hβ hr1 K _).le, Real.rpow_neg hβj.le, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]
      have h1 : Real.sqrt (genBeta β_K r K j / 2) ≤ Real.sqrt (genBeta β_K r K (i' + 1)) := Real.sqrt_le_sqrt hβi_ge
      rw [Real.sqrt_div hβj.le] at h1
      have hinv := inv_anti₀ (div_pos (Real.sqrt_pos.mpr hβj) (Real.sqrt_pos.mpr (by norm_num))) h1
      rw [inv_div] at hinv; simpa [div_eq_mul_inv, mul_comm] using hinv
    nlinarith [mul_le_mul_of_nonneg_left hpow_le (by positivity : 0 ≤ 2 * k * A_step)]
  have hcard_le : (((Finset.range (j - 1 + 1)).filter (· ∈ shTopIdx k r j m)).card : ℝ) ≤ (2 : ℝ) ^ m * (3 * k) := by
    have hsub1 : (Finset.range (j - 1 + 1)).filter (· ∈ shTopIdx k r j m) ⊆ shTopIdx k r j m :=
      fun i hi => (Finset.mem_filter.mp hi).2
    have hsub2 : shTopIdx k r j m ⊆ (Finset.range (2 ^ m * shTopWidth k)).image (fun d => j - d) := fun i hi => by
      obtain ⟨_, hij, _, hlt⟩ := hidx_b i hi
      exact Finset.mem_image.mpr ⟨j - i, Finset.mem_range.mpr hlt, by omega⟩
    have hc : ((Finset.range (j - 1 + 1)).filter (· ∈ shTopIdx k r j m)).card ≤ 2 ^ m * shTopWidth k :=
      (Finset.card_le_card (hsub1.trans hsub2)).trans (Finset.card_image_le.trans (by simp))
    have hs0_le : (shTopWidth k : ℝ) ≤ 3 * k := by
      unfold shTopWidth; have := (Nat.ceil_lt_add_one (by positivity : 0 ≤ 2 * k)).le; linarith
    exact (by exact_mod_cast hc : _ ≤ (2 : ℝ) ^ m * (shTopWidth k : ℝ)).trans (mul_le_mul_of_nonneg_left hs0_le (by positivity))
  have hsr_mul : (genBeta β_K r K j) ^ (-(1 / 2 : ℝ)) = Real.sqrt (genBeta β_K r K j) / genBeta β_K r K j := by
    rw [Real.rpow_neg hβj.le, ← Real.sqrt_eq_rpow]
    have hsq := Real.mul_self_sqrt hβj.le
    field_simp [(Real.sqrt_pos.mpr hβj).ne', hβj.ne']; linarith
  have h6sr2 : 6 * Real.sqrt 2 ≤ 10 := by
    have hsr2 : Real.sqrt 2 ≤ 5 / 3 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
    linarith
  unfold shPeelCost
  calc ∑ i ∈ (Finset.range (j - 1 + 1)).filter (· ∈ shTopIdx k r j m), 2 * k * genA β_K r A_step 1 K i
      ≤ (((Finset.range (j - 1 + 1)).filter (· ∈ shTopIdx k r j m)).card : ℝ) *
          (2 * k * (Real.sqrt 2 * A_step * (genBeta β_K r K j) ^ (-(1 / 2 : ℝ)))) :=
        (Finset.sum_le_sum hterm).trans_eq (by simp)
    _ ≤ ((2 : ℝ) ^ m * (3 * k)) * (2 * k * (Real.sqrt 2 * A_step * (genBeta β_K r K j) ^ (-(1 / 2 : ℝ)))) :=
        mul_le_mul_of_nonneg_right hcard_le (by positivity)
    _ = ((6 * Real.sqrt 2) * k ^ 2 * A_step * Real.sqrt (genBeta β_K r K j)) * (2 : ℝ) ^ m / genBeta β_K r K j := by
        rw [hsr_mul]; ring
    _ ≤ (10 * k ^ 2 * A_step * Real.sqrt β_K) * (2 : ℝ) ^ m / genBeta β_K r K j := by
        refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (by positivity)) hβj.le
        have h1 := mul_le_mul_of_nonneg_right h6sr2 (by positivity : 0 ≤ k ^ 2 * A_step)
        have h2 := mul_le_mul h1 (Real.sqrt_le_sqrt hβj_le) (Real.sqrt_nonneg _) (by positivity)
        linarith
    _ ≤ (1 / 100 : ℝ) * (2 : ℝ) ^ m / genBeta β_K r K j :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hPeel_top (by positivity)) hβj.le

private lemma sh_reg2B_decay_succ {k C₂_grid β_K r A_step ε : ℝ} {K j m' q Xf : ℕ}
    {P : Finset ℕ} {c : ℕ → ℂ}
    (hk : 1 < k) (hC2 : 100 ≤ C₂_grid) (hβ : 0 < β_K) (hβ64 : β_K ≤ 1 / 64)
    (hr1 : 1 < r) (hr_eq : r - 1 = 1 / (2 * k * C₂_grid))
    (hε_eq : ε = 1 / (4 * k * C₂_grid)) (hε4 : ε ≤ 1 / 4) (h80ε : 80 * ε ≤ 1)
    (h2ε : 2 * ε * (2 * k * C₂_grid) = 1)
    (hpre_base : 2 * k * C₂_grid / genBeta β_K r K (j - 1) + 1 / (50 * genBeta β_K r K (j - 1)) ≤
      (2 * k * C₂_grid + 2) / genBeta β_K r K j)
    (hpeel : shPeelCost k β_K r A_step K (j - 1) (shTopIdx k r j (m' + 1)) ≤
      (1 / 100 : ℝ) * (2 : ℝ) ^ (m' + 1) / genBeta β_K r K j)
    (hne : (shTopIdx k r j (m' + 1)).Nonempty)
    (hbd : dirichletPolyDiag Xf (blockHomCoeff P q c) /
        (shTopB k C₂_grid β_K r K j (m' + 1)) ^ (2 * q) ≤
      ((q : ℝ) * (4000 * (8 : ℝ) ^ (m' + 1) / C₂_grid) /
        (shTopB k C₂_grid β_K r K j (m' + 1)) ^ 2) ^ q)
    (hq_hi : (q : ℝ) ≤ (1 - ε) / (genBeta β_K r K j * r ^ (-((2 ^ m' * shTopWidth k : ℕ) : ℝ))))
    (hq_lo : (1 - 2 * ε) / (genBeta β_K r K j * r ^ (-((2 ^ m' * shTopWidth k : ℕ) : ℝ))) ≤ (q : ℝ)) :
    let βj := genBeta β_K r K j
    let βp := genBeta β_K r K (j - 1)
    Real.exp (2 * k * C₂_grid / βp + 1 / (50 * βp) +
        shPeelCost k β_K r A_step K (j - 1) (shTopIdx k r j (m' + 1))) *
      (dirichletPolyDiag Xf (blockHomCoeff P q c) /
        (shTopB k C₂_grid β_K r K j (m' + 1)) ^ (2 * q)) ≤
      Real.exp (-4 / βj - ((m' + 1 : ℕ) : ℝ)) := by
  intro βj βp
  set m := m' + 1
  set x := (2 : ℝ) ^ m'
  set β_top := βj * r ^ (-((2 ^ m' * shTopWidth k : ℕ) : ℝ))
  have hβj : 0 < βj := genBeta_pos hβ hr1 K j
  have hβj_le : βj ≤ β_K := genBeta_le_top hβ hr1 K j
  have hβtop_pos : 0 < β_top := by positivity
  have hε0 : 0 < ε := by rw [hε_eq]; positivity
  obtain ⟨i0, hi0⟩ := hne
  have hhi0 := Finset.mem_filter.mp hi0
  have hstep_le : 2 ^ m' * shTopWidth k ≤ shHalfSteps r := by
    have h1 : 2 ^ m' * shTopWidth k ≤ j - i0 := hhi0.2.1
    have h2 : j - i0 < min (2 ^ m * shTopWidth k) (shHalfSteps r + 1) := hhi0.2.2
    omega
  have hr_pow_le2 : r ^ (2 ^ m' * shTopWidth k) ≤ 2 :=
    (pow_le_pow_right₀ hr1.le hstep_le).trans (r_pow_shHalfSteps_bounds hr1).1
  have hβtop_ge : βj / 2 ≤ β_top := by
    dsimp only [β_top]; rw [Real.rpow_neg (by linarith), Real.rpow_natCast]
    have hinv : (1 / 2 : ℝ) ≤ (r ^ (2 ^ m' * shTopWidth k))⁻¹ := by
      rw [one_div]; exact inv_anti₀ (pow_pos (by linarith) _) hr_pow_le2
    have hm := mul_le_mul_of_nonneg_left hinv hβj.le
    linarith
  have hbern : 1 + x / C₂_grid ≤ r ^ (2 ^ m' * shTopWidth k) := by
    have h1 : 1 + ((2 ^ m' * shTopWidth k : ℕ) : ℝ) * (r - 1) ≤ r ^ (2 ^ m' * shTopWidth k) := by
      simpa [add_sub_cancel] using one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ r - 1) (2 ^ m' * shTopWidth k)
    have hs0 : 2 * k ≤ (shTopWidth k : ℝ) := Nat.le_ceil (2 * k)
    have h2 : x / C₂_grid ≤ ((2 ^ m' * shTopWidth k : ℕ) : ℝ) * (r - 1) := by
      rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, hr_eq]
      have hm := mul_le_mul_of_nonneg_left hs0 (by positivity : 0 ≤ x)
      have hm2 := mul_le_mul_of_nonneg_right hm (by positivity : 0 ≤ 1 / (2 * k * C₂_grid))
      have hrew : x * (2 * k) * (1 / (2 * k * C₂_grid)) = x / C₂_grid := by
        rw [mul_one_div, mul_comm (2 * k) C₂_grid, mul_div_mul_right _ _ (by linarith : 2 * k ≠ 0)]
      linarith
    linarith
  have hx_le_C2 : x ≤ C₂_grid := (div_le_one (by linarith)).mp (by linarith)
  have hinv_βtop : (1 + x / C₂_grid) / βj ≤ 1 / β_top := by
    dsimp only [β_top]
    rw [Real.rpow_neg (by linarith), Real.rpow_natCast, div_le_div_iff₀ hβj (by positivity), ← mul_assoc]
    have hm := mul_le_mul_of_nonneg_right hbern (inv_nonneg.mpr (pow_nonneg (by linarith : 0 ≤ r) (2 ^ m' * shTopWidth k)))
    rw [mul_inv_cancel₀ (pow_ne_zero (2 ^ m' * shTopWidth k) (by linarith : r ≠ 0))] at hm
    have hm2 := mul_le_mul_of_nonneg_left hm hβj.le
    linarith
  have hB_sq : (shTopB k C₂_grid β_K r K j m) ^ 2 =
      40000 / (C₂_grid * βj) * Real.exp (2 * k * C₂_grid + 40) * Real.exp (-(k / 4) * (2 : ℝ) ^ m) := by
    dsimp only [shTopB]
    rw [mul_pow, mul_pow, mul_pow, mul_pow, Real.rpow_neg (by linarith), Real.rpow_neg hβj.le,
      inv_pow, inv_pow, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, Real.sq_sqrt (by linarith),
      Real.sq_sqrt hβj.le, ← Real.exp_nat_mul, ← Real.exp_nat_mul]
    have h1 : ((2 : ℕ) : ℝ) * (k * C₂_grid + 20) = 2 * k * C₂_grid + 40 := by push_cast; ring
    have h2 : ((2 : ℕ) : ℝ) * (-(k / 8) * (2 : ℝ) ^ m) = -(k / 4) * (2 : ℝ) ^ m := by push_cast; ring
    rw [h1, h2]; field_simp [(show C₂_grid ≠ 0 by linarith), hβj.ne']; ring
  have h8m : (8 : ℝ) ^ m ≤ Real.exp ((1 / 8 : ℝ) * (2 : ℝ) ^ m + 11) := by
    have hl8 : Real.log 8 ≤ 3 := by
      have h1 : Real.log 8 = 3 * Real.log 2 := by rw [show (8 : ℝ) = 2 ^ (3 : ℕ) by norm_num, Real.log_pow]; norm_num
      linarith [Real.log_two_lt_d9]
    have h24 : (24 * m : ℝ) ≤ (2 : ℝ) ^ m + 88 := by exact_mod_cast twenty_four_mul_le_pow_add_88 m
    calc (8 : ℝ) ^ m = Real.exp ((m : ℝ) * Real.log 8) := by rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
      _ ≤ Real.exp (3 * (m : ℝ)) := Real.exp_le_exp.mpr (by nlinarith)
      _ ≤ Real.exp ((1 / 8 : ℝ) * (2 : ℝ) ^ m + 11) := Real.exp_le_exp.mpr (by linarith)
  have hbase_le : (q : ℝ) * (4000 * (8 : ℝ) ^ m / C₂_grid) / (shTopB k C₂_grid β_K r K j m) ^ 2 ≤
      Real.exp (-(2 * k * C₂_grid + 29 - (3 * k / 4) * x)) := by
    have hqβj : (q : ℝ) * βj ≤ 2 := by
      have h1 : (q : ℝ) * β_top ≤ 1 := by have := (le_div_iff₀ hβtop_pos).mp hq_hi; linarith
      have h2 := mul_le_mul_of_nonneg_left hβtop_ge (Nat.cast_nonneg q)
      linarith
    have h2m_eq : (2 : ℝ) ^ m = 2 * x := by dsimp only [m, x]; rw [pow_succ']
    rw [hB_sq]
    have hrew : (q : ℝ) * (4000 * (8 : ℝ) ^ m / C₂_grid) /
          (40000 / (C₂_grid * βj) * Real.exp (2 * k * C₂_grid + 40) * Real.exp (-(k / 4) * (2 : ℝ) ^ m)) =
        ((q : ℝ) * βj / 10) * (8 : ℝ) ^ m *
          Real.exp (-(2 * k * C₂_grid + 40)) * Real.exp ((k / 4) * (2 : ℝ) ^ m) := by
      rw [Real.exp_neg, show Real.exp (-(k / 4) * (2 : ℝ) ^ m) = (Real.exp ((k / 4) * (2 : ℝ) ^ m))⁻¹ by rw [← Real.exp_neg]; ring_nf]
      field_simp [(show C₂_grid ≠ 0 by linarith), hβj.ne', (Real.exp_pos _).ne']; ring
    rw [hrew]
    calc ((q : ℝ) * βj / 10) * (8 : ℝ) ^ m * Real.exp (-(2 * k * C₂_grid + 40)) * Real.exp ((k / 4) * (2 : ℝ) ^ m)
        ≤ 1 * Real.exp ((1 / 8 : ℝ) * (2 : ℝ) ^ m + 11) * Real.exp (-(2 * k * C₂_grid + 40)) *
            Real.exp ((k / 4) * (2 : ℝ) ^ m) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul (by linarith) h8m (by positivity) zero_le_one) (Real.exp_pos _).le) (Real.exp_pos _).le
      _ = Real.exp (((1 / 8 : ℝ) * (2 : ℝ) ^ m + 11) + -(2 * k * C₂_grid + 40) + (k / 4) * (2 : ℝ) ^ m) := by
          rw [one_mul, ← Real.exp_add, ← Real.exp_add]
      _ ≤ Real.exp (-(2 * k * C₂_grid + 29 - (3 * k / 4) * x)) := Real.exp_le_exp.mpr (by
          rw [h2m_eq]
          have : (1 / 4 : ℝ) * x ≤ (k / 4) * x := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
          linarith)
  have hpow_le : ((q : ℝ) * (4000 * (8 : ℝ) ^ m / C₂_grid) / (shTopB k C₂_grid β_K r K j m) ^ 2) ^ q ≤
      Real.exp (-(2 * k * C₂_grid + 27 + (k / 4) * x) / βj) := by
    have hD_pos : 0 ≤ 2 * k * C₂_grid + 29 - (3 * k / 4) * x := by
      have h1 : (3 * k / 4) * x ≤ (3 * k / 4) * C₂_grid := mul_le_mul_of_nonneg_left hx_le_C2 (by positivity)
      have h2 : 0 ≤ k * C₂_grid := by positivity
      linarith
    have hq_ge : (1 - 2 * ε) * (1 + x / C₂_grid) / βj ≤ (q : ℝ) := by
      have hε_sm : 0 ≤ 1 - 2 * ε := by linarith
      have := mul_le_mul_of_nonneg_left hinv_βtop hε_sm
      have hrew : (1 - 2 * ε) * (1 / β_top) = (1 - 2 * ε) / β_top := by ring
      rw [mul_div_assoc', hrew] at this; exact this.trans hq_lo
    have hprod_ge : 2 * k * C₂_grid + 29 + (k / 2) * x ≤ (1 + x / C₂_grid) * (2 * k * C₂_grid + 29 - (3 * k / 4) * x) := by
      have h1 : x / C₂_grid * (2 * k * C₂_grid) = 2 * k * x := by field_simp [(show C₂_grid ≠ 0 by linarith)]
      have h2 : x / C₂_grid * ((3 * k / 4) * x) ≤ (3 * k / 4) * x := by
        have hxc : x / C₂_grid ≤ 1 := (div_le_one (by linarith)).mpr hx_le_C2
        simpa using mul_le_mul_of_nonneg_right hxc (show 0 ≤ (3 * k / 4) * x by positivity)
      have h3 : 0 ≤ x / C₂_grid * 29 := by positivity
      have hexp : (1 + x / C₂_grid) * (2 * k * C₂_grid + 29 - (3 * k / 4) * x) =
          2 * k * C₂_grid + 29 - (3 * k / 4) * x + (x / C₂_grid * (2 * k * C₂_grid)) +
            x / C₂_grid * 29 - x / C₂_grid * ((3 * k / 4) * x) := by ring
      linarith
    calc _ ≤ (Real.exp (-(2 * k * C₂_grid + 29 - (3 * k / 4) * x))) ^ q := pow_le_pow_left₀ (by positivity) hbase_le q
      _ = Real.exp ((q : ℝ) * -(2 * k * C₂_grid + 29 - (3 * k / 4) * x)) := (Real.exp_nat_mul _ q).symm
      _ ≤ Real.exp (-(2 * k * C₂_grid + 27 + (k / 4) * x) / βj) := Real.exp_le_exp.mpr (by
          have h1 := mul_le_mul_of_nonneg_right hq_ge hD_pos
          have h2 := mul_le_mul_of_nonneg_left hprod_ge (show 0 ≤ (1 - 2 * ε) / βj by exact div_nonneg (by linarith) hβj.le)
          have h3 : (1 - 2 * ε) / βj * (2 * k * C₂_grid + 29 + (k / 2) * x) =
              (2 * k * C₂_grid + 29 + (k / 2) * x - 2 * ε * (2 * k * C₂_grid) - 58 * ε - ε * k * x) / βj := by ring
          have h4 : ε * k * x ≤ (k / 4) * x := by
            have := mul_le_mul_of_nonneg_right hε4 (show 0 ≤ k * x by positivity); linarith
          have h5 : (2 * k * C₂_grid + 27 + (k / 4) * x) / βj ≤
              (1 - 2 * ε) / βj * (2 * k * C₂_grid + 29 + (k / 2) * x) := by
            rw [h3]; refine div_le_div_of_nonneg_right ?_ hβj.le; linarith
          have h6 : (1 - 2 * ε) * (1 + x / C₂_grid) / βj * (2 * k * C₂_grid + 29 - (3 * k / 4) * x) =
              (1 - 2 * ε) / βj * ((1 + x / C₂_grid) * (2 * k * C₂_grid + 29 - (3 * k / 4) * x)) := by ring
          rw [neg_div, mul_neg, neg_le_neg_iff]; linarith)
  have h2m_eq : (2 : ℝ) ^ m = 2 * x := by dsimp only [m, x]; rw [pow_succ']
  have hm_le_2m : (m : ℝ) ≤ (1 / 10 : ℝ) * (2 : ℝ) ^ m / βj := by
    have h1 : (m : ℝ) ≤ 2 * (2 : ℝ) ^ m := by
      have hR : (m : ℝ) ≤ (2 : ℝ) ^ m := by exact_mod_cast Nat.le_of_lt (Nat.lt_two_pow_self (n := m))
      linarith [show (0 : ℝ) ≤ (2 : ℝ) ^ m by positivity]
    have hβ64' : βj ≤ 1 / 64 := hβj_le.trans hβ64
    rw [le_div_iff₀ hβj]
    have h2 := mul_le_mul h1 hβ64' hβj.le (by positivity)
    have h3 : (0 : ℝ) ≤ (2 : ℝ) ^ m := by positivity
    linarith
  have hB_pos : 0 < shTopB k C₂_grid β_K r K j m := by dsimp only [shTopB]; positivity
  calc _ ≤ Real.exp ((2 * k * C₂_grid + 2) / βj + (1 / 100 : ℝ) * (2 : ℝ) ^ m / βj) *
          Real.exp (-(2 * k * C₂_grid + 27 + (k / 4) * x) / βj) :=
        mul_le_mul (Real.exp_le_exp.mpr (by linarith)) (hbd.trans hpow_le)
          (div_nonneg (dirichletPolyDiag_nonneg _ _) (pow_nonneg hB_pos.le _)) (Real.exp_pos _).le
    _ = Real.exp (((2 * k * C₂_grid + 2) / βj + (1 / 100 : ℝ) * (2 : ℝ) ^ m / βj) +
          -(2 * k * C₂_grid + 27 + (k / 4) * x) / βj) := (Real.exp_add _ _).symm
    _ ≤ Real.exp (-4 / βj - (m : ℝ)) := Real.exp_le_exp.mpr (by
        rw [← add_div, ← add_div]
        have hstep : ((2 * k * C₂_grid + 2) + (1 / 100 : ℝ) * (2 : ℝ) ^ m + -(2 * k * C₂_grid + 27 + (k / 4) * x)) / βj ≤
            (-4 - (1 / 10 : ℝ) * (2 : ℝ) ^ m) / βj := by
          refine div_le_div_of_nonneg_right ?_ hβj.le
          rw [h2m_eq]
          have hx_nn : 0 ≤ x := by positivity
          have : (1 / 4 : ℝ) * x ≤ (k / 4) * x := mul_le_mul_of_nonneg_right (by linarith) hx_nn
          linarith
        rw [sub_div] at hstep; linarith)

/-- Decay helper for a nonempty top shell `(j, m)` in Region 2B. -/
private lemma sh_reg2B_decay_le {k C₂_grid β_K r A_step lam ε T : ℝ} {K j m : ℕ}
    (hk : 1 < k) (hC2 : 100 ≤ C₂_grid) (hβ : 0 < β_K) (hβ64 : β_K ≤ 1 / 64)
    (hr1 : 1 < r) (hr2 : r ≤ 2) (hr_eq : r - 1 = 1 / (2 * k * C₂_grid))
    (hA1 : 1 ≤ A_step) (hlam0 : 0 < lam) (hlam4 : lam ≤ 1 / 4) (hZ : Z_lam lam ≤ C₂_grid)
    (hε_eq : ε = 1 / (4 * k * C₂_grid)) (hβ_hi : β_K ≤ ε / 16)
    (hT : 1000 ≤ T) (hL_ratio : (2 / 3 : ℝ) * Real.log T ≤ L_T T)
    (hx0 : Real.exp 4 ≤ genCutoff β_K r K T 0) (hlog_x0 : 32 / Real.log (genCutoff β_K r K T 0) ≤ r - 1)
    (hPeel_top : 10 * k ^ 2 * A_step * Real.sqrt β_K ≤ 1 / 100)
    (hj1 : 1 ≤ j) (hjK : j ≤ K) (hne : (shTopIdx k r j m).Nonempty) :
    let βj := genBeta β_K r K j
    let βp := genBeta β_K r K (j - 1)
    let β_top := match m with | 0 => βj | m' + 1 => βj * r ^ (-((2 ^ m' * shTopWidth k : ℕ) : ℝ))
    let q := shTopQ k β_K r ε K j m
    let Xf := ⌊T ^ β_top⌋₊ ^ q
    Real.exp (2 * k * C₂_grid / βp + 1 / (50 * βp) + shPeelCost k β_K r A_step K (j - 1) (shTopIdx k r j m)) *
      (dirichletPolyDiag Xf (blockHomCoeff (shTopPrimes β_K r K T k j m) q
          (shDiffCoeff (genCutoff β_K r K T j) (shiftDelta T lam βj))) /
        (shTopB k C₂_grid β_K r K j m) ^ (2 * q)) ≤
      Real.exp (-4 / βj - (m : ℝ)) := by
  intro βj βp β_top q Xf
  have hTpos : 0 < T := by linarith
  have hT1 : (1 : ℝ) ≤ T := by linarith
  have hβj : 0 < βj := genBeta_pos hβ hr1 K j
  have hβj_le : βj ≤ β_K := genBeta_le_top hβ hr1 K j
  have hβp : 0 < βp := genBeta_pos hβ hr1 K (j - 1)
  have hβp_eq : βj = βp * r := by
    have h1 := genBeta_succ (β_K := β_K) hr1 (by omega : j - 1 < K)
    rw [Nat.sub_add_cancel hj1] at h1; dsimp only [βj, βp]; linarith
  have h80ε : 80 * ε ≤ 1 := by rw [hε_eq, show 80 * (1 / (4 * k * C₂_grid)) = 20 / (k * C₂_grid) by ring, div_le_one (by positivity)]; nlinarith
  have h2ε : 2 * ε * (2 * k * C₂_grid) = 1 := by
    rw [hε_eq]; field_simp [(show k ≠ 0 by linarith), (show C₂_grid ≠ 0 by linarith)]; ring
  have hpre_base : 2 * k * C₂_grid / βp + 1 / (50 * βp) ≤ (2 * k * C₂_grid + 2) / βj := by
    have h1 : 2 * k * C₂_grid / βp = (2 * k * C₂_grid * r) / βj := by
      rw [hβp_eq, mul_div_mul_right _ _ (by linarith : r ≠ 0)]
    have h2 : 2 * k * C₂_grid * r = 2 * k * C₂_grid + 1 := by
      rw [show r = 1 + (r - 1) by ring, hr_eq, mul_add, mul_one, mul_one_div_cancel (by positivity)]
    have h3 : 1 / (50 * βp) ≤ 1 / βj := by
      rw [hβp_eq, div_le_div_iff₀ (by positivity) (by positivity)]
      have : βp * r ≤ 2 * βp := by have := mul_le_mul_of_nonneg_left hr2 hβp.le; linarith
      linarith
    rw [h1, h2]
    have h4 : (2 * k * C₂_grid + 2) / βj = (2 * k * C₂_grid + 1) / βj + 1 / βj := by ring
    linarith
  have hpeel := shPeelCost_top_le (m := m) hk hβ hr1 hA1 hj1 hjK hPeel_top
  have hP_pr : ∀ p ∈ shTopPrimes β_K r K T k j m, Nat.Prime p := fun p hp => by
    obtain ⟨i, _, hpBi⟩ := Finset.mem_biUnion.mp hp; exact genBlock_prime β_K r K T i p hpBi
  have hP_le_fl : ∀ p ∈ shTopPrimes β_K r K T k j m, p ≤ ⌊T ^ β_top⌋₊ := fun p hp => by
    obtain ⟨i, hi, hpBi⟩ := Finset.mem_biUnion.mp hp
    have hpx : (p : ℝ) ≤ genCutoff β_K r K T i :=
      (by exact_mod_cast genBlock_le_cutoff β_K r K T i p hpBi : (p : ℝ) ≤ (⌊genCutoff β_K r K T i⌋₊ : ℝ)).trans
        (Nat.floor_le (Real.rpow_nonneg hTpos.le _))
    refine Nat.le_floor (hpx.trans (Real.rpow_le_rpow_of_exponent_le hT1 ?_))
    cases m with
    | zero => exact genBeta_mono hβ hr1 K (Finset.mem_Icc.mp (Finset.mem_filter.mp hi).1).2
    | succ m' =>
      have hhi := Finset.mem_filter.mp hi
      rw [genBeta_ratio hr1 (Finset.mem_Icc.mp hhi.1).2 hjK]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hr1.le (by
        have : ((2 ^ m' * shTopWidth k : ℕ) : ℝ) ≤ ((j - i : ℕ) : ℝ) := by exact_mod_cast hhi.2.1
        linarith)) hβj.le
  have hβtop_pos : 0 < β_top := by cases m <;> dsimp only [β_top] <;> positivity
  have hβtop_le : β_top ≤ βj := by
    cases m with
    | zero => exact le_rfl
    | succ m' =>
      dsimp only [β_top]
      have h1 : r ^ (-((2 ^ m' * shTopWidth k : ℕ) : ℝ)) ≤ 1 := by
        rw [Real.rpow_neg (by linarith), Real.rpow_natCast]
        exact inv_le_one_of_one_le₀ (one_le_pow₀ hr1.le)
      nlinarith
  have hfl1 : 1 ≤ ⌊T ^ β_top⌋₊ := by
    obtain ⟨i, hi⟩ := hne
    have hi0 : genBeta β_K r K 0 ≤ β_top := by
      cases m with
      | zero => exact genBeta_mono hβ hr1 K (Nat.zero_le j)
      | succ m' =>
        have hhi := Finset.mem_filter.mp hi
        calc genBeta β_K r K 0 ≤ genBeta β_K r K i := genBeta_mono hβ hr1 K (Nat.zero_le i)
          _ = βj * r ^ (-((j - i : ℕ) : ℝ)) := genBeta_ratio hr1 (Finset.mem_Icc.mp hhi.1).2 hjK
          _ ≤ βj * r ^ (-((2 ^ m' * shTopWidth k : ℕ) : ℝ)) := mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_exponent_le hr1.le (by
                have : ((2 ^ m' * shTopWidth k : ℕ) : ℝ) ≤ ((j - i : ℕ) : ℝ) := by exact_mod_cast hhi.2.1
                linarith)) hβj.le
    exact Nat.le_floor (by
      have h1 : (4 : ℝ) ≤ genCutoff β_K r K T 0 := (by linarith [Real.add_one_le_exp (4 : ℝ)] : (4 : ℝ) ≤ Real.exp 4).trans hx0
      have h2 := h1.trans (Real.rpow_le_rpow_of_exponent_le hT1 hi0)
      norm_num; linarith)
  have hXf_tr : ∀ n, isSmoothOn (shTopPrimes β_K r K T k j m) n → n.primeFactorsList.length ≤ q → n ≤ Xf :=
    fun n hsm hlen => genSmooth_le_pow hP_le_fl hfl1 hsm hlen
  have hvar := (shTopPrimes_disjoint_and_diag_le (m := m) hk hβ hβ64 hr1 hr_eq hlam0 hlam4 (by linarith) hZ hT
    hL_ratio hx0 hlog_x0 hj1 hjK).2
  have hB_pos : 0 < shTopB k C₂_grid β_K r K j m := by cases m <;> dsimp only [shTopB] <;> positivity
  have hbd := blockHom_diag_div_le hP_pr hXf_tr hvar (by positivity) hB_pos
  have hε4 : ε ≤ 1 / 4 := by rw [hε_eq, div_le_iff₀ (by positivity)]; nlinarith
  have hε0 : 0 < ε := by rw [hε_eq]; positivity
  have hq_hi : (q : ℝ) ≤ (1 - ε) / β_top := by
    cases m <;> exact Nat.floor_le (div_nonneg (by linarith) hβtop_pos.le)
  have hq_lo : (1 - 2 * ε) / β_top ≤ (q : ℝ) := by
    have h1 : (1 - ε) / β_top - 1 ≤ (q : ℝ) := by cases m <;> exact (Nat.sub_one_lt_floor _).le
    have h2 : 1 ≤ ε / β_top := (one_le_div hβtop_pos).mpr (by linarith [hβtop_le.trans (hβj_le.trans hβ_hi)])
    have h3 : (1 - 2 * ε) / β_top = (1 - ε) / β_top - ε / β_top := by ring
    linarith
  cases m with
  | zero =>
    have hB_sq : (shTopB k C₂_grid β_K r K j 0) ^ 2 =
        40000 / (C₂_grid * βj) * Real.exp (2 * k * C₂_grid + 40) := by
      dsimp only [shTopB]
      rw [mul_pow, mul_pow, mul_pow, Real.rpow_neg (by linarith), Real.rpow_neg hβj.le,
        inv_pow, inv_pow, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, Real.sq_sqrt (by linarith),
        Real.sq_sqrt hβj.le, ← Real.exp_nat_mul]
      have : ((2 : ℕ) : ℝ) * (k * C₂_grid + 20) = 2 * k * C₂_grid + 40 := by push_cast; ring
      rw [this]; field_simp [(show C₂_grid ≠ 0 by linarith), hβj.ne']; ring
    have hbase_le : (q : ℝ) * (4000 * (8 : ℝ) ^ 0 / C₂_grid) / (shTopB k C₂_grid β_K r K j 0) ^ 2 ≤
        Real.exp (-(2 * k * C₂_grid + 40)) := by
      rw [hB_sq, pow_zero, mul_one, Real.exp_neg, ← one_div]
      have hqβ : (q : ℝ) * βj ≤ 1 := by
        have := (le_div_iff₀ hβj).mp hq_hi; linarith
      rw [div_le_div_iff₀ (by positivity) (Real.exp_pos _)]
      have hrew : (q : ℝ) * (4000 / C₂_grid) * Real.exp (2 * k * C₂_grid + 40) =
          4000 * ((q : ℝ) * βj) * (Real.exp (2 * k * C₂_grid + 40) / (C₂_grid * βj)) := by
        field_simp [(show C₂_grid ≠ 0 by linarith), hβj.ne']
      have hrew2 : 1 * (40000 / (C₂_grid * βj) * Real.exp (2 * k * C₂_grid + 40)) =
          40000 * (Real.exp (2 * k * C₂_grid + 40) / (C₂_grid * βj)) := by ring
      rw [hrew, hrew2]
      exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have hpow_le : ((q : ℝ) * (4000 * (8 : ℝ) ^ 0 / C₂_grid) / (shTopB k C₂_grid β_K r K j 0) ^ 2) ^ q ≤
        Real.exp (-(2 * k * C₂_grid + 38) / βj) := by
      calc _ ≤ (Real.exp (-(2 * k * C₂_grid + 40))) ^ q := pow_le_pow_left₀ (by positivity) hbase_le q
        _ = Real.exp ((q : ℝ) * -(2 * k * C₂_grid + 40)) := (Real.exp_nat_mul _ q).symm
        _ ≤ Real.exp (-(2 * k * C₂_grid + 38) / βj) := Real.exp_le_exp.mpr (by
            have h1 := mul_le_mul_of_nonneg_right hq_lo (by positivity : 0 ≤ 2 * k * C₂_grid + 40)
            have hnum : (2 * k * C₂_grid + 38) / βj ≤ (1 - 2 * ε) / βj * (2 * k * C₂_grid + 40) := by
              rw [div_mul_eq_mul_div]; refine div_le_div_of_nonneg_right ?_ hβj.le
              have hexp : (1 - 2 * ε) * (2 * k * C₂_grid + 40) =
                  (2 * k * C₂_grid + 40) - (2 * ε * (2 * k * C₂_grid)) - 80 * ε := by ring
              linarith
            rw [neg_div, mul_neg, neg_le_neg_iff]; linarith)
    calc _ ≤ Real.exp ((2 * k * C₂_grid + 2) / βj + (1 / 100 : ℝ) * (2 : ℝ) ^ 0 / βj) *
            Real.exp (-(2 * k * C₂_grid + 38) / βj) :=
          mul_le_mul (Real.exp_le_exp.mpr (by linarith)) (hbd.trans hpow_le)
            (div_nonneg (dirichletPolyDiag_nonneg _ _) (by positivity)) (Real.exp_pos _).le
      _ = Real.exp (((2 * k * C₂_grid + 2) / βj + (1 / 100 : ℝ) * (2 : ℝ) ^ 0 / βj) + -(2 * k * C₂_grid + 38) / βj) :=
          (Real.exp_add _ _).symm
      _ ≤ Real.exp (-4 / βj - ((0 : ℕ) : ℝ)) := Real.exp_le_exp.mpr (by
          simp only [pow_zero, mul_one, Nat.cast_zero, sub_zero]
          rw [← add_div, ← add_div]; refine div_le_div_of_nonneg_right ?_ hβj.le; linarith)
  | succ m' =>
    exact sh_reg2B_decay_succ hk hC2 hβ hβ64 hr1 hr_eq hε_eq hε4 h80ε h2ε
      hpre_base hpeel hne hbd hq_hi hq_lo

/-- **Region-2B Evaluator (`sh_eval_reg2B_le`):**
Evaluates the double sum over `j ∈ Icc 1 K`, `m ∈ range (shTopMaxM r + 1)` via `sh_eval_reg2_modeI_le`,
capturing the exact super-geometric `exp(-(k/8) 2^m)` cancellation on the top shells! -/
theorem sh_eval_reg2B_le
    {C_bfm k C₂_grid C_const β_K r A_step M_w lam ε T : ℝ} {K : ℕ}
    (hCbfm : 0 < C_bfm) (hk : 1 < k) (hC2 : 100 ≤ C₂_grid) (hβ : 0 < β_K) (hβ64 : β_K ≤ 1 / 64)
    (hr1 : 1 < r) (hr2 : r ≤ 2) (hr_eq : r - 1 = 1 / (2 * k * C₂_grid))
    (hA1 : 1 ≤ A_step) (hMw1 : 1 ≤ M_w) (hlam0 : 0 < lam) (hlam4 : lam ≤ 1 / 4) (hZ : Z_lam lam ≤ C₂_grid)
    (hε0 : 0 < ε) (hε_eq : ε = 1 / (4 * k * C₂_grid))
    (hβ_hi : β_K ≤ ε / 16) (hβ_small : β_K ≤ (r - 1) ^ 2 / 4)
    (hPeel_top : 10 * k ^ 2 * A_step * Real.sqrt β_K ≤ 1 / 100)
    (hT : 1000 ≤ T) (hL_ratio : (2 / 3 : ℝ) * Real.log T ≤ L_T T)
    (hL2_big : max 1024 ((41 * (k ^ 2 + k + 10) * M_w ^ 3) ^ 5) ≤ L_2 T)
    (hx0 : Real.exp 4 ≤ genCutoff β_K r K T 0) (hlog_x0 : 32 / Real.log (genCutoff β_K r K T 0) ≤ r - 1)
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
      (∑ j ∈ Finset.Icc 1 K, ∑ m ∈ Finset.range (shTopMaxM r + 1),
        Real.exp (2 * k * (C₂_grid / genBeta β_K r K (j - 1) + C_const) +
            1 / (50 * genBeta β_K r K (j - 1)) + shPeelCost k β_K r A_step K (j - 1) (shTopIdx k r j m)) *
          shSqMajorantAt k β_K r A_step M_w lam ε K T (j - 1) (shTopIdx k r j m) ρ *
          (‖shDPoly (shTopPrimes β_K r K T k j m) (genCutoff β_K r K T j)
              (shiftDelta T lam (genBeta β_K r K j)) ρ‖ / shTopB k C₂_grid β_K r K j m) ^
            (2 * shTopQ k β_K r ε K j m)) ≤
      16 * C_bfm * C_k * Real.exp (2 * k * C_const) * T * L_T T *
        Real.exp (k ^ 2 * (Real.log (Real.log (T ^ β_K)) + 64)) := by
  intro C_k
  have hT1 : (1 : ℝ) ≤ T := by linarith
  have hTpos : 0 < T := by linarith
  have hε4 : ε ≤ 1 / 4 := by rw [hε_eq, div_le_iff₀ (by positivity)]; nlinarith
  have hx0_4 : 4 ≤ genCutoff β_K r K T 0 := (by linarith [Real.add_one_le_exp (4 : ℝ)] : (4 : ℝ) ≤ Real.exp 4).trans hx0
  have hLT_nn : 0 ≤ L_T T := (L_T_pos (by linarith [Real.pi_lt_four])).le
  have hswap : ∑ ρ ∈ zerosFinset T, (Zeta23.zeroMult ρ : ℝ) *
        (∑ j ∈ Finset.Icc 1 K, ∑ m ∈ Finset.range (shTopMaxM r + 1),
          Real.exp (2 * k * (C₂_grid / genBeta β_K r K (j - 1) + C_const) +
              1 / (50 * genBeta β_K r K (j - 1)) + shPeelCost k β_K r A_step K (j - 1) (shTopIdx k r j m)) *
            shSqMajorantAt k β_K r A_step M_w lam ε K T (j - 1) (shTopIdx k r j m) ρ *
            (‖shDPoly (shTopPrimes β_K r K T k j m) (genCutoff β_K r K T j)
                (shiftDelta T lam (genBeta β_K r K j)) ρ‖ / shTopB k C₂_grid β_K r K j m) ^
              (2 * shTopQ k β_K r ε K j m)) =
      Real.exp (2 * k * C_const) *
        ∑ j ∈ Finset.Icc 1 K, ∑ m ∈ Finset.range (shTopMaxM r + 1),
          Real.exp (2 * k * C₂_grid / genBeta β_K r K (j - 1) + 1 / (50 * genBeta β_K r K (j - 1)) +
              shPeelCost k β_K r A_step K (j - 1) (shTopIdx k r j m)) *
            ∑ ρ ∈ zerosFinset T, (Zeta23.zeroMult ρ : ℝ) *
              (shSqMajorantAt k β_K r A_step M_w lam ε K T (j - 1) (shTopIdx k r j m) ρ *
                (‖shDPoly (shTopPrimes β_K r K T k j m) (genCutoff β_K r K T j)
                    (shiftDelta T lam (genBeta β_K r K j)) ρ‖ / shTopB k C₂_grid β_K r K j m) ^
                  (2 * shTopQ k β_K r ε K j m)) := by
    simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun ρ _ => ?_
    rw [show 2 * k * (C₂_grid / genBeta β_K r K (j - 1) + C_const) + 1 / (50 * genBeta β_K r K (j - 1)) +
          shPeelCost k β_K r A_step K (j - 1) (shTopIdx k r j m) =
        2 * k * C_const + (2 * k * C₂_grid / genBeta β_K r K (j - 1) + 1 / (50 * genBeta β_K r K (j - 1)) +
          shPeelCost k β_K r A_step K (j - 1) (shTopIdx k r j m)) by ring, Real.exp_add]; ring
  rw [hswap]
  have hterm : ∀ j ∈ Finset.Icc 1 K, ∀ m ∈ Finset.range (shTopMaxM r + 1),
      Real.exp (2 * k * C₂_grid / genBeta β_K r K (j - 1) + 1 / (50 * genBeta β_K r K (j - 1)) +
          shPeelCost k β_K r A_step K (j - 1) (shTopIdx k r j m)) *
        ∑ ρ ∈ zerosFinset T, (Zeta23.zeroMult ρ : ℝ) *
          (shSqMajorantAt k β_K r A_step M_w lam ε K T (j - 1) (shTopIdx k r j m) ρ *
            (‖shDPoly (shTopPrimes β_K r K T k j m) (genCutoff β_K r K T j)
                (shiftDelta T lam (genBeta β_K r K j)) ρ‖ / shTopB k C₂_grid β_K r K j m) ^
              (2 * shTopQ k β_K r ε K j m)) ≤
      4 * C_bfm * C_k * T * L_T T * Real.exp (k ^ 2 * (Real.log (Real.log (T ^ β_K)) + 64)) *
        Real.exp (-4 / genBeta β_K r K j - (m : ℝ)) := by
    intro j hj m _
    obtain ⟨hj1, hjK⟩ := Finset.mem_Icc.mp hj
    set βj := genBeta β_K r K j
    set βp := genBeta β_K r K (j - 1)
    set q := shTopQ k β_K r ε K j m
    have hβj : 0 < βj := genBeta_pos hβ hr1 K j
    have hβj_le : βj ≤ β_K := genBeta_le_top hβ hr1 K j
    by_cases hne : (shTopIdx k r j m).Nonempty
    · set β_top := match m with | 0 => βj | m' + 1 => βj * r ^ (-((2 ^ m' * shTopWidth k : ℕ) : ℝ))
      set Xf := ⌊T ^ β_top⌋₊ ^ q
      have hβtop_pos : 0 < β_top := by cases m <;> dsimp only [β_top] <;> positivity
      have hβtop_le : β_top ≤ βj := by
        cases m with
        | zero => exact le_rfl
        | succ m' =>
          dsimp only [β_top]; rw [Real.rpow_neg (by linarith), Real.rpow_natCast]
          have : (r ^ (2 ^ m' * shTopWidth k))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hr1.le)
          nlinarith
      have hP_le_fl : ∀ p ∈ shTopPrimes β_K r K T k j m, p ≤ ⌊T ^ β_top⌋₊ := fun p hp => by
        obtain ⟨i, hi, hpBi⟩ := Finset.mem_biUnion.mp hp
        have hpx : (p : ℝ) ≤ genCutoff β_K r K T i :=
          (by exact_mod_cast genBlock_le_cutoff β_K r K T i p hpBi : (p : ℝ) ≤ (⌊genCutoff β_K r K T i⌋₊ : ℝ)).trans
            (Nat.floor_le (Real.rpow_nonneg hTpos.le _))
        refine Nat.le_floor (hpx.trans (Real.rpow_le_rpow_of_exponent_le hT1 ?_))
        cases m with
        | zero => exact genBeta_mono hβ hr1 K (Finset.mem_Icc.mp (Finset.mem_filter.mp hi).1).2
        | succ m' =>
          have hhi := Finset.mem_filter.mp hi
          rw [genBeta_ratio hr1 (Finset.mem_Icc.mp hhi.1).2 hjK]
          exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hr1.le (by
            have : ((2 ^ m' * shTopWidth k : ℕ) : ℝ) ≤ ((j - i : ℕ) : ℝ) := by exact_mod_cast hhi.2.1
            linarith)) hβj.le
      have hP_pr : ∀ p ∈ shTopPrimes β_K r K T k j m, Nat.Prime p ∧ (p : ℝ) ≤ T ^ β_K := fun p hp => by
        obtain ⟨i, _, hpBi⟩ := Finset.mem_biUnion.mp hp
        exact ⟨genBlock_prime β_K r K T i p hpBi,
          (by exact_mod_cast hP_le_fl p hp : (p : ℝ) ≤ (⌊T ^ β_top⌋₊ : ℝ)).trans
            ((Nat.floor_le (Real.rpow_nonneg hTpos.le _)).trans
              (Real.rpow_le_rpow_of_exponent_le hT1 (hβtop_le.trans hβj_le)))⟩
      have hP_djE : Disjoint ((Finset.range (j - 1 + 1)).biUnion (shBlockFilt β_K r K T (shTopIdx k r j m) 0))
          (shTopPrimes β_K r K T k j m) := by
        rw [Finset.disjoint_biUnion_left]; intro i _
        unfold shTopPrimes; rw [Finset.disjoint_biUnion_right]; intro i' hi'
        by_cases heq : i = i'
        · subst heq; simp [shBlockFilt, hi']
        · exact (genBlock_disjoint hβ hr1 hT1 K i i' heq).mono_left (shBlockFilt_subset _ _ _ _ _ _ _)
      have hP_djSq : ∀ m', Disjoint (sqShell (genCutoff β_K r K T (j - 1)) m') (shTopPrimes β_K r K T k j m) := fun m' => by
        have hgt := (shTopPrimes_disjoint_and_diag_le (m := m) hk hβ hβ64 hr1 hr_eq hlam0 hlam4 (by linarith) hZ hT
          hL_ratio hx0 hlog_x0 hj1 hjK).1
        rw [Finset.disjoint_left]; intro p hp1 hp2
        have hle : (p : ℝ) ≤ Real.sqrt (genCutoff β_K r K T (j - 1)) :=
          (by exact_mod_cast ((Finset.mem_Ioc.mp (Finset.mem_filter.mp hp1).1).2.trans (min_le_right _ _)) :
            (p : ℝ) ≤ (⌊Real.sqrt (genCutoff β_K r K T (j - 1))⌋₊ : ℝ)).trans (Nat.floor_le (Real.sqrt_nonneg _))
        linarith [hgt p hp2]
      have hfl1 : 1 ≤ ⌊T ^ β_top⌋₊ := by
        obtain ⟨i, hi⟩ := hne
        have hi0 : genBeta β_K r K 0 ≤ β_top := by
          cases m with
          | zero => exact genBeta_mono hβ hr1 K (Nat.zero_le j)
          | succ m' =>
            have hhi := Finset.mem_filter.mp hi
            calc genBeta β_K r K 0 ≤ genBeta β_K r K i := genBeta_mono hβ hr1 K (Nat.zero_le i)
              _ = βj * r ^ (-((j - i : ℕ) : ℝ)) := genBeta_ratio hr1 (Finset.mem_Icc.mp hhi.1).2 hjK
              _ ≤ βj * r ^ (-((2 ^ m' * shTopWidth k : ℕ) : ℝ)) := mul_le_mul_of_nonneg_left
                  (Real.rpow_le_rpow_of_exponent_le hr1.le (by
                    have : ((2 ^ m' * shTopWidth k : ℕ) : ℝ) ≤ ((j - i : ℕ) : ℝ) := by exact_mod_cast hhi.2.1
                    linarith)) hβj.le
        exact Nat.le_floor (by have := hx0_4.trans (Real.rpow_le_rpow_of_exponent_le hT1 hi0); norm_num; linarith)
      have hXf1 : 1 ≤ Xf := Nat.one_le_pow q _ hfl1
      have hXf_le : (Xf : ℝ) ≤ T ^ (1 - ε) := by
        have hq_hi : (q : ℝ) ≤ (1 - ε) / β_top := by
          cases m <;> exact Nat.floor_le (div_nonneg (by linarith) hβtop_pos.le)
        calc (Xf : ℝ) = (⌊T ^ β_top⌋₊ : ℝ) ^ q := Nat.cast_pow _ _
          _ ≤ (T ^ β_top) ^ q := pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le (Real.rpow_nonneg hTpos.le _)) q
          _ = T ^ (β_top * (q : ℝ)) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hTpos.le]
          _ ≤ T ^ (1 - ε) := Real.rpow_le_rpow_of_exponent_le hT1 (by rw [mul_comm]; exact (le_div_iff₀ hβtop_pos).mp hq_hi)
      have hXf_tr : ∀ n, isSmoothOn (shTopPrimes β_K r K T k j m) n → n.primeFactorsList.length ≤ q → n ≤ Xf :=
        fun n hsm hlen => genSmooth_le_pow hP_le_fl hfl1 hsm hlen
      have hB_pos : 0 < shTopB k C₂_grid β_K r K j m := by cases m <;> dsimp only [shTopB] <;> positivity
      have hdec := sh_reg2B_decay_le hk hC2 hβ hβ64 hr1 hr2 hr_eq hA1 hlam0 hlam4 hZ hε_eq hβ_hi hT hL_ratio
        hx0 hlog_x0 hPeel_top hj1 hjK hne
      have hev := sh_eval_reg2_modeI_le (ℓ := j - 1) (S := shTopIdx k r j m) (P_fail := shTopPrimes β_K r K T k j m)
        (c_fail := shDiffCoeff (genCutoff β_K r K T j) (shiftDelta T lam βj))
        (q_fail := q) (X_fail := Xf) (B_fail := shTopB k C₂_grid β_K r K j m)
        (E_pre := Real.exp (2 * k * C₂_grid / βp + 1 / (50 * βp) + shPeelCost k β_K r A_step K (j - 1) (shTopIdx k r j m)))
        (δ_dec := Real.exp (-4 / βj - (m : ℝ)))
        hCbfm (by linarith) hβ (by linarith) hr1 hMw1 hlam0 hε0 hε4 hβ_hi hT hL2_big hx0_4 hsmall_sp
        (hElen_k (j - 1) (by omega)) (hElen_2k (j - 1) (by omega)) hSmallLen hlogT_big hXlen_T hkeff_2k hMw
        hP_pr hP_djE hP_djSq hXf1 hXf_le hXf_tr hB_pos (Real.exp_pos _).le hdec hBFM hHom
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
      have hq1 : 1 ≤ q := by
        cases m with
        | zero => exact Nat.le_floor (by rw [Nat.cast_one, one_le_div hβj]; linarith [hβj_le.trans hβ64])
        | succ m' =>
          have hβtop_le : βj * r ^ (-((2 ^ m' * shTopWidth k : ℕ) : ℝ)) ≤ 1 / 64 := by
            have h1 : r ^ (-((2 ^ m' * shTopWidth k : ℕ) : ℝ)) ≤ 1 := by
              rw [Real.rpow_neg (by linarith), Real.rpow_natCast]; exact inv_le_one_of_one_le₀ (one_le_pow₀ hr1.le)
            exact (mul_le_of_le_one_right hβj.le h1).trans (hβj_le.trans hβ64)
          exact Nat.le_floor (by rw [Nat.cast_one, one_le_div (by positivity)]; linarith)
      have hzero : ∑ ρ ∈ zerosFinset T, (Zeta23.zeroMult ρ : ℝ) *
            (shSqMajorantAt k β_K r A_step M_w lam ε K T (j - 1) (shTopIdx k r j m) ρ *
              (‖shDPoly (shTopPrimes β_K r K T k j m) (genCutoff β_K r K T j)
                  (shiftDelta T lam βj) ρ‖ / shTopB k C₂_grid β_K r K j m) ^ (2 * q)) = 0 := by
        refine Finset.sum_eq_zero fun ρ _ => ?_
        have hP0 : shTopPrimes β_K r K T k j m = ∅ := by unfold shTopPrimes; rw [hne, Finset.biUnion_empty]
        rw [hP0]; simp [shDPoly, zero_pow (by omega : 2 * q ≠ 0)]
      rw [hzero, mul_zero]; positivity
  calc Real.exp (2 * k * C_const) * ∑ j ∈ Finset.Icc 1 K, ∑ m ∈ Finset.range (shTopMaxM r + 1), _
      ≤ Real.exp (2 * k * C_const) * ∑ j ∈ Finset.Icc 1 K, ∑ m ∈ Finset.range (shTopMaxM r + 1),
          (4 * C_bfm * C_k * T * L_T T * Real.exp (k ^ 2 * (Real.log (Real.log (T ^ β_K)) + 64)) *
            Real.exp (-4 / genBeta β_K r K j - (m : ℝ))) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j hj => Finset.sum_le_sum fun m hm => hterm j hj m hm)
          (Real.exp_pos _).le
    _ = (4 * C_bfm * C_k * Real.exp (2 * k * C_const) * T * L_T T *
          Real.exp (k ^ 2 * (Real.log (Real.log (T ^ β_K)) + 64))) *
        ((∑ j ∈ Finset.Icc 1 K, Real.exp (-4 / genBeta β_K r K j)) *
         (∑ m ∈ Finset.range (shTopMaxM r + 1), Real.exp (-(m : ℝ)))) := by
        simp_rw [sub_eq_add_neg, Real.exp_add, ← mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum]; ring
    _ ≤ (4 * C_bfm * C_k * Real.exp (2 * k * C_const) * T * L_T T *
          Real.exp (k ^ 2 * (Real.log (Real.log (T ^ β_K)) + 64))) * (2 * 2) := by
        have hsum_m : ∑ m ∈ Finset.range (shTopMaxM r + 1), Real.exp (-(m : ℝ)) ≤ 2 := by
          have heq : ∑ m ∈ Finset.range (shTopMaxM r + 1), Real.exp (-(m : ℝ)) =
              ∑ m ∈ Finset.range (shTopMaxM r + 1), (Real.exp (-1)) ^ m :=
            Finset.sum_congr rfl fun m _ => by rw [← Real.exp_nat_mul]; congr 1; ring
          rw [heq, geom_sum_eq (ne_of_lt (Real.exp_lt_one_iff.mpr (by norm_num)))]
          have he1 : Real.exp (-1) ≤ 1 / 2 := by
            rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos 1) (by norm_num)]; linarith [Real.exp_one_gt_d9]
          have hnn : 0 ≤ Real.exp (-1) ^ (shTopMaxM r + 1) := by positivity
          have hrew : (Real.exp (-1) ^ (shTopMaxM r + 1) - 1) / (Real.exp (-1) - 1) =
              (1 - Real.exp (-1) ^ (shTopMaxM r + 1)) / (1 - Real.exp (-1)) := by
            field_simp [(show Real.exp (-1) - 1 ≠ 0 by linarith), (show 1 - Real.exp (-1) ≠ 0 by linarith)]; ring
          rw [hrew]
          exact (div_le_div₀ zero_le_one (by linarith) (by norm_num : (0 : ℝ) < 1 / 2) (by linarith)).trans (by norm_num)
        exact mul_le_mul_of_nonneg_left (mul_le_mul (sum_exp_neg4_div_beta_le hβ hr1 hr2 hβ_small K)
          hsum_m (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le) (by norm_num)) (by positivity)
    _ = _ := by ring

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Non-vacuity witness: top-shell threshold `shTopB` is positive at concrete `k = 2, C₂ = 100, β_K = 1/16, r = 2, K = 3, j = 1, m = 2`. -/
example : 0 < shTopB 2 100 (1 / 16) 2 3 1 2 := by
  unfold shTopB
  have hβ : 0 < genBeta (1 / 16) 2 3 1 := genBeta_pos (by norm_num) (by norm_num) 3 1
  positivity

end MultiscaleBulk.ShavedHarper
