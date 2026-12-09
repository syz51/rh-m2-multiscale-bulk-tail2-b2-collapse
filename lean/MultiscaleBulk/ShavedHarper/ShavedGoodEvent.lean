/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import MultiscaleBulk.ShavedHarper.ShavedSqMajorant
import MultiscaleBulk.OptLambdaHarper.GenHarperPointwise

/-!
# Shaved Unweighted-Partition Harper — Good Event, Peeling & Region 4 (`ShavedGoodEvent`)

100% pure-Mathlib (`Bucket B = 0`, zero `sorry`, zero custom axioms) good event `shGoodAt`,
deterministic difference-budget bound `sh_D_sum_le_on_good`, block-peeling inequality `shG_peel_le`,
and Region-4 pointwise bound `sh_reg4_pointwise` reusing `MultiscaleBulk.OptLambdaHarper.genReg4Majorant`.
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
open MicroWindow.SeamC
  (c_prime c_primeSq P_x Q_sq_x primeSet primeSet_prime Z_lam Z_lam_nonneg W_delta)

namespace MultiscaleBulk.ShavedHarper

noncomputable section

/-! ## 1. Good Event `shGoodAt` & Deterministic `D_j` Sum Bound -/

/-- Level-`j` good event `𝒢_j` for the unweighted-partition Harper decomposition. -/
def shGoodAt (k C₂ β_K r A_step lam : ℝ) (K : ℕ) (T : ℝ) (j : ℕ) (s : ℂ) : Prop :=
  let x := genCutoff β_K r K T j
  let δ := shiftDelta T lam (genBeta β_K r K j)
  match j with
  | 0 =>
      ‖shGBlk β_K r K T 0 s‖ ≤ genA β_K r A_step 1 K 0 ∧
      ‖shDPoly (shB0LargeSet β_K r K T) x δ s‖ ≤ shB0B k β_K r K 0
  | j' + 1 =>
      ‖shGBlk β_K r K T (j' + 1) s‖ ≤ genA β_K r A_step 1 K (j' + 1) ∧
      ‖shDPoly (shB0LargeSet β_K r K T) x δ s‖ ≤ shB0B k β_K r K (j' + 1) ∧
      (∀ m ∈ Finset.range (shTopMaxM r + 1),
        ‖shDPoly (shTopPrimes β_K r K T k (j' + 1) m) x δ s‖ ≤ shTopB k C₂ β_K r K (j' + 1) m) ∧
      (∀ n ∈ Finset.Icc 1 (shLowMaxN β_K r K (j' + 1)),
        ‖shDPoly (shLowPrimes β_K r K T (j' + 1) n) x δ s‖ ≤ shLowB k C₂ β_K r K (j' + 1) n)

private lemma two_mul_le_two_pow (m : ℕ) : 2 * m ≤ 2 ^ m ∨ m = 0 := by
  induction m with
  | zero => exact Or.inr rfl
  | succ n ih =>
    rcases ih with h | rfl
    · left
      cases n with
      | zero => omega
      | succ n' =>
        have : 2 ^ (n' + 1 + 1) = 2 * 2 ^ (n' + 1) := by rw [pow_succ']
        have h2 : 2 ≤ 2 ^ (n' + 1) := by
          calc 2 = 2 ^ 1 := by norm_num
            _ ≤ 2 ^ (n' + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
        omega
    · left; norm_num

private lemma sum_shTopB_le {k C₂ β_K r : ℝ} {K j : ℕ}
    (hk : 1 < k) (hC2 : 1 ≤ C₂) (hβ : 0 < β_K) (hr1 : 1 < r) :
    ∑ m ∈ Finset.range (shTopMaxM r + 1), 2 * k * shTopB k C₂ β_K r K j m ≤
      4000 * k * C₂ ^ (-(1 / 2 : ℝ)) * Real.exp (k * C₂ + 20) * (genBeta β_K r K j) ^ (-(1 / 2 : ℝ)) := by
  set D : ℝ := 200 * C₂ ^ (-(1 / 2 : ℝ)) * Real.exp (k * C₂ + 20) * (genBeta β_K r K j) ^ (-(1 / 2 : ℝ))
  have hβj : 0 < genBeta β_K r K j := genBeta_pos hβ hr1 K j
  have hD_nn : 0 ≤ D := by dsimp only [D]; positivity
  have h45 : Real.exp (-(1 / 4 : ℝ)) ≤ 4 / 5 := by
    rw [Real.exp_neg]
    have h1 : (5 / 4 : ℝ) ≤ Real.exp (1 / 4) := by linarith [Real.add_one_le_exp (1 / 4 : ℝ)]
    have h2 := inv_anti₀ (by norm_num : (0 : ℝ) < 5 / 4) h1
    norm_num at h2; exact h2
  have hterm : ∀ m : ℕ, 2 * k * shTopB k C₂ β_K r K j m ≤ (2 * k * D) * (4 / 5 : ℝ) ^ m := by
    intro m
    cases m with
    | zero => dsimp only [shTopB, D]; simp
    | succ m =>
      dsimp only [shTopB]
      have hrew : 2 * k * (200 * C₂ ^ (-(1 / 2 : ℝ)) * Real.exp (k * C₂ + 20) *
          Real.exp (-(k / 8) * (2 : ℝ) ^ (m + 1)) * (genBeta β_K r K j) ^ (-(1 / 2 : ℝ))) =
          (2 * k * D) * Real.exp (-(k / 8) * (2 : ℝ) ^ (m + 1)) := by dsimp only [D]; ring
      rw [hrew]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have h2m : (2 * (m + 1) : ℕ) ≤ 2 ^ (m + 1) := by
        rcases two_mul_le_two_pow (m + 1) with h | h <;> [exact h; omega]
      have h2mR : 2 * ((m + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (m + 1) := by exact_mod_cast h2m
      have hexp : Real.exp (-(k / 8) * (2 : ℝ) ^ (m + 1)) ≤ Real.exp (-(1 / 4 : ℝ) * ((m + 1 : ℕ) : ℝ)) :=
        Real.exp_le_exp.mpr (by nlinarith)
      have hpow : Real.exp (-(1 / 4 : ℝ) * ((m + 1 : ℕ) : ℝ)) = Real.exp (-(1 / 4 : ℝ)) ^ (m + 1) := by
        rw [← Real.exp_nat_mul]; ring_nf
      exact hexp.trans (hpow ▸ pow_le_pow_left₀ (Real.exp_pos _).le h45 (m + 1))
  have hgeom : ∑ m ∈ Finset.range (shTopMaxM r + 1), (4 / 5 : ℝ) ^ m ≤ 5 := by
    rw [geom_sum_eq (by norm_num : (4 / 5 : ℝ) ≠ 1), show (4 / 5 : ℝ) - 1 = -(1 / 5) by norm_num]
    have hnn : 0 ≤ (4 / 5 : ℝ) ^ (shTopMaxM r + 1) := by positivity
    linarith
  calc ∑ m ∈ Finset.range (shTopMaxM r + 1), 2 * k * shTopB k C₂ β_K r K j m
      ≤ ∑ m ∈ Finset.range (shTopMaxM r + 1), (2 * k * D) * (4 / 5 : ℝ) ^ m := Finset.sum_le_sum fun m _ => hterm m
    _ = (2 * k * D) * ∑ m ∈ Finset.range (shTopMaxM r + 1), (4 / 5 : ℝ) ^ m := (Finset.mul_sum _ _ _).symm
    _ ≤ (2 * k * D) * 5 := mul_le_mul_of_nonneg_left hgeom (by positivity)
    _ ≤ 4000 * k * C₂ ^ (-(1 / 2 : ℝ)) * Real.exp (k * C₂ + 20) * (genBeta β_K r K j) ^ (-(1 / 2 : ℝ)) := by
        dsimp only [D]; nlinarith [hD_nn]

private lemma sum_shLowB_le {k C₂ β_K r : ℝ} {K j : ℕ}
    (hk : 0 < k) (hC2 : 1 ≤ C₂) (hβ : 0 < β_K) (hr1 : 1 < r) :
    ∑ n ∈ Finset.Icc 1 (shLowMaxN β_K r K j), 2 * k * shLowB k C₂ β_K r K j n ≤
      400 * k * C₂ * Real.exp (k * C₂ + 20) * (genBeta β_K r K j) ^ (-(1 / 2 : ℝ)) := by
  set D : ℝ := 100 * k * C₂ * Real.exp (k * C₂ + 20) * (genBeta β_K r K j) ^ (-(1 / 2 : ℝ))
  have hβj : 0 < genBeta β_K r K j := genBeta_pos hβ hr1 K j
  have hD_nn : 0 ≤ D := by dsimp only [D]; positivity
  have h34 : (2 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 3 / 4 := by
    rw [Real.rpow_neg (by norm_num), ← Real.sqrt_eq_rpow, inv_le_comm₀ (Real.sqrt_pos.mpr (by norm_num)) (by norm_num)]
    rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  have hterm : ∀ n : ℕ, 2 * k * shLowB k C₂ β_K r K j n ≤ D * (3 / 4 : ℝ) ^ n := fun n => by
    dsimp only [shLowB]
    have hrew : 2 * k * (50 * C₂ * (2 : ℝ) ^ (-(n : ℝ) / 2) * Real.exp (k * C₂ + 20) * (genBeta β_K r K j) ^ (-(1 / 2 : ℝ))) =
        D * (2 : ℝ) ^ (-(n : ℝ) / 2) := by dsimp only [D]; ring
    rw [hrew]
    have hpow : (2 : ℝ) ^ (-(n : ℝ) / 2) = ((2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ n := by
      rw [← Real.rpow_natCast ((2 : ℝ) ^ (-(1 / 2 : ℝ))) n, ← Real.rpow_mul (by norm_num)]; congr 1; ring
    rw [hpow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h34 n) hD_nn
  have hgeom : ∑ n ∈ Finset.Icc 1 (shLowMaxN β_K r K j), (3 / 4 : ℝ) ^ n ≤ 4 := by
    have hsub : Finset.Icc 1 (shLowMaxN β_K r K j) ⊆ Finset.range (shLowMaxN β_K r K j + 1) :=
      fun n hn => Finset.mem_range.mpr (by have := (Finset.mem_Icc.mp hn).2; omega)
    calc ∑ n ∈ Finset.Icc 1 (shLowMaxN β_K r K j), (3 / 4 : ℝ) ^ n
        ≤ ∑ n ∈ Finset.range (shLowMaxN β_K r K j + 1), (3 / 4 : ℝ) ^ n :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
      _ = ((3 / 4 : ℝ) ^ (shLowMaxN β_K r K j + 1) - 1) / ((3 / 4 : ℝ) - 1) :=
          geom_sum_eq (by norm_num : (3 / 4 : ℝ) ≠ 1) _
      _ ≤ 4 := by
          rw [show (3 / 4 : ℝ) - 1 = -(1 / 4) by norm_num]
          have : 0 ≤ (3 / 4 : ℝ) ^ (shLowMaxN β_K r K j + 1) := by positivity
          linarith
  calc ∑ n ∈ Finset.Icc 1 (shLowMaxN β_K r K j), 2 * k * shLowB k C₂ β_K r K j n
      ≤ ∑ n ∈ Finset.Icc 1 (shLowMaxN β_K r K j), D * (3 / 4 : ℝ) ^ n := Finset.sum_le_sum fun n _ => hterm n
    _ = D * ∑ n ∈ Finset.Icc 1 (shLowMaxN β_K r K j), (3 / 4 : ℝ) ^ n := (Finset.mul_sum _ _ _).symm
    _ ≤ D * 4 := mul_le_mul_of_nonneg_left hgeom hD_nn
    _ = 400 * k * C₂ * Real.exp (k * C₂ + 20) * (genBeta β_K r K j) ^ (-(1 / 2 : ℝ)) := by dsimp only [D]; ring

/-- **Good-Event `D_j` Budget Bound (`sh_D_sum_le_on_good`):**
On `shGoodAt ... j s` (`j ≤ K`), the entire difference `P_{x_j} - ∑_{i ≤ j} G_blk(i)` contributes
at most `1 / (50 * genBeta β_K r K j)` to `2 k Re P_{x_j}`! -/
lemma sh_D_sum_le_on_good {k C₂ β_K r A_step lam T γ : ℝ} {K j : ℕ}
    (hk : 1 < k) (hβ : 0 < β_K) (hβ64 : β_K ≤ 1 / 64) (hr1 : 1 < r)
    (hlam0 : 0 < lam) (hlam4 : lam ≤ 1 / 4) (hC2 : 1 ≤ C₂) (hZ : Z_lam lam ≤ C₂)
    (hT : 1000 ≤ T) (hL2 : 64 ≤ L_2 T) (hL_ratio : (2 / 3 : ℝ) * Real.log T ≤ L_T T)
    (hx0 : 2 ≤ genCutoff β_K r K T 0) (hjK : j ≤ K)
    (hTiny_small : 408 * k * C₂ * (L_2 T) ^ 2 ≤ (1 / 500 : ℝ) * Real.log T)
    (hTopB_small : 4000 * k * C₂ ^ (-(1 / 2 : ℝ)) * Real.exp (k * C₂ + 20) * Real.sqrt β_K ≤ 1 / 500)
    (hLowB_small : 400 * k * C₂ * Real.exp (k * C₂ + 20) * Real.sqrt β_K ≤ 1 / 500)
    (hgood : shGoodAt k C₂ β_K r A_step lam K T j (((1 / 2 : ℝ) : ℂ) + (γ : ℂ) * Complex.I)) :
    let s : ℂ := ((1 / 2 : ℝ) : ℂ) + (γ : ℂ) * Complex.I
    2 * k * (P_x (genCutoff β_K r K T j) (shiftDelta T lam (genBeta β_K r K j)) s).re ≤
      2 * k * (∑ i ∈ Finset.range (j + 1), shGBlk β_K r K T i s).re +
        1 / (50 * genBeta β_K r K j) := by
  intro s
  have hβj : 0 < genBeta β_K r K j := genBeta_pos hβ hr1 K j
  have hβj_le : genBeta β_K r K j ≤ β_K := genBeta_le_top hβ hr1 K j
  have hlogT : 0 < Real.log T := Real.log_pos (by linarith)
  have htiny_bd : 2 * k * (shDPoly (shTinySet β_K r K T) (genCutoff β_K r K T j)
      (shiftDelta T lam (genBeta β_K r K j)) s).re ≤ 1 / (500 * genBeta β_K r K j) := by
    have h1 := (Complex.re_le_norm _).trans (norm_shDPoly_tiny_le (γ := γ) hβ hβ64 hr1 hlam0 hlam4 hC2 hZ hT hL2 hL_ratio hx0 hjK)
    have h2 : 2 * k * (204 * C₂ * (L_2 T) ^ 2 / (genBeta β_K r K j * Real.log T)) =
        (408 * k * C₂ * (L_2 T) ^ 2 / Real.log T) / genBeta β_K r K j := by ring
    have h3 : 408 * k * C₂ * (L_2 T) ^ 2 / Real.log T ≤ 1 / 500 := (div_le_iff₀ hlogT).mpr hTiny_small
    have h4 : (408 * k * C₂ * (L_2 T) ^ 2 / Real.log T) / genBeta β_K r K j ≤ (1 / 500) / genBeta β_K r K j :=
      div_le_div_of_nonneg_right h3 hβj.le
    have h5 : (1 / 500 : ℝ) / genBeta β_K r K j = 1 / (500 * genBeta β_K r K j) := by ring
    nlinarith
  have hsr_mul : (genBeta β_K r K j) ^ (-(1 / 2 : ℝ)) = Real.sqrt (genBeta β_K r K j) / genBeta β_K r K j := by
    rw [Real.rpow_neg hβj.le, ← Real.sqrt_eq_rpow]
    have hsq := Real.mul_self_sqrt hβj.le
    field_simp [(Real.sqrt_pos.mpr hβj).ne', hβj.ne']; linarith
  have hsr_le : Real.sqrt (genBeta β_K r K j) ≤ Real.sqrt β_K := Real.sqrt_le_sqrt hβj_le
  cases j with
  | zero =>
    have hdecomp := P_x_zero_eq_shG_add_shD (lam := lam) hβ hr1 hT hx0 s
    rw [hdecomp, Finset.sum_range_one, Complex.add_re, Complex.add_re]
    have hB0_re : (shDPoly (shB0LargeSet β_K r K T) (genCutoff β_K r K T 0)
        (shiftDelta T lam (genBeta β_K r K 0)) s).re ≤ shB0B k β_K r K 0 :=
      (Complex.re_le_norm _).trans hgood.2
    have hB0_mul : 2 * k * shB0B k β_K r K 0 = 1 / (100 * genBeta β_K r K 0) := by
      unfold shB0B; field_simp [(show k ≠ 0 by linarith), hβj.ne']; ring
    have h150 : 1 / (500 * genBeta β_K r K 0) + 1 / (100 * genBeta β_K r K 0) ≤ 1 / (50 * genBeta β_K r K 0) := by
      have : 0 < 1 / genBeta β_K r K 0 := one_div_pos.mpr hβj
      have hrew1 : 1 / (500 * genBeta β_K r K 0) = (1 / 500) * (1 / genBeta β_K r K 0) := by ring
      have hrew2 : 1 / (100 * genBeta β_K r K 0) = (1 / 100) * (1 / genBeta β_K r K 0) := by ring
      have hrew3 : 1 / (50 * genBeta β_K r K 0) = (1 / 50) * (1 / genBeta β_K r K 0) := by ring
      linarith
    nlinarith
  | succ j' =>
    have hdecomp := P_x_eq_shG_add_shD_decomp (lam := lam) hk hβ hr1 hT hx0 (Nat.succ_pos j') hjK s
    rw [hdecomp, Complex.add_re, Complex.add_re, Complex.add_re, Complex.add_re]
    have hB0_re : 2 * k * (shDPoly (shB0LargeSet β_K r K T) (genCutoff β_K r K T (j' + 1))
        (shiftDelta T lam (genBeta β_K r K (j' + 1))) s).re ≤ 1 / (100 * genBeta β_K r K (j' + 1)) := by
      have h1 := (Complex.re_le_norm _).trans hgood.2.1
      have h2 : 2 * k * shB0B k β_K r K (j' + 1) = 1 / (100 * genBeta β_K r K (j' + 1)) := by
        unfold shB0B; field_simp [(show k ≠ 0 by linarith), hβj.ne']; ring
      nlinarith
    have htop_re : 2 * k * (∑ m ∈ Finset.range (shTopMaxM r + 1),
        shDPoly (shTopPrimes β_K r K T k (j' + 1) m) (genCutoff β_K r K T (j' + 1))
          (shiftDelta T lam (genBeta β_K r K (j' + 1))) s).re ≤ 1 / (500 * genBeta β_K r K (j' + 1)) := by
      rw [Complex.re_sum, Finset.mul_sum]
      calc _ ≤ ∑ m ∈ Finset.range (shTopMaxM r + 1), 2 * k * shTopB k C₂ β_K r K (j' + 1) m :=
            Finset.sum_le_sum fun m hm => mul_le_mul_of_nonneg_left ((Complex.re_le_norm _).trans (hgood.2.2.1 m hm)) (by positivity)
        _ ≤ 4000 * k * C₂ ^ (-(1 / 2 : ℝ)) * Real.exp (k * C₂ + 20) * (genBeta β_K r K (j' + 1)) ^ (-(1 / 2 : ℝ)) :=
            sum_shTopB_le hk hC2 hβ hr1
        _ = (4000 * k * C₂ ^ (-(1 / 2 : ℝ)) * Real.exp (k * C₂ + 20) * Real.sqrt (genBeta β_K r K (j' + 1))) /
              genBeta β_K r K (j' + 1) := by rw [hsr_mul]; ring
        _ ≤ (4000 * k * C₂ ^ (-(1 / 2 : ℝ)) * Real.exp (k * C₂ + 20) * Real.sqrt β_K) /
              genBeta β_K r K (j' + 1) :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsr_le (by positivity)) hβj.le
        _ ≤ (1 / 500) / genBeta β_K r K (j' + 1) := div_le_div_of_nonneg_right hTopB_small hβj.le
        _ = 1 / (500 * genBeta β_K r K (j' + 1)) := by ring
    have hlow_re : 2 * k * (∑ n ∈ Finset.Icc 1 (shLowMaxN β_K r K (j' + 1)),
        shDPoly (shLowPrimes β_K r K T (j' + 1) n) (genCutoff β_K r K T (j' + 1))
          (shiftDelta T lam (genBeta β_K r K (j' + 1))) s).re ≤ 1 / (500 * genBeta β_K r K (j' + 1)) := by
      rw [Complex.re_sum, Finset.mul_sum]
      calc _ ≤ ∑ n ∈ Finset.Icc 1 (shLowMaxN β_K r K (j' + 1)), 2 * k * shLowB k C₂ β_K r K (j' + 1) n :=
            Finset.sum_le_sum fun n hn => mul_le_mul_of_nonneg_left ((Complex.re_le_norm _).trans (hgood.2.2.2 n hn)) (by positivity)
        _ ≤ 400 * k * C₂ * Real.exp (k * C₂ + 20) * (genBeta β_K r K (j' + 1)) ^ (-(1 / 2 : ℝ)) :=
            sum_shLowB_le (by linarith) hC2 hβ hr1
        _ = (400 * k * C₂ * Real.exp (k * C₂ + 20) * Real.sqrt (genBeta β_K r K (j' + 1))) /
              genBeta β_K r K (j' + 1) := by rw [hsr_mul]; ring
        _ ≤ (400 * k * C₂ * Real.exp (k * C₂ + 20) * Real.sqrt β_K) / genBeta β_K r K (j' + 1) :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsr_le (by positivity)) hβj.le
        _ ≤ (1 / 500) / genBeta β_K r K (j' + 1) := div_le_div_of_nonneg_right hLowB_small hβj.le
        _ = 1 / (500 * genBeta β_K r K (j' + 1)) := by ring
    have hsum : 1 / (500 * genBeta β_K r K (j' + 1)) + 1 / (100 * genBeta β_K r K (j' + 1)) +
        1 / (500 * genBeta β_K r K (j' + 1)) + 1 / (500 * genBeta β_K r K (j' + 1)) ≤
        1 / (50 * genBeta β_K r K (j' + 1)) := by
      have : 0 < 1 / genBeta β_K r K (j' + 1) := one_div_pos.mpr hβj
      have h1 : 1 / (500 * genBeta β_K r K (j' + 1)) = (1 / 500) * (1 / genBeta β_K r K (j' + 1)) := by ring
      have h2 : 1 / (100 * genBeta β_K r K (j' + 1)) = (1 / 100) * (1 / genBeta β_K r K (j' + 1)) := by ring
      have h3 : 1 / (50 * genBeta β_K r K (j' + 1)) = (1 / 50) * (1 / genBeta β_K r K (j' + 1)) := by ring
      linarith
    nlinarith

/-! ## 2. Block Peeling & Region-4 Pointwise Bound -/

/-- Peeling identity: on `∀ i ≤ ℓ, ‖shGBlk i s‖ ≤ genA ... 1 K i`, splitting `∑_{i ≤ ℓ} G_blk(i)`
into `i ∉ S` and `i ∈ S` pays at most `shPeelCost k β_K r A_step K ℓ S`. -/
lemma shG_peel_le {k β_K r A_step T : ℝ} {K ℓ : ℕ} (hk : 0 < k) (S : Finset ℕ) (s : ℂ)
    (hgood : ∀ i ≤ ℓ, ‖shGBlk β_K r K T i s‖ ≤ genA β_K r A_step 1 K i) :
    2 * k * (∑ i ∈ Finset.range (ℓ + 1), shGBlk β_K r K T i s).re ≤
      2 * k * (∑ i ∈ Finset.range (ℓ + 1),
          ∑ p ∈ shBlockFilt β_K r K T S 0 i, shUnwCoeff p * (p : ℂ) ^ (-s)).re +
        shPeelCost k β_K r A_step K ℓ S := by
  have hsplit : ∑ i ∈ Finset.range (ℓ + 1), shGBlk β_K r K T i s =
      (∑ i ∈ Finset.range (ℓ + 1), ∑ p ∈ shBlockFilt β_K r K T S 0 i, shUnwCoeff p * (p : ℂ) ^ (-s)) +
      ∑ i ∈ (Finset.range (ℓ + 1)).filter (· ∈ S), shGBlk β_K r K T i s := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (ℓ + 1)) (· ∈ S), add_comm]
    congr 1
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (ℓ + 1)) (· ∈ S)]
    have h0 : ∑ i ∈ (Finset.range (ℓ + 1)).filter (· ∈ S),
        ∑ p ∈ shBlockFilt β_K r K T S 0 i, shUnwCoeff p * (p : ℂ) ^ (-s) = 0 :=
      Finset.sum_eq_zero fun i hi => by simp [shBlockFilt, (Finset.mem_filter.mp hi).2]
    rw [h0, zero_add]
    refine Finset.sum_congr rfl fun i hi => ?_
    unfold shBlockFilt shGBlk
    simp only [(Finset.mem_filter.mp hi).2, ↓reduceIte]
    have heq : (genBlock β_K r K T i).filter (fun p => 0 < p) = genBlock β_K r K T i :=
      Finset.filter_true_of_mem fun p hp => (genBlock_prime β_K r K T i p hp).pos
    rw [heq]
  rw [hsplit, Complex.add_re, mul_add]
  refine add_le_add le_rfl ?_
  rw [Complex.re_sum, Finset.mul_sum]
  unfold shPeelCost
  refine Finset.sum_le_sum fun i hi => ?_
  have hiℓ : i ≤ ℓ := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hi).1)
  exact mul_le_mul_of_nonneg_left ((Complex.re_le_norm _).trans (hgood i hiℓ)) (by positivity)

/-- Region-4 pointwise bound: if `W_delta > V_0`, then `exp(2 k W_delta) ≤ genReg4Majorant`. -/
lemma sh_reg4_pointwise {k C₂_bfh C₂_grid C_const β_K r M_w lam T γ : ℝ} {K : ℕ}
    (hk : 0 < k) (hC2_le : C₂_bfh ≤ C₂_grid) (hC2 : 1 ≤ C₂_grid) (hCconst : 0 ≤ C_const)
    (hβ : 0 < β_K) (hr1 : 1 < r) (hMw1 : 1 ≤ M_w) (hlam0 : 0 < lam) (hlam1 : lam ≤ 1)
    (hT : 1000 ≤ T) (hL2 : 64 ≤ L_2 T) (hL_ratio : (2 / 3 : ℝ) * Real.log T ≤ L_T T)
    (hβmin_le : genBetaMin lam T ≤ genBeta β_K r K 0) (hx_min : 4 ≤ T ^ genBetaMin lam T)
    (hCconst_le : 16 * (C_const + 1) ≤ genV0 C₂_grid β_K r K)
    (hVmax_big : 3 * M_w * (Real.log T) ^ (3 / 4 : ℝ) + C_const ≤ C₂_grid / genBetaMin lam T)
    (hMw : ∀ lam_eff u, lam ≤ lam_eff → 0 < u → u ≤ 1 → |w_lambda lam_eff u| ≤ M_w)
    (hBFH : ∀ β : ℝ, genBetaMin lam T ≤ β → β ≤ β_K →
      W_delta (alpha0 T) γ ≤
        (P_x (T ^ β) (shiftDelta T lam β) (((1 / 2 : ℝ) : ℂ) + (γ : ℂ) * Complex.I) +
         Q_sq_x (T ^ β) (shiftDelta T lam β) (((1 / 2 : ℝ) : ℂ) + (γ : ℂ) * Complex.I)).re +
          C₂_bfh / β + C_const)
    (hW_gt : genV0 C₂_grid β_K r K < W_delta (alpha0 T) γ) :
    Real.exp (2 * k * W_delta (alpha0 T) γ) ≤
      genReg4Majorant k C₂_grid β_K r lam K T (((1 / 2 : ℝ) : ℂ) + (γ : ℂ) * Complex.I) := by
  set s : ℂ := ((1 / 2 : ℝ) : ℂ) + (γ : ℂ) * Complex.I
  have hβmin_pos : 0 < genBetaMin lam T := genBetaMin_pos hlam0 hT
  have hW_le_max : W_delta (alpha0 T) γ ≤ genVMax C₂_grid lam T :=
    gen_W_delta_le_genVMax hlam0 hlam1 hC2_le hC2 hMw1 hT hL2 hx_min hL_ratio hVmax_big hMw
      (hBFH _ le_rfl (hβmin_le.trans (genBeta_le_top hβ hr1 K 0)))
  set n := Nat.floor (W_delta (alpha0 T) γ)
  have hV0_ge16 : 16 ≤ genV0 C₂_grid β_K r K := by linarith
  have hn_in : n ∈ Finset.Icc (Nat.floor (genV0 C₂_grid β_K r K)) (Nat.ceil (genVMax C₂_grid lam T)) :=
    Finset.mem_Icc.mpr ⟨Nat.floor_mono hW_gt.le, (Nat.floor_le_ceil _).trans (Nat.ceil_mono hW_le_max)⟩
  have hn_ge_half : genV0 C₂_grid β_K r K / 2 ≤ (n : ℝ) := by
    have h1 : W_delta (alpha0 T) γ - 1 ≤ (n : ℝ) := (Nat.sub_one_lt_floor _).le
    linarith
  set βn := genReg4Beta C₂_grid n
  have hW_lt_n1 : W_delta (alpha0 T) γ ≤ (n : ℝ) + 1 := (Nat.lt_floor_add_one _).le
  have hn_le_W : (n : ℝ) ≤ W_delta (alpha0 T) γ := Nat.floor_le (by linarith)
  have hβn_hi : βn ≤ β_K := by
    have h1 : βn ≤ genBeta β_K r K 0 := by
      unfold βn genReg4Beta
      have hβ0_pos : 0 < genBeta β_K r K 0 := genBeta_pos hβ hr1 K 0
      rw [div_le_iff₀ (by positivity)]
      have hV0_lt : genV0 C₂_grid β_K r K < (n : ℝ) + 1 := lt_trans hW_gt (Nat.lt_floor_add_one _)
      unfold genV0 at hV0_lt
      have := (div_lt_iff₀ hβ0_pos).mp hV0_lt; linarith
    exact h1.trans (genBeta_le_top hβ hr1 K 0)
  have hβn_lo : genBetaMin lam T ≤ βn := by
    unfold βn genReg4Beta
    rw [le_div_iff₀ (by positivity)]
    have h3 : (n : ℝ) ≤ 2 * C₂_grid / genBetaMin lam T := hn_le_W.trans hW_le_max
    have h1 : (n : ℝ) + 1 ≤ 2 * (2 * C₂_grid / genBetaMin lam T) := by linarith
    have h2 := (le_div_iff₀ hβmin_pos).mp (show ((n : ℝ) + 1) / 2 ≤ 2 * C₂_grid / genBetaMin lam T by linarith)
    linarith
  have hbfh_n := hBFH βn hβn_lo hβn_hi
  have hC2n : C₂_bfh / βn ≤ (n : ℝ) / 4 + 1 / 4 := by
    unfold βn genReg4Beta
    have h1 : C₂_bfh / (4 * C₂_grid / ((n : ℝ) + 1)) ≤ C₂_grid / (4 * C₂_grid / ((n : ℝ) + 1)) :=
      div_le_div_of_nonneg_right hC2_le (by positivity)
    have h2 : C₂_grid / (4 * C₂_grid / ((n : ℝ) + 1)) = ((n : ℝ) + 1) / 4 := by
      field_simp [(show C₂_grid ≠ 0 by linarith), (show (n : ℝ) + 1 ≠ 0 by positivity)]
    linarith
  have hPQ_big : (n : ℝ) / 2 ≤ (P_x (T ^ βn) (shiftDelta T lam βn) s + Q_sq_x (T ^ βn) (shiftDelta T lam βn) s).re := by
    linarith
  have hdisj : (n : ℝ) / 4 ≤ ‖P_x (T ^ βn) (shiftDelta T lam βn) s‖ ∨
      (n : ℝ) / 4 ≤ ‖Q_sq_x (T ^ βn) (shiftDelta T lam βn) s‖ := by
    by_contra hnot; push Not at hnot
    have h1 := (Complex.re_le_norm (P_x (T ^ βn) (shiftDelta T lam βn) s)).trans_lt hnot.1
    have h2 := (Complex.re_le_norm (Q_sq_x (T ^ βn) (shiftDelta T lam βn) s)).trans_lt hnot.2
    rw [Complex.add_re] at hPQ_big; linarith only [h1, h2, hPQ_big]
  set xn := T ^ βn; set δn := shiftDelta T lam βn
  set mp := genReg4MP C₂_grid n; set mq := genReg4MQ C₂_grid n
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hbr : 1 ≤ ‖dirichletPolyAt (⌊xn⌋₊ ^ mp) (blockHomCoeff (primeSet xn) mp (c_prime xn δn)) s‖ ^ 2 /
        ((n : ℝ) / 4) ^ (2 * mp) +
      ‖dirichletPolyAt (⌊xn⌋₊ ^ mq) (sqHomCoeff (primeSet (Real.sqrt xn)) mq (c_primeSq xn δn)) s‖ ^ 2 /
        ((n : ℝ) / 4) ^ (2 * mq) := by
    rcases hdisj with hP | hQ
    · have hev : dirichletPolyAt (⌊xn⌋₊ ^ mp) (blockHomCoeff (primeSet xn) mp (c_prime xn δn)) s = (P_x xn δn s) ^ mp := by
        have hxn4 : 4 ≤ xn := hx_min.trans (Real.rpow_le_rpow_of_exponent_le (by linarith only [hT]) hβn_lo)
        have hX : ∀ m : ℕ, isSmoothOn (primeSet xn) m → m.primeFactorsList.length ≤ mp → m ≤ ⌊xn⌋₊ ^ mp :=
          fun m hsm hlen => genSmooth_le_pow (fun p hp => (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2)
            (Nat.le_floor (by norm_num; linarith only [hxn4])) hsm hlen
        simpa [P_x] using dirichletPolyAt_blockHom_eq (primeSet_prime xn) mp (⌊xn⌋₊ ^ mp) _ s hX
      rw [hev, norm_pow, ← pow_mul, mul_comm mp 2]
      have h1 : 1 ≤ ‖P_x xn δn s‖ ^ (2 * mp) / ((n : ℝ) / 4) ^ (2 * mp) := by
        rw [one_le_div (by positivity)]; exact pow_le_pow_left₀ (by positivity) hP _
      have h2 : 0 ≤ ‖dirichletPolyAt (⌊xn⌋₊ ^ mq) (sqHomCoeff (primeSet (Real.sqrt xn)) mq (c_primeSq xn δn)) s‖ ^ 2 /
          ((n : ℝ) / 4) ^ (2 * mq) := by positivity
      linarith
    · have hev : dirichletPolyAt (⌊xn⌋₊ ^ mq) (sqHomCoeff (primeSet (Real.sqrt xn)) mq (c_primeSq xn δn)) s =
          (Q_sq_x xn δn s) ^ mq := by
        have hX : ∀ q, isSmoothOn (primeSet (Real.sqrt xn)) q → q.primeFactorsList.length ≤ mq →
            q ^ 2 ≤ ⌊xn⌋₊ ^ mq := fun q hsm hlen => by
          have hxn4 : 4 ≤ xn := hx_min.trans (Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ T) hβn_lo)
          have hq : q ≤ ⌊Real.sqrt xn⌋₊ ^ mq :=
            genSmooth_le_pow (fun p hp => (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2)
              (Nat.le_floor (by
                have : (2 : ℝ) ≤ Real.sqrt xn := by
                  rw [show (2 : ℝ) = Real.sqrt 4 by norm_num]; exact Real.sqrt_le_sqrt hxn4
                norm_num; linarith)) hsm hlen
          have hsq : ⌊Real.sqrt xn⌋₊ ^ 2 ≤ ⌊xn⌋₊ := by
            have h1 : (⌊Real.sqrt xn⌋₊ : ℝ) ^ 2 ≤ xn :=
              (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le (Real.sqrt_nonneg _)) 2).trans_eq
                (Real.sq_sqrt (Real.rpow_nonneg (by linarith) _))
            exact Nat.le_floor (by exact_mod_cast h1)
          calc q ^ 2 ≤ (⌊Real.sqrt xn⌋₊ ^ mq) ^ 2 := Nat.pow_le_pow_left hq 2
            _ = (⌊Real.sqrt xn⌋₊ ^ 2) ^ mq := by rw [← pow_mul, ← pow_mul, mul_comm]
            _ ≤ ⌊xn⌋₊ ^ mq := Nat.pow_le_pow_left hsq mq
        simpa [Q_sq_x] using dirichletPolyAt_sqHom_eq (primeSet_prime (Real.sqrt xn)) mq (⌊xn⌋₊ ^ mq) _ s hX
      rw [hev, norm_pow, ← pow_mul, mul_comm mq 2]
      have h1 : 1 ≤ ‖Q_sq_x xn δn s‖ ^ (2 * mq) / ((n : ℝ) / 4) ^ (2 * mq) := by
        rw [one_le_div (by positivity)]; exact pow_le_pow_left₀ (by positivity) hQ _
      have h2 : 0 ≤ ‖dirichletPolyAt (⌊xn⌋₊ ^ mp) (blockHomCoeff (primeSet xn) mp (c_prime xn δn)) s‖ ^ 2 /
          ((n : ℝ) / 4) ^ (2 * mp) := by positivity
      linarith
  have hterm : Real.exp (2 * k * W_delta (alpha0 T) γ) ≤
      Real.exp (2 * k * ((n : ℝ) + 1)) *
        (‖dirichletPolyAt (⌊xn⌋₊ ^ mp) (blockHomCoeff (primeSet xn) mp (c_prime xn δn)) s‖ ^ 2 /
            ((n : ℝ) / 4) ^ (2 * mp) +
          ‖dirichletPolyAt (⌊xn⌋₊ ^ mq) (sqHomCoeff (primeSet (Real.sqrt xn)) mq (c_primeSq xn δn)) s‖ ^ 2 /
            ((n : ℝ) / 4) ^ (2 * mq)) :=
    (show Real.exp (2 * k * W_delta (alpha0 T) γ) ≤ Real.exp (2 * k * ((n : ℝ) + 1)) * 1 by
      rw [mul_one]; exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hW_lt_n1 (by positivity))).trans
      (mul_le_mul_of_nonneg_left hbr (Real.exp_pos _).le)
  exact hterm.trans (Finset.single_le_sum (f := fun m : ℕ =>
      Real.exp (2 * k * ((m : ℝ) + 1)) *
        (‖dirichletPolyAt (⌊T ^ genReg4Beta C₂_grid m⌋₊ ^ genReg4MP C₂_grid m)
            (blockHomCoeff (primeSet (T ^ genReg4Beta C₂_grid m)) (genReg4MP C₂_grid m)
              (c_prime (T ^ genReg4Beta C₂_grid m) (shiftDelta T lam (genReg4Beta C₂_grid m)))) s‖ ^ 2 /
            ((m : ℝ) / 4) ^ (2 * genReg4MP C₂_grid m) +
          ‖dirichletPolyAt (⌊T ^ genReg4Beta C₂_grid m⌋₊ ^ genReg4MQ C₂_grid m)
            (sqHomCoeff (primeSet (Real.sqrt (T ^ genReg4Beta C₂_grid m))) (genReg4MQ C₂_grid m)
              (c_primeSq (T ^ genReg4Beta C₂_grid m) (shiftDelta T lam (genReg4Beta C₂_grid m)))) s‖ ^ 2 /
            ((m : ℝ) / 4) ^ (2 * genReg4MQ C₂_grid m)))
    (fun _ _ => by positivity) hn_in)

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Non-vacuity witness: `shG_peel_le` bounds `shGBlk` with peeling cost `shPeelCost` on concrete parameters. -/
example (s : ℂ) (hgood : ∀ i ≤ 0, ‖shGBlk (1 / 64) 2 0 1000 i s‖ ≤ genA (1 / 64) 2 10 1 0 i) :
    2 * (2 : ℝ) * (∑ i ∈ Finset.range 1, shGBlk (1 / 64) 2 0 1000 i s).re ≤
      2 * (2 : ℝ) * (∑ i ∈ Finset.range 1,
          ∑ p ∈ shBlockFilt (1 / 64) 2 0 1000 ∅ 0 i, shUnwCoeff p * (p : ℂ) ^ (-s)).re +
        shPeelCost 2 (1 / 64) 2 10 0 0 ∅ :=
  shG_peel_le (by norm_num) ∅ s hgood

end MultiscaleBulk.ShavedHarper
