/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import MultiscaleBulk.ShavedHarper.ShavedShellsVar
import MultiscaleBulk.OptLambdaHarper.GenHarperEvalHelpers

/-!
# Shaved Unweighted-Partition Harper — Unweighted Exponential Setup (`ShavedSqSetup`)

100% pure-Mathlib (`Bucket B = 0`, zero `sorry`, zero custom axioms) unweighted prime-block
exponential coefficients `shExpCoeff` (`M_w = 1`, `S_var = 64`, `k_eff = k'`) supporting
arbitrary excluded block-index sets `S : Finset ℕ` and prime cutoffs `cut : ℕ`, together with
shell thresholds/exponents and the universal `exp_two_mul_shG_le_shExp` truncation bound.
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
  (c_prime c_primeSq P_x Q_sq_x primeSet primeSet_prime Z_lam Z_lam_nonneg)

namespace MultiscaleBulk.ShavedHarper

noncomputable section

/-! ## 1. Filtered Unweighted Blocks, `shExpCoeff`, Shell Thresholds & Exponents -/

/-- Unweighted block `i` excluding index set `S` and filtering primes `> cut`. -/
def shBlockFilt (β_K r : ℝ) (K : ℕ) (T : ℝ) (S : Finset ℕ) (cut : ℕ) (i : ℕ) : Finset ℕ :=
  if i ∈ S then ∅ else (genBlock β_K r K T i).filter (fun p => cut < p)

/-- Unweighted multi-exponential Dirichlet coefficient (`M_w = 1`, `shUnwCoeff = -1`) for `0..ℓ`
with excluded block indices `S` and lower prime cutoff `cut`. -/
def shExpCoeff (k' β_K r A_step : ℝ) (K : ℕ) (T : ℝ) (ℓ : ℕ) (S : Finset ℕ) (cut : ℕ) : ℕ → ℂ :=
  multiExpCoeff (shBlockFilt β_K r K T S cut) k' (genR k' β_K r A_step 1 K) shUnwCoeff (ℓ + 1)

/-- Top-shell difference threshold `B_{j,m}^{top}` with super-geometric decay `exp(-(k/8) * 2^m)`. -/
def shTopB (k C₂ β_K r : ℝ) (K j : ℕ) : ℕ → ℝ
  | 0 => 200 * C₂ ^ (-(1 / 2 : ℝ)) * Real.exp (k * C₂ + 20) * (genBeta β_K r K j) ^ (-(1 / 2 : ℝ))
  | m + 1 =>
    200 * C₂ ^ (-(1 / 2 : ℝ)) * Real.exp (k * C₂ + 20) *
      Real.exp (-(k / 8) * (2 : ℝ) ^ (m + 1)) * (genBeta β_K r K j) ^ (-(1 / 2 : ℝ))

/-- Lower-shell difference threshold `B_{j,n}^{low}` (`n ≥ 1`). -/
def shLowB (k C₂ β_K r : ℝ) (K j n : ℕ) : ℝ :=
  50 * C₂ * (2 : ℝ) ^ (-(n : ℝ) / 2) * Real.exp (k * C₂ + 20) * (genBeta β_K r K j) ^ (-(1 / 2 : ℝ))

/-- Block-`0` large-prime difference threshold `B_j^{B0} = 1 / (200 k β_j)`. -/
def shB0B (k β_K r : ℝ) (K j : ℕ) : ℝ :=
  1 / (200 * k * genBeta β_K r K j)

/-- Top-shell moment degree `q_{j,m}^{top}` exploiting `p ≤ T^{β_j r^{-2^{m-1} s₀}}` for `m ≥ 1`. -/
def shTopQ (k β_K r ε : ℝ) (K j : ℕ) : ℕ → ℕ
  | 0 => genM β_K r ε K j
  | m + 1 => Nat.floor ((1 - ε) / (genBeta β_K r K j * r ^ (-((2 ^ m * shTopWidth k : ℕ) : ℝ))))

/-- Lower-shell moment degree `q_{j,n}^{low} = ⌊(1 - ε) / (2 * β_j / 2^n)⌋₊` (`X_n² ≤ T^{1 - ε}`). -/
def shLowQ (β_K r ε : ℝ) (K j n : ℕ) : ℕ :=
  Nat.floor ((1 - ε) / (2 * (genBeta β_K r K j / (2 : ℝ) ^ n)))

/-- Block-`0` moment degree `q_0^{B0} = ⌊(1 - ε) / (2 β_0)⌋₊` (`X_0² ≤ T^{1 - ε}`). -/
def shB0Q (β_K r ε : ℝ) (K : ℕ) : ℕ :=
  Nat.floor ((1 - ε) / (2 * genBeta β_K r K 0))

/-- Deterministic peeling cost `∑_{i ≤ ℓ, i ∈ S} 2 k A_i` for excluding blocks `S` from `G_{x_ℓ}`. -/
def shPeelCost (k β_K r A_step : ℝ) (K ℓ : ℕ) (S : Finset ℕ) : ℝ :=
  ∑ i ∈ (Finset.range (ℓ + 1)).filter (· ∈ S), 2 * k * genA β_K r A_step 1 K i

/-! ## 2. Universal Structural, Diagonal & Prime-Power Recursion Lemmas for `shExpCoeff` -/

lemma shBlockFilt_subset (β_K r : ℝ) (K : ℕ) (T : ℝ) (S : Finset ℕ) (cut i : ℕ) :
    shBlockFilt β_K r K T S cut i ⊆ genBlock β_K r K T i := by
  unfold shBlockFilt; split_ifs
  · exact Finset.empty_subset _
  · exact Finset.filter_subset _ _

lemma shBlockFilt_prime (β_K r : ℝ) (K : ℕ) (T : ℝ) (S : Finset ℕ) (cut i p : ℕ)
    (hp : p ∈ shBlockFilt β_K r K T S cut i) : Nat.Prime p :=
  genBlock_prime β_K r K T i p (shBlockFilt_subset β_K r K T S cut i hp)

lemma shBlockFilt_disjoint {β_K r T : ℝ} (hβ : 0 < β_K) (hr1 : 1 < r) (hT1 : 1 ≤ T) (K : ℕ)
    (S : Finset ℕ) (cut i j : ℕ) (hij : i ≠ j) :
    Disjoint (shBlockFilt β_K r K T S cut i) (shBlockFilt β_K r K T S cut j) :=
  (genBlock_disjoint hβ hr1 hT1 K i j hij).mono
    (shBlockFilt_subset β_K r K T S cut i) (shBlockFilt_subset β_K r K T S cut j)

lemma shBlockFilt_smooth_trunc {β_K r T : ℝ} (hβ : 0 < β_K) (hr1 : 1 < r) (hT : 1000 ≤ T)
    (K : ℕ) (S : Finset ℕ) (cut : ℕ) (hx0 : 4 ≤ genCutoff β_K r K T 0) (R : ℕ → ℕ) :
    ∀ i n, isSmoothOn (shBlockFilt β_K r K T S cut i) n → n.primeFactorsList.length ≤ R i →
      n ≤ ⌊genCutoff β_K r K T i⌋₊ ^ R i := fun i n hsm hlen =>
  genSmooth_le_pow (fun p hp => genBlock_le_cutoff β_K r K T i p (shBlockFilt_subset β_K r K T S cut i hp))
    (Nat.le_floor (by
      have h := hx0.trans (genCutoff_mono hβ hr1 (by linarith : (1 : ℝ) ≤ T) K (Nat.zero_le i))
      norm_num; linarith)) hsm hlen

lemma shBlockFilt_disjoint_sqShell {β_K r T : ℝ} (_hβ : 0 < β_K) (_hr1 : 1 < r) (_hT1 : 1 ≤ T) (K : ℕ)
    (S : Finset ℕ) (m : ℕ) (x : ℝ) (i : ℕ) :
    Disjoint (shBlockFilt β_K r K T S (2 ^ (m + 1)) i) (sqShell x m) := by
  rw [Finset.disjoint_left]
  intro p hp1 hp2
  unfold shBlockFilt at hp1
  split_ifs at hp1 with hi
  · simp at hp1
  · have hgt : 2 ^ (m + 1) < p := (Finset.mem_filter.mp hp1).2
    have hle : p ≤ 2 ^ (m + 1) := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp2).1).2.trans (min_le_left _ _)
    omega

/-- Universal diagonal bound for `shExpCoeff` (`S_var = 64`, completely independent of `C₂` and `S`!). -/
lemma shExpCoeff_diag_le {k' β_K r A_step T : ℝ} {K ℓ : ℕ} {S : Finset ℕ} {cut : ℕ}
    (hβ : 0 < β_K) (hr1 : 1 < r) (hT : 1000 ≤ T) (hx0 : 4 ≤ genCutoff β_K r K T 0) :
    dirichletPolyDiag (genExpLen k' β_K r A_step 1 K T ℓ)
      (shExpCoeff k' β_K r A_step K T ℓ S cut) ≤
      Real.exp (k' ^ 2 * (Real.log (Real.log (genCutoff β_K r K T ℓ)) + 64)) := by
  have hT1 : (1 : ℝ) ≤ T := by linarith
  unfold genExpLen shExpCoeff
  have h1 := dirichletPolyDiag_multiExp_le (shBlockFilt_prime β_K r K T S cut)
    (shBlockFilt_disjoint hβ hr1 hT1 K S cut) k'
    (R := genR k' β_K r A_step 1 K)
    (X := fun i => ⌊genCutoff β_K r K T i⌋₊ ^ genR k' β_K r A_step 1 K i)
    shUnwCoeff (shBlockFilt_smooth_trunc hβ hr1 hT K S cut hx0 _) (ℓ + 1)
  have hsum_le : ∑ i ∈ Finset.range (ℓ + 1), ∑ p ∈ shBlockFilt β_K r K T S cut i,
      ‖shUnwCoeff p‖ ^ 2 / (p : ℝ) ≤ Real.log (Real.log (genCutoff β_K r K T ℓ)) + 64 := by
    have hle1 : ∑ i ∈ Finset.range (ℓ + 1), ∑ p ∈ shBlockFilt β_K r K T S cut i,
        ‖shUnwCoeff p‖ ^ 2 / (p : ℝ) ≤
        ∑ i ∈ Finset.range (ℓ + 1), ∑ p ∈ genBlock β_K r K T i, (1 : ℝ) / (p : ℝ) :=
      Finset.sum_le_sum fun i _ =>
        (Finset.sum_le_sum_of_subset_of_nonneg (shBlockFilt_subset β_K r K T S cut i)
          fun _ _ _ => by positivity).trans_eq (Finset.sum_congr rfl fun _ _ => by simp [shUnwCoeff])
    rw [← Finset.sum_biUnion (fun i _ j _ hij => genBlock_disjoint hβ hr1 hT1 K i j hij),
      genBlock_biUnion_eq_primeSet hβ hr1 hT1 K (by linarith) ℓ] at hle1
    have hxℓ2 : 2 ≤ genCutoff β_K r K T ℓ :=
      (by linarith : (2 : ℝ) ≤ 4).trans (hx0.trans (genCutoff_mono hβ hr1 hT1 K (Nat.zero_le ℓ)))
    exact hle1.trans (sum_inv_prime_le hxℓ2)
  exact h1.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hsum_le (sq_nonneg _)))

/-- Universal prime-power recursion for `shExpCoeff` with `k_eff = k'` (ZERO `M_w` factor!). -/
lemma shExpCoeff_prime_pow_rec {k' β_K r A_step T : ℝ} {K ℓ : ℕ} {S : Finset ℕ} {cut : ℕ}
    (hk : 0 < k') (hβ : 0 < β_K) (hr1 : 1 < r) (hT : 1000 ≤ T) :
    ∀ p r' n, Nat.Prime p → 1 ≤ r' → 1 ≤ n →
      shExpCoeff k' β_K r A_step K T ℓ S cut n ≠ 0 →
      ‖shExpCoeff k' β_K r A_step K T ℓ S cut (p ^ r' * n)‖ ≤
        k' ^ r' / (Nat.factorial r' : ℝ) * ‖shExpCoeff k' β_K r A_step K T ℓ S cut n‖ := by
  have h1 := multiExpCoeff_prime_pow_rec_scaled
    (B := shBlockFilt β_K r K T S cut) (k := k') (M_w := 1)
    (shBlockFilt_disjoint hβ hr1 (by linarith : (1 : ℝ) ≤ T) K S cut)
    hk.le zero_lt_one (genR k' β_K r A_step 1 K)
    (c := shUnwCoeff) (fun _ _ _ => by simp [shUnwCoeff]) (ℓ + 1)
  simpa [shExpCoeff, mul_one] using h1

/-- Universal smoothness of `shExpCoeff`. -/
lemma shExpCoeff_smooth (k' β_K r A_step : ℝ) (K : ℕ) (T : ℝ) (ℓ : ℕ) (S : Finset ℕ) (cut : ℕ) :
    ∀ n : ℕ, ¬isSmoothOn ((Finset.range (ℓ + 1)).biUnion (shBlockFilt β_K r K T S cut)) n →
      shExpCoeff k' β_K r A_step K T ℓ S cut n = 0 :=
  multiExpCoeff_smooth _ _ _ _ (ℓ + 1)

/-- Universal truncation of `shExpCoeff` at `genExpLen k' β_K r A_step 1 K T ℓ`. -/
lemma shExpCoeff_trunc {k' β_K r A_step T : ℝ} {K ℓ : ℕ} {S : Finset ℕ} {cut : ℕ}
    (hβ : 0 < β_K) (hr1 : 1 < r) (hT : 1000 ≤ T) (hx0 : 4 ≤ genCutoff β_K r K T 0) :
    ∀ n : ℕ, genExpLen k' β_K r A_step 1 K T ℓ < n →
      shExpCoeff k' β_K r A_step K T ℓ S cut n = 0 :=
  multiExpCoeff_trunc k' (R := genR k' β_K r A_step 1 K)
    (X := fun i => ⌊genCutoff β_K r K T i⌋₊ ^ genR k' β_K r A_step 1 K i)
    shUnwCoeff (shBlockFilt_smooth_trunc hβ hr1 hT K S cut hx0 _) (ℓ + 1)

/-- Unweighted exponential truncation bound for `∑_{i ≤ ℓ, i ∉ S} G_blk(i)` (arbitrary `S, cut = 0`). -/
lemma exp_two_mul_shG_le_shExp {k' β_K r A_step T : ℝ} {K ℓ : ℕ} {S : Finset ℕ}
    (hk : 0 < k') (hβ : 0 < β_K) (hr1 : 1 < r) (hr2 : r ≤ 2) (hA1 : 1 ≤ A_step)
    (hβ_small : β_K ≤ (r - 1) ^ 2 / 4) (hT : 1000 ≤ T) (hx0 : 4 ≤ genCutoff β_K r K T 0)
    (hℓ : ℓ ≤ K) (s : ℂ)
    (hgood : ∀ i ≤ ℓ, i ∉ S → ‖shGBlk β_K r K T i s‖ ≤ genA β_K r A_step 1 K i) :
    Real.exp (2 * k' * (∑ i ∈ Finset.range (ℓ + 1),
        ∑ p ∈ shBlockFilt β_K r K T S 0 i, shUnwCoeff p * (p : ℂ) ^ (-s)).re) ≤
      Real.exp 2 * ‖dirichletPolyAt (genExpLen k' β_K r A_step 1 K T ℓ)
        (shExpCoeff k' β_K r A_step K T ℓ S 0) s‖ ^ 2 := by
  unfold genExpLen shExpCoeff
  rw [dirichletPolyAt_multiExp (shBlockFilt_prime β_K r K T S 0) k' _ s
      (shBlockFilt_smooth_trunc hβ hr1 hT K S 0 hx0 _) (ℓ + 1),
    norm_prod, ← Finset.prod_pow, Complex.re_sum, Finset.mul_sum, Real.exp_sum]
  have hterm : ∀ i ∈ Finset.range (ℓ + 1),
      Real.exp (2 * k' * (∑ p ∈ shBlockFilt β_K r K T S 0 i, shUnwCoeff p * (p : ℂ) ^ (-s)).re) ≤
        Real.exp (2 * Real.exp (-((genR k' β_K r A_step 1 K i : ℝ) / 2))) *
          ‖truncExp (genR k' β_K r A_step 1 K i)
            ((k' : ℂ) * ∑ p ∈ shBlockFilt β_K r K T S 0 i, shUnwCoeff p * (p : ℂ) ^ (-s))‖ ^ 2 := by
    intro i hi
    have hiℓ : i ≤ ℓ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hR2 : 2 ≤ genR k' β_K r A_step 1 K i := by unfold genR; omega
    have hnorm_le : ‖∑ p ∈ shBlockFilt β_K r K T S 0 i, shUnwCoeff p * (p : ℂ) ^ (-s)‖ ≤
        genA β_K r A_step 1 K i := by
      unfold shBlockFilt
      split_ifs with hiS
      · simp only [Finset.sum_empty, norm_zero]
        have hβi_nn : 0 ≤ genBeta β_K r K i := (genBeta_pos hβ hr1 K i).le
        cases i with
        | zero => dsimp only [genA]; exact mul_nonneg (by positivity) (Real.rpow_nonneg hβi_nn _)
        | succ i => dsimp only [genA]; exact mul_nonneg (by positivity) (Real.rpow_nonneg hβi_nn _)
      · have heq : (genBlock β_K r K T i).filter (fun p => 0 < p) = genBlock β_K r K T i :=
          Finset.filter_true_of_mem fun p hp => (genBlock_prime β_K r K T i p hp).pos
        rw [heq]; exact hgood i hiℓ hiS
    have hz : ‖(k' : ℂ) * ∑ p ∈ shBlockFilt β_K r K T S 0 i, shUnwCoeff p * (p : ℂ) ^ (-s)‖ ≤
        (genR k' β_K r A_step 1 K i : ℝ) / 10 := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hk.le]
      have h1 : k' * ‖∑ p ∈ shBlockFilt β_K r K T S 0 i, shUnwCoeff p * (p : ℂ) ^ (-s)‖ ≤
          k' * genA β_K r A_step 1 K i := mul_le_mul_of_nonneg_left hnorm_le hk.le
      have hβi_nn : 0 ≤ genBeta β_K r K i := (genBeta_pos hβ hr1 K i).le
      have hA_nn : 0 ≤ genA β_K r A_step 1 K i := by
        cases i with
        | zero => dsimp only [genA]; exact mul_nonneg (by positivity) (Real.rpow_nonneg hβi_nn _)
        | succ i => dsimp only [genA]; exact mul_nonneg (by positivity) (Real.rpow_nonneg hβi_nn _)
      have hR_ge : 20 * (k' + 1) * genA β_K r A_step 1 K i ≤ (genR k' β_K r A_step 1 K i : ℝ) := by
        unfold genR; have := Nat.le_ceil (20 * (k' + 1) * genA β_K r A_step 1 K i); push_cast; linarith
      nlinarith
    have htr := exp_two_re_le_truncExp_sq hR2 hz
    rw [Complex.re_ofReal_mul, ← mul_assoc] at htr
    rw [← neg_div]; exact htr
  calc ∏ i ∈ Finset.range (ℓ + 1), _ ≤ ∏ i ∈ Finset.range (ℓ + 1), _ :=
        Finset.prod_le_prod₀ (fun _ _ => (Real.exp_pos _).le) hterm
    _ = (∏ i ∈ Finset.range (ℓ + 1), Real.exp (2 * Real.exp (-((genR k' β_K r A_step 1 K i : ℝ) / 2)))) * _ :=
        Finset.prod_mul_distrib
    _ ≤ Real.exp 2 * _ :=
        mul_le_mul_of_nonneg_right (gen_truncExp_prod_err hk hβ hr1 hr2 hA1 le_rfl hβ_small hℓ)
          (Finset.prod_nonneg fun _ _ => sq_nonneg _)

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Non-vacuity witness: universal `S_var = 64` diagonal bound `shExpCoeff_diag_le` at `S = ∅, cut = 0`. -/
example (T : ℝ) (hT : 1000 ≤ T) (hx0 : 4 ≤ genCutoff (1 / 64) 2 0 T 0) :
    dirichletPolyDiag (genExpLen 2 (1 / 64) 2 10 1 0 T 0)
      (shExpCoeff 2 (1 / 64) 2 10 0 T 0 ∅ 0) ≤
      Real.exp ((2 : ℝ) ^ 2 * (Real.log (Real.log (genCutoff (1 / 64) 2 0 T 0)) + 64)) :=
  shExpCoeff_diag_le (by norm_num) (by norm_num) hT hx0

end MultiscaleBulk.ShavedHarper
