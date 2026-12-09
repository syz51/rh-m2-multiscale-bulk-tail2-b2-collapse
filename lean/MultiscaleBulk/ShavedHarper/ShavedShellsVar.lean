/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import MultiscaleBulk.ShavedHarper.ShavedShellsCore
import MultiscaleBulk.OptLambdaHarper.GenHarperSqShells

/-!
# Shaved Unweighted-Partition Harper — Block & Dyadic Shell `L²`-Variances (`ShavedShellsVar`)

100% pure-Mathlib (`Bucket B = 0`, zero `sorry`, zero custom axioms) variance and deterministic
tiny-set bounds on the disjoint shells of `ShavedShellsCore`:

1. `shGBlk_step_diag_le`, `shGBlk_zero_diag_le`: unweighted block variances (`≤ 2(r-1)`, `≤ 2 L_2 T`,
   eliminating `M_w² ≍ C₂²` completely from the Harper partition).
2. `norm_shDPoly_tiny_le`: deterministic triangle bound `≤ 204 C₂ (L_2 T)² / (β_j log T)` on `shTinySet`.
3. `shTopPrimes_disjoint_and_diag_le`: every prime in `shTopPrimes ... j m` satisfies `√x_{j-1} < p`
   (100% disjoint from all `Q_{sq, x_{j-1}}`) with `L²`-variance `≤ 4000 * 8^m / C₂`.
4. `shLowPrimes_disjoint_and_diag_le`: every prime in `shLowPrimes ... j n` satisfies
   `x_0 < p ≤ T^{β_j / 2^n}` with `L²`-variance `≤ 1200 * C₂² / 4^n`.
5. `shB0Large_diag_le`: `B_0^{>}` variance `≤ 600 * C₂² * (β_0 / β_j)² * L_2 T`.
-/

set_option autoImplicit false

open scoped BigOperators Classical
open Complex Real Finset
open MultiscaleBulk.Bulk
open MultiscaleBulk.OptLambdaHarper
open HardGapBarrier1
open HardGapBarrier1.HadamardBFH
open HardGapBarrier1.LandauGonek
open HardGapBarrier1.HarperComb
open MicroWindow.SeamC (primeSet Z_lam)

namespace MultiscaleBulk.ShavedHarper

noncomputable section

/-- **Unweighted Step-Block Variance (`shGBlk_step_diag_le`, ZERO `M_w²` factor!):**
For `1 ≤ j ≤ K`, `∑_{p ∈ B_j} ‖shUnwCoeff p‖² / p ≤ 2 * (r - 1)`. -/
lemma shGBlk_step_diag_le {β_K r T : ℝ} {K j : ℕ}
    (hβ : 0 < β_K) (hr1 : 1 < r) (hT : 1000 ≤ T)
    (hx0 : Real.exp 4 ≤ genCutoff β_K r K T 0) (hlog_x0 : 32 / Real.log (genCutoff β_K r K T 0) ≤ r - 1)
    (hj1 : 1 ≤ j) (hjK : j ≤ K) :
    ∑ p ∈ genBlock β_K r K T j, ‖shUnwCoeff p‖ ^ 2 / (p : ℝ) ≤ 2 * (r - 1) := by
  cases j with
  | zero => omega
  | succ j =>
    have hxj4 : Real.exp 4 ≤ genCutoff β_K r K T j :=
      hx0.trans (genCutoff_mono hβ hr1 (by linarith) K (Nat.zero_le j))
    have hxj_le : genCutoff β_K r K T j ≤ genCutoff β_K r K T (j + 1) :=
      genCutoff_mono hβ hr1 (by linarith) K (Nat.le_succ j)
    have hmert := sum_inv_prime_Ioc_le hxj4 hxj_le
    have hratio : Real.log (genCutoff β_K r K T (j + 1)) / Real.log (genCutoff β_K r K T j) = r := by
      unfold genCutoff
      rw [Real.log_rpow (by linarith), Real.log_rpow (by linarith), genBeta_succ hr1 (by omega)]
      field_simp [(genBeta_pos hβ hr1 K j).ne', (Real.log_pos (by linarith : (1 : ℝ) < T)).ne']
    rw [hratio] at hmert
    have hlogr : Real.log r ≤ r - 1 := Real.log_le_sub_one_of_pos (by linarith)
    have h32 : 32 / Real.log (genCutoff β_K r K T j) ≤ r - 1 := by
      have hx0_2 : 2 ≤ genCutoff β_K r K T 0 := by linarith [Real.add_one_le_exp (4 : ℝ)]
      have hmono : Real.log (genCutoff β_K r K T 0) ≤ Real.log (genCutoff β_K r K T j) :=
        Real.log_le_log (by linarith) (genCutoff_mono hβ hr1 (by linarith) K (Nat.zero_le j))
      exact (div_le_div_of_nonneg_left (by norm_num) (Real.log_pos (by linarith)) hmono).trans hlog_x0
    have heq : ∑ p ∈ genBlock β_K r K T (j + 1), ‖shUnwCoeff p‖ ^ 2 / (p : ℝ) =
        ∑ p ∈ genBlock β_K r K T (j + 1), (1 : ℝ) / (p : ℝ) :=
      Finset.sum_congr rfl fun _ _ => by simp [shUnwCoeff]
    rw [heq]; change ∑ p ∈ genBlock β_K r K T (j + 1), (1 : ℝ) / (p : ℝ) ≤ _ at hmert
    linarith

/-- **Unweighted Block-0 Variance (`shGBlk_zero_diag_le`, ZERO `M_w²` factor!):** -/
lemma shGBlk_zero_diag_le {β_K r T : ℝ} {K : ℕ}
    (hβ : 0 < β_K) (hβ1 : β_K ≤ 1) (hr1 : 1 < r) (hT : 1000 ≤ T) (hL2 : 64 ≤ L_2 T)
    (hx0 : 2 ≤ genCutoff β_K r K T 0) :
    ∑ p ∈ genBlock β_K r K T 0, ‖shUnwCoeff p‖ ^ 2 / (p : ℝ) ≤ 2 * L_2 T := by
  have heq : ∑ p ∈ genBlock β_K r K T 0, ‖shUnwCoeff p‖ ^ 2 / (p : ℝ) =
      ∑ p ∈ genBlock β_K r K T 0, (1 : ℝ) / (p : ℝ) :=
    Finset.sum_congr rfl fun _ _ => by simp [shUnwCoeff]
  rw [heq]
  have hmert := sum_inv_prime_le hx0
  change ∑ p ∈ genBlock β_K r K T 0, (1 : ℝ) / (p : ℝ) ≤ Real.log (Real.log (genCutoff β_K r K T 0)) + 64 at hmert
  have hx0_leT : genCutoff β_K r K T 0 ≤ T := by
    unfold genCutoff
    calc T ^ genBeta β_K r K 0 ≤ T ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) ((genBeta_le_top hβ hr1 K 0).trans hβ1)
      _ = T := Real.rpow_one T
  have hll : Real.log (Real.log (genCutoff β_K r K T 0)) ≤ L_2 T :=
    Real.log_le_log (Real.log_pos (by linarith)) (Real.log_le_log (by linarith) hx0_leT)
  linarith

/-- **Deterministic Triangle Bound on `shTinySet` (`p ≤ 2 (L_2 T)²`):**
`‖shDPoly (shTinySet) x_j δ_j (1/2 + i γ)‖ ≤ 204 C₂ (L_2 T)² / (β_j log T)`. -/
lemma norm_shDPoly_tiny_le {β_K r lam C₂ T γ : ℝ} {K j : ℕ}
    (hβ : 0 < β_K) (hβ64 : β_K ≤ 1 / 64) (hr1 : 1 < r) (hlam0 : 0 < lam) (hlam4 : lam ≤ 1 / 4)
    (hC2 : 1 ≤ C₂) (hZ : Z_lam lam ≤ C₂) (hT : 1000 ≤ T) (hL2 : 64 ≤ L_2 T)
    (hL_ratio : (2 / 3 : ℝ) * Real.log T ≤ L_T T)
    (hx0 : 2 ≤ genCutoff β_K r K T 0) (_hjK : j ≤ K) :
    let x := genCutoff β_K r K T j
    let δ := shiftDelta T lam (genBeta β_K r K j)
    ‖shDPoly (shTinySet β_K r K T) x δ (((1 / 2 : ℝ) : ℂ) + (γ : ℂ) * Complex.I)‖ ≤
      204 * C₂ * (L_2 T) ^ 2 / (genBeta β_K r K j * Real.log T) := by
  intro x δ
  set s : ℂ := ((1 / 2 : ℝ) : ℂ) + (γ : ℂ) * Complex.I
  have hβj_pos : 0 < genBeta β_K r K j := genBeta_pos hβ hr1 K j
  have hβj_64 : genBeta β_K r K j ≤ 1 / 64 := (genBeta_le_top hβ hr1 K j).trans hβ64
  have hx2 : 2 ≤ x := hx0.trans (genCutoff_mono hβ hr1 (by linarith) K (Nat.zero_le j))
  have hlogx : Real.log x = genBeta β_K r K j * Real.log T := Real.log_rpow (by linarith) _
  have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
  have hterm : ∀ p ∈ shTinySet β_K r K T,
      ‖shDiffCoeff x δ p * (p : ℂ) ^ (-s)‖ ≤
        (51 * C₂ * L_2 T / (genBeta β_K r K j * Real.log T)) * ((1 : ℝ) / Real.sqrt (p : ℝ)) := by
    intro p hp
    obtain ⟨hpB0, hp_le⟩ := Finset.mem_filter.mp hp
    have hpr := genBlock_prime β_K r K T 0 p hpB0
    have hpx : (p : ℝ) ≤ x :=
      (by exact_mod_cast genBlock_le_cutoff β_K r K T 0 p hpB0 : (p : ℝ) ≤ (⌊genCutoff β_K r K T 0⌋₊ : ℝ)).trans
        ((Nat.floor_le (by linarith)).trans (genCutoff_mono hβ hr1 (by linarith) K (Nat.zero_le j)))
    rw [norm_mul, norm_prime_cpow_half p hpr.one_le γ]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have hdiff := norm_shDiffCoeff_le hT hlam0 hlam4 hβj_pos hβj_64 hx2 hL_ratio hZ hpr hpx
    have hu_nn : 0 ≤ Real.log (p : ℝ) / Real.log x := div_nonneg (Real.log_nonneg (by exact_mod_cast hpr.one_le)) hlogx_pos.le
    have hu_le1 : Real.log (p : ℝ) / Real.log x ≤ 1 :=
      (div_le_one hlogx_pos).mpr (Real.log_le_log (by exact_mod_cast hpr.pos) hpx)
    have hlogp_le : Real.log (p : ℝ) ≤ 3 * L_2 T := by
      have h1 : Real.log (p : ℝ) ≤ Real.log (2 * (L_2 T) ^ 2) :=
        Real.log_le_log (by exact_mod_cast hpr.pos) hp_le
      have h2 : Real.log (2 * (L_2 T) ^ 2) ≤ 3 * L_2 T := by
        rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]; push_cast
        have h1' : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
        have h2' : Real.log (L_2 T) ≤ L_2 T := by linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < L_2 T)]
        linarith
      linarith
    have hu_bound : Real.log (p : ℝ) / Real.log x ≤ 3 * L_2 T / (genBeta β_K r K j * Real.log T) := by
      rw [hlogx]; exact div_le_div_of_nonneg_right hlogp_le (by rw [← hlogx]; exact hlogx_pos.le)
    have h17 : 2 * (Real.log (p : ℝ) / Real.log x) * (1 - Real.log (p : ℝ) / Real.log x) * C₂ +
        15 * (Real.log (p : ℝ) / Real.log x) ≤ 17 * C₂ * (Real.log (p : ℝ) / Real.log x) := by
      have hsq : 0 ≤ (Real.log (p : ℝ) / Real.log x) ^ 2 * C₂ := by positivity
      nlinarith only [hu_nn, hC2, hsq]
    calc ‖shDiffCoeff x δ p‖ ≤ 17 * C₂ * (Real.log (p : ℝ) / Real.log x) := hdiff.trans h17
      _ ≤ 17 * C₂ * (3 * L_2 T / (genBeta β_K r K j * Real.log T)) :=
          mul_le_mul_of_nonneg_left hu_bound (by positivity)
      _ = 51 * C₂ * L_2 T / (genBeta β_K r K j * Real.log T) := by ring
  have hsub : shTinySet β_K r K T ⊆ primeSet (2 * (L_2 T) ^ 2) := by
    intro p hp
    obtain ⟨hpB0, hp_le⟩ := Finset.mem_filter.mp hp
    have hpr := genBlock_prime β_K r K T 0 p hpB0
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpr.two_le, Nat.le_floor hp_le⟩, hpr⟩
  have hsum_inv_sr : ∑ p ∈ shTinySet β_K r K T, (1 : ℝ) / Real.sqrt (p : ℝ) ≤ 4 * L_2 T := by
    have h1 := Finset.sum_le_sum_of_subset_of_nonneg (f := fun p : ℕ => (1 : ℝ) / Real.sqrt (p : ℝ)) hsub
      (fun _ _ _ => by positivity)
    have h2 := sum_inv_sqrt_prime_le (x := 2 * (L_2 T) ^ 2) (by nlinarith)
    have hsr : Real.sqrt (2 * (L_2 T) ^ 2) ≤ 2 * L_2 T := by
      rw [Real.sqrt_le_left (by linarith : 0 ≤ 2 * L_2 T)]; nlinarith
    linarith
  calc ‖shDPoly (shTinySet β_K r K T) x δ s‖
      ≤ ∑ p ∈ shTinySet β_K r K T, ‖shDiffCoeff x δ p * (p : ℂ) ^ (-s)‖ := norm_sum_le _ _
    _ ≤ ∑ p ∈ shTinySet β_K r K T, (51 * C₂ * L_2 T / (genBeta β_K r K j * Real.log T)) * ((1 : ℝ) / Real.sqrt (p : ℝ)) :=
        Finset.sum_le_sum hterm
    _ = (51 * C₂ * L_2 T / (genBeta β_K r K j * Real.log T)) * ∑ p ∈ shTinySet β_K r K T, (1 : ℝ) / Real.sqrt (p : ℝ) :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ (51 * C₂ * L_2 T / (genBeta β_K r K j * Real.log T)) * (4 * L_2 T) :=
        mul_le_mul_of_nonneg_left hsum_inv_sr (by rw [← hlogx]; positivity)
    _ = 204 * C₂ * (L_2 T) ^ 2 / (genBeta β_K r K j * Real.log T) := by ring

/-- **Top-Shell `L²` Variance (`shTopPrimes_disjoint_and_diag_le`, `O(8^m / C₂)`):**
For `r = 1 + 1 / (2 k C₂)` (`k > 1`, `C₂ ≥ 2`), EVERY top dyadic shell `shTopPrimes ... j m` satisfies:
1. Every prime `p ∈ shTopPrimes ... j m` obeys `√x_{j-1} < p` (100% disjoint from ALL `Q_{sq, x_{j-1}}`!);
2. `∑_{p ∈ shTopPrimes} ‖shDiffCoeff x_j δ_j p‖² / p ≤ 4000 * (8 : ℝ) ^ m / C₂`! -/
theorem shTopPrimes_disjoint_and_diag_le {k β_K r lam C₂ T : ℝ} {K j m : ℕ}
    (hk : 1 < k) (hβ : 0 < β_K) (hβ64 : β_K ≤ 1 / 64) (hr1 : 1 < r)
    (hr_eq : r - 1 = 1 / (2 * k * C₂)) (hlam0 : 0 < lam) (hlam4 : lam ≤ 1 / 4)
    (hC2 : 2 ≤ C₂) (hZ : Z_lam lam ≤ C₂) (hT : 1000 ≤ T)
    (hL_ratio : (2 / 3 : ℝ) * Real.log T ≤ L_T T)
    (hx0 : Real.exp 4 ≤ genCutoff β_K r K T 0) (hlog_x0 : 32 / Real.log (genCutoff β_K r K T 0) ≤ r - 1)
    (hj1 : 1 ≤ j) (hjK : j ≤ K) :
    let x := genCutoff β_K r K T j
    let δ := shiftDelta T lam (genBeta β_K r K j)
    (∀ p ∈ shTopPrimes β_K r K T k j m, Real.sqrt (genCutoff β_K r K T (j - 1)) < (p : ℝ)) ∧
    ∑ p ∈ shTopPrimes β_K r K T k j m, ‖shDiffCoeff x δ p‖ ^ 2 / (p : ℝ) ≤
      4000 * (8 : ℝ) ^ m / C₂ := by
  intro x δ
  have hT1 : (1 : ℝ) ≤ T := by linarith
  have hTpos : 0 < T := by linarith
  have hβj_pos : 0 < genBeta β_K r K j := genBeta_pos hβ hr1 K j
  have hβj_64 : genBeta β_K r K j ≤ 1 / 64 := (genBeta_le_top hβ hr1 K j).trans hβ64
  have hx0_2 : 2 ≤ genCutoff β_K r K T 0 := by linarith [Real.add_one_le_exp (4 : ℝ)]
  have hx2 : 2 ≤ x := hx0_2.trans (genCutoff_mono hβ hr1 hT1 K (Nat.zero_le j))
  have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
  have hidx_bounds : ∀ i ∈ shTopIdx k r j m, 1 ≤ i ∧ i ≤ j ∧ j - i ≤ shHalfSteps r ∧ j - i < 2 ^ m * shTopWidth k := by
    intro i hi
    cases m with
    | zero =>
      simp only [shTopIdx, Finset.mem_filter, Finset.mem_Icc] at hi
      exact ⟨hi.1.1, hi.1.2, by omega, by simpa using lt_of_lt_of_le hi.2 (min_le_left _ _)⟩
    | succ m =>
      simp only [shTopIdx, Finset.mem_filter, Finset.mem_Icc] at hi
      exact ⟨hi.1.1, hi.1.2, by omega, lt_of_lt_of_le hi.2.2 (min_le_left _ _)⟩
  have hdisj : ∀ p ∈ shTopPrimes β_K r K T k j m, Real.sqrt (genCutoff β_K r K T (j - 1)) < (p : ℝ) := by
    intro p hp
    obtain ⟨i, hi, hpBi⟩ := Finset.mem_biUnion.mp hp
    obtain ⟨hi1, hij, hdh, _⟩ := hidx_bounds i hi
    obtain ⟨i', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
    have hgt_fl : ⌊genCutoff β_K r K T i'⌋₊ < p := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hpBi).1).1
    have hgt_x : genCutoff β_K r K T i' < (p : ℝ) :=
      (Nat.lt_floor_add_one _).trans_le (by exact_mod_cast hgt_fl)
    refine lt_of_le_of_lt ?_ hgt_x
    rw [Real.sqrt_eq_rpow]
    unfold genCutoff
    rw [← Real.rpow_mul hTpos.le]
    refine Real.rpow_le_rpow_of_exponent_le hT1 ?_
    have hβi' : genBeta β_K r K i' = genBeta β_K r K (j - 1) * r ^ (-(((j - 1) - i' : ℕ) : ℝ)) :=
      genBeta_ratio hr1 (by omega) (by omega)
    rw [hβi', Real.rpow_neg (by linarith), Real.rpow_natCast]
    have hpow2 : r ^ ((j - 1) - i') ≤ 2 :=
      (pow_le_pow_right₀ hr1.le (by omega : (j - 1) - i' ≤ shHalfSteps r)).trans (r_pow_shHalfSteps_bounds hr1).1
    have hinv : (1 / 2 : ℝ) ≤ (r ^ ((j - 1) - i'))⁻¹ := by
      rw [one_div]; exact inv_anti₀ (pow_pos (by linarith) _) hpow2
    nlinarith [genBeta_pos hβ hr1 K (j - 1)]
  have hdiag : ∑ p ∈ shTopPrimes β_K r K T k j m, ‖shDiffCoeff x δ p‖ ^ 2 / (p : ℝ) ≤
      4000 * (8 : ℝ) ^ m / C₂ := by
    unfold shTopPrimes
    rw [Finset.sum_biUnion fun i₁ _ i₂ _ hne => genBlock_disjoint hβ hr1 hT1 K i₁ i₂ hne]
    have hs0_le : (shTopWidth k : ℝ) ≤ 3 * k := by
      unfold shTopWidth; have := (Nat.ceil_lt_add_one (by positivity : 0 ≤ 2 * k)).le; linarith
    have hcard_idx : ((shTopIdx k r j m).card : ℝ) ≤ (2 : ℝ) ^ m * (shTopWidth k : ℝ) := by
      have hsub : shTopIdx k r j m ⊆ (Finset.range (2 ^ m * shTopWidth k)).image (fun d => j - d) := by
        intro i hi; obtain ⟨_, hij, _, hlt⟩ := hidx_bounds i hi
        exact Finset.mem_image.mpr ⟨j - i, Finset.mem_range.mpr hlt, by omega⟩
      have hc : (shTopIdx k r j m).card ≤ 2 ^ m * shTopWidth k :=
        (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp))
      exact_mod_cast hc
    have hblk : ∀ i ∈ shTopIdx k r j m,
        ∑ p ∈ genBlock β_K r K T i, ‖shDiffCoeff x δ p‖ ^ 2 / (p : ℝ) ≤
          (21 * (2 : ℝ) ^ m) ^ 2 * (2 * (r - 1)) := by
      intro i hi
      obtain ⟨hi1, hij, _, hlt⟩ := hidx_bounds i hi
      obtain ⟨i', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
      have hpt : ∀ p ∈ genBlock β_K r K T (i' + 1), ‖shDiffCoeff x δ p‖ ≤ 21 * (2 : ℝ) ^ m := by
        intro p hp
        have hpr := genBlock_prime β_K r K T (i' + 1) p hp
        have hpx : (p : ℝ) ≤ x :=
          (by exact_mod_cast genBlock_le_cutoff β_K r K T (i' + 1) p hp : (p : ℝ) ≤ (⌊genCutoff β_K r K T (i' + 1)⌋₊ : ℝ)).trans
            ((Nat.floor_le (Real.rpow_nonneg hTpos.le _)).trans (genCutoff_mono hβ hr1 hT1 K hij))
        have hgt_fl : ⌊genCutoff β_K r K T i'⌋₊ < p := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).1
        have hgt_x : genCutoff β_K r K T i' < (p : ℝ) :=
          (Nat.lt_floor_add_one _).trans_le (by exact_mod_cast hgt_fl)
        have hu_ge : r ^ (-((j - i' : ℕ) : ℝ)) ≤ Real.log (p : ℝ) / Real.log x := by
          have hlogp : Real.log (genCutoff β_K r K T i') ≤ Real.log (p : ℝ) :=
            Real.log_le_log (Real.rpow_pos_of_pos hTpos _) hgt_x.le
          have hrat : Real.log (genCutoff β_K r K T i') / Real.log x = r ^ (-((j - i' : ℕ) : ℝ)) := by
            dsimp only [x]; unfold genCutoff
            rw [Real.log_rpow hTpos, Real.log_rpow hTpos, genBeta_ratio hr1 (by omega) hjK]
            field_simp [hβj_pos.ne', (Real.log_pos (by linarith : (1 : ℝ) < T)).ne']
          rw [← hrat]; exact div_le_div_of_nonneg_right hlogp hlogx_pos.le
        have h1mu : 1 - Real.log (p : ℝ) / Real.log x ≤ ((j - i' : ℕ) : ℝ) * (r - 1) := by
          have hinv : r ^ (-((j - i' : ℕ) : ℝ)) = (r ^ (j - i'))⁻¹ := by
            rw [Real.rpow_neg (by linarith), Real.rpow_natCast]
          have hbern : ∀ n : ℕ, 1 - (n : ℝ) * (r - 1) ≤ (r ^ n)⁻¹ := by
            intro n; induction n with
            | zero => simp
            | succ n ih =>
              have hr0 : 0 < r := by linarith
              have hr1' : r⁻¹ ≤ 1 := (inv_le_one₀ hr0).mpr hr1.le
              have hr_sub : 1 - r⁻¹ ≤ r - 1 := by
                have h1 : r⁻¹ * r = 1 := inv_mul_cancel₀ hr0.ne'
                nlinarith [inv_pos.mpr hr0]
              push_cast
              by_cases hnn : 0 ≤ 1 - (n : ℝ) * (r - 1)
              · rw [pow_succ, mul_inv]
                have hm := mul_le_mul_of_nonneg_right ih (inv_pos.mpr hr0).le
                nlinarith [mul_le_mul_of_nonneg_left hr1' (by positivity : 0 ≤ (n : ℝ) * (r - 1))]
              · push Not at hnn
                have : 1 - ((n : ℝ) + 1) * (r - 1) ≤ 0 := by nlinarith
                exact this.trans (inv_pos.mpr (pow_pos hr0 _)).le
          linarith [hinv, hu_ge, hbern (j - i')]
        have hdiff := norm_shDiffCoeff_le hT hlam0 hlam4 hβj_pos hβj_64 hx2 hL_ratio hZ hpr hpx
        have hu1 : Real.log (p : ℝ) / Real.log x ≤ 1 :=
          (div_le_one hlogx_pos).mpr (Real.log_le_log (by exact_mod_cast hpr.pos) hpx)
        have hu0 : 0 ≤ Real.log (p : ℝ) / Real.log x :=
          div_nonneg (Real.log_nonneg (by exact_mod_cast hpr.one_le)) hlogx_pos.le
        have hji' : ((j - i' : ℕ) : ℝ) ≤ (2 : ℝ) ^ m * (shTopWidth k : ℝ) := by
          have : j - i' ≤ 2 ^ m * shTopWidth k := by omega
          exact_mod_cast this
        have hprod : ((j - i' : ℕ) : ℝ) * (r - 1) * C₂ ≤ 3 * (2 : ℝ) ^ m := by
          rw [hr_eq]
          have h1 : ((j - i' : ℕ) : ℝ) * (1 / (2 * k * C₂)) * C₂ = ((j - i' : ℕ) : ℝ) / (2 * k) := by
            field_simp [(show k ≠ 0 by linarith), (show C₂ ≠ 0 by linarith)]
          rw [h1, div_le_iff₀ (by positivity)]
          calc ((j - i' : ℕ) : ℝ) ≤ (2 : ℝ) ^ m * (shTopWidth k : ℝ) := hji'
            _ ≤ (2 : ℝ) ^ m * (3 * k) := mul_le_mul_of_nonneg_left hs0_le (by positivity)
            _ ≤ 3 * (2 : ℝ) ^ m * (2 * k) := by nlinarith [pow_pos (show (0 : ℝ) < 2 by norm_num) m]
        have h2m_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ m := one_le_pow₀ (by norm_num)
        have hstep1 : 2 * (Real.log (p : ℝ) / Real.log x) * (1 - Real.log (p : ℝ) / Real.log x) * C₂ ≤ 6 * (2 : ℝ) ^ m := by
          have h0 : (1 - Real.log (p : ℝ) / Real.log x) * C₂ ≤ 3 * (2 : ℝ) ^ m :=
            (mul_le_mul_of_nonneg_right h1mu (by positivity)).trans hprod
          have h0_nn : 0 ≤ (1 - Real.log (p : ℝ) / Real.log x) * C₂ := mul_nonneg (by linarith only [hu1]) (by linarith only [hC2])
          calc 2 * (Real.log (p : ℝ) / Real.log x) * (1 - Real.log (p : ℝ) / Real.log x) * C₂
              = 2 * (Real.log (p : ℝ) / Real.log x) * ((1 - Real.log (p : ℝ) / Real.log x) * C₂) := by ring
            _ ≤ (2 * 1) * (3 * (2 : ℝ) ^ m) := mul_le_mul (by linarith only [hu1]) h0 h0_nn (by norm_num)
            _ = 6 * (2 : ℝ) ^ m := by ring
        have h15 : 15 * (Real.log (p : ℝ) / Real.log x) ≤ 15 * (2 : ℝ) ^ m := by nlinarith only [hu1, h2m_ge1]
        have hdiff' : ‖shDiffCoeff x δ p‖ ≤ 2 * (Real.log (p : ℝ) / Real.log x) * (1 - Real.log (p : ℝ) / Real.log x) * C₂ +
            15 * (Real.log (p : ℝ) / Real.log x) := hdiff
        linarith only [hdiff', hstep1, h15]
      have hvar := shGBlk_step_diag_le hβ hr1 hT hx0 hlog_x0 hi1 (hij.trans hjK)
      have heq_unw : ∑ p ∈ genBlock β_K r K T (i' + 1), ‖shUnwCoeff p‖ ^ 2 / (p : ℝ) =
          ∑ p ∈ genBlock β_K r K T (i' + 1), (1 : ℝ) / (p : ℝ) :=
        Finset.sum_congr rfl fun _ _ => by simp [shUnwCoeff]
      rw [heq_unw] at hvar
      calc ∑ p ∈ genBlock β_K r K T (i' + 1), ‖shDiffCoeff x δ p‖ ^ 2 / (p : ℝ)
          ≤ ∑ p ∈ genBlock β_K r K T (i' + 1), (21 * (2 : ℝ) ^ m) ^ 2 * ((1 : ℝ) / (p : ℝ)) := by
            refine Finset.sum_le_sum fun p hp => ?_
            rw [mul_one_div]
            exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hpt p hp) 2) (Nat.cast_nonneg _)
        _ = (21 * (2 : ℝ) ^ m) ^ 2 * ∑ p ∈ genBlock β_K r K T (i' + 1), (1 : ℝ) / (p : ℝ) := (Finset.mul_sum _ _ _).symm
        _ ≤ (21 * (2 : ℝ) ^ m) ^ 2 * (2 * (r - 1)) := mul_le_mul_of_nonneg_left hvar (sq_nonneg _)
    calc ∑ i ∈ shTopIdx k r j m, ∑ p ∈ genBlock β_K r K T i, ‖shDiffCoeff x δ p‖ ^ 2 / (p : ℝ)
        ≤ ∑ _i ∈ shTopIdx k r j m, ((21 * (2 : ℝ) ^ m) ^ 2 * (2 * (r - 1))) := Finset.sum_le_sum hblk
      _ = ((shTopIdx k r j m).card : ℝ) * ((21 * (2 : ℝ) ^ m) ^ 2 * (2 * (r - 1))) := by simp
      _ ≤ ((2 : ℝ) ^ m * (3 * k)) * ((21 * (2 : ℝ) ^ m) ^ 2 * (2 * (r - 1))) := by
          refine mul_le_mul_of_nonneg_right (hcard_idx.trans (mul_le_mul_of_nonneg_left hs0_le (by positivity))) (by positivity)
      _ = (1323 : ℝ) * (8 : ℝ) ^ m / C₂ := by
          rw [hr_eq, show (8 : ℝ) ^ m = ((2 : ℝ) ^ m) ^ 3 by rw [← pow_mul, mul_comm, pow_mul]; norm_num]
          field_simp [(show k ≠ 0 by linarith), (show C₂ ≠ 0 by linarith)]; ring
      _ ≤ 4000 * (8 : ℝ) ^ m / C₂ := div_le_div_of_nonneg_right (by nlinarith [pow_pos (show (0 : ℝ) < 8 by norm_num) m]) (by linarith)
  exact ⟨hdisj, hdiag⟩

/-- **Lower-Shell Disjointness & `L²` Variance (`shLowPrimes_disjoint_and_diag_le`, `O(C₂² / 4^n)`):**
For `1 ≤ n ≤ shLowMaxN`, EVERY prime `p ∈ shLowPrimes ... j n` satisfies `x_0 < p ≤ T^{β_j / 2^n}`
(disjoint from all small prime-square shells `p ≤ 2 (L_2 T)²`) and
`∑_{p ∈ shLowPrimes} ‖shDiffCoeff x_j δ_j p‖² / p ≤ 1200 * C₂² / 4^n`. -/
theorem shLowPrimes_disjoint_and_diag_le {β_K r lam C₂ T : ℝ} {K j n : ℕ}
    (hβ : 0 < β_K) (hβ64 : β_K ≤ 1 / 64) (hr1 : 1 < r) (hr2 : r ≤ 2)
    (hlam0 : 0 < lam) (hlam4 : lam ≤ 1 / 4) (hC2 : 1 ≤ C₂) (hZ : Z_lam lam ≤ C₂)
    (hT : 1000 ≤ T) (hL_ratio : (2 / 3 : ℝ) * Real.log T ≤ L_T T)
    (hx0 : Real.exp 4 ≤ genCutoff β_K r K T 0) (hlog_x0 : 32 / Real.log (genCutoff β_K r K T 0) ≤ r - 1)
    (hjK : j ≤ K) (_hn1 : 1 ≤ n) :
    let x := genCutoff β_K r K T j
    let δ := shiftDelta T lam (genBeta β_K r K j)
    (∀ p ∈ shLowPrimes β_K r K T j n, genCutoff β_K r K T 0 < (p : ℝ) ∧
      (p : ℝ) ≤ T ^ (genBeta β_K r K j / (2 : ℝ) ^ n)) ∧
    ∑ p ∈ shLowPrimes β_K r K T j n, ‖shDiffCoeff x δ p‖ ^ 2 / (p : ℝ) ≤
      1200 * C₂ ^ 2 / (4 : ℝ) ^ n := by
  intro x δ
  have hT1 : (1 : ℝ) ≤ T := by linarith
  have hTpos : 0 < T := by linarith
  have hβj_pos : 0 < genBeta β_K r K j := genBeta_pos hβ hr1 K j
  have hβj_64 : genBeta β_K r K j ≤ 1 / 64 := (genBeta_le_top hβ hr1 K j).trans hβ64
  have hx0_2 : 2 ≤ genCutoff β_K r K T 0 := by linarith [Real.add_one_le_exp (4 : ℝ)]
  have hx2 : 2 ≤ x := hx0_2.trans (genCutoff_mono hβ hr1 hT1 K (Nat.zero_le j))
  have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
  have hbounds : ∀ p ∈ shLowPrimes β_K r K T j n,
      genCutoff β_K r K T 0 < (p : ℝ) ∧ (p : ℝ) ≤ T ^ (genBeta β_K r K j / (2 : ℝ) ^ n) := by
    intro p hp
    obtain ⟨i, hi, hpBi⟩ := Finset.mem_biUnion.mp hp
    obtain ⟨hIcc, _, _, hβi_hi⟩ := Finset.mem_filter.mp hi
    obtain ⟨hi1, _⟩ := Finset.mem_Icc.mp hIcc
    obtain ⟨i', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
    have hgt_fl : ⌊genCutoff β_K r K T i'⌋₊ < p := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hpBi).1).1
    have hgt_x : genCutoff β_K r K T i' < (p : ℝ) :=
      (Nat.lt_floor_add_one _).trans_le (by exact_mod_cast hgt_fl)
    have hle_x : (p : ℝ) ≤ genCutoff β_K r K T (i' + 1) :=
      (by exact_mod_cast genBlock_le_cutoff β_K r K T (i' + 1) p hpBi : (p : ℝ) ≤ (⌊genCutoff β_K r K T (i' + 1)⌋₊ : ℝ)).trans
        (Nat.floor_le (Real.rpow_nonneg hTpos.le _))
    exact ⟨(genCutoff_mono hβ hr1 hT1 K (Nat.zero_le i')).trans_lt hgt_x,
      hle_x.trans (Real.rpow_le_rpow_of_exponent_le hT1 hβi_hi)⟩
  refine ⟨hbounds, ?_⟩
  have hpt : ∀ p ∈ shLowPrimes β_K r K T j n, ‖shDiffCoeff x δ p‖ ≤ 17 * C₂ / (2 : ℝ) ^ n := by
    intro p hp
    obtain ⟨i, hi, hpBi⟩ := Finset.mem_biUnion.mp hp
    have hpr := genBlock_prime β_K r K T i p hpBi
    have hpx_n := (hbounds p hp).2
    have hpx : (p : ℝ) ≤ x := hpx_n.trans (Real.rpow_le_rpow_of_exponent_le hT1
      (div_le_self hβj_pos.le (one_le_pow₀ (by norm_num))))
    have hdiff := norm_shDiffCoeff_le hT hlam0 hlam4 hβj_pos hβj_64 hx2 hL_ratio hZ hpr hpx
    have hu_le : Real.log (p : ℝ) / Real.log x ≤ 1 / (2 : ℝ) ^ n := by
      have hlogp : Real.log (p : ℝ) ≤ (genBeta β_K r K j / (2 : ℝ) ^ n) * Real.log T := by
        have := Real.log_le_log (by exact_mod_cast hpr.pos) hpx_n
        rwa [Real.log_rpow hTpos] at this
      have hlogx_eq : Real.log x = genBeta β_K r K j * Real.log T := Real.log_rpow hTpos _
      rw [hlogx_eq, div_le_div_iff₀ (mul_pos hβj_pos (Real.log_pos (by linarith))) (by positivity)]
      have hm := mul_le_mul_of_nonneg_right hlogp (by positivity : 0 ≤ (2 : ℝ) ^ n)
      have hrew : genBeta β_K r K j / (2 : ℝ) ^ n * Real.log T * (2 : ℝ) ^ n =
          genBeta β_K r K j * Real.log T := by field_simp [pow_ne_zero n (by norm_num : (2 : ℝ) ≠ 0)]
      linarith
    have hu_nn : 0 ≤ Real.log (p : ℝ) / Real.log x :=
      div_nonneg (Real.log_nonneg (by exact_mod_cast hpr.one_le)) hlogx_pos.le
    have h17 : 2 * (Real.log (p : ℝ) / Real.log x) * (1 - Real.log (p : ℝ) / Real.log x) * C₂ +
        15 * (Real.log (p : ℝ) / Real.log x) ≤ 17 * C₂ * (Real.log (p : ℝ) / Real.log x) := by
      have hsq : 0 ≤ (Real.log (p : ℝ) / Real.log x) ^ 2 * C₂ := by positivity
      nlinarith only [hu_nn, hC2, hsq]
    calc ‖shDiffCoeff x δ p‖ ≤ 17 * C₂ * (Real.log (p : ℝ) / Real.log x) := hdiff.trans h17
      _ ≤ 17 * C₂ * (1 / (2 : ℝ) ^ n) := mul_le_mul_of_nonneg_left hu_le (by positivity)
      _ = 17 * C₂ / (2 : ℝ) ^ n := by ring
  have hsum_inv : ∑ p ∈ shLowPrimes β_K r K T j n, (1 : ℝ) / (p : ℝ) ≤ 4 := by
    by_cases hempty : (shLowIdx β_K r K j n).Nonempty
    · set x_lo : ℝ := max (genCutoff β_K r K T 0) (T ^ (genBeta β_K r K j / (2 : ℝ) ^ (n + 1) / r))
      set x_hi : ℝ := T ^ (genBeta β_K r K j / (2 : ℝ) ^ n)
      have hxlo4 : Real.exp 4 ≤ x_lo := hx0.trans (le_max_left _ _)
      have hxlo_le_hi : x_lo ≤ x_hi := by
        obtain ⟨i, hi⟩ := hempty
        have hβi_hi := (Finset.mem_filter.mp hi).2.2.2
        have h0le : genBeta β_K r K 0 ≤ genBeta β_K r K j / (2 : ℝ) ^ n :=
          (genBeta_mono hβ hr1 K (Nat.zero_le i)).trans hβi_hi
        refine max_le (Real.rpow_le_rpow_of_exponent_le hT1 h0le) (Real.rpow_le_rpow_of_exponent_le hT1 ?_)
        have h1 : genBeta β_K r K j / (2 : ℝ) ^ (n + 1) / r ≤ genBeta β_K r K j / (2 : ℝ) ^ (n + 1) :=
          div_le_self (by positivity) hr1.le
        have h2 : genBeta β_K r K j / (2 : ℝ) ^ (n + 1) ≤ genBeta β_K r K j / (2 : ℝ) ^ n :=
          div_le_div_of_nonneg_left hβj_pos.le (by positivity) (pow_le_pow_right₀ (by norm_num) (Nat.le_succ n))
        exact h1.trans h2
      have hsub : shLowPrimes β_K r K T j n ⊆ (Finset.Ioc ⌊x_lo⌋₊ ⌊x_hi⌋₊).filter Nat.Prime := by
        intro p hp
        obtain ⟨i, hi, hpBi⟩ := Finset.mem_biUnion.mp hp
        obtain ⟨hIcc, _, hβi_lo, _⟩ := Finset.mem_filter.mp hi
        obtain ⟨hi1, hij⟩ := Finset.mem_Icc.mp hIcc
        obtain ⟨i', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
        have hpr := genBlock_prime β_K r K T (i' + 1) p hpBi
        have hgt_fl : ⌊genCutoff β_K r K T i'⌋₊ < p := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hpBi).1).1
        have hβi'_eq : genBeta β_K r K i' = genBeta β_K r K (i' + 1) / r := by
          have := genBeta_succ (β_K := β_K) hr1 (by omega : i' < K); field_simp [(show r ≠ 0 by linarith)]; linarith
        have hxlo_le : x_lo ≤ genCutoff β_K r K T i' := by
          refine max_le (genCutoff_mono hβ hr1 hT1 K (Nat.zero_le i')) (Real.rpow_le_rpow_of_exponent_le hT1 ?_)
          rw [hβi'_eq]; exact div_le_div_of_nonneg_right hβi_lo.le (by linarith)
        have hfl_le : ⌊x_lo⌋₊ ≤ ⌊genCutoff β_K r K T i'⌋₊ := Nat.floor_mono hxlo_le
        have hle_hi : p ≤ ⌊x_hi⌋₊ := Nat.le_floor (hbounds p hp).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨lt_of_le_of_lt hfl_le hgt_fl, hle_hi⟩, hpr⟩
      have hmert := sum_inv_prime_Ioc_le hxlo4 hxlo_le_hi
      have hrat_le : Real.log x_hi / Real.log x_lo ≤ 2 * r := by
        have hlog_lo_ge : (genBeta β_K r K j / (2 : ℝ) ^ (n + 1) / r) * Real.log T ≤ Real.log x_lo := by
          rw [← Real.log_rpow hTpos]; exact Real.log_le_log (by positivity) (le_max_right _ _)
        have hlog_hi : Real.log x_hi = (genBeta β_K r K j / (2 : ℝ) ^ n) * Real.log T := Real.log_rpow hTpos _
        have hlog_lo_pos : 0 < Real.log x_lo := Real.log_pos (by linarith [Real.add_one_le_exp (4 : ℝ)])
        rw [hlog_hi, div_le_iff₀ hlog_lo_pos]
        have hm := mul_le_mul_of_nonneg_left hlog_lo_ge (by positivity : 0 ≤ 2 * r)
        have hrew : 2 * r * (genBeta β_K r K j / (2 : ℝ) ^ (n + 1) / r * Real.log T) =
            genBeta β_K r K j / (2 : ℝ) ^ n * Real.log T := by
          rw [pow_succ]; field_simp [(show r ≠ 0 by linarith), pow_ne_zero n (by norm_num : (2 : ℝ) ≠ 0)]
        linarith
      have hlog_2r : Real.log (2 * r) ≤ 3 := by
        have h1 : Real.log (2 * r) ≤ 2 * r - 1 := Real.log_le_sub_one_of_pos (by positivity)
        linarith
      have h32 : 32 / Real.log x_lo ≤ 1 := by
        have h1 : Real.log (genCutoff β_K r K T 0) ≤ Real.log x_lo :=
          Real.log_le_log (by linarith [Real.add_one_le_exp (4 : ℝ)]) (le_max_left _ _)
        exact ((div_le_div_of_nonneg_left (by norm_num) (Real.log_pos (by linarith [Real.add_one_le_exp (4 : ℝ)])) h1).trans hlog_x0).trans (by linarith)
      calc ∑ p ∈ shLowPrimes β_K r K T j n, (1 : ℝ) / (p : ℝ)
          ≤ ∑ p ∈ (Finset.Ioc ⌊x_lo⌋₊ ⌊x_hi⌋₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
        _ ≤ Real.log (Real.log x_hi / Real.log x_lo) + 32 / Real.log x_lo := hmert
        _ ≤ Real.log (2 * r) + 1 := add_le_add (Real.log_le_log (div_pos (Real.log_pos (by linarith [Real.add_one_le_exp (4 : ℝ)]))
            (Real.log_pos (by linarith [Real.add_one_le_exp (4 : ℝ)]))) hrat_le) h32
        _ ≤ 4 := by linarith
    · rw [Finset.not_nonempty_iff_eq_empty] at hempty
      unfold shLowPrimes; rw [hempty, Finset.biUnion_empty, Finset.sum_empty]; norm_num
  calc ∑ p ∈ shLowPrimes β_K r K T j n, ‖shDiffCoeff x δ p‖ ^ 2 / (p : ℝ)
      ≤ ∑ p ∈ shLowPrimes β_K r K T j n, (17 * C₂ / (2 : ℝ) ^ n) ^ 2 * ((1 : ℝ) / (p : ℝ)) := by
        refine Finset.sum_le_sum fun p hp => ?_
        rw [mul_one_div]
        exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hpt p hp) 2) (Nat.cast_nonneg _)
    _ = (17 * C₂ / (2 : ℝ) ^ n) ^ 2 * ∑ p ∈ shLowPrimes β_K r K T j n, (1 : ℝ) / (p : ℝ) := (Finset.mul_sum _ _ _).symm
    _ ≤ (17 * C₂ / (2 : ℝ) ^ n) ^ 2 * 4 := mul_le_mul_of_nonneg_left hsum_inv (sq_nonneg _)
    _ = 1156 * C₂ ^ 2 / (4 : ℝ) ^ n := by
        rw [div_pow, ← pow_mul, mul_comm n 2, pow_mul]; norm_num; ring
    _ ≤ 1200 * C₂ ^ 2 / (4 : ℝ) ^ n := div_le_div_of_nonneg_right (by nlinarith [sq_nonneg C₂]) (by positivity)

/-- **`B_0^{>}` Variance Bound (`shB0Large_diag_le`, with `(β_0 / β_j)²` linear cancellation):**
`∑_{p ∈ shB0LargeSet} ‖shDiffCoeff x_j δ_j p‖² / p ≤ 600 * C₂² * (β_0 / β_j)² * L_2 T`. -/
lemma shB0Large_diag_le {β_K r lam C₂ T : ℝ} {K j : ℕ}
    (hβ : 0 < β_K) (hβ64 : β_K ≤ 1 / 64) (hr1 : 1 < r)
    (hlam0 : 0 < lam) (hlam4 : lam ≤ 1 / 4) (hC2 : 1 ≤ C₂) (hZ : Z_lam lam ≤ C₂)
    (hT : 1000 ≤ T) (hL2 : 64 ≤ L_2 T) (hL_ratio : (2 / 3 : ℝ) * Real.log T ≤ L_T T)
    (hx0 : 2 ≤ genCutoff β_K r K T 0) (_hjK : j ≤ K) :
    let x := genCutoff β_K r K T j
    let δ := shiftDelta T lam (genBeta β_K r K j)
    ∑ p ∈ shB0LargeSet β_K r K T, ‖shDiffCoeff x δ p‖ ^ 2 / (p : ℝ) ≤
      600 * C₂ ^ 2 * (genBeta β_K r K 0 / genBeta β_K r K j) ^ 2 * L_2 T := by
  intro x δ
  have hT1 : (1 : ℝ) ≤ T := by linarith
  have hTpos : 0 < T := by linarith
  have hβj_pos : 0 < genBeta β_K r K j := genBeta_pos hβ hr1 K j
  have hβj_64 : genBeta β_K r K j ≤ 1 / 64 := (genBeta_le_top hβ hr1 K j).trans hβ64
  have hx2 : 2 ≤ x := hx0.trans (genCutoff_mono hβ hr1 hT1 K (Nat.zero_le j))
  have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
  have hpt : ∀ p ∈ shB0LargeSet β_K r K T,
      ‖shDiffCoeff x δ p‖ ≤ 17 * C₂ * (genBeta β_K r K 0 / genBeta β_K r K j) := by
    intro p hp
    have hpB0 := (Finset.mem_filter.mp hp).1
    have hpr := genBlock_prime β_K r K T 0 p hpB0
    have hpx0 : (p : ℝ) ≤ genCutoff β_K r K T 0 :=
      (by exact_mod_cast genBlock_le_cutoff β_K r K T 0 p hpB0 : (p : ℝ) ≤ (⌊genCutoff β_K r K T 0⌋₊ : ℝ)).trans
        (Nat.floor_le (by linarith))
    have hpx : (p : ℝ) ≤ x := hpx0.trans (genCutoff_mono hβ hr1 hT1 K (Nat.zero_le j))
    have hdiff := norm_shDiffCoeff_le hT hlam0 hlam4 hβj_pos hβj_64 hx2 hL_ratio hZ hpr hpx
    have hu_le : Real.log (p : ℝ) / Real.log x ≤ genBeta β_K r K 0 / genBeta β_K r K j := by
      have hlogp : Real.log (p : ℝ) ≤ genBeta β_K r K 0 * Real.log T := by
        have := Real.log_le_log (by exact_mod_cast hpr.pos) hpx0; rwa [genCutoff, Real.log_rpow hTpos] at this
      have hlogx_eq : Real.log x = genBeta β_K r K j * Real.log T := Real.log_rpow hTpos _
      rw [hlogx_eq, div_le_div_iff₀ (mul_pos hβj_pos (Real.log_pos (by linarith))) hβj_pos]
      have := mul_le_mul_of_nonneg_right hlogp hβj_pos.le; linarith
    have hu_nn : 0 ≤ Real.log (p : ℝ) / Real.log x :=
      div_nonneg (Real.log_nonneg (by exact_mod_cast hpr.one_le)) hlogx_pos.le
    have h17 : 2 * (Real.log (p : ℝ) / Real.log x) * (1 - Real.log (p : ℝ) / Real.log x) * C₂ +
        15 * (Real.log (p : ℝ) / Real.log x) ≤ 17 * C₂ * (Real.log (p : ℝ) / Real.log x) := by
      have hsq : 0 ≤ (Real.log (p : ℝ) / Real.log x) ^ 2 * C₂ := by positivity
      nlinarith only [hu_nn, hC2, hsq]
    exact (hdiff.trans h17).trans (mul_le_mul_of_nonneg_left hu_le (by positivity))
  have hsum_inv : ∑ p ∈ shB0LargeSet β_K r K T, (1 : ℝ) / (p : ℝ) ≤ 2 * L_2 T := by
    have h0 := shGBlk_zero_diag_le hβ (by linarith) hr1 hT hL2 hx0
    have heq : ∑ p ∈ genBlock β_K r K T 0, ‖shUnwCoeff p‖ ^ 2 / (p : ℝ) =
        ∑ p ∈ genBlock β_K r K T 0, (1 : ℝ) / (p : ℝ) := Finset.sum_congr rfl fun _ _ => by simp [shUnwCoeff]
    rw [heq] at h0
    exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => by positivity)).trans h0
  calc ∑ p ∈ shB0LargeSet β_K r K T, ‖shDiffCoeff x δ p‖ ^ 2 / (p : ℝ)
      ≤ ∑ p ∈ shB0LargeSet β_K r K T,
          (17 * C₂ * (genBeta β_K r K 0 / genBeta β_K r K j)) ^ 2 * ((1 : ℝ) / (p : ℝ)) := by
        refine Finset.sum_le_sum fun p hp => ?_
        rw [mul_one_div]
        exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hpt p hp) 2) (Nat.cast_nonneg _)
    _ = (17 * C₂ * (genBeta β_K r K 0 / genBeta β_K r K j)) ^ 2 * ∑ p ∈ shB0LargeSet β_K r K T, (1 : ℝ) / (p : ℝ) :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ (17 * C₂ * (genBeta β_K r K 0 / genBeta β_K r K j)) ^ 2 * (2 * L_2 T) :=
        mul_le_mul_of_nonneg_left hsum_inv (sq_nonneg _)
    _ = 578 * C₂ ^ 2 * (genBeta β_K r K 0 / genBeta β_K r K j) ^ 2 * L_2 T := by ring
    _ ≤ 600 * C₂ ^ 2 * (genBeta β_K r K 0 / genBeta β_K r K j) ^ 2 * L_2 T := by
        have hnn : 0 ≤ C₂ ^ 2 * (genBeta β_K r K 0 / genBeta β_K r K j) ^ 2 * L_2 T := by positivity
        linarith

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Non-vacuity witness: unweighted block-`0` variance bound `shGBlk_zero_diag_le` at `K = 0, β_K = 1/64, r = 2`. -/
example (T : ℝ) (hT : 1000 ≤ T) (hL2 : 64 ≤ L_2 T) (hx0 : 2 ≤ genCutoff (1 / 64) 2 0 T 0) :
    ∑ p ∈ genBlock (1 / 64) 2 0 T 0, ‖shUnwCoeff p‖ ^ 2 / (p : ℝ) ≤ 2 * L_2 T :=
  shGBlk_zero_diag_le (by norm_num) (by norm_num) (by norm_num) hT hL2 hx0

end MultiscaleBulk.ShavedHarper
