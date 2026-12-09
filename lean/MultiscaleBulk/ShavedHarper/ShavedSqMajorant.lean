/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import MultiscaleBulk.ShavedHarper.ShavedSqSetup

/-!
# Shaved Unweighted-Partition Harper — Unweighted 3-Branch Prime-Square Majorant (`ShavedSqMajorant`)

100% pure-Mathlib (`Bucket B = 0`, zero `sorry`, zero custom axioms) unified 3-branch prime-square
majorant `shSqMajorantAt` and `sh_sq_majorant_pointwise` for unweighted `G_S + Q_{sq, x_ℓ}`.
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

/-- Unified unweighted 3-branch prime-square majorant at block cutoff `x_ℓ` with excluded block
indices `S : Finset ℕ` (`M_w = 1` on `shExpCoeff`, `M_w` only in Branch 3's `Q_sq` ceiling). -/
def shSqMajorantAt (k β_K r A_step M_w lam ε : ℝ) (K : ℕ) (T : ℝ) (ℓ : ℕ) (S : Finset ℕ)
    (s : ℂ) : ℝ :=
  let x := genCutoff β_K r K T ℓ
  let δ := shiftDelta T lam (genBeta β_K r K ℓ)
  let m₀ := sqStart (3 * k)
  let m_sp := Nat.log 2 ⌊(L_2 T) ^ 2⌋₊
  let m_max := sqMax x
  Real.exp (2 * k * ((m₀ : ℝ) + 80) + 2) *
    ‖dirichletPolyAt (genExpLen k β_K r A_step 1 K T ℓ)
      (shExpCoeff k β_K r A_step K T ℓ S 0) s‖ ^ 2 +
  ∑ m ∈ Finset.Icc m₀ (min m_sp m_max),
    Real.exp (2 * k * ((m₀ : ℝ) + 80) + 2) * Real.exp (24 * k * (2 : ℝ) ^ ((m : ℝ) / 2)) *
      ‖dirichletPolyAt (genExpLen k β_K r A_step 1 K T ℓ * (2 ^ (2 * (m + 1))) ^ sqSmallR m)
        (dirichletConv (shExpCoeff k β_K r A_step K T ℓ S (2 ^ (m + 1)))
          (sqHomCoeff (sqShell x m) (sqSmallR m) (c_primeSq x δ))) s‖ ^ 2 /
      ((2 : ℝ) ^ (-(m : ℝ) / 10)) ^ (2 * sqSmallR m) +
  ∑ m ∈ Finset.Icc (m_sp + 1) m_max,
    Real.exp (2 * k * M_w * L_2 T + 1) *
      ‖dirichletPolyAt (genExpLen (2 * k) β_K r A_step 1 K T ℓ)
        (shExpCoeff (2 * k) β_K r A_step K T ℓ S 0) s‖ *
      ‖dirichletPolyAt ((2 ^ (2 * (m + 1))) ^ genSqLargeR k M_w ε T m)
        (sqHomCoeff (sqShell x m) (genSqLargeR k M_w ε T m) (c_primeSq x δ)) s‖ /
      ((2 : ℝ) ^ (-(m : ℝ) / 10)) ^ (genSqLargeR k M_w ε T m)

private lemma sh_Q_sqHom_eval (β_K r lam : ℝ) (K : ℕ) (T : ℝ) (ℓ m r_p : ℕ) (s : ℂ) :
    dirichletPolyAt ((2 ^ (2 * (m + 1))) ^ r_p)
      (sqHomCoeff (sqShell (genCutoff β_K r K T ℓ) m) r_p
        (c_primeSq (genCutoff β_K r K T ℓ) (shiftDelta T lam (genBeta β_K r K ℓ)))) s =
      (genQ β_K r lam K T ℓ m s) ^ r_p := by
  set x := genCutoff β_K r K T ℓ
  set δ := shiftDelta T lam (genBeta β_K r K ℓ)
  have hP : ∀ p ∈ sqShell x m, Nat.Prime p := fun _ hp => (Finset.mem_filter.mp hp).2
  have hX : ∀ q : ℕ, isSmoothOn (sqShell x m) q → q.primeFactorsList.length ≤ r_p →
      q ^ 2 ≤ (2 ^ (2 * (m + 1))) ^ r_p := fun q hsm hlen => by
    have hq := genSmooth_le_pow (fun p hp => (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).2.trans (min_le_left _ _))
      (Nat.one_le_pow (m + 1) 2 (by omega)) hsm hlen
    calc q ^ 2 ≤ ((2 ^ (m + 1)) ^ r_p) ^ 2 := Nat.pow_le_pow_left hq 2
      _ = (2 ^ (2 * (m + 1))) ^ r_p := by rw [← pow_mul, ← pow_mul, ← pow_mul]; congr 1; ring
  simpa [genQ, x, δ] using dirichletPolyAt_sqHom_eq hP r_p ((2 ^ (2 * (m + 1))) ^ r_p) (c_primeSq x δ) s hX

/-- Branch 3 helper: when some large prime-square shell `m > m_sp` exceeds `2^{-m/10}`. -/
private lemma sh_sq_majorant_branch3 {k β_K r A_step M_w lam ε T : ℝ} {K ℓ : ℕ} {S : Finset ℕ}
    (hk : 0 < k) (hβ : 0 < β_K) (hβ1 : β_K ≤ 1) (hr1 : 1 < r) (hr2 : r ≤ 2)
    (hA1 : 1 ≤ A_step) (hMw1 : 1 ≤ M_w) (hlam : 0 < lam)
    (hβ_small : β_K ≤ (r - 1) ^ 2 / 4) (hT : 1000 ≤ T) (hL2 : 64 ≤ L_2 T)
    (hx0 : 4 ≤ genCutoff β_K r K T 0)
    (hMw : ∀ lam_eff u, lam ≤ lam_eff → 0 < u → u ≤ 1 → |w_lambda lam_eff u| ≤ M_w)
    (hℓ : ℓ ≤ K) (t : ℝ)
    (hgood : ∀ i ≤ ℓ, i ∉ S →
      ‖shGBlk β_K r K T i (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ≤ genA β_K r A_step 1 K i)
    (m : ℕ) (hm_in : m ∈ Finset.Icc (Nat.log 2 ⌊(L_2 T) ^ 2⌋₊ + 1) (sqMax (genCutoff β_K r K T ℓ)))
    (hm_fail : (2 : ℝ) ^ (-(m : ℝ) / 10) < ‖genQ β_K r lam K T ℓ m (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖) :
    let s : ℂ := ((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I
    let G_S : ℂ := ∑ i ∈ Finset.range (ℓ + 1),
      ∑ p ∈ shBlockFilt β_K r K T S 0 i, shUnwCoeff p * (p : ℂ) ^ (-s)
    Real.exp (2 * k * (G_S + Q_sq_x (genCutoff β_K r K T ℓ)
        (shiftDelta T lam (genBeta β_K r K ℓ)) s).re) ≤
      shSqMajorantAt k β_K r A_step M_w lam ε K T ℓ S s := by
  intro s G_S
  set x := genCutoff β_K r K T ℓ
  set βℓ := genBeta β_K r K ℓ
  set δ := shiftDelta T lam βℓ
  have hβℓ_pos : 0 < βℓ := genBeta_pos hβ hr1 K ℓ
  have hβℓ_le1 : βℓ ≤ 1 := (genBeta_le_top hβ hr1 K ℓ).trans hβ1
  have hx4 : 4 ≤ x := hx0.trans (genCutoff_mono hβ hr1 (by linarith) K (Nat.zero_le ℓ))
  have hQ_all : (Q_sq_x x δ s).re ≤ M_w * L_2 T :=
    (Complex.re_le_norm _).trans (norm_Q_sq_all_le hT hlam hβℓ_pos hβℓ_le1 hx4 hL2 hMw1 hMw t)
  have hG2k := exp_two_mul_shG_le_shExp (k' := 2 * k) (by positivity) hβ hr1 hr2 hA1 hβ_small hT hx0 hℓ s hgood
  have hG_sqrt : Real.exp (2 * k * G_S.re) ≤
      Real.exp 1 * ‖dirichletPolyAt (genExpLen (2 * k) β_K r A_step 1 K T ℓ)
        (shExpCoeff (2 * k) β_K r A_step K T ℓ S 0) s‖ := by
    have hsq := Real.sqrt_le_sqrt hG2k
    rw [Real.sqrt_mul (Real.exp_pos 2).le, Real.sqrt_sq (norm_nonneg _),
      show Real.sqrt (Real.exp 2) = Real.exp 1 by rw [← Real.exp_half]; norm_num,
      show Real.sqrt (Real.exp (2 * (2 * k) * G_S.re)) = Real.exp (2 * k * G_S.re) by
        rw [← Real.exp_half]; congr 1; ring] at hsq
    exact hsq
  have hrat : 1 ≤ ‖genQ β_K r lam K T ℓ m s‖ ^ genSqLargeR k M_w ε T m /
      ((2 : ℝ) ^ (-(m : ℝ) / 10)) ^ genSqLargeR k M_w ε T m := by
    rw [one_le_div (by positivity)]; exact pow_le_pow_left₀ (by positivity) hm_fail.le _
  have hsingle : Real.exp (2 * k * (G_S + Q_sq_x x δ s).re) ≤
      Real.exp (2 * k * M_w * L_2 T + 1) *
        ‖dirichletPolyAt (genExpLen (2 * k) β_K r A_step 1 K T ℓ)
          (shExpCoeff (2 * k) β_K r A_step K T ℓ S 0) s‖ *
        ‖dirichletPolyAt ((2 ^ (2 * (m + 1))) ^ genSqLargeR k M_w ε T m)
          (sqHomCoeff (sqShell x m) (genSqLargeR k M_w ε T m) (c_primeSq x δ)) s‖ /
        ((2 : ℝ) ^ (-(m : ℝ) / 10)) ^ genSqLargeR k M_w ε T m := by
    rw [sh_Q_sqHom_eval, norm_pow, Complex.add_re, mul_add, Real.exp_add]
    have hQ_exp : Real.exp (2 * k * (Q_sq_x x δ s).re) ≤ Real.exp (2 * k * (M_w * L_2 T)) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hQ_all (by positivity : 0 ≤ 2 * k))
    have h1 := mul_le_mul hG_sqrt hQ_exp (Real.exp_pos _).le (by positivity)
    have h2 : Real.exp (2 * k * G_S.re) * Real.exp (2 * k * (Q_sq_x x δ s).re) ≤
        Real.exp (2 * k * M_w * L_2 T + 1) *
          ‖dirichletPolyAt (genExpLen (2 * k) β_K r A_step 1 K T ℓ)
            (shExpCoeff (2 * k) β_K r A_step K T ℓ S 0) s‖ :=
      h1.trans_eq (by rw [Real.exp_add, mul_assoc (2 * k) M_w]; ring)
    calc _ ≤ Real.exp (2 * k * M_w * L_2 T + 1) *
          ‖dirichletPolyAt (genExpLen (2 * k) β_K r A_step 1 K T ℓ)
            (shExpCoeff (2 * k) β_K r A_step K T ℓ S 0) s‖ * 1 := by linarith only [h2]
      _ ≤ _ := by
          rw [mul_div_assoc]
          exact mul_le_mul_of_nonneg_left hrat (by positivity)
  have hle_sum := Finset.single_le_sum
    (f := fun n : ℕ =>
      Real.exp (2 * k * M_w * L_2 T + 1) *
        ‖dirichletPolyAt (genExpLen (2 * k) β_K r A_step 1 K T ℓ)
          (shExpCoeff (2 * k) β_K r A_step K T ℓ S 0) s‖ *
        ‖dirichletPolyAt ((2 ^ (2 * (n + 1))) ^ genSqLargeR k M_w ε T n)
          (sqHomCoeff (sqShell x n) (genSqLargeR k M_w ε T n) (c_primeSq x δ)) s‖ /
        ((2 : ℝ) ^ (-(n : ℝ) / 10)) ^ genSqLargeR k M_w ε T n)
    (fun _ _ => by positivity) hm_in
  dsimp only [shSqMajorantAt]
  exact le_add_of_nonneg_of_le (add_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => by positivity))
    (hsingle.trans hle_sum)

/-- Branch 2 helper: peeling primes `p ≤ 2^{m+1}` from `G_S` costs `≤ 4 * 2^{m/2}` and preserves
the truncated exponential bound on `G_hi`. -/
private lemma sh_sq_peel_and_trunc_hi {k β_K r A_step T : ℝ} {K ℓ m : ℕ} {S : Finset ℕ}
    (hk : 0 < k) (hβ : 0 < β_K) (hr1 : 1 < r) (hr2 : r ≤ 2) (hA1 : 1 ≤ A_step)
    (hβ_small : β_K ≤ (r - 1) ^ 2 / 4) (hT : 1000 ≤ T) (hL2 : 64 ≤ L_2 T)
    (hβ0_le : genBeta β_K r K 0 ≤ 1 / (L_2 T) ^ 2)
    (hx0 : 4 ≤ genCutoff β_K r K T 0) (hx0_sp : 2 * (L_2 T) ^ 2 ≤ genCutoff β_K r K T 0)
    (h2m1_le : ((2 ^ (m + 1) : ℕ) : ℝ) ≤ 2 * (L_2 T) ^ 2)
    (hℓ : ℓ ≤ K) (t : ℝ)
    (hgood : ∀ i ≤ ℓ, i ∉ S →
      ‖shGBlk β_K r K T i (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ≤ genA β_K r A_step 1 K i) :
    let s : ℂ := ((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I
    let G_S : ℂ := ∑ i ∈ Finset.range (ℓ + 1),
      ∑ p ∈ shBlockFilt β_K r K T S 0 i, shUnwCoeff p * (p : ℂ) ^ (-s)
    let G_hi : ℂ := ∑ i ∈ Finset.range (ℓ + 1),
      ∑ p ∈ shBlockFilt β_K r K T S (2 ^ (m + 1)) i, shUnwCoeff p * (p : ℂ) ^ (-s)
    (G_S - G_hi).re ≤ 4 * (2 : ℝ) ^ ((m : ℝ) / 2) ∧
    Real.exp (2 * k * G_hi.re) ≤
      Real.exp 2 * ‖dirichletPolyAt (genExpLen k β_K r A_step 1 K T ℓ)
        (shExpCoeff k β_K r A_step K T ℓ S (2 ^ (m + 1))) s‖ ^ 2 := by
  intro s G_S G_hi
  have hT1 : (1 : ℝ) ≤ T := by linarith
  refine ⟨?_, ?_⟩
  · refine (Complex.re_le_norm _).trans ?_
    have hdiff_eq : G_S - G_hi = ∑ i ∈ Finset.range (ℓ + 1),
        ∑ p ∈ (shBlockFilt β_K r K T S 0 i).filter (fun p => p ≤ 2 ^ (m + 1)),
          shUnwCoeff p * (p : ℂ) ^ (-s) := by
      dsimp only [G_S, G_hi]; rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      unfold shBlockFilt
      split_ifs with hiS
      · simp
      · have h1 : (genBlock β_K r K T i).filter (fun p => 0 < p) = genBlock β_K r K T i :=
          Finset.filter_true_of_mem fun p hp => (genBlock_prime β_K r K T i p hp).pos
        rw [h1]
        have hnot : (genBlock β_K r K T i).filter (fun p => ¬(p ≤ 2 ^ (m + 1))) =
            (genBlock β_K r K T i).filter (fun p => 2 ^ (m + 1) < p) := by
          congr 1; ext p; exact Nat.not_le
        have hsp := Finset.sum_filter_add_sum_filter_not (genBlock β_K r K T i)
          (fun p => p ≤ 2 ^ (m + 1)) (fun p => shUnwCoeff p * (p : ℂ) ^ (-s))
        rw [hnot] at hsp; linear_combination -hsp
    rw [hdiff_eq]
    have hdj_peel : ∀ i ∈ Finset.range (ℓ + 1), ∀ j ∈ Finset.range (ℓ + 1), i ≠ j →
        Disjoint ((shBlockFilt β_K r K T S 0 i).filter (fun p => p ≤ 2 ^ (m + 1)))
          ((shBlockFilt β_K r K T S 0 j).filter (fun p => p ≤ 2 ^ (m + 1))) :=
      fun i _ j _ hij => (shBlockFilt_disjoint hβ hr1 hT1 K S 0 i j hij).mono
        (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    rw [← Finset.sum_biUnion hdj_peel]
    have hsub : (Finset.range (ℓ + 1)).biUnion
          (fun i => (shBlockFilt β_K r K T S 0 i).filter (fun p => p ≤ 2 ^ (m + 1))) ⊆
        primeSet ((2 ^ (m + 1) : ℕ) : ℝ) := by
      intro p hp
      obtain ⟨i, _, hpi⟩ := Finset.mem_biUnion.mp hp
      obtain ⟨hp1, hple⟩ := Finset.mem_filter.mp hpi
      have hpr := shBlockFilt_prime β_K r K T S 0 i p hp1
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpr.two_le, by rw [Nat.floor_natCast]; exact hple⟩, hpr⟩
    set P_peel := (Finset.range (ℓ + 1)).biUnion
      (fun i => (shBlockFilt β_K r K T S 0 i).filter (fun p => p ≤ 2 ^ (m + 1)))
    calc ‖∑ p ∈ P_peel, shUnwCoeff p * (p : ℂ) ^ (-s)‖
        ≤ ∑ p ∈ P_peel, (1 : ℝ) / Real.sqrt (p : ℝ) := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p hp => ?_)
          have hpr := primeSet_prime _ p (hsub hp)
          rw [norm_mul, norm_prime_cpow_half p hpr.one_le t]; simp [shUnwCoeff]
      _ ≤ ∑ p ∈ primeSet ((2 ^ (m + 1) : ℕ) : ℝ), (1 : ℝ) / Real.sqrt (p : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg (f := fun p : ℕ => (1 : ℝ) / Real.sqrt (p : ℝ)) hsub fun _ _ _ => by positivity
      _ ≤ 2 * Real.sqrt ((2 ^ (m + 1) : ℕ) : ℝ) := sum_inv_sqrt_prime_le (by exact_mod_cast Nat.one_le_pow (m + 1) 2 (by omega))
      _ ≤ 4 * (2 : ℝ) ^ ((m : ℝ) / 2) := by
          have hsq : Real.sqrt ((2 ^ (m + 1) : ℕ) : ℝ) ≤ 2 * (2 : ℝ) ^ ((m : ℝ) / 2) := by
            rw [Real.sqrt_le_left (by positivity), mul_pow, ← Real.rpow_natCast ((2 : ℝ) ^ ((m : ℝ) / 2)) 2,
              ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
            push_cast
            have : ((m : ℝ) / 2) * 2 = (m : ℝ) := by ring
            rw [this, Real.rpow_natCast, pow_succ]; nlinarith [pow_pos (show (0 : ℝ) < 2 by norm_num) m]
          linarith
  · unfold genExpLen shExpCoeff
    rw [dirichletPolyAt_multiExp (shBlockFilt_prime β_K r K T S (2 ^ (m + 1))) k _ s
        (shBlockFilt_smooth_trunc hβ hr1 hT K S (2 ^ (m + 1)) hx0 _) (ℓ + 1),
      norm_prod, ← Finset.prod_pow]
    dsimp only [G_hi]
    rw [Complex.re_sum, Finset.mul_sum, Real.exp_sum]
    have hterm : ∀ i ∈ Finset.range (ℓ + 1),
        Real.exp (2 * k * (∑ p ∈ shBlockFilt β_K r K T S (2 ^ (m + 1)) i, shUnwCoeff p * (p : ℂ) ^ (-s)).re) ≤
          Real.exp (2 * Real.exp (-((genR k β_K r A_step 1 K i : ℝ) / 2))) *
            ‖truncExp (genR k β_K r A_step 1 K i)
              ((k : ℂ) * ∑ p ∈ shBlockFilt β_K r K T S (2 ^ (m + 1)) i, shUnwCoeff p * (p : ℂ) ^ (-s))‖ ^ 2 := by
      intro i hi
      have hiℓ : i ≤ ℓ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hR2 : 2 ≤ genR k β_K r A_step 1 K i := by unfold genR; omega
      have hnorm_le : ‖∑ p ∈ shBlockFilt β_K r K T S (2 ^ (m + 1)) i, shUnwCoeff p * (p : ℂ) ^ (-s)‖ ≤
          2 * genA β_K r A_step 1 K i := by
        unfold shBlockFilt
        split_ifs with hiS
        · simp only [Finset.sum_empty, norm_zero]
          have hβi_nn : 0 ≤ genBeta β_K r K i := (genBeta_pos hβ hr1 K i).le
          cases i with
          | zero => dsimp only [genA]; exact mul_nonneg zero_le_two (mul_nonneg (by positivity) (Real.rpow_nonneg hβi_nn _))
          | succ i => dsimp only [genA]; exact mul_nonneg zero_le_two (mul_nonneg (by positivity) (Real.rpow_nonneg hβi_nn _))
        · cases i with
          | zero =>
            have hsp := Finset.sum_filter_add_sum_filter_not (genBlock β_K r K T 0)
              (fun p => p ≤ 2 ^ (m + 1)) (fun p => shUnwCoeff p * (p : ℂ) ^ (-s))
            have hnot : (genBlock β_K r K T 0).filter (fun p => ¬(p ≤ 2 ^ (m + 1))) =
                (genBlock β_K r K T 0).filter (fun p => 2 ^ (m + 1) < p) := by
              congr 1; ext p; exact Nat.not_le
            rw [hnot] at hsp
            have heq : ∑ p ∈ (genBlock β_K r K T 0).filter (fun p => 2 ^ (m + 1) < p),
                  shUnwCoeff p * (p : ℂ) ^ (-s) =
                shGBlk β_K r K T 0 s - ∑ p ∈ (genBlock β_K r K T 0).filter (fun p => p ≤ 2 ^ (m + 1)),
                  shUnwCoeff p * (p : ℂ) ^ (-s) := by
              unfold shGBlk; exact eq_sub_of_add_eq' hsp
            rw [heq]
            have hlo_sub : (genBlock β_K r K T 0).filter (fun p => p ≤ 2 ^ (m + 1)) ⊆
                primeSet (2 * (L_2 T) ^ 2) := by
              intro p hp; obtain ⟨hp0, hple⟩ := Finset.mem_filter.mp hp
              have hpr := genBlock_prime β_K r K T 0 p hp0
              exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpr.two_le, Nat.le_floor ((show (p : ℝ) ≤ ((2 ^ (m + 1) : ℕ) : ℝ) by exact_mod_cast hple).trans h2m1_le)⟩, hpr⟩
            have hlo_bd : ‖∑ p ∈ (genBlock β_K r K T 0).filter (fun p => p ≤ 2 ^ (m + 1)),
                shUnwCoeff p * (p : ℂ) ^ (-s)‖ ≤ genA β_K r A_step 1 K 0 := by
              have h1 : ‖∑ p ∈ (genBlock β_K r K T 0).filter (fun p => p ≤ 2 ^ (m + 1)),
                  shUnwCoeff p * (p : ℂ) ^ (-s)‖ ≤ 4 * L_2 T := by
                calc _ ≤ ∑ p ∈ (genBlock β_K r K T 0).filter (fun p => p ≤ 2 ^ (m + 1)), (1 : ℝ) / Real.sqrt (p : ℝ) := by
                      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p hp => ?_)
                      have hpr := genBlock_prime β_K r K T 0 p (Finset.mem_filter.mp hp).1
                      rw [norm_mul, norm_prime_cpow_half p hpr.one_le t]; simp [shUnwCoeff]
                  _ ≤ ∑ p ∈ primeSet (2 * (L_2 T) ^ 2), (1 : ℝ) / Real.sqrt (p : ℝ) :=
                      Finset.sum_le_sum_of_subset_of_nonneg hlo_sub fun _ _ _ => by positivity
                  _ ≤ 2 * Real.sqrt (2 * (L_2 T) ^ 2) := sum_inv_sqrt_prime_le (by nlinarith)
                  _ ≤ 4 * L_2 T := by
                      have hsr : Real.sqrt (2 * (L_2 T) ^ 2) ≤ 2 * L_2 T := by rw [Real.sqrt_le_left (by positivity)]; nlinarith
                      linarith
              have hA0_ge : 4 * L_2 T ≤ genA β_K r A_step 1 K 0 := by
                dsimp only [genA]
                have hβ0_pos : 0 < genBeta β_K r K 0 := genBeta_pos hβ hr1 K 0
                have hL2_pos : 0 < L_2 T := by linarith
                have hinv : (L_2 T) ^ (3 / 2 : ℝ) ≤ (genBeta β_K r K 0) ^ (-(3 / 4 : ℝ)) := by
                  rw [Real.rpow_neg hβ0_pos.le]
                  have h1 : (genBeta β_K r K 0) ^ (3 / 4 : ℝ) ≤ (1 / (L_2 T) ^ 2) ^ (3 / 4 : ℝ) :=
                    Real.rpow_le_rpow hβ0_pos.le hβ0_le (by norm_num)
                  have h2 : (1 / (L_2 T) ^ 2) ^ (3 / 4 : ℝ) = ((L_2 T) ^ (3 / 2 : ℝ))⁻¹ := by
                    rw [one_div, Real.inv_rpow (sq_nonneg _), ← Real.rpow_natCast (L_2 T) 2,
                      ← Real.rpow_mul hL2_pos.le]; congr 2; push_cast; ring
                  rw [h2] at h1
                  have h3 := inv_anti₀ (Real.rpow_pos_of_pos hβ0_pos _) h1
                  rwa [inv_inv] at h3
                have hL2_32 : 2 * L_2 T ≤ (L_2 T) ^ (3 / 2 : ℝ) := by
                  have hsq : (2 : ℝ) ≤ (L_2 T) ^ (1 / 2 : ℝ) := by
                    rw [← Real.sqrt_eq_rpow, Real.le_sqrt (by norm_num) hL2_pos.le]; nlinarith
                  calc 2 * L_2 T = 2 * (L_2 T) ^ (1 : ℝ) := by rw [Real.rpow_one]
                    _ ≤ (L_2 T) ^ (1 / 2 : ℝ) * (L_2 T) ^ (1 : ℝ) := mul_le_mul_of_nonneg_right hsq (by positivity)
                    _ = (L_2 T) ^ (3 / 2 : ℝ) := by rw [← Real.rpow_add hL2_pos]; norm_num
                linarith
              exact h1.trans hA0_ge
            exact (norm_sub_le _ _).trans (by linarith [hgood 0 (Nat.zero_le ℓ) hiS])
          | succ i' =>
            have heq : (genBlock β_K r K T (i' + 1)).filter (fun p => 2 ^ (m + 1) < p) =
                genBlock β_K r K T (i' + 1) := by
              refine Finset.filter_true_of_mem fun p hp => ?_
              have hgt : ⌊genCutoff β_K r K T i'⌋₊ < p := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).1
              have hle : 2 ^ (m + 1) ≤ ⌊genCutoff β_K r K T i'⌋₊ :=
                Nat.le_floor (h2m1_le.trans (hx0_sp.trans (genCutoff_mono hβ hr1 hT1 K (Nat.zero_le i'))))
              omega
            rw [heq]
            have hA_nn : 0 ≤ genA β_K r A_step 1 K (i' + 1) := by
              dsimp only [genA]; have := genBeta_pos hβ hr1 K (i' + 1); positivity
            have hg := hgood (i' + 1) hiℓ hiS
            unfold shGBlk at hg
            linarith
      have hz : ‖(k : ℂ) * ∑ p ∈ shBlockFilt β_K r K T S (2 ^ (m + 1)) i, shUnwCoeff p * (p : ℂ) ^ (-s)‖ ≤
          (genR k β_K r A_step 1 K i : ℝ) / 10 := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hk.le]
        have h1 := mul_le_mul_of_nonneg_left hnorm_le hk.le
        have hR_ge : 20 * (k + 1) * genA β_K r A_step 1 K i ≤ (genR k β_K r A_step 1 K i : ℝ) := by
          unfold genR; have := Nat.le_ceil (20 * (k + 1) * genA β_K r A_step 1 K i); push_cast; linarith
        have hA_nn : 0 ≤ genA β_K r A_step 1 K i := by
          have hβi_nn : 0 ≤ genBeta β_K r K i := (genBeta_pos hβ hr1 K i).le
          cases i with
          | zero => dsimp only [genA]; exact mul_nonneg (by positivity) (Real.rpow_nonneg hβi_nn _)
          | succ i => dsimp only [genA]; exact mul_nonneg (by positivity) (Real.rpow_nonneg hβi_nn _)
        nlinarith
      have htr := exp_two_re_le_truncExp_sq hR2 hz
      rw [Complex.re_ofReal_mul, ← mul_assoc] at htr
      rw [← neg_div]; exact htr
    calc ∏ i ∈ Finset.range (ℓ + 1), _ ≤ ∏ i ∈ Finset.range (ℓ + 1), _ :=
          Finset.prod_le_prod₀ (fun _ _ => (Real.exp_pos _).le) hterm
      _ = (∏ i ∈ Finset.range (ℓ + 1), Real.exp (2 * Real.exp (-((genR k β_K r A_step 1 K i : ℝ) / 2)))) * _ :=
          Finset.prod_mul_distrib
      _ ≤ Real.exp 2 * _ :=
          mul_le_mul_of_nonneg_right (gen_truncExp_prod_err hk hβ hr1 hr2 hA1 le_rfl hβ_small hℓ)
            (Finset.prod_nonneg fun _ _ => sq_nonneg _)

/-- Branch 2 helper: all large shells small, some small shell `m ∈ Icc m₀ (min m_sp m_max)` fails. -/
private lemma sh_sq_majorant_branch2 {k β_K r A_step M_w lam ε T : ℝ} {K ℓ : ℕ} {S : Finset ℕ}
    (hk : 0 < k) (hβ : 0 < β_K) (hr1 : 1 < r) (hr2 : r ≤ 2)
    (hA1 : 1 ≤ A_step) (hlam : 0 < lam)
    (hβ_small : β_K ≤ (r - 1) ^ 2 / 4) (hT : 1000 ≤ T) (hL2 : 64 ≤ L_2 T)
    (hβ0_le : genBeta β_K r K 0 ≤ 1 / (L_2 T) ^ 2)
    (hx0 : 4 ≤ genCutoff β_K r K T 0) (hx0_sp : 2 * (L_2 T) ^ 2 ≤ genCutoff β_K r K T 0)
    (hsmall_sp : (2 * Real.log (2 * (L_2 T) ^ 2) / Real.log (genCutoff β_K r K T 0)) *
      (10 + 2 * Z_lam lam) ≤ 1)
    (hℓ : ℓ ≤ K) (t : ℝ)
    (htiny : ‖∑ p ∈ (primeSet (Real.sqrt (genCutoff β_K r K T ℓ))).filter (fun p => p ≤ 2 ^ sqStart (3 * k)),
      c_primeSq (genCutoff β_K r K T ℓ) (shiftDelta T lam (genBeta β_K r K ℓ)) p *
        ((p ^ 2 : ℕ) : ℂ) ^ (-(((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I))‖ ≤ (sqStart (3 * k) : ℝ) + 64)
    (hgood : ∀ i ≤ ℓ, i ∉ S →
      ‖shGBlk β_K r K T i (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ≤ genA β_K r A_step 1 K i)
    (hgoodQ : ∃ m ∈ Finset.Icc (sqStart (3 * k)) (sqMax (genCutoff β_K r K T ℓ)),
      (2 : ℝ) ^ (-(m : ℝ) / 10) < ‖genQ β_K r lam K T ℓ m (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖)
    (hlarge : ∀ m ∈ Finset.Icc (Nat.log 2 ⌊(L_2 T) ^ 2⌋₊ + 1) (sqMax (genCutoff β_K r K T ℓ)),
      ‖genQ β_K r lam K T ℓ m (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ≤ (2 : ℝ) ^ (-(m : ℝ) / 10)) :
    let s : ℂ := ((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I
    let G_S : ℂ := ∑ i ∈ Finset.range (ℓ + 1),
      ∑ p ∈ shBlockFilt β_K r K T S 0 i, shUnwCoeff p * (p : ℂ) ^ (-s)
    Real.exp (2 * k * (G_S + Q_sq_x (genCutoff β_K r K T ℓ)
        (shiftDelta T lam (genBeta β_K r K ℓ)) s).re) ≤
      shSqMajorantAt k β_K r A_step M_w lam ε K T ℓ S s := by
  intro s G_S
  set x := genCutoff β_K r K T ℓ
  set βℓ := genBeta β_K r K ℓ
  set δ := shiftDelta T lam βℓ
  set m₀ := sqStart (3 * k)
  set m_sp := Nat.log 2 ⌊(L_2 T) ^ 2⌋₊
  set m_max := sqMax x
  have hT1 : (1 : ℝ) ≤ T := by linarith
  have hβℓ_pos : 0 < βℓ := genBeta_pos hβ hr1 K ℓ
  have hx4 : 4 ≤ x := hx0.trans (genCutoff_mono hβ hr1 hT1 K (Nat.zero_le ℓ))
  have hx2 : 2 ≤ x := by linarith
  have hlogx0_pos : 0 < Real.log (genCutoff β_K r K T 0) := Real.log_pos (by linarith)
  have hlogx_ge : Real.log (genCutoff β_K r K T 0) ≤ Real.log x :=
    Real.log_le_log (by linarith) (genCutoff_mono hβ hr1 hT1 K (Nat.zero_le ℓ))
  set badSet : Finset ℕ := (Finset.Icc m₀ (min m_sp m_max)).filter
    (fun (n : ℕ) => (2 : ℝ) ^ (-(n : ℝ) / 10) < ‖genQ β_K r lam K T ℓ n s‖)
  have hbad_ne : badSet.Nonempty := by
    obtain ⟨m, hm_in, hm_lt⟩ := hgoodQ
    obtain ⟨hm_lo, hm_hi⟩ := Finset.mem_Icc.mp hm_in
    have hm_sp : m ≤ m_sp := by
      by_contra hgt; push Not at hgt
      exact not_lt_of_ge (hlarge m (Finset.mem_Icc.mpr ⟨by omega, hm_hi⟩)) hm_lt
    exact ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hm_lo, le_min hm_sp hm_hi⟩, hm_lt⟩⟩
  set m := badSet.max' hbad_ne
  have hm_mem : m ∈ badSet := Finset.max'_mem badSet hbad_ne
  have hm_in : m ∈ Finset.Icc m₀ (min m_sp m_max) := (Finset.mem_filter.mp hm_mem).1
  have hm_fail : (2 : ℝ) ^ (-(m : ℝ) / 10) < ‖genQ β_K r lam K T ℓ m s‖ := (Finset.mem_filter.mp hm_mem).2
  have hm_sp : m ≤ m_sp := (Finset.mem_Icc.mp hm_in).2.trans (min_le_left _ _)
  have h2m1_le : ((2 ^ (m + 1) : ℕ) : ℝ) ≤ 2 * (L_2 T) ^ 2 := by
    have hnz : ⌊(L_2 T) ^ 2⌋₊ ≠ 0 := by
      have : 1 ≤ ⌊(L_2 T) ^ 2⌋₊ := Nat.le_floor (by push_cast; nlinarith only [hL2]); omega
    have h2m : ((2 ^ m : ℕ) : ℝ) ≤ (L_2 T) ^ 2 :=
      (by exact_mod_cast (Nat.pow_le_pow_right (by norm_num) hm_sp).trans (Nat.pow_log_le_self 2 hnz) :
        ((2 ^ m : ℕ) : ℝ) ≤ (⌊(L_2 T) ^ 2⌋₊ : ℝ)).trans (Nat.floor_le (sq_nonneg _))
    rw [pow_succ, Nat.cast_mul, Nat.cast_ofNat]; linarith
  have hQ_re : (Q_sq_x x δ s).re ≤ (m₀ : ℝ) + 80 + 4 * (2 : ℝ) ^ ((m : ℝ) / 2) := by
    refine (Complex.re_le_norm _).trans ?_
    rw [Q_sq_x_split_shells m₀ s]
    refine (norm_add_le _ _).trans ?_
    have hsplit_sum : ∑ n ∈ Finset.Icc m₀ m_max, genQ β_K r lam K T ℓ n s =
        ∑ n ∈ (Finset.Icc m₀ m_max).filter (fun n => n ≤ m), genQ β_K r lam K T ℓ n s +
        ∑ n ∈ (Finset.Icc m₀ m_max).filter (fun n => ¬(n ≤ m)), genQ β_K r lam K T ℓ n s :=
      (Finset.sum_filter_add_sum_filter_not _ _ _).symm
    have hhi_sum : ‖∑ n ∈ (Finset.Icc m₀ m_max).filter (fun n => ¬(n ≤ m)), genQ β_K r lam K T ℓ n s‖ ≤ 16 := by
      have hpt : ∀ n ∈ (Finset.Icc m₀ m_max).filter (fun n => ¬(n ≤ m)),
          ‖genQ β_K r lam K T ℓ n s‖ ≤ (2 : ℝ) ^ (-(n : ℝ) / 10) := fun n hn => by
        obtain ⟨hn_in, hn_gt⟩ := Finset.mem_filter.mp hn
        by_cases hnsp : n ≤ m_sp
        · by_contra hlt; push Not at hlt
          have hn_bad : n ∈ badSet := Finset.mem_filter.mpr
            ⟨Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hn_in).1, le_min hnsp (Finset.mem_Icc.mp hn_in).2⟩, hlt⟩
          exact hn_gt (Finset.le_max' badSet n hn_bad)
        · exact hlarge n (Finset.mem_Icc.mpr ⟨by omega, (Finset.mem_Icc.mp hn_in).2⟩)
      calc _ ≤ ∑ n ∈ (Finset.Icc m₀ m_max).filter (fun n => ¬(n ≤ m)), (2 : ℝ) ^ (-(n : ℝ) / 10) :=
            (norm_sum_le _ _).trans (Finset.sum_le_sum hpt)
        _ ≤ ∑ n ∈ Finset.Icc m₀ m_max, (2 : ℝ) ^ (-(n : ℝ) / 10) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by positivity
        _ ≤ 16 := sum_two_rpow_neg_tenth_le m₀ m_max
    have hlo_sum : ‖∑ n ∈ (Finset.Icc m₀ m_max).filter (fun n => n ≤ m), genQ β_K r lam K T ℓ n s‖ ≤
        4 * (2 : ℝ) ^ ((m : ℝ) / 2) := by
      have hsm_m : (2 * Real.log ((2 ^ (m + 1) : ℕ) : ℝ) / Real.log x) * (10 + 2 * Z_lam lam) ≤ 1 := by
        have h1 : Real.log ((2 ^ (m + 1) : ℕ) : ℝ) ≤ Real.log (2 * (L_2 T) ^ 2) :=
          Real.log_le_log (by positivity) h2m1_le
        have h2 : 2 * Real.log ((2 ^ (m + 1) : ℕ) : ℝ) / Real.log x ≤
            2 * Real.log (2 * (L_2 T) ^ 2) / Real.log (genCutoff β_K r K T 0) :=
          div_le_div₀ (mul_nonneg zero_le_two (Real.log_nonneg (by nlinarith))) (by linarith) hlogx0_pos hlogx_ge
        exact (mul_le_mul_of_nonneg_right h2 (by linarith [Z_lam_nonneg hlam])).trans hsmall_sp
      have hsub_le : ∀ n ∈ (Finset.Icc m₀ m_max).filter (fun n => n ≤ m),
          ‖genQ β_K r lam K T ℓ n s‖ ≤ 1 := fun n hn => by
        have hnm : n ≤ m := (Finset.mem_filter.mp hn).2
        have hterm : ∀ p ∈ sqShell x n, ‖c_primeSq x δ p * ((p ^ 2 : ℕ) : ℂ) ^ (-s)‖ ≤ 1 / ((2 ^ n : ℕ) : ℝ) := by
          intro p hp
          have hIoc := Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1
          have hpr := (Finset.mem_filter.mp hp).2
          have hple : (p : ℝ) ≤ 2 * (L_2 T) ^ 2 := by
            have h1 : p ≤ 2 ^ (n + 1) := hIoc.2.trans (min_le_left _ _)
            have h2 : 2 ^ (n + 1) ≤ 2 ^ (m + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
            exact le_trans (by exact_mod_cast h1.trans h2) h2m1_le
          have hp_sq : (p : ℝ) ^ 2 ≤ x := by
            have h1 : (p : ℝ) ≤ Real.sqrt x :=
              (by exact_mod_cast (hIoc.2.trans (min_le_right _ _)) : (p : ℝ) ≤ (⌊Real.sqrt x⌋₊ : ℝ)).trans
                (Nat.floor_le (Real.sqrt_nonneg _))
            calc (p : ℝ) ^ 2 ≤ (Real.sqrt x) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) h1 2
              _ = x := Real.sq_sqrt (by linarith)
          have hsm : (2 * Real.log (p : ℝ) / Real.log x) * (10 + 2 * Z_lam lam) ≤ 1 := by
            have hK : 0 ≤ 10 + 2 * Z_lam lam := by linarith [Z_lam_nonneg hlam]
            have h1 : Real.log (p : ℝ) ≤ Real.log (2 * (L_2 T) ^ 2) := Real.log_le_log (by exact_mod_cast hpr.pos) hple
            have h2 : 2 * Real.log (p : ℝ) / Real.log x ≤
                2 * Real.log (2 * (L_2 T) ^ 2) / Real.log (genCutoff β_K r K T 0) :=
              div_le_div₀ (mul_nonneg zero_le_two (Real.log_nonneg (by nlinarith))) (by linarith) hlogx0_pos hlogx_ge
            exact (mul_le_mul_of_nonneg_right h2 hK).trans hsmall_sp
          rw [norm_mul, norm_sq_cpow_half p hpr.one_le t]
          have hc := norm_c_primeSq_small_le_one hT hlam hβℓ_pos hx2 hpr hp_sq hsm
          have hpgt : ((2 ^ n : ℕ) : ℝ) ≤ (p : ℝ) := by exact_mod_cast hIoc.1.le
          calc ‖c_primeSq x δ p‖ * (1 / (p : ℝ)) ≤ 1 * (1 / (p : ℝ)) := mul_le_mul_of_nonneg_right hc (by positivity)
            _ = 1 / (p : ℝ) := one_mul _
            _ ≤ 1 / ((2 ^ n : ℕ) : ℝ) := one_div_le_one_div_of_le (by positivity) hpgt
        have hcard : (sqShell x n).card ≤ 2 ^ n := by
          have hsub : sqShell x n ⊆ Finset.Ioc (2 ^ n) (2 ^ (n + 1)) := fun p hp => by
            have hIoc := Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1
            exact Finset.mem_Ioc.mpr ⟨hIoc.1, hIoc.2.trans (min_le_left _ _)⟩
          calc (sqShell x n).card ≤ (Finset.Ioc (2 ^ n) (2 ^ (n + 1))).card := Finset.card_le_card hsub
            _ = 2 ^ (n + 1) - 2 ^ n := Nat.card_Ioc _ _
            _ = 2 ^ n := by rw [pow_succ]; omega
        calc ‖genQ β_K r lam K T ℓ n s‖ ≤ ∑ _p ∈ sqShell x n, (1 : ℝ) / ((2 ^ n : ℕ) : ℝ) :=
              (norm_sum_le _ _).trans (Finset.sum_le_sum hterm)
          _ = ((sqShell x n).card : ℝ) * ((1 : ℝ) / ((2 ^ n : ℕ) : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ((2 ^ n : ℕ) : ℝ) * ((1 : ℝ) / ((2 ^ n : ℕ) : ℝ)) := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
          _ = 1 := by field_simp [(by positivity : ((2 ^ n : ℕ) : ℝ) ≠ 0)]
      have hcard_le : ((Finset.Icc m₀ m_max).filter (fun n => n ≤ m)).card ≤ m + 1 := by
        have hsub : (Finset.Icc m₀ m_max).filter (fun n => n ≤ m) ⊆ Finset.range (m + 1) :=
          fun n hn => Finset.mem_range.mpr (by have := (Finset.mem_filter.mp hn).2; omega)
        exact (Finset.card_le_card hsub).trans (by simp)
      calc _ ≤ ∑ _n ∈ (Finset.Icc m₀ m_max).filter (fun n => n ≤ m), (1 : ℝ) :=
            (norm_sum_le _ _).trans (Finset.sum_le_sum hsub_le)
        _ = (((Finset.Icc m₀ m_max).filter (fun n => n ≤ m)).card : ℝ) := by simp
        _ ≤ (m : ℝ) + 1 := by exact_mod_cast hcard_le
        _ ≤ 4 * (2 : ℝ) ^ ((m : ℝ) / 2) := by
            have h2m_half : (m : ℝ) / 4 ≤ (2 : ℝ) ^ ((m : ℝ) / 2) - 1 := by
              have h1 : Real.log 2 * ((m : ℝ) / 2) + 1 ≤ Real.exp (Real.log 2 * ((m : ℝ) / 2)) :=
                Real.add_one_le_exp _
              rw [← Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)] at h1
              have hl2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
              nlinarith [Nat.cast_nonneg (α := ℝ) m]
            linarith
    change ‖∑ p ∈ (primeSet (Real.sqrt x)).filter (fun p => p ≤ 2 ^ m₀), c_primeSq x δ p * ((p ^ 2 : ℕ) : ℂ) ^ (-s)‖ +
      ‖∑ n ∈ Finset.Icc m₀ m_max, genQ β_K r lam K T ℓ n s‖ ≤ _
    rw [hsplit_sum]
    have htri := norm_add_le
      (∑ n ∈ (Finset.Icc m₀ m_max).filter (fun n => n ≤ m), genQ β_K r lam K T ℓ n s)
      (∑ n ∈ (Finset.Icc m₀ m_max).filter (fun n => ¬(n ≤ m)), genQ β_K r lam K T ℓ n s)
    have htiny' : ‖∑ p ∈ (primeSet (Real.sqrt x)).filter (fun p => p ≤ 2 ^ m₀), c_primeSq x δ p * ((p ^ 2 : ℕ) : ℂ) ^ (-s)‖ ≤
        (m₀ : ℝ) + 64 := htiny
    linarith
  set G_hi : ℂ := ∑ i ∈ Finset.range (ℓ + 1),
    ∑ p ∈ shBlockFilt β_K r K T S (2 ^ (m + 1)) i, shUnwCoeff p * (p : ℂ) ^ (-s)
  obtain ⟨hpeel, hGhi_bd⟩ := sh_sq_peel_and_trunc_hi hk hβ hr1 hr2 hA1 hβ_small hT hL2 hβ0_le hx0 hx0_sp h2m1_le hℓ t hgood
  have hconv_eq : dirichletPolyAt (genExpLen k β_K r A_step 1 K T ℓ * (2 ^ (2 * (m + 1))) ^ sqSmallR m)
        (dirichletConv (shExpCoeff k β_K r A_step K T ℓ S (2 ^ (m + 1)))
          (sqHomCoeff (sqShell x m) (sqSmallR m) (c_primeSq x δ))) s =
      dirichletPolyAt (genExpLen k β_K r A_step 1 K T ℓ)
        (shExpCoeff k β_K r A_step K T ℓ S (2 ^ (m + 1))) s *
      (genQ β_K r lam K T ℓ m s) ^ sqSmallR m := by
    have hXq : ∀ q, isSmoothOn (sqShell x m) q → q.primeFactorsList.length ≤ sqSmallR m →
        q ^ 2 ≤ (2 ^ (2 * (m + 1))) ^ sqSmallR m := fun q hsm hlen => by
      have hq := genSmooth_le_pow (fun p hp => (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).2.trans (min_le_left _ _))
        (Nat.one_le_pow (m + 1) 2 (by omega)) hsm hlen
      calc q ^ 2 ≤ ((2 ^ (m + 1)) ^ sqSmallR m) ^ 2 := Nat.pow_le_pow_left hq 2
        _ = (2 ^ (2 * (m + 1))) ^ sqSmallR m := by rw [← pow_mul, ← pow_mul, ← pow_mul]; congr 1; ring
    have hQ_tr : ∀ n, (2 ^ (2 * (m + 1))) ^ sqSmallR m < n →
        sqHomCoeff (sqShell x m) (sqSmallR m) (c_primeSq x δ) n = 0 := fun n hgt => by
      unfold sqHomCoeff
      have hnot : ¬∃ q, n = q ^ 2 ∧ isSmoothOn (sqShell x m) q ∧ q.primeFactorsList.length = sqSmallR m := by
        rintro ⟨q, rfl, hsm, hlen⟩; have := hXq q hsm hlen.le; omega
      simp [hnot]
    rw [dirichletPolyAt_dirichletConv le_rfl (shExpCoeff_trunc hβ hr1 hT hx0) hQ_tr s, sh_Q_sqHom_eval]
  have hrat : 1 ≤ ‖genQ β_K r lam K T ℓ m s‖ ^ (2 * sqSmallR m) /
      ((2 : ℝ) ^ (-(m : ℝ) / 10)) ^ (2 * sqSmallR m) := by
    rw [one_le_div (by positivity)]; exact pow_le_pow_left₀ (by positivity) hm_fail.le _
  have hre_split : (G_S + Q_sq_x x δ s).re = G_hi.re + (G_S - G_hi).re + (Q_sq_x x δ s).re := by
    rw [Complex.add_re, Complex.sub_re]; ring
  have hsingle : Real.exp (2 * k * (G_S + Q_sq_x x δ s).re) ≤
      Real.exp (2 * k * ((m₀ : ℝ) + 80) + 2) * Real.exp (24 * k * (2 : ℝ) ^ ((m : ℝ) / 2)) *
        ‖dirichletPolyAt (genExpLen k β_K r A_step 1 K T ℓ * (2 ^ (2 * (m + 1))) ^ sqSmallR m)
          (dirichletConv (shExpCoeff k β_K r A_step K T ℓ S (2 ^ (m + 1)))
            (sqHomCoeff (sqShell x m) (sqSmallR m) (c_primeSq x δ))) s‖ ^ 2 /
        ((2 : ℝ) ^ (-(m : ℝ) / 10)) ^ (2 * sqSmallR m) := by
    rw [hconv_eq, norm_mul, norm_pow, mul_pow, ← pow_mul, mul_comm (sqSmallR m) 2, hre_split]
    have hexp_le : 2 * k * (G_hi.re + (G_S - G_hi).re + (Q_sq_x x δ s).re) ≤
        2 * k * G_hi.re + (2 * k * ((m₀ : ℝ) + 80)) + 24 * k * (2 : ℝ) ^ ((m : ℝ) / 2) := by
      have h2m_nn : 0 ≤ (2 : ℝ) ^ ((m : ℝ) / 2) := by positivity
      nlinarith [hpeel, hQ_re]
    calc Real.exp (2 * k * (G_hi.re + (G_S - G_hi).re + (Q_sq_x x δ s).re))
        ≤ Real.exp (2 * k * G_hi.re + 2 * k * ((m₀ : ℝ) + 80) + 24 * k * (2 : ℝ) ^ ((m : ℝ) / 2)) :=
          Real.exp_le_exp.mpr hexp_le
      _ = Real.exp (2 * k * G_hi.re) * Real.exp (2 * k * ((m₀ : ℝ) + 80)) *
            Real.exp (24 * k * (2 : ℝ) ^ ((m : ℝ) / 2)) := by rw [Real.exp_add, Real.exp_add]
      _ ≤ (Real.exp 2 * ‖dirichletPolyAt (genExpLen k β_K r A_step 1 K T ℓ)
            (shExpCoeff k β_K r A_step K T ℓ S (2 ^ (m + 1))) s‖ ^ 2) *
          Real.exp (2 * k * ((m₀ : ℝ) + 80)) * Real.exp (24 * k * (2 : ℝ) ^ ((m : ℝ) / 2)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hGhi_bd (Real.exp_pos _).le) (Real.exp_pos _).le
      _ = Real.exp (2 * k * ((m₀ : ℝ) + 80) + 2) * Real.exp (24 * k * (2 : ℝ) ^ ((m : ℝ) / 2)) *
            ‖dirichletPolyAt (genExpLen k β_K r A_step 1 K T ℓ)
              (shExpCoeff k β_K r A_step K T ℓ S (2 ^ (m + 1))) s‖ ^ 2 * 1 := by
          rw [Real.exp_add]; ring
      _ ≤ Real.exp (2 * k * ((m₀ : ℝ) + 80) + 2) * Real.exp (24 * k * (2 : ℝ) ^ ((m : ℝ) / 2)) *
            ‖dirichletPolyAt (genExpLen k β_K r A_step 1 K T ℓ)
              (shExpCoeff k β_K r A_step K T ℓ S (2 ^ (m + 1))) s‖ ^ 2 *
            (‖genQ β_K r lam K T ℓ m s‖ ^ (2 * sqSmallR m) /
              ((2 : ℝ) ^ (-(m : ℝ) / 10)) ^ (2 * sqSmallR m)) :=
          mul_le_mul_of_nonneg_left hrat (by positivity)
      _ = _ := by ring
  have hle_sum := Finset.single_le_sum
    (f := fun n : ℕ =>
      Real.exp (2 * k * ((m₀ : ℝ) + 80) + 2) * Real.exp (24 * k * (2 : ℝ) ^ ((n : ℝ) / 2)) *
        ‖dirichletPolyAt (genExpLen k β_K r A_step 1 K T ℓ * (2 ^ (2 * (n + 1))) ^ sqSmallR n)
          (dirichletConv (shExpCoeff k β_K r A_step K T ℓ S (2 ^ (n + 1)))
            (sqHomCoeff (sqShell x n) (sqSmallR n) (c_primeSq x δ))) s‖ ^ 2 /
        ((2 : ℝ) ^ (-(n : ℝ) / 10)) ^ (2 * sqSmallR n))
    (fun _ _ => by positivity) hm_in
  dsimp only [shSqMajorantAt]
  exact le_add_of_le_of_nonneg
    (le_add_of_nonneg_of_le (by positivity) (hsingle.trans hle_sum))
    (Finset.sum_nonneg fun _ _ => by positivity)

/-- **Master Unweighted 3-Branch Prime-Square Majorant (`sh_sq_majorant_pointwise`):**
For ANY excluded index set `S : Finset ℕ` and `ℓ ≤ K`, if every `i ≤ ℓ` with `i ∉ S` satisfies
`‖shGBlk ... i s‖ ≤ genA ... 1 K i`, then
`exp(2 k Re (∑_{i ≤ ℓ, i ∉ S} G_blk(i) + Q_{sq, x_ℓ})) ≤ shSqMajorantAt ... ℓ S s`. -/
theorem sh_sq_majorant_pointwise {k β_K r A_step M_w lam ε T : ℝ} {K ℓ : ℕ} {S : Finset ℕ}
    (hk : 0 < k) (hβ : 0 < β_K) (hβ1 : β_K ≤ 1) (hr1 : 1 < r) (hr2 : r ≤ 2)
    (hA1 : 1 ≤ A_step) (hMw1 : 1 ≤ M_w) (hlam : 0 < lam)
    (hβ_small : β_K ≤ (r - 1) ^ 2 / 4) (hT : 1000 ≤ T) (hL2 : 64 ≤ L_2 T)
    (hβ0_le : genBeta β_K r K 0 ≤ 1 / (L_2 T) ^ 2)
    (hx0 : 4 ≤ genCutoff β_K r K T 0) (hx0_sp : 2 * (L_2 T) ^ 2 ≤ genCutoff β_K r K T 0)
    (hsmall_sp : (2 * Real.log (2 * (L_2 T) ^ 2) / Real.log (genCutoff β_K r K T 0)) *
      (10 + 2 * Z_lam lam) ≤ 1)
    (hm0_le : ((2 ^ sqStart (3 * k) : ℕ) : ℝ) ≤ 2 * (L_2 T) ^ 2)
    (hMw : ∀ lam_eff u, lam ≤ lam_eff → 0 < u → u ≤ 1 → |w_lambda lam_eff u| ≤ M_w)
    (hℓ : ℓ ≤ K) (t : ℝ)
    (hgood : ∀ i ≤ ℓ, i ∉ S →
      ‖shGBlk β_K r K T i (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ≤ genA β_K r A_step 1 K i) :
    let s : ℂ := ((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I
    let G_S : ℂ := ∑ i ∈ Finset.range (ℓ + 1),
      ∑ p ∈ shBlockFilt β_K r K T S 0 i, shUnwCoeff p * (p : ℂ) ^ (-s)
    Real.exp (2 * k * (G_S + Q_sq_x (genCutoff β_K r K T ℓ)
        (shiftDelta T lam (genBeta β_K r K ℓ)) s).re) ≤
      shSqMajorantAt k β_K r A_step M_w lam ε K T ℓ S s := by
  intro s G_S
  set x := genCutoff β_K r K T ℓ
  set βℓ := genBeta β_K r K ℓ
  set δ := shiftDelta T lam βℓ
  set m₀ := sqStart (3 * k)
  set m_sp := Nat.log 2 ⌊(L_2 T) ^ 2⌋₊
  set m_max := sqMax x
  have hT1 : (1 : ℝ) ≤ T := by linarith
  have hβℓ_pos : 0 < βℓ := genBeta_pos hβ hr1 K ℓ
  have hx4 : 4 ≤ x := hx0.trans (genCutoff_mono hβ hr1 hT1 K (Nat.zero_le ℓ))
  have hx2 : 2 ≤ x := by linarith
  have hlogx0_pos : 0 < Real.log (genCutoff β_K r K T 0) := Real.log_pos (by linarith)
  have hlogx_ge : Real.log (genCutoff β_K r K T 0) ≤ Real.log x :=
    Real.log_le_log (by linarith) (genCutoff_mono hβ hr1 hT1 K (Nat.zero_le ℓ))
  have hsmall_m0 : (2 * Real.log ((2 ^ m₀ : ℕ) : ℝ) / Real.log x) * (10 + 2 * Z_lam lam) ≤ 1 := by
    have hK : 0 ≤ 10 + 2 * Z_lam lam := by linarith [Z_lam_nonneg hlam]
    have h1 : Real.log ((2 ^ m₀ : ℕ) : ℝ) ≤ Real.log (2 * (L_2 T) ^ 2) := Real.log_le_log (by positivity) hm0_le
    have h2 : 2 * Real.log ((2 ^ m₀ : ℕ) : ℝ) / Real.log x ≤
        2 * Real.log (2 * (L_2 T) ^ 2) / Real.log (genCutoff β_K r K T 0) :=
      div_le_div₀ (mul_nonneg zero_le_two (Real.log_nonneg (by nlinarith))) (by linarith) hlogx0_pos hlogx_ge
    exact (mul_le_mul_of_nonneg_right h2 hK).trans hsmall_sp
  have htiny := norm_Q_sq_tiny_le (m₀ := m₀) hT hlam hβℓ_pos hx2 hsmall_m0 t
  by_cases hgoodQ : ∀ m ∈ Finset.Icc m₀ m_max, ‖genQ β_K r lam K T ℓ m s‖ ≤ (2 : ℝ) ^ (-(m : ℝ) / 10)
  · have hQ_re : (Q_sq_x x δ s).re ≤ (m₀ : ℝ) + 80 := by
      refine (Complex.re_le_norm _).trans ?_
      rw [Q_sq_x_split_shells m₀ s]
      refine (norm_add_le _ _).trans ?_
      have htail : ‖∑ m ∈ Finset.Icc m₀ m_max, genQ β_K r lam K T ℓ m s‖ ≤ 16 :=
        ((norm_sum_le _ _).trans (Finset.sum_le_sum hgoodQ)).trans (sum_two_rpow_neg_tenth_le m₀ m_max)
      change ‖∑ p ∈ (primeSet (Real.sqrt x)).filter (fun p => p ≤ 2 ^ m₀), c_primeSq x δ p * ((p ^ 2 : ℕ) : ℂ) ^ (-s)‖ +
        ‖∑ m ∈ Finset.Icc m₀ m_max, genQ β_K r lam K T ℓ m s‖ ≤ _
      have htiny' : ‖∑ p ∈ (primeSet (Real.sqrt x)).filter (fun p => p ≤ 2 ^ m₀), c_primeSq x δ p * ((p ^ 2 : ℕ) : ℂ) ^ (-s)‖ ≤
          (m₀ : ℝ) + 64 := htiny
      linarith
    have hG_bd := exp_two_mul_shG_le_shExp hk hβ hr1 hr2 hA1 hβ_small hT hx0 hℓ s hgood
    have h1 : Real.exp (2 * k * (G_S + Q_sq_x x δ s).re) ≤
        Real.exp (2 * k * ((m₀ : ℝ) + 80) + 2) *
          ‖dirichletPolyAt (genExpLen k β_K r A_step 1 K T ℓ)
            (shExpCoeff k β_K r A_step K T ℓ S 0) s‖ ^ 2 := by
      rw [Complex.add_re, mul_add, Real.exp_add, Real.exp_add]
      calc Real.exp (2 * k * G_S.re) * Real.exp (2 * k * (Q_sq_x x δ s).re)
          ≤ (Real.exp 2 * ‖dirichletPolyAt (genExpLen k β_K r A_step 1 K T ℓ)
              (shExpCoeff k β_K r A_step K T ℓ S 0) s‖ ^ 2) * Real.exp (2 * k * ((m₀ : ℝ) + 80)) :=
            mul_le_mul hG_bd (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hQ_re (by positivity)))
              (Real.exp_pos _).le (by positivity)
        _ = _ := by ring
    dsimp only [shSqMajorantAt]
    exact le_add_of_le_of_nonneg (le_add_of_le_of_nonneg h1 (Finset.sum_nonneg fun _ _ => by positivity))
      (Finset.sum_nonneg fun _ _ => by positivity)
  · push Not at hgoodQ
    by_cases hlarge : ∃ m ∈ Finset.Icc (m_sp + 1) m_max, (2 : ℝ) ^ (-(m : ℝ) / 10) < ‖genQ β_K r lam K T ℓ m s‖
    · obtain ⟨m, hm_in, hm_fail⟩ := hlarge
      exact sh_sq_majorant_branch3 hk hβ hβ1 hr1 hr2 hA1 hMw1 hlam hβ_small hT hL2 hx0 hMw hℓ t hgood m hm_in hm_fail
    · push Not at hlarge
      exact sh_sq_majorant_branch2 hk hβ hr1 hr2 hA1 hlam hβ_small hT hL2 hβ0_le hx0 hx0_sp hsmall_sp hℓ t htiny hgood hgoodQ hlarge

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Non-vacuity witness: `shSqMajorantAt` is nonnegative everywhere for `k = 2, K = 0, S = ∅`. -/
example (T : ℝ) (s : ℂ) :
    0 ≤ shSqMajorantAt 2 (1 / 64) 2 10 10 (1 / 4) (1 / 16) 0 T 0 ∅ s := by
  unfold shSqMajorantAt
  exact add_nonneg (add_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => by positivity))
    (Finset.sum_nonneg fun _ _ => by positivity)

end MultiscaleBulk.ShavedHarper
