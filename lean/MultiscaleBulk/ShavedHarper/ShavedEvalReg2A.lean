/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import MultiscaleBulk.ShavedHarper.ShavedEvalReg2ModeII

/-!
# Shaved Unweighted-Partition Harper — Region-2A Evaluator (`ShavedEvalReg2A`)

100% pure-Mathlib (`Bucket B = 0`, zero `sorry`, zero custom axioms) Region-2A (`shGBlk j`)
evaluator via `sh_eval_reg2_modeI_le`, plus shared Chebyshev diagonal & geometric-sum helpers.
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

/-! ## 1. Shared Chebyshev Diagonal & Geometric-Sum Helpers -/

lemma blockHom_diag_div_le {P : Finset ℕ} {c : ℕ → ℂ} {q X : ℕ} {σsq B : ℝ}
    (hP : ∀ p ∈ P, Nat.Prime p) (hX : ∀ n, isSmoothOn P n → n.primeFactorsList.length ≤ q → n ≤ X)
    (hσ : ∑ p ∈ P, ‖c p‖ ^ 2 / (p : ℝ) ≤ σsq) (_hσ_nn : 0 ≤ σsq) (hB : 0 < B) :
    dirichletPolyDiag X (blockHomCoeff P q c) / B ^ (2 * q) ≤ ((q : ℝ) * σsq / B ^ 2) ^ q := by
  have h1 := dirichletPolyDiag_blockHom_le hP q X c hX
  have hfac : (Nat.factorial q : ℝ) ≤ (q : ℝ) ^ q := by exact_mod_cast Nat.factorial_le_pow q
  have hsum_nn : 0 ≤ ∑ p ∈ P, ‖c p‖ ^ 2 / (p : ℝ) := Finset.sum_nonneg fun _ _ => div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)
  have hdiag : dirichletPolyDiag X (blockHomCoeff P q c) ≤ ((q : ℝ) * σsq) ^ q := by
    rw [mul_pow]; exact h1.trans (mul_le_mul hfac (pow_le_pow_left₀ hsum_nn hσ q) (pow_nonneg hsum_nn q) (by positivity))
  have hpow : B ^ (2 * q) = (B ^ 2) ^ q := by rw [← pow_mul]
  rw [hpow]
  exact (div_le_div_of_nonneg_right hdiag (by positivity)).trans_eq (div_pow _ _ _).symm

lemma blockHom_sqrt_diag2_div_le {P : Finset ℕ} {c : ℕ → ℂ} {q X : ℕ} {σsq B : ℝ}
    (hP : ∀ p ∈ P, Nat.Prime p) (hX2 : ∀ n, isSmoothOn P n → n.primeFactorsList.length ≤ 2 * q → n ≤ X ^ 2)
    (hσ : ∑ p ∈ P, ‖c p‖ ^ 2 / (p : ℝ) ≤ σsq) (hσ_nn : 0 ≤ σsq) (hB : 0 < B) :
    Real.sqrt (dirichletPolyDiag (X ^ 2) (blockHomCoeff P (2 * q) c)) / B ^ (2 * q) ≤
      ((2 * (q : ℝ)) * σsq / B ^ 2) ^ q := by
  have h1 := dirichletPolyDiag_blockHom_le hP (2 * q) (X ^ 2) c hX2
  have hfac : (Nat.factorial (2 * q) : ℝ) ≤ ((2 * q : ℕ) : ℝ) ^ (2 * q) := by exact_mod_cast Nat.factorial_le_pow (2 * q)
  have hsum_nn : 0 ≤ ∑ p ∈ P, ‖c p‖ ^ 2 / (p : ℝ) := Finset.sum_nonneg fun _ _ => div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)
  have hdiag : dirichletPolyDiag (X ^ 2) (blockHomCoeff P (2 * q) c) ≤ (((2 * (q : ℝ)) * σsq) ^ q) ^ 2 := by
    rw [← pow_mul, mul_comm q 2, mul_pow]
    have hfac' : (Nat.factorial (2 * q) : ℝ) ≤ (2 * (q : ℝ)) ^ (2 * q) := by simpa [Nat.cast_mul, Nat.cast_ofNat] using hfac
    exact h1.trans (mul_le_mul hfac' (pow_le_pow_left₀ hsum_nn hσ (2 * q)) (pow_nonneg hsum_nn _) (by positivity))
  have hsq : Real.sqrt (dirichletPolyDiag (X ^ 2) (blockHomCoeff P (2 * q) c)) ≤ ((2 * (q : ℝ)) * σsq) ^ q :=
    (Real.sqrt_le_sqrt hdiag).trans_eq (Real.sqrt_sq (by positivity))
  have hpow : B ^ (2 * q) = (B ^ 2) ^ q := by rw [← pow_mul]
  rw [hpow]
  exact (div_le_div_of_nonneg_right hsq (by positivity)).trans_eq (div_pow _ _ _).symm

lemma sum_exp_neg4_div_beta_le {β_K r : ℝ} (hβ : 0 < β_K) (hr1 : 1 < r) (hr2 : r ≤ 2)
    (hβ_small : β_K ≤ (r - 1) ^ 2 / 4) (K : ℕ) :
    ∑ j ∈ Finset.Icc 1 K, Real.exp (-4 / genBeta β_K r K j) ≤ 2 := by
  calc ∑ j ∈ Finset.Icc 1 K, Real.exp (-4 / genBeta β_K r K j)
      ≤ ∑ j ∈ Finset.Icc 1 K, ((K - j + 1 : ℕ) : ℝ) * Real.exp (-4 / genBeta β_K r K j) :=
        Finset.sum_le_sum fun j _ => le_mul_of_one_le_left (Real.exp_pos _).le (by exact_mod_cast (by omega : 1 ≤ K - j + 1))
    _ ≤ 2 := gen_region2_geom_sum_le hβ hr1 hr2 hβ_small K

/-! ## 2. Region-2A Evaluator (`sh_eval_reg2A_le`, Unweighted `shGBlk j`) -/

/-- Per-block Region-2A exponential decay helper. -/
private lemma sh_reg2A_dec {k C₂_grid β_K r A_step ε T : ℝ} {K j : ℕ}
    (hk : 1 < k) (hC2 : 100 ≤ C₂_grid) (hβ : 0 < β_K)
    (hr1 : 1 < r) (hr2 : r ≤ 2) (hr_eq : r - 1 = 1 / (2 * k * C₂_grid))
    (hA_ge : 2 * Real.sqrt (r - 1) * Real.exp (k * C₂_grid + 20) ≤ A_step)
    (hε_eq : ε = 1 / (4 * k * C₂_grid)) (hβ_hi : β_K ≤ ε / 16)
    (hT : 1000 ≤ T) (hx0 : Real.exp 4 ≤ genCutoff β_K r K T 0)
    (hlog_x0 : 32 / Real.log (genCutoff β_K r K T 0) ≤ r - 1)
    (hj1 : 1 ≤ j) (hjK : j ≤ K) :
    let βj := genBeta β_K r K j
    let βp := genBeta β_K r K (j - 1)
    let q := genM β_K r ε K j
    let Xf := ⌊genCutoff β_K r K T j⌋₊ ^ q
    Real.exp (2 * k * C₂_grid / βp + 1 / (50 * βp)) *
      (dirichletPolyDiag Xf (blockHomCoeff (genBlock β_K r K T j) q shUnwCoeff) /
        (genA β_K r A_step 1 K j) ^ (2 * q)) ≤ Real.exp (-4 / βj) := by
  intro βj βp q Xf
  have hε4 : ε ≤ 1 / 4 := by rw [hε_eq, div_le_iff₀ (by positivity)]; nlinarith
  have h80ε : 80 * ε ≤ 1 := by
    rw [hε_eq, show 80 * (1 / (4 * k * C₂_grid)) = 20 / (k * C₂_grid) by ring, div_le_one (by positivity)]; nlinarith
  have hx0_4 : 4 ≤ genCutoff β_K r K T 0 := (by linarith [Real.add_one_le_exp (4 : ℝ)] : (4 : ℝ) ≤ Real.exp 4).trans hx0
  have hβj : 0 < βj := genBeta_pos hβ hr1 K j
  have hβj_le : βj ≤ β_K := genBeta_le_top hβ hr1 K j
  have hβp : 0 < βp := genBeta_pos hβ hr1 K (j - 1)
  have hβp_eq : βj = βp * r := by
    have h1 := genBeta_succ (β_K := β_K) hr1 (by omega : j - 1 < K)
    rw [Nat.sub_add_cancel hj1] at h1; dsimp only [βj, βp]; linarith
  have hA_pos : 0 < A_step := lt_of_lt_of_le (by positivity) hA_ge
  have hAj_eq : genA β_K r A_step 1 K j = A_step * βj ^ (-(1 / 2 : ℝ)) := by
    cases j with | zero => omega | succ _ => rfl
  have hAj_pos : 0 < genA β_K r A_step 1 K j := by rw [hAj_eq]; positivity
  have hq_hi : (q : ℝ) ≤ (1 - ε) / βj := Nat.floor_le (div_nonneg (by linarith) hβj.le)
  have hq_lo : (1 - 2 * ε) / βj ≤ (q : ℝ) := by
    have h1 : (1 - ε) / βj - 1 ≤ (q : ℝ) := (Nat.sub_one_lt_floor _).le
    have h2 : 1 ≤ ε / βj := (one_le_div hβj).mpr (by linarith [hβj_le.trans hβ_hi])
    have h3 : (1 - 2 * ε) / βj = (1 - ε) / βj - ε / βj := by ring
    linarith
  have hvar := shGBlk_step_diag_le hβ hr1 hT hx0 hlog_x0 hj1 hjK
  have hbd := blockHom_diag_div_le (genBlock_prime β_K r K T j)
    (genBlock_smooth_trunc hβ hr1 hT K hx0_4 (fun _ => q) j) hvar (by linarith) hAj_pos
  have hbase_le : (q : ℝ) * (2 * (r - 1)) / (genA β_K r A_step 1 K j) ^ 2 ≤ Real.exp (-(2 * k * C₂_grid + 40)) := by
    have hAj_sq : (genA β_K r A_step 1 K j) ^ 2 = A_step ^ 2 / βj := by
      rw [hAj_eq, mul_pow, Real.rpow_neg hβj.le, inv_pow, ← Real.sqrt_eq_rpow, Real.sq_sqrt hβj.le, div_eq_mul_inv]
    have hA2_ge : 4 * (r - 1) * Real.exp (2 * k * C₂_grid + 40) ≤ A_step ^ 2 := by
      have h1 := pow_le_pow_left₀ (by positivity) hA_ge 2
      rw [mul_pow, mul_pow, Real.sq_sqrt (by linarith), ← Real.exp_nat_mul] at h1
      have : ((2 : ℕ) : ℝ) * (k * C₂_grid + 20) = 2 * k * C₂_grid + 40 := by push_cast; ring
      rw [this] at h1; linarith
    have hqβ : (q : ℝ) * βj ≤ 1 := by have := (le_div_iff₀ hβj).mp hq_hi; linarith
    rw [hAj_sq, div_div_eq_mul_div, Real.exp_neg, ← one_div, div_le_div_iff₀ (by positivity) (Real.exp_pos _)]
    calc (q : ℝ) * (2 * (r - 1)) * βj * Real.exp (2 * k * C₂_grid + 40)
        = ((q : ℝ) * βj) * (2 * (r - 1) * Real.exp (2 * k * C₂_grid + 40)) := by ring
      _ ≤ 1 * (2 * (r - 1) * Real.exp (2 * k * C₂_grid + 40)) := mul_le_mul_of_nonneg_right hqβ (by positivity)
      _ ≤ 1 * A_step ^ 2 := by
        have hpos : 0 ≤ (r - 1) * Real.exp (2 * k * C₂_grid + 40) := mul_nonneg (by linarith) (Real.exp_pos _).le
        linarith
  have hpow_le : ((q : ℝ) * (2 * (r - 1)) / (genA β_K r A_step 1 K j) ^ 2) ^ q ≤
      Real.exp (-(2 * k * C₂_grid + 38) / βj) := by
    calc _ ≤ (Real.exp (-(2 * k * C₂_grid + 40))) ^ q := pow_le_pow_left₀ (by positivity) hbase_le q
      _ = Real.exp ((q : ℝ) * -(2 * k * C₂_grid + 40)) := (Real.exp_nat_mul _ q).symm
      _ ≤ Real.exp (-(2 * k * C₂_grid + 38) / βj) := Real.exp_le_exp.mpr (by
          have h1 := mul_le_mul_of_nonneg_right hq_lo (by positivity : 0 ≤ 2 * k * C₂_grid + 40)
          have h2ε : 2 * ε * (2 * k * C₂_grid) = 1 := by
            rw [hε_eq]; field_simp [(show k ≠ 0 by linarith), (show C₂_grid ≠ 0 by linarith)]; ring
          have hnum : (2 * k * C₂_grid + 38) / βj ≤ (1 - 2 * ε) / βj * (2 * k * C₂_grid + 40) := by
            rw [div_mul_eq_mul_div]
            refine div_le_div_of_nonneg_right ?_ hβj.le
            have hexp : (1 - 2 * ε) * (2 * k * C₂_grid + 40) =
                (2 * k * C₂_grid + 40) - (2 * ε * (2 * k * C₂_grid)) - 80 * ε := by ring
            linarith
          rw [neg_div, mul_neg, neg_le_neg_iff]; linarith)
  have hpre_le : 2 * k * C₂_grid / βp + 1 / (50 * βp) ≤ (2 * k * C₂_grid + 2) / βj := by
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
  calc Real.exp (2 * k * C₂_grid / βp + 1 / (50 * βp)) *
        (dirichletPolyDiag Xf (blockHomCoeff (genBlock β_K r K T j) q shUnwCoeff) /
          (genA β_K r A_step 1 K j) ^ (2 * q))
      ≤ Real.exp ((2 * k * C₂_grid + 2) / βj) * Real.exp (-(2 * k * C₂_grid + 38) / βj) :=
        mul_le_mul (Real.exp_le_exp.mpr hpre_le) (hbd.trans hpow_le)
          (div_nonneg (dirichletPolyDiag_nonneg _ _) (by positivity)) (Real.exp_pos _).le
    _ = Real.exp (((2 * k * C₂_grid + 2) / βj) + (-(2 * k * C₂_grid + 38) / βj)) := (Real.exp_add _ _).symm
    _ ≤ Real.exp (-4 / βj) := Real.exp_le_exp.mpr (by rw [← add_div]; refine div_le_div_of_nonneg_right ?_ hβj.le; linarith)

/-- **Region-2A Evaluator (`sh_eval_reg2A_le`):**
Evaluates the sum over `j ∈ Icc 1 K` of the unweighted block-`j` failure branch via `sh_eval_reg2_modeI_le`. -/
theorem sh_eval_reg2A_le
    {C_bfm k C₂_grid C_const β_K r A_step M_w lam ε T : ℝ} {K : ℕ}
    (hCbfm : 0 < C_bfm) (hk : 1 < k) (hC2 : 100 ≤ C₂_grid) (hβ : 0 < β_K) (hβ64 : β_K ≤ 1 / 64)
    (hr1 : 1 < r) (hr2 : r ≤ 2) (hr_eq : r - 1 = 1 / (2 * k * C₂_grid))
    (hA1 : 1 ≤ A_step) (hA_ge : 2 * Real.sqrt (r - 1) * Real.exp (k * C₂_grid + 20) ≤ A_step)
    (hMw1 : 1 ≤ M_w) (hlam : 0 < lam) (hε0 : 0 < ε) (hε_eq : ε = 1 / (4 * k * C₂_grid))
    (hβ_hi : β_K ≤ ε / 16) (hβ_small : β_K ≤ (r - 1) ^ 2 / 4)
    (hT : 1000 ≤ T) (hL2_big : max 1024 ((41 * (k ^ 2 + k + 10) * M_w ^ 3) ^ 5) ≤ L_2 T)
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
      (∑ j ∈ Finset.Icc 1 K,
        Real.exp (2 * k * (C₂_grid / genBeta β_K r K (j - 1) + C_const) + 1 / (50 * genBeta β_K r K (j - 1))) *
          shSqMajorantAt k β_K r A_step M_w lam ε K T (j - 1) ∅ ρ *
          (‖shGBlk β_K r K T j ρ‖ / genA β_K r A_step 1 K j) ^ (2 * genM β_K r ε K j)) ≤
      8 * C_bfm * C_k * Real.exp (2 * k * C_const) * T * L_T T *
        Real.exp (k ^ 2 * (Real.log (Real.log (T ^ β_K)) + 64)) := by
  intro C_k
  have hT1 : (1 : ℝ) ≤ T := by linarith
  have hTpos : 0 < T := by linarith
  have hε4 : ε ≤ 1 / 4 := by rw [hε_eq, div_le_iff₀ (by positivity)]; nlinarith
  have h80ε : 80 * ε ≤ 1 := by rw [hε_eq, show 80 * (1 / (4 * k * C₂_grid)) = 20 / (k * C₂_grid) by ring, div_le_one (by positivity)]; nlinarith
  have hx0_4 : 4 ≤ genCutoff β_K r K T 0 := (by linarith [Real.add_one_le_exp (4 : ℝ)] : (4 : ℝ) ≤ Real.exp 4).trans hx0
  have hswap : ∑ ρ ∈ zerosFinset T, (Zeta23.zeroMult ρ : ℝ) *
        (∑ j ∈ Finset.Icc 1 K,
          Real.exp (2 * k * (C₂_grid / genBeta β_K r K (j - 1) + C_const) + 1 / (50 * genBeta β_K r K (j - 1))) *
            shSqMajorantAt k β_K r A_step M_w lam ε K T (j - 1) ∅ ρ *
            (‖shGBlk β_K r K T j ρ‖ / genA β_K r A_step 1 K j) ^ (2 * genM β_K r ε K j)) =
      Real.exp (2 * k * C_const) *
        ∑ j ∈ Finset.Icc 1 K,
          Real.exp (2 * k * C₂_grid / genBeta β_K r K (j - 1) + 1 / (50 * genBeta β_K r K (j - 1))) *
            ∑ ρ ∈ zerosFinset T, (Zeta23.zeroMult ρ : ℝ) *
              (shSqMajorantAt k β_K r A_step M_w lam ε K T (j - 1) ∅ ρ *
                (‖shGBlk β_K r K T j ρ‖ / genA β_K r A_step 1 K j) ^ (2 * genM β_K r ε K j)) := by
    simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun ρ _ => ?_
    rw [show 2 * k * (C₂_grid / genBeta β_K r K (j - 1) + C_const) + 1 / (50 * genBeta β_K r K (j - 1)) =
        2 * k * C_const + (2 * k * C₂_grid / genBeta β_K r K (j - 1) + 1 / (50 * genBeta β_K r K (j - 1))) by ring,
      Real.exp_add]; ring
  rw [hswap]
  have hterm : ∀ j ∈ Finset.Icc 1 K,
      Real.exp (2 * k * C₂_grid / genBeta β_K r K (j - 1) + 1 / (50 * genBeta β_K r K (j - 1))) *
        ∑ ρ ∈ zerosFinset T, (Zeta23.zeroMult ρ : ℝ) *
          (shSqMajorantAt k β_K r A_step M_w lam ε K T (j - 1) ∅ ρ *
            (‖shGBlk β_K r K T j ρ‖ / genA β_K r A_step 1 K j) ^ (2 * genM β_K r ε K j)) ≤
      4 * C_bfm * C_k * T * L_T T * Real.exp (k ^ 2 * (Real.log (Real.log (T ^ β_K)) + 64)) *
        Real.exp (-4 / genBeta β_K r K j) := by
    intro j hj
    obtain ⟨hj1, hjK⟩ := Finset.mem_Icc.mp hj
    set βj := genBeta β_K r K j
    set βp := genBeta β_K r K (j - 1)
    set q := genM β_K r ε K j
    set Xf := ⌊genCutoff β_K r K T j⌋₊ ^ q
    have hβj : 0 < βj := genBeta_pos hβ hr1 K j
    have hβj_le : βj ≤ β_K := genBeta_le_top hβ hr1 K j
    have hβp : 0 < βp := genBeta_pos hβ hr1 K (j - 1)
    have hβp_eq : βj = βp * r := by
      have h1 := genBeta_succ (β_K := β_K) hr1 (by omega : j - 1 < K)
      rw [Nat.sub_add_cancel hj1] at h1
      dsimp only [βj, βp]; linarith
    have hAj_eq : genA β_K r A_step 1 K j = A_step * βj ^ (-(1 / 2 : ℝ)) := by
      cases j with | zero => omega | succ _ => rfl
    have hAj_pos : 0 < genA β_K r A_step 1 K j := by rw [hAj_eq]; positivity
    have hq_hi : (q : ℝ) ≤ (1 - ε) / βj := Nat.floor_le (div_nonneg (by linarith) hβj.le)
    have hq_lo : (1 - 2 * ε) / βj ≤ (q : ℝ) := by
      have h1 : (1 - ε) / βj - 1 ≤ (q : ℝ) := (Nat.sub_one_lt_floor _).le
      have h2 : 1 ≤ ε / βj := (one_le_div hβj).mpr (by linarith [hβj_le.trans hβ_hi])
      have h3 : (1 - 2 * ε) / βj = (1 - ε) / βj - ε / βj := by ring
      linarith
    have hP_pr : ∀ p ∈ genBlock β_K r K T j, Nat.Prime p ∧ (p : ℝ) ≤ T ^ β_K := fun p hp =>
      ⟨genBlock_prime β_K r K T j p hp,
        (by exact_mod_cast genBlock_le_cutoff β_K r K T j p hp : (p : ℝ) ≤ (⌊genCutoff β_K r K T j⌋₊ : ℝ)).trans
          ((Nat.floor_le (Real.rpow_nonneg hTpos.le _)).trans (Real.rpow_le_rpow_of_exponent_le hT1 hβj_le))⟩
    have hP_djE : Disjoint ((Finset.range (j - 1 + 1)).biUnion (shBlockFilt β_K r K T ∅ 0)) (genBlock β_K r K T j) := by
      rw [Finset.disjoint_biUnion_left]; intro i hi
      exact (genBlock_disjoint hβ hr1 hT1 K i j (by have := Finset.mem_range.mp hi; omega)).mono_left
        (shBlockFilt_subset _ _ _ _ _ _ _)
    have hP_djSq : ∀ m, Disjoint (sqShell (genCutoff β_K r K T (j - 1)) m) (genBlock β_K r K T j) := fun m => by
      rw [Finset.disjoint_left]; intro p hp1 hp2
      have hle_sq : p ≤ ⌊Real.sqrt (genCutoff β_K r K T (j - 1))⌋₊ :=
        (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp1).1).2.trans (min_le_right _ _)
      have hxp : 1 ≤ genCutoff β_K r K T (j - 1) := by
        have := hx0_4.trans (genCutoff_mono hβ hr1 hT1 K (Nat.zero_le (j - 1))); linarith
      have hsr_le : Real.sqrt (genCutoff β_K r K T (j - 1)) ≤ genCutoff β_K r K T (j - 1) := by
        rw [Real.sqrt_le_left (by linarith)]; nlinarith
      have hgt : ⌊genCutoff β_K r K T (j - 1)⌋₊ < p := by
        obtain ⟨j', hj'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
        subst hj'; simpa [genBlock] using (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp2).1).1
      have hfl : ⌊Real.sqrt (genCutoff β_K r K T (j - 1))⌋₊ ≤ ⌊genCutoff β_K r K T (j - 1)⌋₊ := Nat.floor_mono hsr_le
      omega
    have hXf1 : 1 ≤ Xf := Nat.one_le_pow q _ (Nat.le_floor (by
      have := hx0_4.trans (genCutoff_mono hβ hr1 hT1 K (Nat.zero_le j)); norm_num; linarith))
    have hXf_le : (Xf : ℝ) ≤ T ^ (1 - ε) := by
      calc (Xf : ℝ) = (⌊genCutoff β_K r K T j⌋₊ : ℝ) ^ q := Nat.cast_pow _ _
        _ ≤ (genCutoff β_K r K T j) ^ q := pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le (Real.rpow_nonneg hTpos.le _)) q
        _ = T ^ (βj * (q : ℝ)) := by unfold genCutoff; rw [← Real.rpow_natCast, ← Real.rpow_mul hTpos.le]
        _ ≤ T ^ (1 - ε) := Real.rpow_le_rpow_of_exponent_le hT1 (by rw [mul_comm]; exact (le_div_iff₀ hβj).mp hq_hi)
    have hdec_2A := sh_reg2A_dec hk hC2 hβ hr1 hr2 hr_eq hA_ge hε_eq hβ_hi hT hx0 hlog_x0 hj1 hjK
    dsimp only at hdec_2A
    have hev := sh_eval_reg2_modeI_le (ℓ := j - 1) (S := ∅) (P_fail := genBlock β_K r K T j)
      (c_fail := shUnwCoeff) (q_fail := q) (X_fail := Xf) (B_fail := genA β_K r A_step 1 K j)
      (E_pre := Real.exp (2 * k * C₂_grid / βp + 1 / (50 * βp))) (δ_dec := Real.exp (-4 / βj))
      hCbfm (by linarith) hβ (by linarith) hr1 hMw1 hlam hε0 hε4 hβ_hi hT hL2_big hx0_4 hsmall_sp
      (hElen_k (j - 1) (by omega)) (hElen_2k (j - 1) (by omega)) hSmallLen hlogT_big hXlen_T hkeff_2k hMw
      hP_pr hP_djE hP_djSq hXf1 hXf_le (genBlock_smooth_trunc hβ hr1 hT K hx0_4 (fun _ => q) j)
      hAj_pos (Real.exp_pos _).le hdec_2A hBFM hHom
    have hll_le : Real.log (Real.log (genCutoff β_K r K T (j - 1))) ≤ Real.log (Real.log (T ^ β_K)) :=
      Real.log_le_log (Real.log_pos (by linarith [hx0_4.trans (genCutoff_mono hβ hr1 hT1 K (Nat.zero_le (j - 1)))]))
        (Real.log_le_log (by linarith [hx0_4.trans (genCutoff_mono hβ hr1 hT1 K (Nat.zero_le (j - 1)))])
          (Real.rpow_le_rpow_of_exponent_le hT1 (genBeta_le_top hβ hr1 K (j - 1))))
    have hEd_le : Real.exp (k ^ 2 * (Real.log (Real.log (genCutoff β_K r K T (j - 1))) + 64)) ≤
        Real.exp (k ^ 2 * (Real.log (Real.log (T ^ β_K)) + 64)) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg k))
    have hLT_nn : 0 ≤ L_T T := (L_T_pos (by linarith [Real.pi_lt_four])).le
    exact hev.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hEd_le (by positivity)) (Real.exp_pos _).le)
  have hLT_nn : 0 ≤ L_T T := (L_T_pos (by linarith [Real.pi_lt_four])).le
  calc Real.exp (2 * k * C_const) * ∑ j ∈ Finset.Icc 1 K, _
      ≤ Real.exp (2 * k * C_const) * ∑ j ∈ Finset.Icc 1 K,
          (4 * C_bfm * C_k * T * L_T T * Real.exp (k ^ 2 * (Real.log (Real.log (T ^ β_K)) + 64)) *
            Real.exp (-4 / genBeta β_K r K j)) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm) (Real.exp_pos _).le
    _ = (4 * C_bfm * C_k * Real.exp (2 * k * C_const) * T * L_T T *
          Real.exp (k ^ 2 * (Real.log (Real.log (T ^ β_K)) + 64))) *
        ∑ j ∈ Finset.Icc 1 K, Real.exp (-4 / genBeta β_K r K j) := by rw [← Finset.mul_sum]; ring
    _ ≤ (4 * C_bfm * C_k * Real.exp (2 * k * C_const) * T * L_T T *
          Real.exp (k ^ 2 * (Real.log (Real.log (T ^ β_K)) + 64))) * 2 :=
        mul_le_mul_of_nonneg_left (sum_exp_neg4_div_beta_le hβ hr1 hr2 hβ_small K) (by positivity)
    _ = _ := by ring

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Non-vacuity witness: `sum_exp_neg4_div_beta_le` at concrete `β_K = 1/16, r = 2, K = 3`. -/
example : ∑ j ∈ Finset.Icc 1 3, Real.exp (-4 / genBeta (1 / 16) 2 3 j) ≤ 2 :=
  sum_exp_neg4_div_beta_le (by norm_num) (by norm_num) (by norm_num) (by norm_num) 3

end MultiscaleBulk.ShavedHarper
