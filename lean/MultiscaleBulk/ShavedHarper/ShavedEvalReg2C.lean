/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import MultiscaleBulk.ShavedHarper.ShavedEvalReg2CLow

/-!
# Shaved Unweighted-Partition Harper — Region-2C-B0 Evaluator (`ShavedEvalReg2C`)

100% pure-Mathlib (`Bucket B = 0`, zero `sorry`, zero custom axioms) Mode-II evaluator for
Region 2C-B0 (`shB0LargeSet`), proving exact `β_j^2 / β_j^2` cancellation via
`sh_eval_reg2_modeII_le`, and re-exporting `ShavedEvalReg2CLow`.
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

/-! ## 1. Block-`0` Peeling-Cost & Decay Helpers -/

private lemma shPeelCost_b0_le {k β_K r A_step : ℝ} {K ℓ : ℕ}
    (hk : 1 < k) (hβ : 0 < β_K) (hβ1 : β_K ≤ 1) (hr1 : 1 < r) :
    shPeelCost k β_K r A_step K ℓ {0} ≤ 4 * k / genBeta β_K r K 0 := by
  have hβ0 : 0 < genBeta β_K r K 0 := genBeta_pos hβ hr1 K 0
  have hβ0_le1 : genBeta β_K r K 0 ≤ 1 := (genBeta_le_top hβ hr1 K 0).trans hβ1
  have hfilt : (Finset.range (ℓ + 1)).filter (· ∈ ({0} : Finset ℕ)) = {0} := by
    ext i; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
    exact ⟨fun h => h.2, fun h => ⟨by omega, h⟩⟩
  unfold shPeelCost; rw [hfilt, Finset.sum_singleton]; dsimp only [genA]
  have hpow : (genBeta β_K r K 0) ^ (-(3 / 4 : ℝ)) ≤ 1 / genBeta β_K r K 0 := by
    rw [one_div, ← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_ge hβ0 hβ0_le1 (by norm_num)
  calc 2 * k * (2 * 1 * (genBeta β_K r K 0) ^ (-(3 / 4 : ℝ)))
      = 4 * k * (genBeta β_K r K 0) ^ (-(3 / 4 : ℝ)) := by ring
    _ ≤ 4 * k * (1 / genBeta β_K r K 0) := mul_le_mul_of_nonneg_left hpow (by positivity)
    _ = 4 * k / genBeta β_K r K 0 := by ring

private lemma sh_reg2C_b0_decay_le {k C₂_grid β_K r A_step lam ε T : ℝ} {K j q Xf : ℕ}
    (hk : 1 < k) (hC2 : 100 ≤ C₂_grid) (hβ : 0 < β_K) (hβ64 : β_K ≤ 1 / 64)
    (hr1 : 1 < r) (_hε0 : 0 < ε) (hε4 : ε ≤ 1 / 4) (hβ_hi : β_K ≤ ε / 16)
    (hL2 : 1024 ≤ L_2 T)
    (hB0_small : 24000000 * k ^ 2 * C₂_grid ^ 2 * genBeta β_K r K 0 * L_2 T ≤ Real.exp (-(96 * k * C₂_grid + 64)))
    (hq_eq : q = shB0Q β_K r ε K)
    (hP_pr : ∀ p ∈ shB0LargeSet β_K r K T, Nat.Prime p)
    (hXf_tr : ∀ n, isSmoothOn (shB0LargeSet β_K r K T) n → n.primeFactorsList.length ≤ q → n ≤ Xf)
    (hXf2_tr : ∀ n, isSmoothOn (shB0LargeSet β_K r K T) n → n.primeFactorsList.length ≤ 2 * q → n ≤ Xf ^ 2)
    (hvar : ∑ p ∈ shB0LargeSet β_K r K T,
        ‖shDiffCoeff (genCutoff β_K r K T j) (shiftDelta T lam (genBeta β_K r K j)) p‖ ^ 2 / (p : ℝ) ≤
      600 * C₂_grid ^ 2 * (genBeta β_K r K 0 / genBeta β_K r K j) ^ 2 * L_2 T) :
    let βj := genBeta β_K r K j
    let βp := genBeta β_K r K (j - 1)
    let E_pre := Real.exp (2 * k * C₂_grid / βp + 1 / (50 * βp) + shPeelCost k β_K r A_step K (j - 1) {0})
    E_pre * (dirichletPolyDiag Xf (blockHomCoeff (shB0LargeSet β_K r K T) q
        (shDiffCoeff (genCutoff β_K r K T j) (shiftDelta T lam βj))) / (shB0B k β_K r K j) ^ (2 * q)) ≤
      Real.exp (-4 / βj) ∧
    E_pre * (Real.sqrt (dirichletPolyDiag (Xf ^ 2) (blockHomCoeff (shB0LargeSet β_K r K T) (2 * q)
        (shDiffCoeff (genCutoff β_K r K T j) (shiftDelta T lam βj)))) / (shB0B k β_K r K j) ^ (2 * q)) ≤
      Real.exp (-4 / βj) := by
  intro βj βp E_pre
  set β0 := genBeta β_K r K 0
  have hβ0 : 0 < β0 := genBeta_pos hβ hr1 K 0
  have hβ0_le : β0 ≤ β_K := genBeta_le_top hβ hr1 K 0
  have hβj : 0 < βj := genBeta_pos hβ hr1 K j
  have hβp : 0 < βp := genBeta_pos hβ hr1 K (j - 1)
  have hβ0_le_βp : β0 ≤ βp := genBeta_mono hβ hr1 K (Nat.zero_le (j - 1))
  have hβ0_le_βj : β0 ≤ βj := genBeta_mono hβ hr1 K (Nat.zero_le j)
  have hq_hi : (q : ℝ) ≤ (1 - ε) / (2 * β0) := by
    rw [hq_eq]; exact Nat.floor_le (div_nonneg (by linarith) (by positivity))
  have hq_lo : 1 / (4 * β0) ≤ (q : ℝ) := by
    have h1 : (1 - ε) / (2 * β0) - 1 ≤ (q : ℝ) := by rw [hq_eq]; exact (Nat.sub_one_lt_floor _).le
    have h2 : 1 ≤ ε / (2 * β0) := (one_le_div (by positivity)).mpr (by linarith [hβ0_le.trans hβ_hi])
    have h3 : (1 - 2 * ε) / (2 * β0) = (1 - ε) / (2 * β0) - ε / (2 * β0) := by ring
    have h4 : 1 / (4 * β0) ≤ (1 - 2 * ε) / (2 * β0) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have := mul_le_mul_of_nonneg_left (show (1 / 2 : ℝ) ≤ 1 - 2 * ε by linarith) hβ0.le
      linarith
    linarith
  have hB_pos : 0 < shB0B k β_K r K j := by unfold shB0B; positivity
  have hbase2_le : (2 * (q : ℝ)) * (600 * C₂_grid ^ 2 * (β0 / βj) ^ 2 * L_2 T) / (shB0B k β_K r K j) ^ 2 ≤
      Real.exp (-(96 * k * C₂_grid + 64)) := by
    have h2qβ : (2 * (q : ℝ)) * β0 ≤ 1 := by have := (le_div_iff₀ (by positivity)).mp hq_hi; linarith
    unfold shB0B
    have hrew : 2 * (q : ℝ) * (600 * C₂_grid ^ 2 * (β0 / βj) ^ 2 * L_2 T) / (1 / (200 * k * βj)) ^ 2 =
        ((2 * (q : ℝ)) * β0) * (24000000 * k ^ 2 * C₂_grid ^ 2 * β0 * L_2 T) := by
      field_simp [hβj.ne', hβ0.ne', (show k ≠ 0 by linarith)]; ring
    rw [hrew]
    calc ((2 * (q : ℝ)) * β0) * (24000000 * k ^ 2 * C₂_grid ^ 2 * β0 * L_2 T)
        ≤ 1 * (24000000 * k ^ 2 * C₂_grid ^ 2 * β0 * L_2 T) := mul_le_mul_of_nonneg_right h2qβ (by positivity)
      _ = 24000000 * k ^ 2 * C₂_grid ^ 2 * β0 * L_2 T := one_mul _
      _ ≤ Real.exp (-(96 * k * C₂_grid + 64)) := hB0_small
  have hbase1_le : (q : ℝ) * (600 * C₂_grid ^ 2 * (β0 / βj) ^ 2 * L_2 T) / (shB0B k β_K r K j) ^ 2 ≤
      Real.exp (-(96 * k * C₂_grid + 64)) :=
    le_trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith [Nat.cast_nonneg (α := ℝ) q]) (by positivity)) (sq_nonneg _)) hbase2_le
  have hpow_exp : (Real.exp (-(96 * k * C₂_grid + 64))) ^ q ≤ Real.exp (-(24 * k * C₂_grid + 16) / β0) := by
    rw [← Real.exp_nat_mul]; refine Real.exp_le_exp.mpr ?_
    have h1 := mul_le_mul_of_nonneg_right hq_lo (by positivity : 0 ≤ 96 * k * C₂_grid + 64)
    have h2 : 1 / (4 * β0) * (96 * k * C₂_grid + 64) = (24 * k * C₂_grid + 16) / β0 := by ring
    rw [neg_div, mul_neg, neg_le_neg_iff]; linarith
  have hpre_le : 2 * k * C₂_grid / βp + 1 / (50 * βp) + shPeelCost k β_K r A_step K (j - 1) {0} ≤
      (6 * k * C₂_grid + 1) / β0 := by
    have h1 : 2 * k * C₂_grid / βp ≤ 2 * k * C₂_grid / β0 := div_le_div_of_nonneg_left (by positivity) hβ0 hβ0_le_βp
    have h2 : 1 / (50 * βp) ≤ 1 / β0 := by rw [div_le_div_iff₀ (by positivity) hβ0]; linarith
    have h3 : shPeelCost k β_K r A_step K (j - 1) {0} ≤ 4 * k * C₂_grid / β0 :=
      (shPeelCost_b0_le (A_step := A_step) (ℓ := j - 1) hk hβ (by linarith) hr1).trans
        (div_le_div_of_nonneg_right (by
          have := mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ C₂_grid by linarith) (show 0 ≤ 4 * k by positivity)
          linarith) hβ0.le)
    have h4 : 2 * k * C₂_grid / β0 + 1 / β0 + 4 * k * C₂_grid / β0 = (6 * k * C₂_grid + 1) / β0 := by ring
    linarith
  have hnet : E_pre * Real.exp (-(24 * k * C₂_grid + 16) / β0) ≤ Real.exp (-4 / βj) := by
    dsimp only [E_pre]; rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
    have h1 : (6 * k * C₂_grid + 1) / β0 + -(24 * k * C₂_grid + 16) / β0 ≤ -4 / β0 := by
      rw [← add_div]; refine div_le_div_of_nonneg_right ?_ hβ0.le
      have : 0 ≤ k * C₂_grid := by positivity
      linarith
    have h2 : -4 / β0 ≤ -4 / βj := by
      rw [neg_div, neg_div, neg_le_neg_iff]; exact div_le_div_of_nonneg_left (by norm_num) hβ0 hβ0_le_βj
    linarith
  refine ⟨?_, ?_⟩
  · exact (mul_le_mul_of_nonneg_left ((blockHom_diag_div_le hP_pr hXf_tr hvar (by positivity) hB_pos).trans
      ((pow_le_pow_left₀ (by positivity) hbase1_le q).trans hpow_exp)) (Real.exp_pos _).le).trans hnet
  · exact (mul_le_mul_of_nonneg_left ((blockHom_sqrt_diag2_div_le hP_pr hXf2_tr hvar (by positivity) hB_pos).trans
      ((pow_le_pow_left₀ (by positivity) hbase2_le q).trans hpow_exp)) (Real.exp_pos _).le).trans hnet

/-! ## 2. Region-2C-B0 Evaluator (`sh_eval_reg2C_b0_le`, Block-`0` Large Primes `shB0LargeSet`) -/

/-- **Region-2C-B0 Evaluator (`sh_eval_reg2C_b0_le`):**
Evaluates the sum over `j ∈ Icc 1 K` of the `shB0LargeSet` failure branch via `sh_eval_reg2_modeII_le`,
where `β_j^2` cancels identically against `shB0B k β_K r K j = 1 / (200 k β_j)`. -/
theorem sh_eval_reg2C_b0_le
    {C_bfm k C₂_grid C_const β_K r A_step M_w lam ε T : ℝ} {K : ℕ}
    (hCbfm : 0 < C_bfm) (hk : 1 < k) (hC2 : 100 ≤ C₂_grid) (hβ : 0 < β_K) (hβ64 : β_K ≤ 1 / 64)
    (hr1 : 1 < r) (hr2 : r ≤ 2) (hMw1 : 1 ≤ M_w) (hlam0 : 0 < lam) (hlam4 : lam ≤ 1 / 4) (hZ : Z_lam lam ≤ C₂_grid)
    (hε0 : 0 < ε) (hε4 : ε ≤ 1 / 4) (hβ_hi : β_K ≤ ε / 16) (hβ_small : β_K ≤ (r - 1) ^ 2 / 4)
    (hT : 1000 ≤ T) (hL_ratio : (2 / 3 : ℝ) * Real.log T ≤ L_T T)
    (hL2_big : max 1024 ((41 * (k ^ 2 + k + 10) * M_w ^ 3) ^ 5) ≤ L_2 T)
    (hx0 : 4 ≤ genCutoff β_K r K T 0)
    (hB0_small : 24000000 * k ^ 2 * C₂_grid ^ 2 * genBeta β_K r K 0 * L_2 T ≤ Real.exp (-(96 * k * C₂_grid + 64)))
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
        Real.exp (2 * k * (C₂_grid / genBeta β_K r K (j - 1) + C_const) +
            1 / (50 * genBeta β_K r K (j - 1)) + shPeelCost k β_K r A_step K (j - 1) {0}) *
          shSqMajorantAt k β_K r A_step M_w lam ε K T (j - 1) {0} ρ *
          (‖shDPoly (shB0LargeSet β_K r K T) (genCutoff β_K r K T j)
              (shiftDelta T lam (genBeta β_K r K j)) ρ‖ / shB0B k β_K r K j) ^ (2 * shB0Q β_K r ε K)) ≤
      8 * C_bfm * C_k * Real.exp (2 * k * C_const) * T * L_T T *
        Real.exp (k ^ 2 * (Real.log (Real.log (T ^ β_K)) + 64)) := by
  intro C_k
  have hT1 : (1 : ℝ) ≤ T := by linarith
  have hTpos : 0 < T := by linarith
  have hL2 : 1024 ≤ L_2 T := (le_max_left _ _).trans hL2_big
  have hLT_nn : 0 ≤ L_T T := (L_T_pos (by linarith [Real.pi_lt_four])).le
  set β0 := genBeta β_K r K 0
  set q := shB0Q β_K r ε K
  set Xf := ⌊genCutoff β_K r K T 0⌋₊ ^ q
  have hβ0 : 0 < β0 := genBeta_pos hβ hr1 K 0
  have hβ0_le : β0 ≤ β_K := genBeta_le_top hβ hr1 K 0
  have hq_hi : (q : ℝ) ≤ (1 - ε) / (2 * β0) := Nat.floor_le (div_nonneg (by linarith) (by positivity))
  have hP_pr : ∀ p ∈ shB0LargeSet β_K r K T, Nat.Prime p ∧ (p : ℝ) ≤ T ^ β_K := fun p hp =>
    ⟨genBlock_prime β_K r K T 0 p (Finset.mem_filter.mp hp).1,
      (by exact_mod_cast genBlock_le_cutoff β_K r K T 0 p (Finset.mem_filter.mp hp).1 : (p : ℝ) ≤ (⌊genCutoff β_K r K T 0⌋₊ : ℝ)).trans
        ((Nat.floor_le (Real.rpow_nonneg hTpos.le _)).trans (Real.rpow_le_rpow_of_exponent_le hT1 hβ0_le))⟩
  have hfl1 : 1 ≤ ⌊genCutoff β_K r K T 0⌋₊ := Nat.le_floor (by norm_num; linarith)
  have hXf1 : 1 ≤ Xf := Nat.one_le_pow q _ hfl1
  have hXf2_le : ((Xf ^ 2 : ℕ) : ℝ) ≤ T ^ (1 - ε) := by
    calc ((Xf ^ 2 : ℕ) : ℝ) = ((⌊genCutoff β_K r K T 0⌋₊ : ℝ) ^ q) ^ 2 := by rw [Nat.cast_pow, Nat.cast_pow]
      _ ≤ ((genCutoff β_K r K T 0) ^ q) ^ 2 := pow_le_pow_left₀ (by positivity)
          (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le (Real.rpow_nonneg hTpos.le _)) q) 2
      _ = T ^ ((q : ℝ) * (2 * β0)) := by
          unfold genCutoff; rw [← pow_mul, ← Real.rpow_natCast, ← Real.rpow_mul hTpos.le]; congr 1; push_cast; ring
      _ ≤ T ^ (1 - ε) := Real.rpow_le_rpow_of_exponent_le hT1 ((le_div_iff₀ (by positivity)).mp hq_hi)
  have hP_le_fl : ∀ p ∈ shB0LargeSet β_K r K T, p ≤ ⌊genCutoff β_K r K T 0⌋₊ :=
    fun p hp => genBlock_le_cutoff β_K r K T 0 p (Finset.mem_filter.mp hp).1
  have hXf_tr : ∀ n, isSmoothOn (shB0LargeSet β_K r K T) n → n.primeFactorsList.length ≤ q → n ≤ Xf :=
    fun n hsm hlen => genSmooth_le_pow hP_le_fl hfl1 hsm hlen
  have hXf2_tr : ∀ n, isSmoothOn (shB0LargeSet β_K r K T) n → n.primeFactorsList.length ≤ 2 * q → n ≤ Xf ^ 2 :=
    fun n hsm hlen => (genSmooth_le_pow hP_le_fl hfl1 hsm hlen).trans_eq (by dsimp only [Xf]; rw [← pow_mul, mul_comm])
  have hswap : ∑ ρ ∈ zerosFinset T, (Zeta23.zeroMult ρ : ℝ) *
        (∑ j ∈ Finset.Icc 1 K,
          Real.exp (2 * k * (C₂_grid / genBeta β_K r K (j - 1) + C_const) +
              1 / (50 * genBeta β_K r K (j - 1)) + shPeelCost k β_K r A_step K (j - 1) {0}) *
            shSqMajorantAt k β_K r A_step M_w lam ε K T (j - 1) {0} ρ *
            (‖shDPoly (shB0LargeSet β_K r K T) (genCutoff β_K r K T j)
                (shiftDelta T lam (genBeta β_K r K j)) ρ‖ / shB0B k β_K r K j) ^ (2 * q)) =
      Real.exp (2 * k * C_const) *
        ∑ j ∈ Finset.Icc 1 K,
          Real.exp (2 * k * C₂_grid / genBeta β_K r K (j - 1) + 1 / (50 * genBeta β_K r K (j - 1)) +
              shPeelCost k β_K r A_step K (j - 1) {0}) *
            ∑ ρ ∈ zerosFinset T, (Zeta23.zeroMult ρ : ℝ) *
              (shSqMajorantAt k β_K r A_step M_w lam ε K T (j - 1) {0} ρ *
                (‖shDPoly (shB0LargeSet β_K r K T) (genCutoff β_K r K T j)
                    (shiftDelta T lam (genBeta β_K r K j)) ρ‖ / shB0B k β_K r K j) ^ (2 * q)) := by
    simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun ρ _ => ?_
    rw [show 2 * k * (C₂_grid / genBeta β_K r K (j - 1) + C_const) + 1 / (50 * genBeta β_K r K (j - 1)) +
          shPeelCost k β_K r A_step K (j - 1) {0} =
        2 * k * C_const + (2 * k * C₂_grid / genBeta β_K r K (j - 1) + 1 / (50 * genBeta β_K r K (j - 1)) +
          shPeelCost k β_K r A_step K (j - 1) {0}) by ring, Real.exp_add]; ring
  rw [hswap]
  have hterm : ∀ j ∈ Finset.Icc 1 K,
      Real.exp (2 * k * C₂_grid / genBeta β_K r K (j - 1) + 1 / (50 * genBeta β_K r K (j - 1)) +
          shPeelCost k β_K r A_step K (j - 1) {0}) *
        ∑ ρ ∈ zerosFinset T, (Zeta23.zeroMult ρ : ℝ) *
          (shSqMajorantAt k β_K r A_step M_w lam ε K T (j - 1) {0} ρ *
            (‖shDPoly (shB0LargeSet β_K r K T) (genCutoff β_K r K T j)
                (shiftDelta T lam (genBeta β_K r K j)) ρ‖ / shB0B k β_K r K j) ^ (2 * q)) ≤
      4 * C_bfm * C_k * T * L_T T * Real.exp (k ^ 2 * (Real.log (Real.log (T ^ β_K)) + 64)) *
        Real.exp (-4 / genBeta β_K r K j) := by
    intro j hj
    obtain ⟨hj1, hjK⟩ := Finset.mem_Icc.mp hj
    set βj := genBeta β_K r K j
    set βp := genBeta β_K r K (j - 1)
    have hP_djE : Disjoint ((Finset.range (j - 1 + 1)).biUnion (shBlockFilt β_K r K T {0} 0))
        (shB0LargeSet β_K r K T) := by
      rw [Finset.disjoint_biUnion_left]; intro i _
      by_cases hi0 : i = 0
      · subst hi0; simp [shBlockFilt]
      · exact (genBlock_disjoint hβ hr1 hT1 K i 0 hi0).mono (shBlockFilt_subset _ _ _ _ _ _ _) (Finset.filter_subset _ _)
    have hP_djSq : ∀ m ≤ Nat.log 2 ⌊(L_2 T) ^ 2⌋₊,
        Disjoint (sqShell (genCutoff β_K r K T (j - 1)) m) (shB0LargeSet β_K r K T) := fun m hm => by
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
      have hpgt : 2 * (L_2 T) ^ 2 < (p : ℝ) := (Finset.mem_filter.mp hp2).2
      linarith
    have hβj : 0 < βj := genBeta_pos hβ hr1 K j
    have hB_pos : 0 < shB0B k β_K r K j := by unfold shB0B; positivity
    have hvar := shB0Large_diag_le hβ hβ64 hr1 hlam0 hlam4 (by linarith) hZ hT (by linarith) hL_ratio (by linarith) hjK
    obtain ⟨hdec_F1, hdec_F2⟩ := sh_reg2C_b0_decay_le hk hC2 hβ hβ64 hr1 hε0 hε4 hβ_hi hL2
      hB0_small rfl (fun p hp => (hP_pr p hp).1) hXf_tr hXf2_tr hvar
    have hev := sh_eval_reg2_modeII_le (ℓ := j - 1) (S := {0}) (P_fail := shB0LargeSet β_K r K T)
      (c_fail := shDiffCoeff (genCutoff β_K r K T j) (shiftDelta T lam βj))
      (q_fail := q) (X_fail := Xf) (B_fail := shB0B k β_K r K j)
      (E_pre := Real.exp (2 * k * C₂_grid / βp + 1 / (50 * βp) + shPeelCost k β_K r A_step K (j - 1) {0}))
      (δ_dec := Real.exp (-4 / βj))
      hCbfm (by linarith) hβ (by linarith) hr1 hMw1 hlam0 hε0 hε4 hβ_hi hT hL2_big hx0 hsmall_sp
      (hElen_k (j - 1) (by omega)) (hElen_2k (j - 1) (by omega)) hSmallLen hlogT_big hXlen_T hkeff_2k hMw
      hP_pr hP_djE hP_djSq hXf1 hXf2_le hXf_tr hXf2_tr hB_pos (Real.exp_pos _).le hdec_F1 hdec_F2 hBFM hHom
    have hll_le : Real.log (Real.log (genCutoff β_K r K T (j - 1))) ≤ Real.log (Real.log (T ^ β_K)) :=
      Real.log_le_log (Real.log_pos (by linarith [hx0.trans (genCutoff_mono hβ hr1 hT1 K (Nat.zero_le (j - 1)))]))
        (Real.log_le_log (by linarith [hx0.trans (genCutoff_mono hβ hr1 hT1 K (Nat.zero_le (j - 1)))])
          (Real.rpow_le_rpow_of_exponent_le hT1 (genBeta_le_top hβ hr1 K (j - 1))))
    have hEd_le : Real.exp (k ^ 2 * (Real.log (Real.log (genCutoff β_K r K T (j - 1))) + 64)) ≤
        Real.exp (k ^ 2 * (Real.log (Real.log (T ^ β_K)) + 64)) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg k))
    exact hev.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hEd_le (by positivity)) (Real.exp_pos _).le)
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

/-- Non-vacuity witness: `shPeelCost_b0_le` at `k = 2, K = 0, β_K = 1/64`. -/
example : shPeelCost 2 (1 / 64) 2 10 0 0 {0} ≤ 4 * 2 / genBeta (1 / 64) 2 0 0 :=
  shPeelCost_b0_le (by norm_num) (by norm_num) (by norm_num) (by norm_num)

end MultiscaleBulk.ShavedHarper
