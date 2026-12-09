/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import MultiscaleBulk.ShavedHarper.ShavedEvalReg2C
import MultiscaleBulk.OptLambdaHarper.GenHarperEvalReg34
import MultiscaleBulk.Bulk.HadamardBridge

/-!
# Shaved Unweighted-Partition Harper — Master Engine (`ShavedEvalMaster`)

100% pure-Mathlib (`Bucket B = 0`, zero `sorry`, zero custom axioms) master evaluation engine
combining Region 1 (`sh_eval_sqMajorantAt_le`), Regions 2A/2B/2C-low/2C-B0 (`sh_eval_reg2A_le`,
`sh_eval_reg2B_le`, `sh_eval_reg2C_low_le`, `sh_eval_reg2C_b0_le`), Region 3 (`sh_eval_reg3_le`),
and Region 4 (`MultiscaleBulk.OptLambdaHarper.gen_eval_region4_le`) into `shaved_harper_M_hor_subset_bound`
and `shaved_harper_J_neg_subset_bound` with exact `S_var = 64` and `exp(2 k (C₂_bfh / β_K + C_const)
+ 1 / (50 β_K) + 64 k²) * (2 β_K)^{k²} * T * (L_T T)^{(k - 1)²}`.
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

/-! ## 1. Region-3 Evaluator (`sh_eval_reg3_le`, Block `0` Homogeneous Moments) -/

private lemma sh_eval_reg3_le
    {C_bfm k C₂_grid β_K r A_step lam ε c_β T : ℝ} {K : ℕ}
    (hCbfm : 0 < C_bfm) (hk : 1 < k) (hC2 : 100 ≤ C₂_grid) (hβ : 0 < β_K) (hβ64 : β_K ≤ 1 / 64)
    (hr1 : 1 < r) (hlam0 : 0 < lam) (hlam4 : lam ≤ 1 / 4) (hZ : Z_lam lam ≤ C₂_grid)
    (hε0 : 0 < ε) (hε4 : ε ≤ 1 / 4) (hβ_hi : β_K ≤ ε / 16)
    (hc0 : 0 < c_β) (hc_small : c_β ≤ Real.exp (-(128 * k * C₂_grid + 128)))
    (hT : 1000 ≤ T) (hL2 : 64 ≤ L_2 T) (hL_ratio : (2 / 3 : ℝ) * Real.log T ≤ L_T T)
    (hx0 : 4 ≤ genCutoff β_K r K T 0)
    (hβ0_cβ : genBeta β_K r K 0 ≤ c_β / (L_2 T) ^ 2)
    (hB0_small : 24000000 * k ^ 2 * C₂_grid ^ 2 * genBeta β_K r K 0 * L_2 T ≤ Real.exp (-(96 * k * C₂_grid + 64)))
    (hXlen_T : 2 * L_2 T + 4 ≤ (ε / 2) * Real.log T)
    (hHom : ∀ (X m : ℕ) (a : ℕ → ℂ),
      2 ≤ X → (X : ℝ) * (Real.log ((X : ℝ) * T)) ^ 2 ≤ T →
      (∀ n : ℕ, n.primeFactorsList.length ≠ m → a n = 0) →
      ∑ ρ ∈ zerosFinset T, (Zeta23.zeroMult ρ : ℝ) * ‖dirichletPolyAt X a ρ‖ ^ 2 ≤
        C_bfm * T * L_T T * dirichletPolyDiag X a) :
    Real.exp (2 * k * genV0 C₂_grid β_K r K) *
      ∑ ρ ∈ zerosFinset T, (Zeta23.zeroMult ρ : ℝ) *
        ((‖shGBlk β_K r K T 0 ρ‖ / genA β_K r A_step 1 K 0) ^ (2 * shB0Q β_K r ε K) +
         (‖shDPoly (shB0LargeSet β_K r K T) (genCutoff β_K r K T 0)
            (shiftDelta T lam (genBeta β_K r K 0)) ρ‖ / shB0B k β_K r K 0) ^ (2 * shB0Q β_K r ε K)) ≤
      2 * C_bfm * T * L_T T := by
  have hT1 : (1 : ℝ) ≤ T := by linarith
  have hTpos : 0 < T := by linarith
  have hLT_nn : 0 ≤ L_T T := (L_T_pos (by linarith [Real.pi_lt_four])).le
  have hCTL_nn : 0 ≤ C_bfm * T * L_T T := by positivity
  set β0 := genBeta β_K r K 0
  set q := shB0Q β_K r ε K
  set Xf := ⌊genCutoff β_K r K T 0⌋₊ ^ q
  have hβ0 : 0 < β0 := genBeta_pos hβ hr1 K 0
  have hβ0_le : β0 ≤ β_K := genBeta_le_top hβ hr1 K 0
  have hq_hi : (q : ℝ) ≤ (1 - ε) / (2 * β0) := Nat.floor_le (div_nonneg (by linarith) (by positivity))
  have hq_lo : 1 / (4 * β0) ≤ (q : ℝ) := by
    have h1 : (1 - ε) / (2 * β0) - 1 ≤ (q : ℝ) := (Nat.sub_one_lt_floor _).le
    have h2 : 1 ≤ ε / (2 * β0) := (one_le_div (by positivity)).mpr (by linarith [hβ0_le.trans hβ_hi])
    have h3' : (1 - 2 * ε) / (2 * β0) = (1 - ε) / (2 * β0) - ε / (2 * β0) := by ring
    have h3 : 1 / (4 * β0) ≤ (1 - 2 * ε) / (2 * β0) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have := mul_le_mul_of_nonneg_left (show (1 / 2 : ℝ) ≤ 1 - 2 * ε by linarith) hβ0.le
      linarith
    linarith
  have hq1 : 1 ≤ q := Nat.le_floor (by rw [Nat.cast_one, one_le_div (by positivity)]; linarith [hβ0_le.trans hβ64])
  have hfl4 : 4 ≤ ⌊genCutoff β_K r K T 0⌋₊ := Nat.le_floor (by norm_num; linarith)
  have hXf2 : 2 ≤ Xf := le_trans (by norm_num : 2 ≤ 4) (hfl4.trans (Nat.le_self_pow (by omega : q ≠ 0) _))
  have hXf_le : (Xf : ℝ) ≤ T ^ (1 - ε / 2) := by
    calc (Xf : ℝ) = (⌊genCutoff β_K r K T 0⌋₊ : ℝ) ^ q := Nat.cast_pow _ _
      _ ≤ (genCutoff β_K r K T 0) ^ q := pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le (Real.rpow_nonneg hTpos.le _)) q
      _ = T ^ (β0 * (q : ℝ)) := by unfold genCutoff; rw [← Real.rpow_natCast, ← Real.rpow_mul hTpos.le]
      _ ≤ T ^ (1 - ε / 2) := Real.rpow_le_rpow_of_exponent_le hT1 (by
          have := (le_div_iff₀ (by positivity)).mp hq_hi; linarith)
  have hXf_len := bfm_Xlen_of_rpow (le_trans (by norm_num) hXf2) hT hε0 hε4 hXf_le hXlen_T
  have hV0_eq : 2 * k * genV0 C₂_grid β_K r K = 8 * k * C₂_grid / β0 := by unfold genV0; ring
  have hP0_tr : ∀ n, isSmoothOn (genBlock β_K r K T 0) n → n.primeFactorsList.length ≤ q → n ≤ Xf :=
    fun n hsm hlen => genBlock_smooth_trunc hβ hr1 hT K hx0 (fun _ => q) 0 n hsm hlen
  have hPb_tr : ∀ n, isSmoothOn (shB0LargeSet β_K r K T) n → n.primeFactorsList.length ≤ q → n ≤ Xf :=
    fun n hsm hlen => genSmooth_le_pow (fun p hp => genBlock_le_cutoff β_K r K T 0 p (Finset.mem_filter.mp hp).1)
      (by omega) hsm hlen
  -- Term 3a: `shGBlk 0`
  have h3a : Real.exp (2 * k * genV0 C₂_grid β_K r K) *
      ∑ ρ ∈ zerosFinset T, (Zeta23.zeroMult ρ : ℝ) *
        (‖shGBlk β_K r K T 0 ρ‖ / genA β_K r A_step 1 K 0) ^ (2 * q) ≤ C_bfm * T * L_T T := by
    have hA0_pos : 0 < genA β_K r A_step 1 K 0 := by dsimp only [genA]; positivity
    have hrew : ∑ ρ ∈ zerosFinset T, (Zeta23.zeroMult ρ : ℝ) *
          (‖shGBlk β_K r K T 0 ρ‖ / genA β_K r A_step 1 K 0) ^ (2 * q) =
        (∑ ρ ∈ zerosFinset T, (Zeta23.zeroMult ρ : ℝ) *
          ‖dirichletPolyAt Xf (blockHomCoeff (genBlock β_K r K T 0) q shUnwCoeff) ρ‖ ^ 2) /
            (genA β_K r A_step 1 K 0) ^ (2 * q) := by
      rw [Finset.sum_div]; refine Finset.sum_congr rfl fun ρ _ => ?_
      have hev := dirichletPolyAt_blockHom_eq (genBlock_prime β_K r K T 0) q Xf shUnwCoeff ρ hP0_tr
      rw [hev, norm_pow, ← pow_mul, mul_comm q 2, div_pow]; unfold shGBlk; ring
    rw [hrew]
    have hmom := hHom Xf q (blockHomCoeff (genBlock β_K r K T 0) q shUnwCoeff) hXf2 hXf_len
      (fun n hne => by unfold blockHomCoeff; simp [hne])
    have hvar := shGBlk_zero_diag_le hβ (by linarith) hr1 hT hL2 (by linarith)
    have hdiag := blockHom_diag_div_le (genBlock_prime β_K r K T 0) hP0_tr hvar (by linarith) hA0_pos
    have hbase : (q : ℝ) * (2 * L_2 T) / (genA β_K r A_step 1 K 0) ^ 2 ≤ Real.exp (-(64 * k * C₂_grid + 64)) := by
      have hqβ : (q : ℝ) * β0 ≤ 1 / 2 := by have := (le_div_iff₀ (by positivity)).mp hq_hi; linarith
      have hA0_sq : (genA β_K r A_step 1 K 0) ^ 2 = 4 * β0 ^ (-(3 / 2 : ℝ)) := by
        dsimp only [genA]; rw [mul_one, mul_pow, ← Real.rpow_natCast (β0 ^ (-(3 / 4 : ℝ))) 2,
          ← Real.rpow_mul hβ0.le]; norm_num
      have hsr_bd : Real.sqrt β0 * L_2 T ≤ Real.exp (-(64 * k * C₂_grid + 64)) := by
        have h1 : Real.sqrt β0 ≤ Real.sqrt c_β / L_2 T := by
          have := Real.sqrt_le_sqrt hβ0_cβ
          rwa [Real.sqrt_div hc0.le, Real.sqrt_sq (by linarith : 0 ≤ L_2 T)] at this
        have h2 : Real.sqrt c_β ≤ Real.exp (-(64 * k * C₂_grid + 64)) := by
          have := Real.sqrt_le_sqrt hc_small
          rw [← Real.exp_half] at this
          exact this.trans (Real.exp_le_exp.mpr (by linarith))
        have h3 := (mul_le_mul_of_nonneg_right h1 (by linarith : 0 ≤ L_2 T)).trans_eq
          (div_mul_cancel₀ _ (by linarith : L_2 T ≠ 0))
        exact h3.trans h2
      have hrew_b : (q : ℝ) * (2 * L_2 T) / (genA β_K r A_step 1 K 0) ^ 2 =
          ((q : ℝ) * β0) / 2 * (Real.sqrt β0 * L_2 T) := by
        rw [hA0_sq, Real.rpow_neg hβ0.le, ← div_eq_mul_inv, div_div_eq_mul_div]
        have hβ32 : β0 ^ (3 / 2 : ℝ) = β0 * Real.sqrt β0 := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' hβ0.le (by norm_num)]; congr 1; norm_num
        rw [hβ32]; ring
      rw [hrew_b]
      calc ((q : ℝ) * β0) / 2 * (Real.sqrt β0 * L_2 T) ≤ 1 * Real.exp (-(64 * k * C₂_grid + 64)) :=
            mul_le_mul (by linarith) hsr_bd (by positivity) zero_le_one
        _ = Real.exp (-(64 * k * C₂_grid + 64)) := one_mul _
    have hkill : Real.exp (2 * k * genV0 C₂_grid β_K r K) *
        (dirichletPolyDiag Xf (blockHomCoeff (genBlock β_K r K T 0) q shUnwCoeff) /
          (genA β_K r A_step 1 K 0) ^ (2 * q)) ≤ 1 := by
      have hpow : ((q : ℝ) * (2 * L_2 T) / (genA β_K r A_step 1 K 0) ^ 2) ^ q ≤
          Real.exp (-(16 * k * C₂_grid + 16) / β0) := by
        calc _ ≤ (Real.exp (-(64 * k * C₂_grid + 64))) ^ q := pow_le_pow_left₀ (by positivity) hbase q
          _ = Real.exp ((q : ℝ) * -(64 * k * C₂_grid + 64)) := (Real.exp_nat_mul _ q).symm
          _ ≤ Real.exp (-(16 * k * C₂_grid + 16) / β0) := Real.exp_le_exp.mpr (by
              have h1 := mul_le_mul_of_nonneg_right hq_lo (by positivity : 0 ≤ 64 * k * C₂_grid + 64)
              have h2 : 1 / (4 * β0) * (64 * k * C₂_grid + 64) = (16 * k * C₂_grid + 16) / β0 := by ring
              rw [neg_div, mul_neg, neg_le_neg_iff]; linarith)
      calc _ ≤ Real.exp (8 * k * C₂_grid / β0) * Real.exp (-(16 * k * C₂_grid + 16) / β0) := by
            rw [← hV0_eq]; exact mul_le_mul_of_nonneg_left (hdiag.trans hpow) (Real.exp_pos _).le
        _ = Real.exp (8 * k * C₂_grid / β0 + -(16 * k * C₂_grid + 16) / β0) := (Real.exp_add _ _).symm
        _ ≤ Real.exp 0 := Real.exp_le_exp.mpr (by
            rw [← add_div]; exact div_nonpos_of_nonpos_of_nonneg (by have : 0 ≤ k * C₂_grid := (by positivity); linarith) hβ0.le)
        _ = 1 := Real.exp_zero
    calc Real.exp (2 * k * genV0 C₂_grid β_K r K) * (_ / (genA β_K r A_step 1 K 0) ^ (2 * q))
        ≤ Real.exp (2 * k * genV0 C₂_grid β_K r K) *
            ((C_bfm * T * L_T T * dirichletPolyDiag Xf (blockHomCoeff (genBlock β_K r K T 0) q shUnwCoeff)) /
              (genA β_K r A_step 1 K 0) ^ (2 * q)) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hmom (by positivity)) (Real.exp_pos _).le
      _ = (C_bfm * T * L_T T) * (Real.exp (2 * k * genV0 C₂_grid β_K r K) *
            (dirichletPolyDiag Xf (blockHomCoeff (genBlock β_K r K T 0) q shUnwCoeff) /
              (genA β_K r A_step 1 K 0) ^ (2 * q))) := by ring
      _ ≤ (C_bfm * T * L_T T) * 1 := mul_le_mul_of_nonneg_left hkill hCTL_nn
      _ = C_bfm * T * L_T T := mul_one _
  -- Term 3b: `shDPoly shB0LargeSet` at `j = 0`
  have h3b : Real.exp (2 * k * genV0 C₂_grid β_K r K) *
      ∑ ρ ∈ zerosFinset T, (Zeta23.zeroMult ρ : ℝ) *
        (‖shDPoly (shB0LargeSet β_K r K T) (genCutoff β_K r K T 0)
            (shiftDelta T lam β0) ρ‖ / shB0B k β_K r K 0) ^ (2 * q) ≤ C_bfm * T * L_T T := by
    have hB0_pos : 0 < shB0B k β_K r K 0 := by unfold shB0B; positivity
    have hP_pr : ∀ p ∈ shB0LargeSet β_K r K T, Nat.Prime p := fun p hp =>
      genBlock_prime β_K r K T 0 p (Finset.mem_filter.mp hp).1
    have hrew : ∑ ρ ∈ zerosFinset T, (Zeta23.zeroMult ρ : ℝ) *
          (‖shDPoly (shB0LargeSet β_K r K T) (genCutoff β_K r K T 0) (shiftDelta T lam β0) ρ‖ / shB0B k β_K r K 0) ^ (2 * q) =
        (∑ ρ ∈ zerosFinset T, (Zeta23.zeroMult ρ : ℝ) *
          ‖dirichletPolyAt Xf (blockHomCoeff (shB0LargeSet β_K r K T) q
            (shDiffCoeff (genCutoff β_K r K T 0) (shiftDelta T lam β0))) ρ‖ ^ 2) / (shB0B k β_K r K 0) ^ (2 * q) := by
      rw [Finset.sum_div]; refine Finset.sum_congr rfl fun ρ _ => ?_
      have hev := dirichletPolyAt_blockHom_eq hP_pr q Xf
        (shDiffCoeff (genCutoff β_K r K T 0) (shiftDelta T lam β0)) ρ hPb_tr
      rw [hev, norm_pow, ← pow_mul, mul_comm q 2, div_pow]; unfold shDPoly; ring
    rw [hrew]
    have hmom := hHom Xf q (blockHomCoeff (shB0LargeSet β_K r K T) q
      (shDiffCoeff (genCutoff β_K r K T 0) (shiftDelta T lam β0))) hXf2 hXf_len
      (fun n hne => by unfold blockHomCoeff; simp [hne])
    have hvar := shB0Large_diag_le (j := 0) hβ hβ64 hr1 hlam0 hlam4 (by linarith) hZ hT hL2 hL_ratio (by linarith) (Nat.zero_le K)
    have hdiag := blockHom_diag_div_le hP_pr hPb_tr hvar (by positivity) hB0_pos
    have hbase : (q : ℝ) * (600 * C₂_grid ^ 2 * (β0 / β0) ^ 2 * L_2 T) / (shB0B k β_K r K 0) ^ 2 ≤
        Real.exp (-(96 * k * C₂_grid + 64)) := by
      have hqβ : (q : ℝ) * β0 ≤ 1 := by have := (le_div_iff₀ (by positivity)).mp hq_hi; linarith
      unfold shB0B
      have hrew_b : (q : ℝ) * (600 * C₂_grid ^ 2 * (β0 / β0) ^ 2 * L_2 T) / (1 / (200 * k * β0)) ^ 2 =
          ((q : ℝ) * β0) * (24000000 * k ^ 2 * C₂_grid ^ 2 * β0 * L_2 T) := by
        field_simp [hβ0.ne', (show k ≠ 0 by linarith)]; ring
      rw [hrew_b]
      exact (mul_le_mul_of_nonneg_right hqβ (by positivity)).trans ((one_mul _).le.trans hB0_small)
    have hkill : Real.exp (2 * k * genV0 C₂_grid β_K r K) *
        (dirichletPolyDiag Xf (blockHomCoeff (shB0LargeSet β_K r K T) q
            (shDiffCoeff (genCutoff β_K r K T 0) (shiftDelta T lam β0))) / (shB0B k β_K r K 0) ^ (2 * q)) ≤ 1 := by
      have hpow : ((q : ℝ) * (600 * C₂_grid ^ 2 * (β0 / β0) ^ 2 * L_2 T) / (shB0B k β_K r K 0) ^ 2) ^ q ≤
          Real.exp (-(24 * k * C₂_grid + 16) / β0) := by
        calc _ ≤ (Real.exp (-(96 * k * C₂_grid + 64))) ^ q := pow_le_pow_left₀ (by positivity) hbase q
          _ = Real.exp ((q : ℝ) * -(96 * k * C₂_grid + 64)) := (Real.exp_nat_mul _ q).symm
          _ ≤ Real.exp (-(24 * k * C₂_grid + 16) / β0) := Real.exp_le_exp.mpr (by
              have h1 := mul_le_mul_of_nonneg_right hq_lo (by positivity : 0 ≤ 96 * k * C₂_grid + 64)
              have h2 : 1 / (4 * β0) * (96 * k * C₂_grid + 64) = (24 * k * C₂_grid + 16) / β0 := by ring
              rw [neg_div, mul_neg, neg_le_neg_iff]; linarith)
      calc _ ≤ Real.exp (8 * k * C₂_grid / β0) * Real.exp (-(24 * k * C₂_grid + 16) / β0) := by
            rw [← hV0_eq]; exact mul_le_mul_of_nonneg_left (hdiag.trans hpow) (Real.exp_pos _).le
        _ = Real.exp (8 * k * C₂_grid / β0 + -(24 * k * C₂_grid + 16) / β0) := (Real.exp_add _ _).symm
        _ ≤ Real.exp 0 := Real.exp_le_exp.mpr (by
            rw [← add_div]; exact div_nonpos_of_nonpos_of_nonneg (by have : 0 ≤ k * C₂_grid := (by positivity); linarith) hβ0.le)
        _ = 1 := Real.exp_zero
    calc Real.exp (2 * k * genV0 C₂_grid β_K r K) * (_ / (shB0B k β_K r K 0) ^ (2 * q))
        ≤ Real.exp (2 * k * genV0 C₂_grid β_K r K) *
            ((C_bfm * T * L_T T * dirichletPolyDiag Xf _) / (shB0B k β_K r K 0) ^ (2 * q)) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hmom (by positivity)) (Real.exp_pos _).le
      _ = (C_bfm * T * L_T T) * (Real.exp (2 * k * genV0 C₂_grid β_K r K) * (dirichletPolyDiag Xf _ / (shB0B k β_K r K 0) ^ (2 * q))) := by ring
      _ ≤ (C_bfm * T * L_T T) * 1 := mul_le_mul_of_nonneg_left hkill hCTL_nn
      _ = C_bfm * T * L_T T := mul_one _
  simp_rw [mul_add, Finset.sum_add_distrib, mul_add]; linarith

/-! ## 2. Master Shaved Horizontal & Negative Moment Theorems -/

private lemma shMajorantTotal_nonneg {k C₂_bfh C₂_grid C_const β_K r A_step M_w lam ε T : ℝ} {K : ℕ}
    (hk : 0 < k) (hβ : 0 < β_K) (hr1 : 1 < r) (hA1 : 1 ≤ A_step) (hC2 : 1 ≤ C₂_grid) (s : ℂ) :
    0 ≤ shMajorantTotal k C₂_bfh C₂_grid C_const β_K r A_step M_w lam ε K T s := by
  have hsq : ∀ ℓ S, 0 ≤ shSqMajorantAt k β_K r A_step M_w lam ε K T ℓ S s := fun ℓ S => by
    unfold shSqMajorantAt; exact add_nonneg (add_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => by positivity))
      (Finset.sum_nonneg fun _ _ => by positivity)
  have hA : ∀ i, 0 ≤ genA β_K r A_step 1 K i := fun i => by
    have := (genBeta_pos hβ hr1 K i).le; cases i <;> dsimp only [genA] <;> positivity
  have hTopB : ∀ j m, 0 ≤ shTopB k C₂_grid β_K r K j m := fun j m => by
    have := (genBeta_pos hβ hr1 K j).le; cases m <;> dsimp only [shTopB] <;> positivity
  have hLowB : ∀ j n, 0 ≤ shLowB k C₂_grid β_K r K j n := fun j n => by
    have := (genBeta_pos hβ hr1 K j).le; unfold shLowB; positivity
  have hB0B : ∀ j, 0 ≤ shB0B k β_K r K j := fun j => by
    have := (genBeta_pos hβ hr1 K j).le; unfold shB0B; positivity
  unfold shMajorantTotal genReg4Majorant
  refine add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg ?_ ?_) ?_) ?_) ?_) ?_) ?_
  · exact mul_nonneg (Real.exp_pos _).le (hsq _ _)
  · exact Finset.sum_nonneg fun j _ => mul_nonneg (mul_nonneg (Real.exp_pos _).le (hsq _ _))
      (pow_nonneg (div_nonneg (norm_nonneg _) (hA j)) _)
  · exact Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun m _ =>
      mul_nonneg (mul_nonneg (Real.exp_pos _).le (hsq _ _)) (pow_nonneg (div_nonneg (norm_nonneg _) (hTopB j m)) _)
  · exact Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun n _ =>
      mul_nonneg (mul_nonneg (Real.exp_pos _).le (hsq _ _)) (pow_nonneg (div_nonneg (norm_nonneg _) (hLowB j n)) _)
  · exact Finset.sum_nonneg fun j _ => mul_nonneg (mul_nonneg (Real.exp_pos _).le (hsq _ _))
      (pow_nonneg (div_nonneg (norm_nonneg _) (hB0B j)) _)
  · exact mul_nonneg (Real.exp_pos _).le (add_nonneg (pow_nonneg (div_nonneg (norm_nonneg _) (hA 0)) _)
      (pow_nonneg (div_nonneg (norm_nonneg _) (hB0B 0)) _))
  · exact Finset.sum_nonneg fun _ _ => by positivity

/-- **Master Shaved Unweighted-Partition Horizontal Moment Theorem (`shaved_harper_M_hor_subset_bound`):**
For ANY subset `S : Set ℂ` whose zeros in `(T, 2T]` obey the general-`λ` `BFH` bound on
`[genBetaMin lam T, β_K]`, bounds `M_hor_subset k T (alpha0 T) S` with universal constant `C_bfm > 0`
and pure-constant `S_var = 64`! -/
theorem shaved_harper_M_hor_subset_bound :
    ∃ C_bfm T_bfm : ℝ, 0 < C_bfm ∧ 1000 ≤ T_bfm ∧
      ∀ {k C₂_bfh C₂_grid C_const β_K r A_step M_w lam ε c_β T : ℝ} {K : ℕ} {S : Set ℂ},
        RiemannHypothesis →
        1 < k → 0 ≤ C₂_bfh → C₂_bfh ≤ C₂_grid → 100 ≤ C₂_grid → 0 ≤ C_const →
        0 < β_K → β_K ≤ 1 / 64 → 1 < r → r ≤ 2 → r - 1 = 1 / (2 * k * C₂_grid) →
        1 ≤ A_step → 2 * Real.sqrt (r - 1) * Real.exp (k * C₂_grid + 20) ≤ A_step →
        1 ≤ M_w → 0 < lam → lam ≤ 1 / 4 → Z_lam lam ≤ C₂_grid →
        0 < ε → ε = 1 / (4 * k * C₂_grid) →
        β_K ≤ ε / 16 → β_K ≤ (r - 1) ^ 2 / 4 →
        10 * k ^ 2 * A_step * Real.sqrt β_K ≤ 1 / 100 →
        16 * k * A_step / (r - 1) * Real.sqrt β_K ≤ 1 →
        4000 * k * C₂_grid ^ (-(1 / 2 : ℝ)) * Real.exp (k * C₂_grid + 20) * Real.sqrt β_K ≤ 1 / 500 →
        400 * k * C₂_grid * Real.exp (k * C₂_grid + 20) * Real.sqrt β_K ≤ 1 / 500 →
        0 < c_β → c_β ≤ Real.exp (-(128 * k * C₂_grid + 128)) →
        T_bfm ≤ T →
        max 1024 ((41 * (k ^ 2 + k + 10) * M_w ^ 3) ^ 5) ≤ L_2 T →
        (2 / 3 : ℝ) * Real.log T ≤ L_T T →
        genBeta β_K r K 0 ≤ c_β / (L_2 T) ^ 2 →
        genBetaMin lam T ≤ genBeta β_K r K 0 →
        Real.exp 4 ≤ T ^ genBetaMin lam T →
        32 / Real.log (genCutoff β_K r K T 0) ≤ r - 1 →
        2 * (L_2 T) ^ 2 ≤ genCutoff β_K r K T 0 →
        (2 * Real.log (2 * (L_2 T) ^ 2) / Real.log (genCutoff β_K r K T 0)) * (10 + 2 * Z_lam lam) ≤ 1 →
        ((2 ^ sqStart (3 * k) : ℕ) : ℝ) ≤ 2 * (L_2 T) ^ 2 →
        408 * k * C₂_grid * (L_2 T) ^ 2 ≤ (1 / 500 : ℝ) * Real.log T →
        24000000 * k ^ 2 * C₂_grid ^ 2 * genBeta β_K r K 0 * L_2 T ≤ Real.exp (-(96 * k * C₂_grid + 64)) →
        16 * (C_const + 1) ≤ genV0 C₂_grid β_K r K →
        64 * C₂_grid ≤ genV0 C₂_grid β_K r K →
        3 * M_w * (Real.log T) ^ (3 / 4 : ℝ) + C_const ≤ C₂_grid / genBetaMin lam T →
        48 * (2 * k + 1) * (genBeta β_K r K 0) ^ (1 / 4 : ℝ) ≤ ε / 8 →
        96 * (2 * k + 1) * A_step / (r - 1) * Real.sqrt β_K ≤ ε / 8 →
        8 * (L_2 T) ^ 2 * Real.log (2 * (L_2 T) ^ 2) ≤ (ε / 4) * Real.log T →
        640 * (20 * (k ^ 2 + k + 10) * M_w * L_2 T + L_2 T + 2) ≤ ε * Real.log T →
        2 * L_2 T + 4 ≤ (ε / 2) * Real.log T →
        (2 * k) * (Real.log (T ^ β_K) + Real.log 4 + 4) +
          100 * (2 * k) ^ 2 * Real.exp ((2 * k) / 2) ≤ Real.log T →
        8 * M_w ^ 2 * L_2 T / (C₂_grid * genV0 C₂_grid β_K r K) ≤ Real.exp (-(96 * k * C₂_grid + 64 * C₂_grid)) →
        (∀ lam_eff u, lam ≤ lam_eff → 0 < u → u ≤ 1 → |w_lambda lam_eff u| ≤ M_w) →
        (∀ ρ ∈ zerosFinset T, ρ ∈ S → ∀ β : ℝ, genBetaMin lam T ≤ β → β ≤ β_K →
          W_delta (alpha0 T) ρ.im ≤
            (P_x (T ^ β) (shiftDelta T lam β) (((1 / 2 : ℝ) : ℂ) + (ρ.im : ℂ) * Complex.I) +
             Q_sq_x (T ^ β) (shiftDelta T lam β) (((1 / 2 : ℝ) : ℂ) + (ρ.im : ℂ) * Complex.I)).re +
              C₂_bfh / β + C_const) →
        M_hor_subset k T (alpha0 T) S ≤
          56 * C_bfm * Real.exp (2 * k * ((sqStart (3 * k) : ℝ) + 80) + 2) *
            Real.exp (2 * k * (C₂_bfh / β_K + C_const) + 1 / (50 * β_K) + 64 * k ^ 2) *
            (2 * β_K) ^ (k ^ 2) * T * (L_T T) ^ (1 + k ^ 2) := by
  obtain ⟨C₁, T₁, hC₁, hT₁, hBFM_raw⟩ := disc_harper_moment_asymp
  obtain ⟨C₂, T₂, hC₂, hT₂, hHom_raw⟩ := disc_hom_moment_asymp
  refine ⟨max C₁ C₂, max T₁ T₂, lt_of_lt_of_le hC₁ (le_max_left _ _), le_trans hT₁ (le_max_left _ _), ?_⟩
  intro k C₂_bfh C₂_grid C_const β_K r A_step M_w lam ε c_β T K S hRH
    hk hC2bfh0 hC2_le hC2 hCconst hβ hβ64 hr1 hr2 hr_eq hA1 hA_ge hMw1 hlam0 hlam4 hZ hε0 hε_eq
    hβ_hi hβ_small hPeel_top hPeel_low hTopB_small hLowB_small hc0 hc_small hT hL2_big hL_ratio
    hβ0_cβ hβmin_le hx_min_e4 hlog_x0 hx0_sp hsmall_sp hm0_le hTiny_small hB0_small hCconst_le
    hV0_64 hVmax_big hElen0 hElen1 hSmallLen hlogT_big hXlen_T hkeff_2k hreg4_small hMw hBFH_S
  set C_bfm := max C₁ C₂
  have hCbfm : 0 < C_bfm := lt_of_lt_of_le hC₁ (le_max_left _ _)
  have hT1000 : 1000 ≤ T := le_trans (le_trans hT₁ (le_max_left _ _)) hT
  have hT1 : (1 : ℝ) ≤ T := by linarith
  have hTpos : 0 < T := by linarith
  have hLT : 0 < L_T T := L_T_pos (by linarith [Real.pi_lt_four])
  have hL2 : 1024 ≤ L_2 T := le_trans (le_max_left _ _) hL2_big
  have hε4 : ε ≤ 1 / 4 := by
    rw [hε_eq, div_le_iff₀ (by positivity)]
    have : 1 ≤ k * C₂_grid := one_le_mul_of_one_le_of_one_le hk.le (by linarith)
    linarith
  have hc1 : c_β ≤ 1 := hc_small.trans (Real.exp_le_one_iff.mpr (by
    have : 0 ≤ k * C₂_grid := by positivity
    linarith))
  have hβ0_le : genBeta β_K r K 0 ≤ 1 / (L_2 T) ^ 2 := hβ0_cβ.trans (div_le_div_of_nonneg_right hc1 (sq_nonneg _))
  have hx_min_4 : 4 ≤ T ^ genBetaMin lam T := (by linarith [Real.add_one_le_exp (4 : ℝ)] : (4 : ℝ) ≤ Real.exp 4).trans hx_min_e4
  have hx0_e4 : Real.exp 4 ≤ genCutoff β_K r K T 0 := hx_min_e4.trans (Real.rpow_le_rpow_of_exponent_le hT1 hβmin_le)
  have hx0_4 : 4 ≤ genCutoff β_K r K T 0 := (by linarith [Real.add_one_le_exp (4 : ℝ)] : (4 : ℝ) ≤ Real.exp 4).trans hx0_e4
  have hElen_2k : ∀ ℓ ≤ K, (genExpLen (2 * k) β_K r A_step 1 K T ℓ : ℝ) ≤ T ^ (ε / 4) := fun ℓ hℓ =>
    genExpLen_le (by positivity) hβ (by linarith) hr1 hr2 hA1 le_rfl hT1000 hℓ (by simpa using hElen0) hElen1
  have hβ0_pos : 0 < genBeta β_K r K 0 := genBeta_pos hβ hr1 K 0
  have hElen_k : ∀ ℓ ≤ K, (genExpLen k β_K r A_step 1 K T ℓ : ℝ) ≤ T ^ (ε / 4) := fun ℓ hℓ =>
    genExpLen_le (by positivity) hβ (by linarith) hr1 hr2 hA1 le_rfl hT1000 hℓ
      (by simpa [mul_one] using le_trans (mul_le_mul_of_nonneg_right (by linarith : 48 * (k + 1) ≤ 48 * (2 * k + 1)) (by positivity)) hElen0)
      (le_trans (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
        (by linarith : 96 * (k + 1) ≤ 96 * (2 * k + 1)) (by linarith)) (by linarith)) (Real.sqrt_nonneg _)) hElen1)
  have hBFM : ∀ (X : ℕ) (B k_eff : ℝ) (a : ℕ → ℂ),
      2 ≤ X → 1 ≤ B → B ≤ T → 0 ≤ k_eff → (X : ℝ) * (Real.log ((X : ℝ) * T)) ^ 2 ≤ T →
      k_eff * (Real.log B + Real.log 4 + 4) + 100 * k_eff ^ 2 * Real.exp (k_eff / 2) ≤ Real.log T →
      (∀ n : ℕ, (∃ p : ℕ, Nat.Prime p ∧ p ∣ n ∧ B < (p : ℝ)) → a n = 0) →
      (∀ p r n : ℕ, Nat.Prime p → 1 ≤ r → 1 ≤ n → a n ≠ 0 →
        ‖a (p ^ r * n)‖ ≤ k_eff ^ r / (Nat.factorial r : ℝ) * ‖a n‖) →
      ∑ ρ ∈ zerosFinset T, (Zeta23.zeroMult ρ : ℝ) * ‖dirichletPolyAt X a ρ‖ ^ 2 ≤
        C_bfm * T * L_T T * dirichletPolyDiag X a := fun X B k_eff a hX hB1 hBT hk' hXl hke hsm hrec =>
    (hBFM_raw hRH X T B k_eff a hX (le_trans (le_max_left _ _) hT) hB1 hBT hk' hXl hke hsm hrec).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (le_max_left C₁ C₂) hTpos.le) hLT.le) (dirichletPolyDiag_nonneg X a))
  have hHom : ∀ (X m : ℕ) (a : ℕ → ℂ),
      2 ≤ X → (X : ℝ) * (Real.log ((X : ℝ) * T)) ^ 2 ≤ T →
      (∀ n : ℕ, n.primeFactorsList.length ≠ m → a n = 0) →
      ∑ ρ ∈ zerosFinset T, (Zeta23.zeroMult ρ : ℝ) * ‖dirichletPolyAt X a ρ‖ ^ 2 ≤
        C_bfm * T * L_T T * dirichletPolyDiag X a := fun X m a hX hXl hhom =>
    (hHom_raw hRH X m T a hX (le_trans (le_max_right _ _) hT) hXl hhom).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (le_max_right C₁ C₂) hTpos.le) hLT.le) (dirichletPolyDiag_nonneg X a))
  -- Step 1: Pointwise bound on `M_hor_subset`
  have hM_le : M_hor_subset k T (alpha0 T) S ≤
      ∑ ρ ∈ zerosFinset T, (Zeta23.zeroMult ρ : ℝ) *
        shMajorantTotal k C₂_bfh C₂_grid C_const β_K r A_step M_w lam ε K T ρ := by
    unfold M_hor_subset
    have hpt : ∀ ρ ∈ (zerosFinset T).filter (fun ρ => ρ ∈ S),
        (Zeta23.zeroMult ρ : ℝ) * ‖riemannZeta (((1 / 2 + alpha0 T : ℝ) : ℂ) + (ρ.im : ℂ) * Complex.I)‖ ^ (-(2 * k)) ≤
        (Zeta23.zeroMult ρ : ℝ) * shMajorantTotal k C₂_bfh C₂_grid C_const β_K r A_step M_w lam ε K T ρ := by
      intro ρ hρ; obtain ⟨hZ_in, hmem⟩ := Finset.mem_filter.mp hρ
      obtain ⟨hnt, hγ_gt, _⟩ := mem_zerosFinset_iff.mp hZ_in
      have hα_pos : 0 < alpha0 T := alpha0_pos (by linarith [Real.pi_lt_four])
      have hζ_pos : 0 < ‖riemannZeta (((1 / 2 + alpha0 T : ℝ) : ℂ) + (ρ.im : ℂ) * Complex.I)‖ :=
        norm_pos_iff.mpr (riemannZeta_ne_zero_of_re_gt_half_RH hRH hα_pos (by linarith only [hγ_gt, hTpos]))
      have hpow_eq : ‖riemannZeta (((1 / 2 + alpha0 T : ℝ) : ℂ) + (ρ.im : ℂ) * Complex.I)‖ ^ (-(2 * k)) =
          Real.exp (2 * k * W_delta (alpha0 T) ρ.im) := by
        rw [Real.rpow_def_of_pos hζ_pos, MicroWindow.SeamC.W_delta_eq_neg_log]; congr 1; ring
      have hρ_eq : (((1 / 2 : ℝ) : ℂ) + (ρ.im : ℂ) * Complex.I) = ρ := by
        have h := eq_half_add_im_I_of_RH hRH hnt
        have hc : ((1 / 2 : ℝ) : ℂ) = (1 / 2 : ℂ) := by push_cast; rfl
        rw [hc]; exact h.symm
      have hpt_bd := sh_harper_pointwise_majorant (ε := ε) hk hC2_le (by linarith) hCconst hβ hβ64 hr1 hr2 hA1 hMw1
        hlam0 hlam4 hZ hβ_small hT1000 (by linarith) hL_ratio hβ0_le hβmin_le hx_min_4 hx0_sp hCconst_le hVmax_big
        hsmall_sp hm0_le hTiny_small hTopB_small hLowB_small hMw (hBFH_S ρ hZ_in hmem)
      rw [hρ_eq] at hpt_bd; rw [hpow_eq]; exact mul_le_mul_of_nonneg_left hpt_bd (Nat.cast_nonneg _)
    exact (Finset.sum_le_sum hpt).trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      fun ρ _ _ => mul_nonneg (Nat.cast_nonneg _) (shMajorantTotal_nonneg (by linarith) hβ hr1 hA1 (by linarith) ρ))
  -- Step 2: Evaluate all 7 regions
  set C_k := Real.exp (2 * k * ((sqStart (3 * k) : ℝ) + 80) + 2)
  set E_K := Real.exp (k ^ 2 * (Real.log (Real.log (T ^ β_K)) + 64))
  set E_bfh := Real.exp (2 * k * (C₂_bfh / β_K + C_const) + 1 / (50 * β_K))
  have hE_ge_Cc : Real.exp (2 * k * C_const) ≤ E_bfh :=
    Real.exp_le_exp.mpr (by have : 0 ≤ 2 * k * (C₂_bfh / β_K) + 1 / (50 * β_K) := (by positivity); linarith)
  have h1_le_Ebfh : 1 ≤ E_bfh := (Real.one_le_exp (by positivity)).trans hE_ge_Cc
  have h1_le_Ck : 1 ≤ C_k := Real.one_le_exp (by positivity)
  have h1_le_EK : 1 ≤ E_K := Real.one_le_exp (mul_nonneg (sq_nonneg k) (by
    have hxK : Real.exp 1 ≤ T ^ β_K := (Real.exp_le_exp.mpr (by norm_num : (1 : ℝ) ≤ 4)).trans
      (hx0_e4.trans (Real.rpow_le_rpow_of_exponent_le hT1 (genBeta_le_top hβ hr1 K 0)))
    have := Real.log_nonneg (show 1 ≤ Real.log (T ^ β_K) by have := Real.log_le_log (Real.exp_pos 1) hxK; rwa [Real.log_exp] at this)
    linarith))
  have hR1 : E_bfh * ∑ ρ ∈ zerosFinset T, (Zeta23.zeroMult ρ : ℝ) *
        shSqMajorantAt k β_K r A_step M_w lam ε K T K ∅ ρ ≤ 4 * C_bfm * C_k * E_bfh * T * L_T T * E_K := by
    have h1 := sh_eval_sqMajorantAt_le (ℓ := K) (S := ∅) hCbfm (by linarith) hβ (by linarith) hr1 hMw1 hlam0
      hε0 hε4 hβ_hi hT1000 hL2_big hx0_4 hsmall_sp (hElen_k K le_rfl) (hElen_2k K le_rfl) hSmallLen hlogT_big
      hXlen_T hkeff_2k hMw hBFM hHom
    rw [show genCutoff β_K r K T K = T ^ β_K by unfold genCutoff genBeta; simp] at h1
    exact (mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le).trans_eq (by ring)
  have hR2A := (sh_eval_reg2A_le hCbfm hk hC2 hβ hβ64 hr1 hr2 hr_eq hA1 hA_ge hMw1 hlam0 hε0 hε_eq
    hβ_hi hβ_small hT1000 hL2_big hx0_e4 hlog_x0 hsmall_sp hElen_k hElen_2k hSmallLen hlogT_big hXlen_T hkeff_2k
    hMw hBFM hHom).trans (show _ ≤ 8 * C_bfm * C_k * E_bfh * T * L_T T * E_K by
      have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hE_ge_Cc (show 0 ≤ 8 * C_bfm * C_k by positivity))
        (show 0 ≤ T * L_T T * E_K by positivity)
      linarith)
  have hR2B := (sh_eval_reg2B_le hCbfm hk hC2 hβ hβ64 hr1 hr2 hr_eq hA1 hMw1 hlam0 hlam4 hZ hε0 hε_eq
    hβ_hi hβ_small hPeel_top hT1000 hL_ratio hL2_big hx0_e4 hlog_x0 hsmall_sp hElen_k hElen_2k hSmallLen hlogT_big
    hXlen_T hkeff_2k hMw hBFM hHom).trans (show _ ≤ 16 * C_bfm * C_k * E_bfh * T * L_T T * E_K by
      have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hE_ge_Cc (show 0 ≤ 16 * C_bfm * C_k by positivity))
        (show 0 ≤ T * L_T T * E_K by positivity)
      linarith)
  have hR2Cl := (sh_eval_reg2C_low_le hCbfm hk hC2 hβ hβ64 hr1 hr2 hr_eq hA1 hMw1 hlam0 hlam4 hZ hε0 hε_eq
    hβ_hi hβ_small hPeel_low hT1000 hL_ratio hL2_big hx0_e4 hx0_sp hlog_x0 hsmall_sp hElen_k hElen_2k hSmallLen
    hlogT_big hXlen_T hkeff_2k hMw hBFM hHom).trans (show _ ≤ 16 * C_bfm * C_k * E_bfh * T * L_T T * E_K by
      have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hE_ge_Cc (show 0 ≤ 16 * C_bfm * C_k by positivity))
        (show 0 ≤ T * L_T T * E_K by positivity)
      linarith)
  have hR2Cb := (sh_eval_reg2C_b0_le hCbfm hk hC2 hβ hβ64 hr1 hr2 hMw1 hlam0 hlam4 hZ hε0 hε4 hβ_hi hβ_small
    hT1000 hL_ratio hL2_big hx0_4 hB0_small hsmall_sp hElen_k hElen_2k hSmallLen hlogT_big hXlen_T hkeff_2k
    hMw hBFM hHom).trans (show _ ≤ 8 * C_bfm * C_k * E_bfh * T * L_T T * E_K by
      have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hE_ge_Cc (show 0 ≤ 8 * C_bfm * C_k by positivity))
        (show 0 ≤ T * L_T T * E_K by positivity)
      linarith)
  have hR3 := sh_eval_reg3_le (A_step := A_step) hCbfm hk hC2 hβ hβ64 hr1 hlam0 hlam4 hZ hε0 hε4 hβ_hi hc0 hc_small
    hT1000 (by linarith) hL_ratio hx0_4 hβ0_cβ hB0_small hXlen_T hHom
  have hR4 := gen_eval_region4_le hCbfm (by linarith) (by linarith) hMw1 hβ (by linarith) hr1 hlam0 hε0 hε4
    hT1000 (by linarith) hβmin_le hx_min_4 hV0_64 hXlen_T hreg4_small hMw hHom
  have hlift34 : 4 * C_bfm * T * L_T T ≤ 4 * C_bfm * C_k * E_bfh * T * L_T T * E_K := by
    have h1 : 1 ≤ C_k * E_bfh * E_K := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h1_le_Ck h1_le_Ebfh) h1_le_EK
    have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 4 * C_bfm * T * L_T T by positivity)
    linarith
  have hsplit : ∑ ρ ∈ zerosFinset T, (Zeta23.zeroMult ρ : ℝ) *
        shMajorantTotal k C₂_bfh C₂_grid C_const β_K r A_step M_w lam ε K T ρ =
      E_bfh * (∑ ρ ∈ zerosFinset T, (Zeta23.zeroMult ρ : ℝ) * shSqMajorantAt k β_K r A_step M_w lam ε K T K ∅ ρ) +
      (∑ ρ ∈ zerosFinset T, (Zeta23.zeroMult ρ : ℝ) *
        (∑ j ∈ Finset.Icc 1 K,
          Real.exp (2 * k * (C₂_grid / genBeta β_K r K (j - 1) + C_const) + 1 / (50 * genBeta β_K r K (j - 1))) *
            shSqMajorantAt k β_K r A_step M_w lam ε K T (j - 1) ∅ ρ *
            (‖shGBlk β_K r K T j ρ‖ / genA β_K r A_step 1 K j) ^ (2 * genM β_K r ε K j))) +
      (∑ ρ ∈ zerosFinset T, (Zeta23.zeroMult ρ : ℝ) *
        (∑ j ∈ Finset.Icc 1 K, ∑ m ∈ Finset.range (shTopMaxM r + 1),
          Real.exp (2 * k * (C₂_grid / genBeta β_K r K (j - 1) + C_const) +
              1 / (50 * genBeta β_K r K (j - 1)) + shPeelCost k β_K r A_step K (j - 1) (shTopIdx k r j m)) *
            shSqMajorantAt k β_K r A_step M_w lam ε K T (j - 1) (shTopIdx k r j m) ρ *
            (‖shDPoly (shTopPrimes β_K r K T k j m) (genCutoff β_K r K T j)
                (shiftDelta T lam (genBeta β_K r K j)) ρ‖ / shTopB k C₂_grid β_K r K j m) ^
              (2 * shTopQ k β_K r ε K j m))) +
      (∑ ρ ∈ zerosFinset T, (Zeta23.zeroMult ρ : ℝ) *
        (∑ j ∈ Finset.Icc 1 K, ∑ n ∈ Finset.Icc 1 (shLowMaxN β_K r K j),
          Real.exp (2 * k * (C₂_grid / genBeta β_K r K (j - 1) + C_const) +
              1 / (50 * genBeta β_K r K (j - 1)) + shPeelCost k β_K r A_step K (j - 1) (shLowIdx β_K r K j n)) *
            shSqMajorantAt k β_K r A_step M_w lam ε K T (j - 1) (shLowIdx β_K r K j n) ρ *
            (‖shDPoly (shLowPrimes β_K r K T j n) (genCutoff β_K r K T j)
                (shiftDelta T lam (genBeta β_K r K j)) ρ‖ / shLowB k C₂_grid β_K r K j n) ^
              (2 * shLowQ β_K r ε K j n))) +
      (∑ ρ ∈ zerosFinset T, (Zeta23.zeroMult ρ : ℝ) *
        (∑ j ∈ Finset.Icc 1 K,
          Real.exp (2 * k * (C₂_grid / genBeta β_K r K (j - 1) + C_const) +
              1 / (50 * genBeta β_K r K (j - 1)) + shPeelCost k β_K r A_step K (j - 1) {0}) *
            shSqMajorantAt k β_K r A_step M_w lam ε K T (j - 1) {0} ρ *
            (‖shDPoly (shB0LargeSet β_K r K T) (genCutoff β_K r K T j)
                (shiftDelta T lam (genBeta β_K r K j)) ρ‖ / shB0B k β_K r K j) ^ (2 * shB0Q β_K r ε K))) +
      (Real.exp (2 * k * genV0 C₂_grid β_K r K) * ∑ ρ ∈ zerosFinset T, (Zeta23.zeroMult ρ : ℝ) *
        ((‖shGBlk β_K r K T 0 ρ‖ / genA β_K r A_step 1 K 0) ^ (2 * shB0Q β_K r ε K) +
         (‖shDPoly (shB0LargeSet β_K r K T) (genCutoff β_K r K T 0)
            (shiftDelta T lam (genBeta β_K r K 0)) ρ‖ / shB0B k β_K r K 0) ^ (2 * shB0Q β_K r ε K))) +
      ∑ ρ ∈ zerosFinset T, (Zeta23.zeroMult ρ : ℝ) * genReg4Majorant k C₂_grid β_K r lam K T ρ := by
    rw [Finset.mul_sum, Finset.mul_sum]
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ρ _ => ?_
    unfold shMajorantTotal; dsimp only [E_bfh]; ring
  have hsum56 : M_hor_subset k T (alpha0 T) S ≤ 56 * C_bfm * C_k * E_bfh * T * L_T T * E_K := by
    rw [hsplit] at hM_le; linarith
  have hEK_le : E_K ≤ Real.exp (64 * k ^ 2) * (2 * β_K) ^ (k ^ 2) * (L_T T) ^ (k ^ 2) := by
    have hlogT_pos : 0 < Real.log T := Real.log_pos (by linarith)
    have h1 : Real.log (T ^ β_K) = β_K * Real.log T := Real.log_rpow hTpos β_K
    have hprod_le : β_K * Real.log T ≤ (2 * β_K) * L_T T := by
      have h1' : Real.log T ≤ 2 * L_T T := by linarith [hL_ratio]
      have h2' := mul_le_mul_of_nonneg_left h1' hβ.le
      linarith
    calc E_K = Real.exp (64 * k ^ 2) * Real.exp (k ^ 2 * Real.log (β_K * Real.log T)) := by
          dsimp only [E_K]; rw [h1, ← Real.exp_add]; congr 1; ring
      _ = Real.exp (64 * k ^ 2) * (β_K * Real.log T) ^ (k ^ 2) := by
          rw [Real.rpow_def_of_pos (mul_pos hβ hlogT_pos), mul_comm (Real.log _)]
      _ ≤ Real.exp (64 * k ^ 2) * ((2 * β_K) * L_T T) ^ (k ^ 2) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (mul_pos hβ hlogT_pos).le hprod_le (sq_nonneg k)) (Real.exp_pos _).le
      _ = Real.exp (64 * k ^ 2) * (2 * β_K) ^ (k ^ 2) * (L_T T) ^ (k ^ 2) := by
          rw [Real.mul_rpow (by positivity) hLT.le]; ring
  have hLT_pow : L_T T * (L_T T) ^ (k ^ 2) = (L_T T) ^ (1 + k ^ 2) := by rw [Real.rpow_add hLT, Real.rpow_one]
  calc M_hor_subset k T (alpha0 T) S
      ≤ (56 * C_bfm * C_k * E_bfh * T * L_T T) * E_K := hsum56
    _ ≤ (56 * C_bfm * C_k * E_bfh * T * L_T T) * (Real.exp (64 * k ^ 2) * (2 * β_K) ^ (k ^ 2) * (L_T T) ^ (k ^ 2)) :=
        mul_le_mul_of_nonneg_left hEK_le (by positivity)
    _ = 56 * C_bfm * C_k * (E_bfh * Real.exp (64 * k ^ 2)) * (2 * β_K) ^ (k ^ 2) * T * (L_T T * (L_T T) ^ (k ^ 2)) := by ring
    _ = 56 * C_bfm * C_k * Real.exp (2 * k * (C₂_bfh / β_K + C_const) + 1 / (50 * β_K) + 64 * k ^ 2) *
          (2 * β_K) ^ (k ^ 2) * T * (L_T T) ^ (1 + k ^ 2) := by rw [← Real.exp_add, hLT_pow]

/-- **Master Shaved Unweighted-Partition Negative Moment Theorem (`shaved_harper_J_neg_subset_bound`):**
Composes `MultiscaleBulk.Bulk.J_neg_subset_le_M_hor_B2` with `shaved_harper_M_hor_subset_bound` to bound
`J_neg_subset k T S` with exact `(L_T T)^{(k - 1)²}` and pure-constant `S_var = 64`. -/
theorem shaved_harper_J_neg_subset_bound :
    ∃ C_bfm T_bfm : ℝ, 0 < C_bfm ∧ 1000 ≤ T_bfm ∧
      ∀ {k C₀ C₂_bfh C₂_grid C_const β_K r A_step M_w lam ε c_β T : ℝ} {K : ℕ} {S : Set ℂ},
        RiemannHypothesis →
        1 < k → 1 ≤ C₀ → S ⊆ B_2 T C₀ →
        0 ≤ C₂_bfh → C₂_bfh ≤ C₂_grid → 100 ≤ C₂_grid → 0 ≤ C_const →
        0 < β_K → β_K ≤ 1 / 64 → 1 < r → r ≤ 2 → r - 1 = 1 / (2 * k * C₂_grid) →
        1 ≤ A_step → 2 * Real.sqrt (r - 1) * Real.exp (k * C₂_grid + 20) ≤ A_step →
        1 ≤ M_w → 0 < lam → lam ≤ 1 / 4 → Z_lam lam ≤ C₂_grid →
        0 < ε → ε = 1 / (4 * k * C₂_grid) →
        β_K ≤ ε / 16 → β_K ≤ (r - 1) ^ 2 / 4 →
        10 * k ^ 2 * A_step * Real.sqrt β_K ≤ 1 / 100 →
        16 * k * A_step / (r - 1) * Real.sqrt β_K ≤ 1 →
        4000 * k * C₂_grid ^ (-(1 / 2 : ℝ)) * Real.exp (k * C₂_grid + 20) * Real.sqrt β_K ≤ 1 / 500 →
        400 * k * C₂_grid * Real.exp (k * C₂_grid + 20) * Real.sqrt β_K ≤ 1 / 500 →
        0 < c_β → c_β ≤ Real.exp (-(128 * k * C₂_grid + 128)) →
        T_bfm ≤ T →
        max 1024 ((41 * (k ^ 2 + k + 10) * M_w ^ 3) ^ 5) ≤ L_2 T →
        (2 / 3 : ℝ) * Real.log T ≤ L_T T →
        genBeta β_K r K 0 ≤ c_β / (L_2 T) ^ 2 →
        genBetaMin lam T ≤ genBeta β_K r K 0 →
        Real.exp 4 ≤ T ^ genBetaMin lam T →
        32 / Real.log (genCutoff β_K r K T 0) ≤ r - 1 →
        2 * (L_2 T) ^ 2 ≤ genCutoff β_K r K T 0 →
        (2 * Real.log (2 * (L_2 T) ^ 2) / Real.log (genCutoff β_K r K T 0)) * (10 + 2 * Z_lam lam) ≤ 1 →
        ((2 ^ sqStart (3 * k) : ℕ) : ℝ) ≤ 2 * (L_2 T) ^ 2 →
        408 * k * C₂_grid * (L_2 T) ^ 2 ≤ (1 / 500 : ℝ) * Real.log T →
        24000000 * k ^ 2 * C₂_grid ^ 2 * genBeta β_K r K 0 * L_2 T ≤ Real.exp (-(96 * k * C₂_grid + 64)) →
        16 * (C_const + 1) ≤ genV0 C₂_grid β_K r K →
        64 * C₂_grid ≤ genV0 C₂_grid β_K r K →
        3 * M_w * (Real.log T) ^ (3 / 4 : ℝ) + C_const ≤ C₂_grid / genBetaMin lam T →
        48 * (2 * k + 1) * (genBeta β_K r K 0) ^ (1 / 4 : ℝ) ≤ ε / 8 →
        96 * (2 * k + 1) * A_step / (r - 1) * Real.sqrt β_K ≤ ε / 8 →
        8 * (L_2 T) ^ 2 * Real.log (2 * (L_2 T) ^ 2) ≤ (ε / 4) * Real.log T →
        640 * (20 * (k ^ 2 + k + 10) * M_w * L_2 T + L_2 T + 2) ≤ ε * Real.log T →
        2 * L_2 T + 4 ≤ (ε / 2) * Real.log T →
        (2 * k) * (Real.log (T ^ β_K) + Real.log 4 + 4) +
          100 * (2 * k) ^ 2 * Real.exp ((2 * k) / 2) ≤ Real.log T →
        8 * M_w ^ 2 * L_2 T / (C₂_grid * genV0 C₂_grid β_K r K) ≤ Real.exp (-(96 * k * C₂_grid + 64 * C₂_grid)) →
        (∀ lam_eff u, lam ≤ lam_eff → 0 < u → u ≤ 1 → |w_lambda lam_eff u| ≤ M_w) →
        (∀ ρ ∈ zerosFinset T, ρ ∈ S → ∀ β : ℝ, genBetaMin lam T ≤ β → β ≤ β_K →
          W_delta (alpha0 T) ρ.im ≤
            (P_x (T ^ β) (shiftDelta T lam β) (((1 / 2 : ℝ) : ℂ) + (ρ.im : ℂ) * Complex.I) +
             Q_sq_x (T ^ β) (shiftDelta T lam β) (((1 / 2 : ℝ) : ℂ) + (ρ.im : ℂ) * Complex.I)).re +
              C₂_bfh / β + C_const) →
        J_neg_subset k T S ≤
          (2 * Real.pi * Real.exp (1 - Real.pi)) ^ (2 * k) * C₀ ^ k *
            (56 * C_bfm * Real.exp (2 * k * ((sqStart (3 * k) : ℝ) + 80) + 2) *
              Real.exp (2 * k * (C₂_bfh / β_K + C_const) + 1 / (50 * β_K) + 64 * k ^ 2) *
              (2 * β_K) ^ (k ^ 2)) * T * (L_T T) ^ ((k - 1) ^ 2) := by
  obtain ⟨C_bfm, T_bfm, hCbfm, hTbfm, hM⟩ := shaved_harper_M_hor_subset_bound
  refine ⟨C_bfm, T_bfm, hCbfm, hTbfm, ?_⟩
  intro k C₀ C₂_bfh C₂_grid C_const β_K r A_step M_w lam ε c_β T K S hRH hk hC₀ hSB2
    hC2bfh0 hC2_le hC2 hCconst hβ hβ64 hr1 hr2 hr_eq hA1 hA_ge hMw1 hlam0 hlam4 hZ hε0 hε_eq
    hβ_hi hβ_small hPeel_top hPeel_low hTopB_small hLowB_small hc0 hc_small hT hL2_big hL_ratio
    hβ0_cβ hβmin_le hx_min_e4 hlog_x0 hx0_sp hsmall_sp hm0_le hTiny_small hB0_small hCconst_le
    hV0_64 hVmax_big hElen0 hElen1 hSmallLen hlogT_big hXlen_T hkeff_2k hreg4_small hMw hBFH_S
  have hT1000 : 1000 ≤ T := le_trans hTbfm hT
  have hLT : 0 < L_T T := L_T_pos (by linarith [Real.pi_lt_four])
  have hJ := J_neg_subset_le_M_hor_B2 hRH (k := k) (by linarith) hC₀ hT1000 hSB2
  have hMb := hM hRH hk hC2bfh0 hC2_le hC2 hCconst hβ hβ64 hr1 hr2 hr_eq hA1 hA_ge hMw1 hlam0 hlam4 hZ
    hε0 hε_eq hβ_hi hβ_small hPeel_top hPeel_low hTopB_small hLowB_small hc0 hc_small hT hL2_big hL_ratio
    hβ0_cβ hβmin_le hx_min_e4 hlog_x0 hx0_sp hsmall_sp hm0_le hTiny_small hB0_small hCconst_le hV0_64
    hVmax_big hElen0 hElen1 hSmallLen hlogT_big hXlen_T hkeff_2k hreg4_small hMw hBFH_S
  have hLT_comb : (L_T T) ^ (-(2 * k)) * (L_T T) ^ (1 + k ^ 2) = (L_T T) ^ ((k - 1) ^ 2) := by
    rw [← Real.rpow_add hLT]; congr 1; ring
  have hpre_nn : 0 ≤ (2 * Real.pi * Real.exp (1 - Real.pi)) ^ (2 * k) * C₀ ^ k * (L_T T) ^ (-(2 * k)) := by positivity
  calc J_neg_subset k T S
      ≤ (2 * Real.pi * Real.exp (1 - Real.pi)) ^ (2 * k) * C₀ ^ k * (L_T T) ^ (-(2 * k)) *
          M_hor_subset k T (alpha0 T) S := hJ
    _ ≤ (2 * Real.pi * Real.exp (1 - Real.pi)) ^ (2 * k) * C₀ ^ k * (L_T T) ^ (-(2 * k)) *
          (56 * C_bfm * Real.exp (2 * k * ((sqStart (3 * k) : ℝ) + 80) + 2) *
            Real.exp (2 * k * (C₂_bfh / β_K + C_const) + 1 / (50 * β_K) + 64 * k ^ 2) *
            (2 * β_K) ^ (k ^ 2) * T * (L_T T) ^ (1 + k ^ 2)) := mul_le_mul_of_nonneg_left hMb hpre_nn
    _ = (2 * Real.pi * Real.exp (1 - Real.pi)) ^ (2 * k) * C₀ ^ k *
          (56 * C_bfm * Real.exp (2 * k * ((sqStart (3 * k) : ℝ) + 80) + 2) *
            Real.exp (2 * k * (C₂_bfh / β_K + C_const) + 1 / (50 * β_K) + 64 * k ^ 2) *
            (2 * β_K) ^ (k ^ 2)) * T * ((L_T T) ^ (-(2 * k)) * (L_T T) ^ (1 + k ^ 2)) := by ring
    _ = _ := by rw [hLT_comb]

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Non-vacuity witness: universal shaved-Harper constants `(C_bfm, T_bfm)` exist with `0 < C_bfm`, `1000 ≤ T_bfm`. -/
example : ∃ C_bfm T_bfm : ℝ, 0 < C_bfm ∧ 1000 ≤ T_bfm := by
  obtain ⟨C, T, hC, hT, _⟩ := shaved_harper_J_neg_subset_bound
  exact ⟨C, T, hC, hT⟩

end MultiscaleBulk.ShavedHarper
