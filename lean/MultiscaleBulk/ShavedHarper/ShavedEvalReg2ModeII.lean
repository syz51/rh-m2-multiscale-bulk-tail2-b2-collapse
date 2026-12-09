/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import MultiscaleBulk.ShavedHarper.ShavedEvalReg2ModeI
import MultiscaleBulk.ShavedHarper.ShavedSqMajorant

/-!
# Shaved Unweighted-Partition Harper — Mode-II Region-2 Evaluator (`ShavedEvalReg2ModeII`)

100% pure-Mathlib (`Bucket B = 0`, zero `sorry`, zero custom axioms) Region-2 evaluator for Mode-II
failing prime polynomials (`P_fail` disjoint from `E` and small `sqShell x_ℓ m` only, `X_fail² ≤ T^{1-ε}`,
serving 2C-low and 2C-B0 without requiring large prime-square disjointness).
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

/-- Branch 3 helper for `sh_eval_reg2_modeII_le`. -/
private lemma sh_eval_reg2_modeII_B3
    {C_bfm k β_K r A_step M_w lam ε T : ℝ} {K ℓ q_fail X_fail : ℕ}
    {S P_fail : Finset ℕ} {c_fail : ℕ → ℂ} {B_fail E_pre δ_dec : ℝ}
    (hCbfm : 0 < C_bfm) (hk : 0 < k) (hβ : 0 < β_K) (hβ1 : β_K ≤ 1) (hr1 : 1 < r)
    (hMw1 : 1 ≤ M_w) (hlam : 0 < lam) (hε0 : 0 < ε) (hε4 : ε ≤ 1 / 4)
    (hβ_hi : β_K ≤ ε / 16) (hT : 1000 ≤ T)
    (hL2_big : max 1024 ((41 * (k ^ 2 + k + 10) * M_w ^ 3) ^ 5) ≤ L_2 T)
    (hx0 : 4 ≤ genCutoff β_K r K T 0)
    (hElen_2k : (genExpLen (2 * k) β_K r A_step 1 K T ℓ : ℝ) ≤ T ^ (ε / 4))
    (hlogT_big : 640 * (20 * (k ^ 2 + k + 10) * M_w * L_2 T + L_2 T + 2) ≤ ε * Real.log T)
    (hXlen_T : 2 * L_2 T + 4 ≤ (ε / 2) * Real.log T)
    (hkeff_2k : (2 * k) * (Real.log (T ^ β_K) + Real.log 4 + 4) +
      100 * (2 * k) ^ 2 * Real.exp ((2 * k) / 2) ≤ Real.log T)
    (hMw : ∀ lam_eff u, lam ≤ lam_eff → 0 < u → u ≤ 1 → |w_lambda lam_eff u| ≤ M_w)
    (hP_pr : ∀ p ∈ P_fail, Nat.Prime p ∧ (p : ℝ) ≤ T ^ β_K)
    (hP_djE : Disjoint ((Finset.range (ℓ + 1)).biUnion (shBlockFilt β_K r K T S 0)) P_fail)
    (hXf1 : 1 ≤ X_fail) (hXf2_le : ((X_fail ^ 2 : ℕ) : ℝ) ≤ T ^ (1 - ε))
    (hXf2_tr : ∀ n, isSmoothOn P_fail n → n.primeFactorsList.length ≤ 2 * q_fail → n ≤ X_fail ^ 2)
    (hBpos : 0 < B_fail) (hEpre : 0 ≤ E_pre)
    (hdec_F2 : E_pre * (Real.sqrt (dirichletPolyDiag (X_fail ^ 2) (blockHomCoeff P_fail (2 * q_fail) c_fail)) /
      B_fail ^ (2 * q_fail)) ≤ δ_dec)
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
    let x := genCutoff β_K r K T ℓ
    let δ := shiftDelta T lam (genBeta β_K r K ℓ)
    let m_sp := Nat.log 2 ⌊(L_2 T) ^ 2⌋₊
    let m_max := sqMax x
    let F := fun s : ℂ => ∑ p ∈ P_fail, c_fail p * (p : ℂ) ^ (-s)
    E_pre * ∑ ρ ∈ zerosFinset T, (Zeta23.zeroMult ρ : ℝ) *
      ((∑ m ∈ Finset.Icc (m_sp + 1) m_max,
        Real.exp (2 * k * M_w * L_2 T + 1) *
          ‖dirichletPolyAt (genExpLen (2 * k) β_K r A_step 1 K T ℓ)
            (shExpCoeff (2 * k) β_K r A_step K T ℓ S 0) ρ‖ *
          ‖dirichletPolyAt ((2 ^ (2 * (m + 1))) ^ genSqLargeR k M_w ε T m)
            (sqHomCoeff (sqShell x m) (genSqLargeR k M_w ε T m) (c_primeSq x δ)) ρ‖ /
          ((2 : ℝ) ^ (-(m : ℝ) / 10)) ^ genSqLargeR k M_w ε T m) * (‖F ρ‖ / B_fail) ^ (2 * q_fail)) ≤
      2 * C_bfm * T * L_T T * δ_dec := by
  intro x δ m_sp m_max F
  set b_F2 := blockHomCoeff P_fail (2 * q_fail) c_fail
  have hTpos : 0 < T := by linarith
  have hT1 : (1 : ℝ) ≤ T := by linarith
  have hLT : 0 < L_T T := L_T_pos (by linarith [Real.pi_lt_four])
  have hL2 : 1024 ≤ L_2 T := (le_max_left _ _).trans hL2_big
  have hβℓ : 0 < genBeta β_K r K ℓ := genBeta_pos hβ hr1 K ℓ
  have hβℓ_le : genBeta β_K r K ℓ ≤ β_K := genBeta_le_top hβ hr1 K ℓ
  have hx4 : 4 ≤ x := hx0.trans (genCutoff_mono hβ hr1 hT1 K (Nat.zero_le ℓ))
  have hxK1 : 1 ≤ T ^ β_K := Real.one_le_rpow hT1 hβ.le
  have hxK_leT : T ^ β_K ≤ T := (Real.rpow_le_rpow_of_exponent_le hT1 hβ1).trans_eq (Real.rpow_one T)
  have hCTL_nn : 0 ≤ C_bfm * T * L_T T := by positivity
  have hF2_tr : ∀ n, X_fail ^ 2 < n → b_F2 n = 0 := fun n hgt => by
    unfold b_F2 blockHomCoeff
    have hnot : ¬(isSmoothOn P_fail n ∧ n.primeFactorsList.length = 2 * q_fail) := by rintro ⟨hsm, hlen⟩; have := hXf2_tr n hsm hlen.le; omega
    simp [hnot]
  have hF2_ev : ∀ s : ℂ, dirichletPolyAt (X_fail ^ 2) b_F2 s = (F s) ^ (2 * q_fail) := fun s =>
    dirichletPolyAt_blockHom_eq (fun p hp => (hP_pr p hp).1) (2 * q_fail) (X_fail ^ 2) c_fail s hXf2_tr
  have hll_le : Real.log (Real.log x) ≤ L_2 T :=
    Real.log_le_log (Real.log_pos (by linarith)) (Real.log_le_log (by linarith)
      ((Real.rpow_le_rpow_of_exponent_le hT1 hβℓ_le).trans hxK_leT))
  have hE2kF2_bfm : ∑ ρ ∈ zerosFinset T, (Zeta23.zeroMult ρ : ℝ) *
        ‖dirichletPolyAt (genExpLen (2 * k) β_K r A_step 1 K T ℓ * X_fail ^ 2)
          (dirichletConv (shExpCoeff (2 * k) β_K r A_step K T ℓ S 0) b_F2) ρ‖ ^ 2 ≤
      C_bfm * T * L_T T * (Real.exp ((2 * k) ^ 2 * (Real.log (Real.log x) + 64)) * dirichletPolyDiag (X_fail ^ 2) b_F2) := by
    have hX1_2 := two_le_genExpLen (k' := 2 * k) (A_step := A_step) (M_w := 1) (ℓ := ℓ) hβ hr1 hT hx0
    have hXf2_1 : 1 ≤ X_fail ^ 2 := by nlinarith
    have hX_le : ((genExpLen (2 * k) β_K r A_step 1 K T ℓ * X_fail ^ 2 : ℕ) : ℝ) ≤ T ^ (1 - ε / 2) := by
      rw [Nat.cast_mul]
      calc _ ≤ T ^ (ε / 4) * T ^ (1 - ε) := mul_le_mul hElen_2k hXf2_le (Nat.cast_nonneg _) (by positivity)
        _ = T ^ (1 - 3 * ε / 4) := by rw [← Real.rpow_add hTpos]; congr 1; ring
        _ ≤ T ^ (1 - ε / 2) := Real.rpow_le_rpow_of_exponent_le hT1 (by linarith)
    have hB_u : ∀ p ∈ ((Finset.range (ℓ + 1)).biUnion (shBlockFilt β_K r K T S 0)) ∪ P_fail, (p : ℝ) ≤ T ^ β_K :=
      fun p hp => (Finset.mem_union.mp hp).elim (shBlockFilt_biUnion_le_xK hβ hr1 hT hx0 p) (fun h => (hP_pr p h).2)
    have hX_ge2 : 2 ≤ genExpLen (2 * k) β_K r A_step 1 K T ℓ * X_fail ^ 2 :=
      hX1_2.trans (Nat.le_mul_of_pos_right _ (by omega : 0 < X_fail ^ 2))
    have hbfm := hBFM (genExpLen (2 * k) β_K r A_step 1 K T ℓ * X_fail ^ 2) (T ^ β_K) (2 * k)
      (dirichletConv (shExpCoeff (2 * k) β_K r A_step K T ℓ S 0) b_F2)
      hX_ge2 hxK1 hxK_leT (by positivity)
      (bfm_Xlen_of_rpow (le_trans (by norm_num) hX_ge2) hT hε0 hε4 hX_le hXlen_T) hkeff_2k
      (vanish_of_smoothOn_le hB_u (dirichletConv_smooth (shExpCoeff_smooth _ _ _ _ _ _ _ _ _) (gen_blockHomCoeff_smooth _ _ _)))
      (dirichletConv_prime_pow_rec hP_djE (by positivity) (shExpCoeff_smooth _ _ _ _ _ _ _ _ _) (gen_blockHomCoeff_smooth _ _ _)
        (shExpCoeff_prime_pow_rec (by positivity) hβ hr1 hT)
        (fun p r' n hp hr' hn han => by dsimp only [b_F2] at han ⊢; rw [blockHomCoeff_prime_pow_zero p r' n hp hr' hn han, norm_zero]; positivity))
    have hdiag_eq := dirichletPolyDiag_dirichletConv
      (X₁ := genExpLen (2 * k) β_K r A_step 1 K T ℓ) (X₂ := X_fail ^ 2) hP_djE le_rfl
      (shExpCoeff_smooth _ _ _ _ _ _ _ _ _) (gen_blockHomCoeff_smooth _ _ _)
      (shExpCoeff_trunc hβ hr1 hT hx0) hF2_tr
    exact hbfm.trans (mul_le_mul_of_nonneg_left (hdiag_eq ▸
      mul_le_mul_of_nonneg_right (shExpCoeff_diag_le hβ hr1 hT hx0) (dirichletPolyDiag_nonneg _ _)) hCTL_nn)
  have hterm : ∀ m ∈ Finset.Icc (m_sp + 1) m_max,
      Real.exp (2 * k * M_w * L_2 T + 1) / ((2 : ℝ) ^ (-(m : ℝ) / 10)) ^ genSqLargeR k M_w ε T m *
        ∑ ρ ∈ zerosFinset T, (Zeta23.zeroMult ρ : ℝ) *
          (‖dirichletPolyAt (genExpLen (2 * k) β_K r A_step 1 K T ℓ)
              (shExpCoeff (2 * k) β_K r A_step K T ℓ S 0) ρ‖ *
           ‖dirichletPolyAt ((2 ^ (2 * (m + 1))) ^ genSqLargeR k M_w ε T m)
              (sqHomCoeff (sqShell x m) (genSqLargeR k M_w ε T m) (c_primeSq x δ)) ρ‖ *
           ‖F ρ‖ ^ (2 * q_fail)) ≤
      ((2 : ℝ) ^ (-(m : ℝ)) + 1 / (2 * Real.log T)) *
        (C_bfm * T * L_T T * Real.sqrt (dirichletPolyDiag (X_fail ^ 2) b_F2)) := by
    intro m hm
    obtain ⟨hm_lo, hm_hi⟩ := Finset.mem_Icc.mp hm
    set r_m := genSqLargeR k M_w ε T m
    have hm_gt : (L_2 T) ^ 2 < ((2 ^ m : ℕ) : ℝ) := by
      have h1 : ⌊(L_2 T) ^ 2⌋₊ < 2 ^ m := (Nat.lt_pow_succ_log_self one_lt_two _).trans_le (Nat.pow_le_pow_right (by norm_num) hm_lo)
      have h2 := Nat.lt_floor_add_one ((L_2 T) ^ 2)
      have h3 : (⌊(L_2 T) ^ 2⌋₊ : ℝ) + 1 ≤ ((2 ^ m : ℕ) : ℝ) := by exact_mod_cast h1
      linarith
    obtain ⟨hrm1, hQ_diag⟩ := sqHom_large_diag_and_rm hβ hr1 hMw1 hlam hβ_hi hT hL2 hx0 hlogT_big hMw hm_hi
    have hXQ_2 : 2 ≤ (2 ^ (2 * (m + 1))) ^ r_m :=
      le_trans (by norm_num : 2 ≤ 2 ^ 2)
        ((Nat.pow_le_pow_right (by norm_num) (by omega : 2 ≤ 2 * (m + 1))).trans (Nat.le_self_pow (by omega : r_m ≠ 0) _))
    have hQ_bfm := hHom ((2 ^ (2 * (m + 1))) ^ r_m) (2 * r_m) (sqHomCoeff (sqShell x m) r_m (c_primeSq x δ)) hXQ_2
      (bfm_Xlen_of_rpow (le_trans (by norm_num) hXQ_2) hT hε0 hε4
        ((genSqLargeLen_le hε0 hT m).trans (Real.rpow_le_rpow_of_exponent_le hT1 (by linarith))) hXlen_T)
      sqHomCoeff_homogeneous
    have heq_inner : ∑ ρ ∈ zerosFinset T, (Zeta23.zeroMult ρ : ℝ) *
          (‖dirichletPolyAt (genExpLen (2 * k) β_K r A_step 1 K T ℓ)
              (shExpCoeff (2 * k) β_K r A_step K T ℓ S 0) ρ‖ *
           ‖dirichletPolyAt ((2 ^ (2 * (m + 1))) ^ r_m) (sqHomCoeff (sqShell x m) r_m (c_primeSq x δ)) ρ‖ *
           ‖F ρ‖ ^ (2 * q_fail)) =
        ∑ ρ ∈ zerosFinset T, (Zeta23.zeroMult ρ : ℝ) *
          (‖dirichletPolyAt (genExpLen (2 * k) β_K r A_step 1 K T ℓ * X_fail ^ 2)
              (dirichletConv (shExpCoeff (2 * k) β_K r A_step K T ℓ S 0) b_F2) ρ‖ *
           ‖dirichletPolyAt ((2 ^ (2 * (m + 1))) ^ r_m) (sqHomCoeff (sqShell x m) r_m (c_primeSq x δ)) ρ‖) :=
      Finset.sum_congr rfl fun ρ _ => by
        rw [dirichletPolyAt_dirichletConv le_rfl (shExpCoeff_trunc hβ hr1 hT hx0) hF2_tr ρ,
          hF2_ev ρ, norm_mul, norm_pow]; ring
    rw [heq_inner]
    have hCS := weighted_cauchy_schwarz (zerosFinset T) (fun ρ => (Zeta23.zeroMult ρ : ℝ))
      (fun ρ => ‖dirichletPolyAt (genExpLen (2 * k) β_K r A_step 1 K T ℓ * X_fail ^ 2)
        (dirichletConv (shExpCoeff (2 * k) β_K r A_step K T ℓ S 0) b_F2) ρ‖)
      (fun ρ => ‖dirichletPolyAt ((2 ^ (2 * (m + 1))) ^ r_m)
        (sqHomCoeff (sqShell x m) r_m (c_primeSq x δ)) ρ‖)
      (fun _ _ => Nat.cast_nonneg _) (fun _ _ => norm_nonneg _) (fun _ _ => norm_nonneg _)
    have hsqrt_E : Real.sqrt (∑ ρ ∈ zerosFinset T, (Zeta23.zeroMult ρ : ℝ) *
          ‖dirichletPolyAt (genExpLen (2 * k) β_K r A_step 1 K T ℓ * X_fail ^ 2)
            (dirichletConv (shExpCoeff (2 * k) β_K r A_step K T ℓ S 0) b_F2) ρ‖ ^ 2) ≤
        Real.sqrt (C_bfm * T * L_T T) * Real.exp (2 * k ^ 2 * (L_2 T + 64)) * Real.sqrt (dirichletPolyDiag (X_fail ^ 2) b_F2) := by
      refine (Real.sqrt_le_sqrt hE2kF2_bfm).trans ?_
      rw [Real.sqrt_mul hCTL_nn, Real.sqrt_mul (Real.exp_pos _).le, ← Real.exp_half, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (by
          have h1 : Real.log (Real.log x) + 64 ≤ L_2 T + 64 := by linarith
          have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 2 * k ^ 2 by positivity)
          linarith)) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
    have hden_pos : 0 < ((2 : ℝ) ^ (-(m : ℝ) / 10)) ^ r_m := by positivity
    have hdec := genSqLarge_decay_le hk hMw1 hε0 hβℓ (hβℓ_le.trans hβ_hi) hT hm_gt hm_hi hL2_big hlogT_big
    have hsqrt_Q : Real.sqrt (∑ ρ ∈ zerosFinset T, (Zeta23.zeroMult ρ : ℝ) *
          ‖dirichletPolyAt ((2 ^ (2 * (m + 1))) ^ r_m)
            (sqHomCoeff (sqShell x m) r_m (c_primeSq x δ)) ρ‖ ^ 2) / ((2 : ℝ) ^ (-(m : ℝ) / 10)) ^ r_m ≤
        Real.sqrt (C_bfm * T * L_T T) *
          (((2 : ℝ) ^ (-(m : ℝ)) + 1 / (2 * Real.log T)) * Real.exp (-20 * (k ^ 2 + k + 10) * M_w * L_2 T)) := by
      have h1 : Real.sqrt (∑ ρ ∈ zerosFinset T, (Zeta23.zeroMult ρ : ℝ) *
            ‖dirichletPolyAt ((2 ^ (2 * (m + 1))) ^ r_m)
              (sqHomCoeff (sqShell x m) r_m (c_primeSq x δ)) ρ‖ ^ 2) ≤
          Real.sqrt (C_bfm * T * L_T T) * Real.sqrt (((r_m : ℝ) * (M_w ^ 2 * (2 : ℝ) ^ (-(m : ℝ)))) ^ r_m) := by
        refine (Real.sqrt_le_sqrt (hQ_bfm.trans (mul_le_mul_of_nonneg_left hQ_diag hCTL_nn))).trans_eq (Real.sqrt_mul hCTL_nn _)
      have hdiv : Real.sqrt (((r_m : ℝ) * (M_w ^ 2 * (2 : ℝ) ^ (-(m : ℝ)))) ^ r_m) / ((2 : ℝ) ^ (-(m : ℝ) / 10)) ^ r_m =
          Real.sqrt ((((r_m : ℝ) * (M_w ^ 2 * (2 : ℝ) ^ (-(m : ℝ)))) / ((2 : ℝ) ^ (-(m : ℝ) / 10)) ^ 2) ^ r_m) := by
        rw [← Real.sqrt_sq hden_pos.le, ← Real.sqrt_div (by positivity), ← pow_mul, mul_comm r_m 2, pow_mul, div_pow]
      calc _ ≤ Real.sqrt (C_bfm * T * L_T T) * (Real.sqrt (((r_m : ℝ) * (M_w ^ 2 * (2 : ℝ) ^ (-(m : ℝ)))) ^ r_m) /
            ((2 : ℝ) ^ (-(m : ℝ) / 10)) ^ r_m) := by rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right h1 hden_pos.le
        _ = _ := by rw [hdiv]
        _ ≤ _ := mul_le_mul_of_nonneg_left hdec (Real.sqrt_nonneg _)
    have hexp_kill : Real.exp (2 * k * M_w * L_2 T + 1) * Real.exp (2 * k ^ 2 * (L_2 T + 64)) *
        Real.exp (-20 * (k ^ 2 + k + 10) * M_w * L_2 T) ≤ 1 := by
      rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_one_iff]
      have hL2_pos : 0 ≤ L_2 T := by linarith
      have hML : 1024 ≤ M_w * L_2 T := by
        calc (1024 : ℝ) = 1 * 1024 := by ring
          _ ≤ M_w * L_2 T := mul_le_mul hMw1 hL2 (by norm_num) (by linarith)
      have h1 : 2 * k * M_w * L_2 T ≤ 20 * k * (M_w * L_2 T) := by
        have : 0 ≤ k * (M_w * L_2 T) := by positivity
        linarith
      have h2 : 2 * k ^ 2 * (L_2 T + 64) ≤ 20 * k ^ 2 * (M_w * L_2 T) := by
        have hL64 : L_2 T + 64 ≤ 10 * (M_w * L_2 T) := by
          have : L_2 T ≤ M_w * L_2 T := le_mul_of_one_le_left hL2_pos hMw1
          linarith
        have := mul_le_mul_of_nonneg_left hL64 (show 0 ≤ 2 * k ^ 2 by positivity)
        linarith
      linarith
    calc _ ≤ Real.exp (2 * k * M_w * L_2 T + 1) *
          ((Real.sqrt (C_bfm * T * L_T T) * Real.exp (2 * k ^ 2 * (L_2 T + 64)) * Real.sqrt (dirichletPolyDiag (X_fail ^ 2) b_F2)) *
           (Real.sqrt (C_bfm * T * L_T T) *
              (((2 : ℝ) ^ (-(m : ℝ)) + 1 / (2 * Real.log T)) * Real.exp (-20 * (k ^ 2 + k + 10) * M_w * L_2 T)))) := by
          rw [div_mul_eq_mul_div, mul_div_assoc]
          exact mul_le_mul_of_nonneg_left ((div_le_div_of_nonneg_right hCS hden_pos.le).trans
            (by rw [mul_div_assoc]; exact mul_le_mul hsqrt_E hsqrt_Q (by positivity) (by positivity))) (Real.exp_pos _).le
      _ = (Real.exp (2 * k * M_w * L_2 T + 1) * Real.exp (2 * k ^ 2 * (L_2 T + 64)) *
            Real.exp (-20 * (k ^ 2 + k + 10) * M_w * L_2 T)) *
          ((Real.sqrt (C_bfm * T * L_T T) * Real.sqrt (C_bfm * T * L_T T)) *
            Real.sqrt (dirichletPolyDiag (X_fail ^ 2) b_F2) * ((2 : ℝ) ^ (-(m : ℝ)) + 1 / (2 * Real.log T))) := by ring
      _ ≤ 1 * ((C_bfm * T * L_T T) * Real.sqrt (dirichletPolyDiag (X_fail ^ 2) b_F2) *
            ((2 : ℝ) ^ (-(m : ℝ)) + 1 / (2 * Real.log T))) := by
          have hlogT_nn : 0 ≤ Real.log T := Real.log_nonneg hT1
          rw [Real.mul_self_sqrt hCTL_nn]; exact mul_le_mul_of_nonneg_right hexp_kill (by positivity)
      _ = _ := by ring
  have hrew3 : E_pre * ∑ ρ ∈ zerosFinset T, (Zeta23.zeroMult ρ : ℝ) *
        ((∑ m ∈ Finset.Icc (m_sp + 1) m_max,
          Real.exp (2 * k * M_w * L_2 T + 1) *
            ‖dirichletPolyAt (genExpLen (2 * k) β_K r A_step 1 K T ℓ)
              (shExpCoeff (2 * k) β_K r A_step K T ℓ S 0) ρ‖ *
            ‖dirichletPolyAt ((2 ^ (2 * (m + 1))) ^ genSqLargeR k M_w ε T m)
              (sqHomCoeff (sqShell x m) (genSqLargeR k M_w ε T m) (c_primeSq x δ)) ρ‖ /
            ((2 : ℝ) ^ (-(m : ℝ) / 10)) ^ genSqLargeR k M_w ε T m) * (‖F ρ‖ / B_fail) ^ (2 * q_fail)) =
      (E_pre / B_fail ^ (2 * q_fail)) *
        ∑ m ∈ Finset.Icc (m_sp + 1) m_max,
          Real.exp (2 * k * M_w * L_2 T + 1) / ((2 : ℝ) ^ (-(m : ℝ) / 10)) ^ genSqLargeR k M_w ε T m *
            ∑ ρ ∈ zerosFinset T, (Zeta23.zeroMult ρ : ℝ) *
              (‖dirichletPolyAt (genExpLen (2 * k) β_K r A_step 1 K T ℓ)
                  (shExpCoeff (2 * k) β_K r A_step K T ℓ S 0) ρ‖ *
               ‖dirichletPolyAt ((2 ^ (2 * (m + 1))) ^ genSqLargeR k M_w ε T m)
                  (sqHomCoeff (sqShell x m) (genSqLargeR k M_w ε T m) (c_primeSq x δ)) ρ‖ *
               ‖F ρ‖ ^ (2 * q_fail)) := by
    simp_rw [div_pow, Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm (s := zerosFinset T)]
    refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun ρ _ => by ring
  rw [hrew3]
  calc _ ≤ (E_pre / B_fail ^ (2 * q_fail)) *
          (2 * (C_bfm * T * L_T T * Real.sqrt (dirichletPolyDiag (X_fail ^ 2) b_F2))) := by
        refine mul_le_mul_of_nonneg_left ?_ (div_nonneg hEpre (pow_nonneg hBpos.le _))
        calc _ ≤ ∑ m ∈ Finset.Icc (m_sp + 1) m_max, ((2 : ℝ) ^ (-(m : ℝ)) + 1 / (2 * Real.log T)) *
              (C_bfm * T * L_T T * Real.sqrt (dirichletPolyDiag (X_fail ^ 2) b_F2)) := Finset.sum_le_sum hterm
          _ = (∑ m ∈ Finset.Icc (m_sp + 1) m_max, _) * _ := (Finset.sum_mul _ _ _).symm
          _ ≤ 2 * _ := mul_le_mul_of_nonneg_right (sh_b3_sum_tail hT (hβℓ_le.trans hβ1) m_sp) (by positivity)
    _ = (2 * C_bfm * T * L_T T) * (E_pre * (Real.sqrt (dirichletPolyDiag (X_fail ^ 2) b_F2) / B_fail ^ (2 * q_fail))) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hdec_F2 (by positivity)

theorem sh_eval_reg2_modeII_le
    {C_bfm k β_K r A_step M_w lam ε T : ℝ} {K ℓ q_fail X_fail : ℕ}
    {S P_fail : Finset ℕ} {c_fail : ℕ → ℂ} {B_fail E_pre δ_dec : ℝ}
    (hCbfm : 0 < C_bfm) (hk : 0 < k) (hβ : 0 < β_K) (hβ1 : β_K ≤ 1) (hr1 : 1 < r)
    (hMw1 : 1 ≤ M_w) (hlam : 0 < lam) (hε0 : 0 < ε) (hε4 : ε ≤ 1 / 4)
    (hβ_hi : β_K ≤ ε / 16) (hT : 1000 ≤ T)
    (hL2_big : max 1024 ((41 * (k ^ 2 + k + 10) * M_w ^ 3) ^ 5) ≤ L_2 T)
    (hx0 : 4 ≤ genCutoff β_K r K T 0)
    (hsmall_sp : (2 * Real.log (2 * (L_2 T) ^ 2) / Real.log (genCutoff β_K r K T 0)) * (10 + 2 * Z_lam lam) ≤ 1)
    (hElen_k : (genExpLen k β_K r A_step 1 K T ℓ : ℝ) ≤ T ^ (ε / 4))
    (hElen_2k : (genExpLen (2 * k) β_K r A_step 1 K T ℓ : ℝ) ≤ T ^ (ε / 4))
    (hSmallLen : 8 * (L_2 T) ^ 2 * Real.log (2 * (L_2 T) ^ 2) ≤ (ε / 4) * Real.log T)
    (hlogT_big : 640 * (20 * (k ^ 2 + k + 10) * M_w * L_2 T + L_2 T + 2) ≤ ε * Real.log T)
    (hXlen_T : 2 * L_2 T + 4 ≤ (ε / 2) * Real.log T)
    (hkeff_2k : (2 * k) * (Real.log (T ^ β_K) + Real.log 4 + 4) +
      100 * (2 * k) ^ 2 * Real.exp ((2 * k) / 2) ≤ Real.log T)
    (hMw : ∀ lam_eff u, lam ≤ lam_eff → 0 < u → u ≤ 1 → |w_lambda lam_eff u| ≤ M_w)
    (hP_pr : ∀ p ∈ P_fail, Nat.Prime p ∧ (p : ℝ) ≤ T ^ β_K)
    (hP_djE : Disjoint ((Finset.range (ℓ + 1)).biUnion (shBlockFilt β_K r K T S 0)) P_fail)
    (hP_djSq : ∀ m ≤ Nat.log 2 ⌊(L_2 T) ^ 2⌋₊, Disjoint (sqShell (genCutoff β_K r K T ℓ) m) P_fail)
    (hXf1 : 1 ≤ X_fail) (hXf2_le : ((X_fail ^ 2 : ℕ) : ℝ) ≤ T ^ (1 - ε))
    (hXf_tr : ∀ n, isSmoothOn P_fail n → n.primeFactorsList.length ≤ q_fail → n ≤ X_fail)
    (hXf2_tr : ∀ n, isSmoothOn P_fail n → n.primeFactorsList.length ≤ 2 * q_fail → n ≤ X_fail ^ 2)
    (hBpos : 0 < B_fail) (hEpre : 0 ≤ E_pre)
    (hdec_F1 : E_pre * (dirichletPolyDiag X_fail (blockHomCoeff P_fail q_fail c_fail) / B_fail ^ (2 * q_fail)) ≤ δ_dec)
    (hdec_F2 : E_pre * (Real.sqrt (dirichletPolyDiag (X_fail ^ 2) (blockHomCoeff P_fail (2 * q_fail) c_fail)) /
      B_fail ^ (2 * q_fail)) ≤ δ_dec)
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
    let x := genCutoff β_K r K T ℓ
    let C_k := Real.exp (2 * k * ((sqStart (3 * k) : ℝ) + 80) + 2)
    let F := fun s : ℂ => ∑ p ∈ P_fail, c_fail p * (p : ℂ) ^ (-s)
    E_pre * ∑ ρ ∈ zerosFinset T, (Zeta23.zeroMult ρ : ℝ) *
      (shSqMajorantAt k β_K r A_step M_w lam ε K T ℓ S ρ * (‖F ρ‖ / B_fail) ^ (2 * q_fail)) ≤
      4 * C_bfm * C_k * T * L_T T * Real.exp (k ^ 2 * (Real.log (Real.log x) + 64)) * δ_dec := by
  intro x C_k F
  set δ := shiftDelta T lam (genBeta β_K r K ℓ)
  set m₀ := sqStart (3 * k)
  set m_sp := Nat.log 2 ⌊(L_2 T) ^ 2⌋₊
  set m_max := sqMax x
  set b_F2 := blockHomCoeff P_fail (2 * q_fail) c_fail
  set E_diag := Real.exp (k ^ 2 * (Real.log (Real.log x) + 64))
  have hTpos : 0 < T := by linarith
  have hT1 : (1 : ℝ) ≤ T := by linarith
  have hLT : 0 < L_T T := L_T_pos (by linarith [Real.pi_lt_four])
  have hL2 : 1024 ≤ L_2 T := (le_max_left _ _).trans hL2_big
  have hβℓ : 0 < genBeta β_K r K ℓ := genBeta_pos hβ hr1 K ℓ
  have hβℓ_le : genBeta β_K r K ℓ ≤ β_K := genBeta_le_top hβ hr1 K ℓ
  have hx4 : 4 ≤ x := hx0.trans (genCutoff_mono hβ hr1 hT1 K (Nat.zero_le ℓ))
  have hxK1 : 1 ≤ T ^ β_K := Real.one_le_rpow hT1 hβ.le
  have hxK_leT : T ^ β_K ≤ T := (Real.rpow_le_rpow_of_exponent_le hT1 hβ1).trans_eq (Real.rpow_one T)
  have hCTL_nn : 0 ≤ C_bfm * T * L_T T := by positivity
  have hXf_le : (X_fail : ℝ) ≤ T ^ (1 - ε) :=
    (show (X_fail : ℝ) ≤ ((X_fail ^ 2 : ℕ) : ℝ) by exact_mod_cast (by nlinarith : X_fail ≤ X_fail ^ 2)).trans hXf2_le
  have hkeff_k : k * (Real.log (T ^ β_K) + Real.log 4 + 4) + 100 * k ^ 2 * Real.exp (k / 2) ≤ Real.log T := by
    have : 0 ≤ Real.log (T ^ β_K) + Real.log 4 + 4 := by
      have := Real.log_nonneg hxK1; have := Real.log_nonneg (show (1 : ℝ) ≤ 4 by norm_num); linarith
    have := Real.exp_le_exp.mpr (show k / 2 ≤ (2 * k) / 2 by linarith)
    nlinarith [Real.exp_pos (k / 2)]
  have hB12 := sh_eval_reg2_b12_le hCbfm hk hβ hβ1 hr1 hlam hε0 hε4 hT hL2 hx0 hsmall_sp hElen_k hSmallLen hXlen_T hkeff_k
    hP_pr hP_djE hP_djSq hXf1 hXf_le hXf_tr hBpos hEpre hdec_F1 hBFM
  have hB3 := sh_eval_reg2_modeII_B3 (A_step := A_step) (K := K) (ℓ := ℓ) (S := S)
    hCbfm hk hβ hβ1 hr1 hMw1 hlam hε0 hε4 hβ_hi hT hL2_big hx0
    hElen_2k hlogT_big hXlen_T hkeff_2k hMw hP_pr hP_djE hXf1 hXf2_le hXf2_tr hBpos hEpre hdec_F2 hBFM hHom
  dsimp only at hB3
  have h1_le_Ck : 1 ≤ C_k := Real.one_le_exp (by positivity)
  have h1_le_Ed : 1 ≤ E_diag := Real.one_le_exp (mul_nonneg (sq_nonneg k) (by
    have : 0 ≤ Real.log (Real.log x) := Real.log_nonneg (by
      have := Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9] : Real.exp 1 ≤ x)
      rwa [Real.log_exp] at this)
    linarith))
  have hδ_nn : 0 ≤ δ_dec := le_trans (mul_nonneg hEpre (div_nonneg (dirichletPolyDiag_nonneg _ _) (pow_nonneg hBpos.le _))) hdec_F1
  have hB3_lift : 2 * C_bfm * T * L_T T * δ_dec ≤ 2 * C_bfm * C_k * T * L_T T * E_diag * δ_dec := by
    have h1 : 1 ≤ C_k * E_diag := one_le_mul_of_one_le_of_one_le h1_le_Ck h1_le_Ed
    have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 2 * C_bfm * T * L_T T * δ_dec by positivity)
    linarith
  have hsplit : E_pre * ∑ ρ ∈ zerosFinset T, (Zeta23.zeroMult ρ : ℝ) *
        (shSqMajorantAt k β_K r A_step M_w lam ε K T ℓ S ρ * (‖F ρ‖ / B_fail) ^ (2 * q_fail)) =
      E_pre * ∑ ρ ∈ zerosFinset T, (Zeta23.zeroMult ρ : ℝ) *
        ((C_k * ‖dirichletPolyAt (genExpLen k β_K r A_step 1 K T ℓ)
              (shExpCoeff k β_K r A_step K T ℓ S 0) ρ‖ ^ 2 +
          ∑ m ∈ Finset.Icc m₀ (min m_sp m_max),
            C_k * Real.exp (24 * k * (2 : ℝ) ^ ((m : ℝ) / 2)) *
              ‖dirichletPolyAt (genExpLen k β_K r A_step 1 K T ℓ * (2 ^ (2 * (m + 1))) ^ sqSmallR m)
                (dirichletConv (shExpCoeff k β_K r A_step K T ℓ S (2 ^ (m + 1)))
                  (sqHomCoeff (sqShell x m) (sqSmallR m) (c_primeSq x δ))) ρ‖ ^ 2 /
              ((2 : ℝ) ^ (-(m : ℝ) / 10)) ^ (2 * sqSmallR m)) * (‖F ρ‖ / B_fail) ^ (2 * q_fail)) +
      E_pre * ∑ ρ ∈ zerosFinset T, (Zeta23.zeroMult ρ : ℝ) *
        ((∑ m ∈ Finset.Icc (m_sp + 1) m_max,
          Real.exp (2 * k * M_w * L_2 T + 1) *
            ‖dirichletPolyAt (genExpLen (2 * k) β_K r A_step 1 K T ℓ)
              (shExpCoeff (2 * k) β_K r A_step K T ℓ S 0) ρ‖ *
            ‖dirichletPolyAt ((2 ^ (2 * (m + 1))) ^ genSqLargeR k M_w ε T m)
              (sqHomCoeff (sqShell x m) (genSqLargeR k M_w ε T m) (c_primeSq x δ)) ρ‖ /
            ((2 : ℝ) ^ (-(m : ℝ) / 10)) ^ genSqLargeR k M_w ε T m) * (‖F ρ‖ / B_fail) ^ (2 * q_fail)) := by
    unfold shSqMajorantAt; dsimp only [C_k, x, δ, m₀, m_sp, m_max]
    rw [← mul_add, ← Finset.sum_add_distrib]
    congr 1; refine Finset.sum_congr rfl fun ρ _ => ?_
    rw [← mul_add, ← add_mul]
  rw [hsplit]; linarith

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Non-vacuity witness: `shSqMajorantAt` is non-negative at concrete `k = 2, β_K = 1/64, r = 2`. -/
example (s : ℂ) :
    0 ≤ shSqMajorantAt 2 (1 / 64) 2 10 2 (1 / 4) (1 / 8) 0 2000 0 ∅ s := by
  unfold shSqMajorantAt
  positivity

end MultiscaleBulk.ShavedHarper
