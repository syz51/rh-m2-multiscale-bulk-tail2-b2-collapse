/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import MultiscaleBulk.ShavedHarper.ShavedPointwise

/-!
# Shaved Unweighted-Partition Harper — Unified `BFM` Core Evaluators (`ShavedEvalCore`)

100% pure-Mathlib (`Bucket B = 0`, zero `sorry`, zero custom axioms) Region-1 `BFM` evaluator and
shared prime-square homogeneous-diagonal lemmas for `shSqMajorantAt` (`S_var = 64`, `k_eff = k` /
`2k`, ZERO `M_w` inside `shExpCoeff`):
- `sh_eval_sqMajorantAt_le`: evaluates `shSqMajorantAt ... ℓ S` (Region 1, exact `S_var = 64`).
- Mode-I and Mode-II Region-2 evaluators live in `ShavedEvalReg2ModeI` and `ShavedEvalReg2ModeII`.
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

/-! ## 1. Shared Structural & Prime-Square Helpers -/

lemma shBlockFilt_biUnion_le_xK {β_K r T : ℝ} {K ℓ : ℕ} {S : Finset ℕ} {cut : ℕ}
    (hβ : 0 < β_K) (hr1 : 1 < r) (hT : 1000 ≤ T) (hx0 : 4 ≤ genCutoff β_K r K T 0) :
    ∀ p ∈ (Finset.range (ℓ + 1)).biUnion (shBlockFilt β_K r K T S cut), (p : ℝ) ≤ T ^ β_K := by
  intro p hp
  obtain ⟨i, hi, hpi⟩ := Finset.mem_biUnion.mp hp
  exact genBlock_biUnion_le_xK hβ hr1 hT hx0 p
    (Finset.mem_biUnion.mpr ⟨i, hi, shBlockFilt_subset β_K r K T S cut i hpi⟩)

lemma sqHom_trunc (x δ : ℝ) (m r_p : ℕ) :
    ∀ n, (2 ^ (2 * (m + 1))) ^ r_p < n → sqHomCoeff (sqShell x m) r_p (c_primeSq x δ) n = 0 := by
  intro n hgt; unfold sqHomCoeff
  have hXq : ∀ q, isSmoothOn (sqShell x m) q → q.primeFactorsList.length ≤ r_p →
      q ^ 2 ≤ (2 ^ (2 * (m + 1))) ^ r_p := fun q hsm hlen => by
    have hq := genSmooth_le_pow (fun p hp => (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).2.trans (min_le_left _ _))
      (Nat.one_le_pow (m + 1) 2 (by omega)) hsm hlen
    calc q ^ 2 ≤ ((2 ^ (m + 1)) ^ r_p) ^ 2 := Nat.pow_le_pow_left hq 2
      _ = (2 ^ (2 * (m + 1))) ^ r_p := by rw [← pow_mul, ← pow_mul, ← pow_mul]; congr 1; ring
  have hnot : ¬∃ q, n = q ^ 2 ∧ isSmoothOn (sqShell x m) q ∧ q.primeFactorsList.length = r_p := by
    rintro ⟨q, rfl, hsm, hlen⟩; have := hXq q hsm hlen.le; omega
  simp [hnot]

lemma sqHom_small_diag_le {β_K r lam T : ℝ} {K ℓ m : ℕ}
    (hβ : 0 < β_K) (hr1 : 1 < r) (hlam : 0 < lam) (hT : 1000 ≤ T) (hL2 : 1024 ≤ L_2 T)
    (hx0 : 4 ≤ genCutoff β_K r K T 0)
    (hsmall_sp : (2 * Real.log (2 * (L_2 T) ^ 2) / Real.log (genCutoff β_K r K T 0)) * (10 + 2 * Z_lam lam) ≤ 1)
    (h2m1_le : ((2 ^ (m + 1) : ℕ) : ℝ) ≤ 2 * (L_2 T) ^ 2) :
    let x := genCutoff β_K r K T ℓ
    let δ := shiftDelta T lam (genBeta β_K r K ℓ)
    dirichletPolyDiag ((2 ^ (2 * (m + 1))) ^ sqSmallR m) (sqHomCoeff (sqShell x m) (sqSmallR m) (c_primeSq x δ)) ≤
      ((sqSmallR m : ℝ) * (2 : ℝ) ^ (-(m : ℝ))) ^ sqSmallR m := by
  intro x δ
  have hT1 : (1 : ℝ) ≤ T := by linarith
  have hβℓ : 0 < genBeta β_K r K ℓ := genBeta_pos hβ hr1 K ℓ
  have hx4 : 4 ≤ x := hx0.trans (genCutoff_mono hβ hr1 hT1 K (Nat.zero_le ℓ))
  have hXq : ∀ q, isSmoothOn (sqShell x m) q → q.primeFactorsList.length ≤ sqSmallR m →
      q ^ 2 ≤ (2 ^ (2 * (m + 1))) ^ sqSmallR m := fun q hsm hlen => by
    have hq := genSmooth_le_pow (fun p hp => (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).2.trans (min_le_left _ _))
      (Nat.one_le_pow (m + 1) 2 (by omega)) hsm hlen
    calc q ^ 2 ≤ ((2 ^ (m + 1)) ^ sqSmallR m) ^ 2 := Nat.pow_le_pow_left hq 2
      _ = (2 ^ (2 * (m + 1))) ^ sqSmallR m := by rw [← pow_mul, ← pow_mul, ← pow_mul]; congr 1; ring
  have hsm_cond : (2 * Real.log ((2 ^ (m + 1) : ℕ) : ℝ) / Real.log x) * (10 + 2 * Z_lam lam) ≤ 1 := by
    have h1 : Real.log ((2 ^ (m + 1) : ℕ) : ℝ) ≤ Real.log (2 * (L_2 T) ^ 2) := Real.log_le_log (by positivity) h2m1_le
    have h2 : Real.log (genCutoff β_K r K T 0) ≤ Real.log x := Real.log_le_log (by linarith) (genCutoff_mono hβ hr1 hT1 K (Nat.zero_le ℓ))
    have h3 : 2 * Real.log ((2 ^ (m + 1) : ℕ) : ℝ) / Real.log x ≤
        2 * Real.log (2 * (L_2 T) ^ 2) / Real.log (genCutoff β_K r K T 0) :=
      div_le_div₀ (mul_nonneg zero_le_two (Real.log_nonneg (by nlinarith))) (by linarith) (Real.log_pos (by linarith)) h2
    exact (mul_le_mul_of_nonneg_right h3 (by linarith [Z_lam_nonneg hlam])).trans hsmall_sp
  have h1 := dirichletPolyDiag_sqHom_le (P := sqShell x m) (fun _ hp => (Finset.mem_filter.mp hp).2)
    (sqSmallR m) ((2 ^ (2 * (m + 1))) ^ sqSmallR m) (c_primeSq x δ) hXq
  have hx2' : 2 ≤ T ^ genBeta β_K r K ℓ := by dsimp only [x, genCutoff] at hx4; linarith
  have h2' : ∑ p ∈ sqShell x m, ‖c_primeSq x δ p‖ ^ 2 / ((p : ℝ) ^ 2) ≤ (2 : ℝ) ^ (-(m : ℝ)) := by
    simpa only [x, δ, genCutoff, Nat.cast_pow] using genSqShell_small_diag_le (m := m) hT hlam hβℓ hx2' hsm_cond
  have hfac : (Nat.factorial (sqSmallR m) : ℝ) ≤ (sqSmallR m : ℝ) ^ sqSmallR m := by
    exact_mod_cast Nat.factorial_le_pow (sqSmallR m)
  have hsum_nn : 0 ≤ ∑ p ∈ sqShell x m, ‖c_primeSq x δ p‖ ^ 2 / ((p : ℝ) ^ 2) :=
    Finset.sum_nonneg fun _ _ => div_nonneg (sq_nonneg _) (sq_nonneg _)
  rw [mul_pow]
  exact h1.trans (mul_le_mul hfac (pow_le_pow_left₀ hsum_nn h2' _) (pow_nonneg hsum_nn _) (by positivity))

lemma sqHom_large_diag_and_rm {k β_K r M_w lam ε T : ℝ} {K ℓ m : ℕ}
    (hβ : 0 < β_K) (hr1 : 1 < r) (hMw1 : 1 ≤ M_w) (hlam : 0 < lam)
    (hβ_hi : β_K ≤ ε / 16) (hT : 1000 ≤ T) (hL2 : 1024 ≤ L_2 T)
    (hx0 : 4 ≤ genCutoff β_K r K T 0)
    (hlogT_big : 640 * (20 * (k ^ 2 + k + 10) * M_w * L_2 T + L_2 T + 2) ≤ ε * Real.log T)
    (hMw : ∀ lam_eff u, lam ≤ lam_eff → 0 < u → u ≤ 1 → |w_lambda lam_eff u| ≤ M_w)
    (hm_hi : m ≤ sqMax (genCutoff β_K r K T ℓ)) :
    let x := genCutoff β_K r K T ℓ
    let δ := shiftDelta T lam (genBeta β_K r K ℓ)
    let r_m := genSqLargeR k M_w ε T m
    1 ≤ r_m ∧
    dirichletPolyDiag ((2 ^ (2 * (m + 1))) ^ r_m) (sqHomCoeff (sqShell x m) r_m (c_primeSq x δ)) ≤
      ((r_m : ℝ) * (M_w ^ 2 * (2 : ℝ) ^ (-(m : ℝ)))) ^ r_m := by
  intro x δ r_m
  have hTpos : 0 < T := by linarith
  have hT1 : (1 : ℝ) ≤ T := by linarith
  have hβℓ : 0 < genBeta β_K r K ℓ := genBeta_pos hβ hr1 K ℓ
  have hβℓ_le : genBeta β_K r K ℓ ≤ β_K := genBeta_le_top hβ hr1 K ℓ
  have hx4 : 4 ≤ x := hx0.trans (genCutoff_mono hβ hr1 hT1 K (Nat.zero_le ℓ))
  have hrm1 : 1 ≤ r_m := by
    unfold r_m genSqLargeR
    refine le_min ?_ ?_
    · have h1 : (1 : ℝ) ≤ 40 * (k ^ 2 + k + 10) * M_w * L_2 T := by
        have hk10 : (1 : ℝ) ≤ k ^ 2 + k + 10 := by nlinarith [sq_nonneg (k + 1 / 2)]
        have hkM : (1 : ℝ) ≤ (k ^ 2 + k + 10) * M_w := by nlinarith
        nlinarith
      exact Nat.one_le_iff_ne_zero.mpr (by
        intro h0
        have := h1.trans (Nat.le_ceil _)
        rw [h0, Nat.cast_zero] at this
        linarith)
    have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
    have hm_log_le : (m : ℝ) * Real.log 2 ≤ (genBeta β_K r K ℓ / 2) * Real.log T := by
      have h2m_le : (2 : ℝ) ^ m ≤ Real.sqrt x := by
        have hnz : ⌊Real.sqrt x⌋₊ ≠ 0 := by
          have : (2 : ℝ) ≤ Real.sqrt x := by rw [show (2 : ℝ) = Real.sqrt 4 by norm_num]; exact Real.sqrt_le_sqrt hx4
          have : 2 ≤ ⌊Real.sqrt x⌋₊ := Nat.le_floor (by norm_num; linarith); omega
        exact (by exact_mod_cast (Nat.pow_le_pow_right (by norm_num) hm_hi).trans (Nat.pow_log_le_self 2 hnz) :
          (2 : ℝ) ^ m ≤ (⌊Real.sqrt x⌋₊ : ℝ)).trans (Nat.floor_le (Real.sqrt_nonneg _))
      have hlog := Real.log_le_log (by positivity) h2m_le
      dsimp only [x, genCutoff] at hlog
      rw [Real.log_pow, Real.log_sqrt (Real.rpow_nonneg hTpos.le _), Real.log_rpow hTpos] at hlog
      linarith
    have hlogT_nn : 0 ≤ Real.log T := Real.log_nonneg (by linarith)
    have h1 : Real.log 2 ≤ (ε / 16) * Real.log T := by
      have hk10 : (0 : ℝ) ≤ k ^ 2 + k + 10 := by nlinarith [sq_nonneg (k + 1 / 2)]
      have h0 : (1280 : ℝ) ≤ ε * Real.log T := by nlinarith [mul_nonneg (mul_nonneg hk10 (by linarith : 0 ≤ M_w)) (by linarith : 0 ≤ L_2 T)]
      linarith
    have hm1_le : ((m + 1 : ℕ) : ℝ) * Real.log 2 ≤ (ε / 8) * Real.log T := by push_cast; nlinarith [hβℓ_le.trans hβ_hi]
    exact Nat.le_floor ((one_le_div (by positivity)).mpr hm1_le)
  refine ⟨hrm1, ?_⟩
  have hXq : ∀ q, isSmoothOn (sqShell x m) q → q.primeFactorsList.length ≤ r_m →
      q ^ 2 ≤ (2 ^ (2 * (m + 1))) ^ r_m := fun q hsm hlen => by
    have hq := genSmooth_le_pow (fun p hp => (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).2.trans (min_le_left _ _))
      (Nat.one_le_pow (m + 1) 2 (by omega)) hsm hlen
    calc q ^ 2 ≤ ((2 ^ (m + 1)) ^ r_m) ^ 2 := Nat.pow_le_pow_left hq 2
      _ = (2 ^ (2 * (m + 1))) ^ r_m := by rw [← pow_mul, ← pow_mul, ← pow_mul]; congr 1; ring
  have h1 := dirichletPolyDiag_sqHom_le (P := sqShell x m) (fun _ hp => (Finset.mem_filter.mp hp).2) r_m
    ((2 ^ (2 * (m + 1))) ^ r_m) (c_primeSq x δ) hXq
  have hx2' : 2 ≤ T ^ genBeta β_K r K ℓ := by dsimp only [x, genCutoff] at hx4; linarith
  have h2' : ∑ p ∈ sqShell x m, ‖c_primeSq x δ p‖ ^ 2 / ((p : ℝ) ^ 2) ≤ M_w ^ 2 * (2 : ℝ) ^ (-(m : ℝ)) := by
    simpa only [x, δ, genCutoff, Nat.cast_pow] using genSqShell_large_diag_le (m := m) hT hlam hβℓ hx2' hMw1 hMw
  have hfac : (Nat.factorial r_m : ℝ) ≤ (r_m : ℝ) ^ r_m := by exact_mod_cast Nat.factorial_le_pow r_m
  have hsum_nn : 0 ≤ ∑ p ∈ sqShell x m, ‖c_primeSq x δ p‖ ^ 2 / ((p : ℝ) ^ 2) :=
    Finset.sum_nonneg fun _ _ => div_nonneg (sq_nonneg _) (sq_nonneg _)
  rw [mul_pow]
  exact h1.trans (mul_le_mul hfac (pow_le_pow_left₀ hsum_nn h2' _) (pow_nonneg hsum_nn _) (by positivity))

lemma sh_b3_sum_tail {T β : ℝ} (hT : 1000 ≤ T) (hβ1 : β ≤ 1) (m_sp : ℕ) :
    ∑ m ∈ Finset.Icc (m_sp + 1) (sqMax (T ^ β)), ((2 : ℝ) ^ (-(m : ℝ)) + 1 / (2 * Real.log T)) ≤ 2 := by
  rw [Finset.sum_add_distrib]
  have h1 : ∑ m ∈ Finset.Icc (m_sp + 1) (sqMax (T ^ β)), (2 : ℝ) ^ (-(m : ℝ)) ≤ 1 :=
    sum_two_pow_neg_Icc_le_one (Nat.succ_pos m_sp)
  have h2 : ∑ _m ∈ Finset.Icc (m_sp + 1) (sqMax (T ^ β)), (1 / (2 * Real.log T)) ≤ 1 := by
    rw [Finset.sum_const, nsmul_eq_mul]
    have hcard : ((Finset.Icc (m_sp + 1) (sqMax (T ^ β))).card : ℝ) ≤ Real.log T := by
      have hc : (Finset.Icc (m_sp + 1) (sqMax (T ^ β))).card ≤ sqMax (T ^ β) := by rw [Nat.card_Icc]; omega
      exact (by exact_mod_cast hc : _ ≤ (sqMax (T ^ β) : ℝ)).trans (sqMax_le_logT hT hβ1)
    have hlogT : 0 < Real.log T := Real.log_pos (by linarith)
    calc _ ≤ Real.log T * (1 / (2 * Real.log T)) := mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = 1 / 2 := by field_simp [hlogT.ne']
      _ ≤ 1 := by norm_num
  linarith

/-! ## 2. Region-1 Evaluator (`sh_eval_sqMajorantAt_le`, `S_var = 64`) -/

/-- Branch 3 helper for `sh_eval_sqMajorantAt_le`. -/
private lemma sh_eval_sqMajorantAt_B3 {C_bfm k β_K r A_step M_w lam ε T : ℝ} {K ℓ : ℕ} {S : Finset ℕ}
    (hCbfm : 0 < C_bfm) (hk : 0 < k) (hβ : 0 < β_K) (hβ1 : β_K ≤ 1)
    (hr1 : 1 < r) (hMw1 : 1 ≤ M_w) (hlam : 0 < lam)
    (hε0 : 0 < ε) (hε4 : ε ≤ 1 / 4) (hβ_hi : β_K ≤ ε / 16)
    (hT : 1000 ≤ T)
    (hL2_big : max 1024 ((41 * (k ^ 2 + k + 10) * M_w ^ 3) ^ 5) ≤ L_2 T)
    (hx0 : 4 ≤ genCutoff β_K r K T 0)
    (hElen_2k : (genExpLen (2 * k) β_K r A_step 1 K T ℓ : ℝ) ≤ T ^ (ε / 4))
    (hlogT_big : 640 * (20 * (k ^ 2 + k + 10) * M_w * L_2 T + L_2 T + 2) ≤ ε * Real.log T)
    (hXlen_T : 2 * L_2 T + 4 ≤ (ε / 2) * Real.log T)
    (hkeff_2k : 2 * k * (Real.log (T ^ β_K) + Real.log 4 + 4) +
      100 * (2 * k) ^ 2 * Real.exp ((2 * k) / 2) ≤ Real.log T)
    (hMw : ∀ lam_eff u, lam ≤ lam_eff → 0 < u → u ≤ 1 → |w_lambda lam_eff u| ≤ M_w)
    (hBFM : ∀ (X : ℕ) (B k_eff : ℝ) (a : ℕ → ℂ),
      2 ≤ X → 1 ≤ B → B ≤ T → 0 ≤ k_eff →
      (X : ℝ) * (Real.log ((X : ℝ) * T)) ^ 2 ≤ T →
      k_eff * (Real.log B + Real.log 4 + 4) + 100 * k_eff ^ 2 * Real.exp (k_eff / 2) ≤ Real.log T →
      (∀ n, (∃ p, Nat.Prime p ∧ p ∣ n ∧ B < (p : ℝ)) → a n = 0) →
      (∀ p r n, Nat.Prime p → 1 ≤ r → 1 ≤ n → a n ≠ 0 →
        ‖a (p ^ r * n)‖ ≤ k_eff ^ r / (Nat.factorial r : ℝ) * ‖a n‖) →
      ∑ ρ ∈ zerosFinset T, (Zeta23.zeroMult ρ : ℝ) * ‖dirichletPolyAt X a ρ‖ ^ 2 ≤
        C_bfm * T * L_T T * dirichletPolyDiag X a)
    (hHom : ∀ (X m : ℕ) (a : ℕ → ℂ),
      2 ≤ X → (X : ℝ) * (Real.log ((X : ℝ) * T)) ^ 2 ≤ T →
      (∀ n, n.primeFactorsList.length ≠ m → a n = 0) →
      ∑ ρ ∈ zerosFinset T, (Zeta23.zeroMult ρ : ℝ) * ‖dirichletPolyAt X a ρ‖ ^ 2 ≤
        C_bfm * T * L_T T * dirichletPolyDiag X a) :
    let x := genCutoff β_K r K T ℓ
    let δ := shiftDelta T lam (genBeta β_K r K ℓ)
    let m_sp := Nat.log 2 ⌊(L_2 T) ^ 2⌋₊
    let m_max := sqMax x
    ∑ m ∈ Finset.Icc (m_sp + 1) m_max,
      Real.exp (2 * k * M_w * L_2 T + 1) / ((2 : ℝ) ^ (-(m : ℝ) / 10)) ^ genSqLargeR k M_w ε T m *
        ∑ ρ ∈ zerosFinset T, (Zeta23.zeroMult ρ : ℝ) *
          (‖dirichletPolyAt (genExpLen (2 * k) β_K r A_step 1 K T ℓ)
              (shExpCoeff (2 * k) β_K r A_step K T ℓ S 0) ρ‖ *
           ‖dirichletPolyAt ((2 ^ (2 * (m + 1))) ^ genSqLargeR k M_w ε T m)
              (sqHomCoeff (sqShell x m) (genSqLargeR k M_w ε T m) (c_primeSq x δ)) ρ‖) ≤
      2 * C_bfm * T * L_T T := by
  intro x δ m_sp m_max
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
  have hll_le : Real.log (Real.log x) ≤ L_2 T :=
    Real.log_le_log (Real.log_pos (by linarith)) (Real.log_le_log (by linarith)
      ((Real.rpow_le_rpow_of_exponent_le hT1 hβℓ_le).trans hxK_leT))
  have hE2k_bfm : ∑ ρ ∈ zerosFinset T, (Zeta23.zeroMult ρ : ℝ) *
        ‖dirichletPolyAt (genExpLen (2 * k) β_K r A_step 1 K T ℓ)
          (shExpCoeff (2 * k) β_K r A_step K T ℓ S 0) ρ‖ ^ 2 ≤
      C_bfm * T * L_T T * Real.exp ((2 * k) ^ 2 * (Real.log (Real.log x) + 64)) := by
    have hX2 := two_le_genExpLen (k' := 2 * k) (A_step := A_step) (M_w := 1) (ℓ := ℓ) hβ hr1 hT hx0
    have hXl := bfm_Xlen_of_rpow (by omega) hT hε0 hε4
      (hElen_2k.trans (Real.rpow_le_rpow_of_exponent_le hT1 (by linarith))) hXlen_T
    exact (hBFM (genExpLen (2 * k) β_K r A_step 1 K T ℓ) (T ^ β_K) (2 * k)
      (shExpCoeff (2 * k) β_K r A_step K T ℓ S 0) hX2 hxK1 hxK_leT (by positivity) hXl hkeff_2k
      (vanish_of_smoothOn_le (shBlockFilt_biUnion_le_xK hβ hr1 hT hx0) (shExpCoeff_smooth _ _ _ _ _ _ _ _ _))
      (shExpCoeff_prime_pow_rec (by positivity) hβ hr1 hT)).trans
      (mul_le_mul_of_nonneg_left (shExpCoeff_diag_le hβ hr1 hT hx0) hCTL_nn)
  have hterm : ∀ m ∈ Finset.Icc (m_sp + 1) m_max,
      Real.exp (2 * k * M_w * L_2 T + 1) / ((2 : ℝ) ^ (-(m : ℝ) / 10)) ^ genSqLargeR k M_w ε T m *
        ∑ ρ ∈ zerosFinset T, (Zeta23.zeroMult ρ : ℝ) *
          (‖dirichletPolyAt (genExpLen (2 * k) β_K r A_step 1 K T ℓ)
              (shExpCoeff (2 * k) β_K r A_step K T ℓ S 0) ρ‖ *
           ‖dirichletPolyAt ((2 ^ (2 * (m + 1))) ^ genSqLargeR k M_w ε T m)
              (sqHomCoeff (sqShell x m) (genSqLargeR k M_w ε T m) (c_primeSq x δ)) ρ‖) ≤
      ((2 : ℝ) ^ (-(m : ℝ)) + 1 / (2 * Real.log T)) * (C_bfm * T * L_T T) := by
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
    have hXQ_l := bfm_Xlen_of_rpow (le_trans (by norm_num) hXQ_2) hT hε0 hε4
      ((genSqLargeLen_le hε0 hT m).trans (Real.rpow_le_rpow_of_exponent_le hT1 (by linarith))) hXlen_T
    have hQ_bfm := hHom ((2 ^ (2 * (m + 1))) ^ r_m) (2 * r_m) (sqHomCoeff (sqShell x m) r_m (c_primeSq x δ))
      hXQ_2 hXQ_l sqHomCoeff_homogeneous
    have hCS := weighted_cauchy_schwarz (zerosFinset T) (fun ρ => (Zeta23.zeroMult ρ : ℝ))
      (fun ρ => ‖dirichletPolyAt (genExpLen (2 * k) β_K r A_step 1 K T ℓ)
        (shExpCoeff (2 * k) β_K r A_step K T ℓ S 0) ρ‖)
      (fun ρ => ‖dirichletPolyAt ((2 ^ (2 * (m + 1))) ^ r_m)
        (sqHomCoeff (sqShell x m) r_m (c_primeSq x δ)) ρ‖)
      (fun _ _ => Nat.cast_nonneg _) (fun _ _ => norm_nonneg _) (fun _ _ => norm_nonneg _)
    have hsqrt_E : Real.sqrt (∑ ρ ∈ zerosFinset T, (Zeta23.zeroMult ρ : ℝ) *
          ‖dirichletPolyAt (genExpLen (2 * k) β_K r A_step 1 K T ℓ)
            (shExpCoeff (2 * k) β_K r A_step K T ℓ S 0) ρ‖ ^ 2) ≤
        Real.sqrt (C_bfm * T * L_T T) * Real.exp (2 * k ^ 2 * (L_2 T + 64)) := by
      refine (Real.sqrt_le_sqrt hE2k_bfm).trans ?_
      rw [Real.sqrt_mul hCTL_nn, ← Real.exp_half]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [hll_le, sq_nonneg k])) (Real.sqrt_nonneg _)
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
        _ = Real.sqrt (C_bfm * T * L_T T) * Real.sqrt ((((r_m : ℝ) * (M_w ^ 2 * (2 : ℝ) ^ (-(m : ℝ)))) /
            ((2 : ℝ) ^ (-(m : ℝ) / 10)) ^ 2) ^ r_m) := by rw [hdiv]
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
          (Real.sqrt (∑ ρ ∈ zerosFinset T, (Zeta23.zeroMult ρ : ℝ) *
              ‖dirichletPolyAt (genExpLen (2 * k) β_K r A_step 1 K T ℓ)
                (shExpCoeff (2 * k) β_K r A_step K T ℓ S 0) ρ‖ ^ 2) *
           (Real.sqrt (∑ ρ ∈ zerosFinset T, (Zeta23.zeroMult ρ : ℝ) *
              ‖dirichletPolyAt ((2 ^ (2 * (m + 1))) ^ r_m)
                (sqHomCoeff (sqShell x m) r_m (c_primeSq x δ)) ρ‖ ^ 2) / ((2 : ℝ) ^ (-(m : ℝ) / 10)) ^ r_m)) := by
          rw [div_mul_eq_mul_div, mul_div_assoc, ← mul_div_assoc (Real.sqrt _)]
          exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hCS hden_pos.le) (Real.exp_pos _).le
      _ ≤ Real.exp (2 * k * M_w * L_2 T + 1) *
          ((Real.sqrt (C_bfm * T * L_T T) * Real.exp (2 * k ^ 2 * (L_2 T + 64))) *
           (Real.sqrt (C_bfm * T * L_T T) *
              (((2 : ℝ) ^ (-(m : ℝ)) + 1 / (2 * Real.log T)) * Real.exp (-20 * (k ^ 2 + k + 10) * M_w * L_2 T)))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hsqrt_E hsqrt_Q (by positivity) (by positivity)) (Real.exp_pos _).le
      _ = (Real.exp (2 * k * M_w * L_2 T + 1) * Real.exp (2 * k ^ 2 * (L_2 T + 64)) *
            Real.exp (-20 * (k ^ 2 + k + 10) * M_w * L_2 T)) *
          ((Real.sqrt (C_bfm * T * L_T T) * Real.sqrt (C_bfm * T * L_T T)) *
            ((2 : ℝ) ^ (-(m : ℝ)) + 1 / (2 * Real.log T))) := by ring
      _ ≤ 1 * ((C_bfm * T * L_T T) * ((2 : ℝ) ^ (-(m : ℝ)) + 1 / (2 * Real.log T))) := by
          have hlogT_nn : 0 ≤ Real.log T := Real.log_nonneg hT1
          rw [Real.mul_self_sqrt hCTL_nn]; exact mul_le_mul_of_nonneg_right hexp_kill (by positivity)
      _ = _ := by ring
  calc _ ≤ ∑ m ∈ Finset.Icc (m_sp + 1) m_max, ((2 : ℝ) ^ (-(m : ℝ)) + 1 / (2 * Real.log T)) * (C_bfm * T * L_T T) :=
        Finset.sum_le_sum hterm
    _ = (∑ m ∈ Finset.Icc (m_sp + 1) m_max, ((2 : ℝ) ^ (-(m : ℝ)) + 1 / (2 * Real.log T))) * (C_bfm * T * L_T T) :=
        (Finset.sum_mul _ _ _).symm
    _ ≤ 2 * (C_bfm * T * L_T T) := mul_le_mul_of_nonneg_right (sh_b3_sum_tail hT (hβℓ_le.trans hβ1) m_sp) hCTL_nn
    _ = 2 * C_bfm * T * L_T T := by ring

/-- **Unweighted 3-Branch Prime-Square Evaluator (`sh_eval_sqMajorantAt_le`, `S_var = 64`):**
Evaluates `∑_{ρ ∈ zerosFinset T} m_ρ * shSqMajorantAt ... ℓ S ρ` with ZERO `M_w` in `S_var` or `k_eff`! -/
theorem sh_eval_sqMajorantAt_le
    {C_bfm k β_K r A_step M_w lam ε T : ℝ} {K ℓ : ℕ} {S : Finset ℕ}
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
    ∑ ρ ∈ zerosFinset T, (Zeta23.zeroMult ρ : ℝ) *
      shSqMajorantAt k β_K r A_step M_w lam ε K T ℓ S ρ ≤
      4 * C_bfm * C_k * T * L_T T * Real.exp (k ^ 2 * (Real.log (Real.log x) + 64)) := by
  intro x C_k
  set δ := shiftDelta T lam (genBeta β_K r K ℓ)
  set m₀ := sqStart (3 * k)
  set m_sp := Nat.log 2 ⌊(L_2 T) ^ 2⌋₊
  set m_max := sqMax x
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
  have hkeff_k : k * (Real.log (T ^ β_K) + Real.log 4 + 4) + 100 * k ^ 2 * Real.exp (k / 2) ≤ Real.log T := by
    have hlog_nn : 0 ≤ Real.log (T ^ β_K) + Real.log 4 + 4 := by
      have : 0 ≤ Real.log (T ^ β_K) := Real.log_nonneg hxK1
      have : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num); linarith
    have hexp_le : Real.exp (k / 2) ≤ Real.exp ((2 * k) / 2) := Real.exp_le_exp.mpr (by linarith)
    nlinarith [Real.exp_pos (k / 2)]
  have hCTL_nn : 0 ≤ C_bfm * T * L_T T := by positivity
  -- Branch 1
  have hB1 : C_k * ∑ ρ ∈ zerosFinset T, (Zeta23.zeroMult ρ : ℝ) *
        ‖dirichletPolyAt (genExpLen k β_K r A_step 1 K T ℓ)
          (shExpCoeff k β_K r A_step K T ℓ S 0) ρ‖ ^ 2 ≤
      C_bfm * C_k * T * L_T T * E_diag := by
    have hX2 := two_le_genExpLen (k' := k) (A_step := A_step) (M_w := 1) (ℓ := ℓ) hβ hr1 hT hx0
    have hXl := bfm_Xlen_of_rpow (by omega) hT hε0 hε4
      (hElen_k.trans (Real.rpow_le_rpow_of_exponent_le hT1 (by linarith))) hXlen_T
    have hbfm := hBFM _ (T ^ β_K) k (shExpCoeff k β_K r A_step K T ℓ S 0) hX2 hxK1 hxK_leT hk.le hXl hkeff_k
      (vanish_of_smoothOn_le (shBlockFilt_biUnion_le_xK hβ hr1 hT hx0) (shExpCoeff_smooth _ _ _ _ _ _ _ _ _))
      (shExpCoeff_prime_pow_rec hk hβ hr1 hT)
    have hdiag := shExpCoeff_diag_le (k' := k) (A_step := A_step) (S := S) (cut := 0) (ℓ := ℓ) hβ hr1 hT hx0
    calc C_k * _ ≤ C_k * (C_bfm * T * L_T T * E_diag) :=
          mul_le_mul_of_nonneg_left (hbfm.trans (mul_le_mul_of_nonneg_left hdiag hCTL_nn)) (Real.exp_pos _).le
      _ = _ := by ring
  -- Branch 2
  have hB2 : ∑ m ∈ Finset.Icc m₀ (min m_sp m_max),
        C_k * Real.exp (24 * k * (2 : ℝ) ^ ((m : ℝ) / 2)) / ((2 : ℝ) ^ (-(m : ℝ) / 10)) ^ (2 * sqSmallR m) *
          ∑ ρ ∈ zerosFinset T, (Zeta23.zeroMult ρ : ℝ) *
            ‖dirichletPolyAt (genExpLen k β_K r A_step 1 K T ℓ * (2 ^ (2 * (m + 1))) ^ sqSmallR m)
              (dirichletConv (shExpCoeff k β_K r A_step K T ℓ S (2 ^ (m + 1)))
                (sqHomCoeff (sqShell x m) (sqSmallR m) (c_primeSq x δ))) ρ‖ ^ 2 ≤
      C_bfm * C_k * T * L_T T * E_diag := by
    have hterm : ∀ m ∈ Finset.Icc m₀ (min m_sp m_max),
        C_k * Real.exp (24 * k * (2 : ℝ) ^ ((m : ℝ) / 2)) / ((2 : ℝ) ^ (-(m : ℝ) / 10)) ^ (2 * sqSmallR m) *
          ∑ ρ ∈ zerosFinset T, (Zeta23.zeroMult ρ : ℝ) *
            ‖dirichletPolyAt (genExpLen k β_K r A_step 1 K T ℓ * (2 ^ (2 * (m + 1))) ^ sqSmallR m)
              (dirichletConv (shExpCoeff k β_K r A_step K T ℓ S (2 ^ (m + 1)))
                (sqHomCoeff (sqShell x m) (sqSmallR m) (c_primeSq x δ))) ρ‖ ^ 2 ≤
          (2 : ℝ) ^ (-(m : ℝ)) * (C_bfm * C_k * T * L_T T * E_diag) := by
      intro m hm
      obtain ⟨hm_lo, hm_hi⟩ := Finset.mem_Icc.mp hm
      have hm_sp : m ≤ m_sp := hm_hi.trans (min_le_left _ _)
      have h2m_le : ((2 ^ m : ℕ) : ℝ) ≤ (L_2 T) ^ 2 := by
        have hnz : ⌊(L_2 T) ^ 2⌋₊ ≠ 0 := by have : 1 ≤ ⌊(L_2 T) ^ 2⌋₊ := Nat.le_floor (by push_cast; nlinarith); omega
        exact (by exact_mod_cast (Nat.pow_le_pow_right (by norm_num) hm_sp).trans (Nat.pow_log_le_self 2 hnz) :
          ((2 ^ m : ℕ) : ℝ) ≤ (⌊(L_2 T) ^ 2⌋₊ : ℝ)).trans (Nat.floor_le (sq_nonneg _))
      have h2m1_le : ((2 ^ (m + 1) : ℕ) : ℝ) ≤ 2 * (L_2 T) ^ 2 := by rw [pow_succ, Nat.cast_mul, Nat.cast_ofNat]; linarith
      have hX1_2 := two_le_genExpLen (k' := k) (A_step := A_step) (M_w := 1) (ℓ := ℓ) hβ hr1 hT hx0
      have hX2_1 : 1 ≤ (2 ^ (2 * (m + 1))) ^ sqSmallR m := one_le_pow₀ (one_le_pow₀ (by norm_num))
      have hX2_le := genSqSmallLen_le hT h2m_le (by linarith) hSmallLen
      have hX_le : ((genExpLen k β_K r A_step 1 K T ℓ * (2 ^ (2 * (m + 1))) ^ sqSmallR m : ℕ) : ℝ) ≤ T ^ (1 - ε / 2) := by
        rw [Nat.cast_mul]
        calc _ ≤ T ^ (ε / 4) * T ^ (ε / 4) := mul_le_mul hElen_k hX2_le (Nat.cast_nonneg _) (by positivity)
          _ = T ^ (ε / 2) := by rw [← Real.rpow_add hTpos]; congr 1; ring
          _ ≤ T ^ (1 - ε / 2) := Real.rpow_le_rpow_of_exponent_le hT1 (by linarith)
      have hdj : Disjoint ((Finset.range (ℓ + 1)).biUnion (shBlockFilt β_K r K T S (2 ^ (m + 1)))) (sqShell x m) := by
        rw [Finset.disjoint_biUnion_left]; intro i _; exact shBlockFilt_disjoint_sqShell hβ hr1 hT1 K S m x i
      have hB_u : ∀ p ∈ ((Finset.range (ℓ + 1)).biUnion (shBlockFilt β_K r K T S (2 ^ (m + 1)))) ∪ sqShell x m,
          (p : ℝ) ≤ T ^ β_K := fun p hp => by
        rcases Finset.mem_union.mp hp with hp1 | hp2
        · exact shBlockFilt_biUnion_le_xK hβ hr1 hT hx0 p hp1
        · exact genSqShell_le_xK hβ hr1 hT hx0 p hp2
      have hX_ge2 : 2 ≤ genExpLen k β_K r A_step 1 K T ℓ * (2 ^ (2 * (m + 1))) ^ sqSmallR m :=
        hX1_2.trans (Nat.le_mul_of_pos_right _ (by omega : 0 < (2 ^ (2 * (m + 1))) ^ sqSmallR m))
      have hbfm := hBFM (genExpLen k β_K r A_step 1 K T ℓ * (2 ^ (2 * (m + 1))) ^ sqSmallR m)
        (T ^ β_K) k
        (dirichletConv (shExpCoeff k β_K r A_step K T ℓ S (2 ^ (m + 1)))
          (sqHomCoeff (sqShell x m) (sqSmallR m) (c_primeSq x δ)))
        hX_ge2 hxK1 hxK_leT hk.le
        (bfm_Xlen_of_rpow (by omega) hT hε0 hε4 hX_le hXlen_T) hkeff_k
        (vanish_of_smoothOn_le hB_u (dirichletConv_smooth (shExpCoeff_smooth _ _ _ _ _ _ _ _ _) (gen_sqHomCoeff_smooth _ _ _)))
        (dirichletConv_prime_pow_rec hdj hk.le (shExpCoeff_smooth _ _ _ _ _ _ _ _ _) (gen_sqHomCoeff_smooth _ _ _)
          (shExpCoeff_prime_pow_rec hk hβ hr1 hT)
          (fun p r' n hp hr' hn han => by rw [sqHomCoeff_prime_pow_zero p r' n hp hr' hn han, norm_zero]; positivity))
      have hdiag_eq := dirichletPolyDiag_dirichletConv
        (X₁ := genExpLen k β_K r A_step 1 K T ℓ)
        (X₂ := (2 ^ (2 * (m + 1))) ^ sqSmallR m)
        hdj le_rfl
        (shExpCoeff_smooth _ _ _ _ _ _ _ _ _) (gen_sqHomCoeff_smooth _ _ _)
        (shExpCoeff_trunc hβ hr1 hT hx0) (sqHom_trunc x δ m (sqSmallR m))
      have hdiag_E := shExpCoeff_diag_le (k' := k) (A_step := A_step) (S := S) (cut := 2 ^ (m + 1)) (ℓ := ℓ) hβ hr1 hT hx0
      have hdiag_Q := sqHom_small_diag_le (K := K) (ℓ := ℓ) hβ hr1 hlam hT hL2 hx0 hsmall_sp h2m1_le
      have hdec := sqSmall_decay_le (k := 3 * k) (by positivity) hm_lo
      rw [show 8 * (3 * k) = 24 * k by ring] at hdec
      have hpow_rew : ((sqSmallR m : ℝ) * (2 : ℝ) ^ (-(m : ℝ))) ^ sqSmallR m /
          ((2 : ℝ) ^ (-(m : ℝ) / 10)) ^ (2 * sqSmallR m) =
          (((sqSmallR m : ℝ) * (2 : ℝ) ^ (-(m : ℝ))) / ((2 : ℝ) ^ (-(m : ℝ) / 10)) ^ 2) ^ sqSmallR m := by
        rw [div_pow, ← pow_mul]
      calc _ ≤ C_k * Real.exp (24 * k * (2 : ℝ) ^ ((m : ℝ) / 2)) / ((2 : ℝ) ^ (-(m : ℝ) / 10)) ^ (2 * sqSmallR m) *
            (C_bfm * T * L_T T * (E_diag * ((sqSmallR m : ℝ) * (2 : ℝ) ^ (-(m : ℝ))) ^ sqSmallR m)) :=
            mul_le_mul_of_nonneg_left (hbfm.trans (mul_le_mul_of_nonneg_left
              (hdiag_eq ▸ mul_le_mul hdiag_E hdiag_Q (dirichletPolyDiag_nonneg _ _) (Real.exp_pos _).le) hCTL_nn)) (by positivity)
        _ = (Real.exp (24 * k * (2 : ℝ) ^ ((m : ℝ) / 2)) *
              (((sqSmallR m : ℝ) * (2 : ℝ) ^ (-(m : ℝ))) / ((2 : ℝ) ^ (-(m : ℝ) / 10)) ^ 2) ^ sqSmallR m) *
            (C_bfm * C_k * T * L_T T * E_diag) := by rw [← hpow_rew]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hdec (by positivity)
    have hm0_ge1 : 1 ≤ m₀ := by dsimp only [m₀]; unfold sqStart; omega
    calc _ ≤ ∑ m ∈ Finset.Icc m₀ (min m_sp m_max), (2 : ℝ) ^ (-(m : ℝ)) * (C_bfm * C_k * T * L_T T * E_diag) :=
          Finset.sum_le_sum hterm
      _ = (∑ m ∈ Finset.Icc m₀ (min m_sp m_max), (2 : ℝ) ^ (-(m : ℝ))) * (C_bfm * C_k * T * L_T T * E_diag) :=
          (Finset.sum_mul _ _ _).symm
      _ ≤ 1 * _ := mul_le_mul_of_nonneg_right (sum_two_pow_neg_Icc_le_one hm0_ge1) (by positivity)
      _ = _ := one_mul _
  -- Branch 3
  have hB3 := sh_eval_sqMajorantAt_B3 (A_step := A_step) (K := K) (ℓ := ℓ) (S := S)
    hCbfm hk hβ hβ1 hr1 hMw1 hlam hε0 hε4 hβ_hi hT hL2_big hx0
    hElen_2k hlogT_big hXlen_T hkeff_2k hMw hBFM hHom
  dsimp only at hB3
  -- Combine all 3 branches
  have h1_le_Ck : 1 ≤ C_k := Real.one_le_exp (by positivity)
  have h1_le_Ed : 1 ≤ E_diag := Real.one_le_exp (mul_nonneg (sq_nonneg k) (by
    have : 0 ≤ Real.log (Real.log x) := Real.log_nonneg (by
      have := Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9] : Real.exp 1 ≤ x)
      rwa [Real.log_exp] at this)
    linarith))
  have hB3_lift : 2 * C_bfm * T * L_T T ≤ 2 * C_bfm * C_k * T * L_T T * E_diag := by
    have : 1 ≤ C_k * E_diag := one_le_mul_of_one_le_of_one_le h1_le_Ck h1_le_Ed
    nlinarith [mul_nonneg hCTL_nn (show 0 ≤ C_k * E_diag - 1 by linarith)]
  have hrew : ∑ ρ ∈ zerosFinset T, (Zeta23.zeroMult ρ : ℝ) * shSqMajorantAt k β_K r A_step M_w lam ε K T ℓ S ρ =
      C_k * ∑ ρ ∈ zerosFinset T, (Zeta23.zeroMult ρ : ℝ) *
        ‖dirichletPolyAt (genExpLen k β_K r A_step 1 K T ℓ) (shExpCoeff k β_K r A_step K T ℓ S 0) ρ‖ ^ 2 +
      (∑ m ∈ Finset.Icc m₀ (min m_sp m_max),
        C_k * Real.exp (24 * k * (2 : ℝ) ^ ((m : ℝ) / 2)) / ((2 : ℝ) ^ (-(m : ℝ) / 10)) ^ (2 * sqSmallR m) *
          ∑ ρ ∈ zerosFinset T, (Zeta23.zeroMult ρ : ℝ) *
            ‖dirichletPolyAt (genExpLen k β_K r A_step 1 K T ℓ * (2 ^ (2 * (m + 1))) ^ sqSmallR m)
              (dirichletConv (shExpCoeff k β_K r A_step K T ℓ S (2 ^ (m + 1)))
                (sqHomCoeff (sqShell x m) (sqSmallR m) (c_primeSq x δ))) ρ‖ ^ 2) +
      (∑ m ∈ Finset.Icc (m_sp + 1) m_max,
        Real.exp (2 * k * M_w * L_2 T + 1) / ((2 : ℝ) ^ (-(m : ℝ) / 10)) ^ genSqLargeR k M_w ε T m *
          ∑ ρ ∈ zerosFinset T, (Zeta23.zeroMult ρ : ℝ) *
            (‖dirichletPolyAt (genExpLen (2 * k) β_K r A_step 1 K T ℓ)
                (shExpCoeff (2 * k) β_K r A_step K T ℓ S 0) ρ‖ *
             ‖dirichletPolyAt ((2 ^ (2 * (m + 1))) ^ genSqLargeR k M_w ε T m)
                (sqHomCoeff (sqShell x m) (genSqLargeR k M_w ε T m) (c_primeSq x δ)) ρ‖)) := by
    unfold shSqMajorantAt
    dsimp only [C_k, x, δ, m₀, m_sp, m_max]
    simp_rw [mul_add, Finset.sum_add_distrib]
    congr 1; congr 1
    · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ρ _ => by ring
    · simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun ρ _ => by ring
    · simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun ρ _ => by ring
  rw [hrew]; linarith

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Non-vacuity witness: `sh_b3_sum_tail` bounds the prime-square large-shell tail sum by `2`. -/
example : ∑ m ∈ Finset.Icc 1 (sqMax ((1000 : ℝ) ^ (1 / 64 : ℝ))),
    ((2 : ℝ) ^ (-(m : ℝ)) + 1 / (2 * Real.log 1000)) ≤ 2 :=
  sh_b3_sum_tail (by norm_num) (by norm_num) 0

end MultiscaleBulk.ShavedHarper
