/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import MultiscaleBulk.B2Collapse.BFHLemma73Case2Blocks
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Paper B2-5 `B25B2Collapse` — BFH Lemma 7.3 Case 2 & Integrated Discrete Tail (`BFHLemma73Case2`)

100% pure-Mathlib (`Bucket B = 0`, zero `sorry`, standard axioms) proof of BFH [246] Lemma 7.3
Case 2 (`V ≥ B_mid δ L_T T`) and the full integrated discrete RH tail bound for EVERY `k > 1/2`
(building on the dyadic event cover and `Q₀`/`Q_sq` bounds in `BFHLemma73Case2Blocks`):
1. `bfh_lemma73_case2_disc`: for any `k > 1/2` and `C_* ≥ 1`, there exist `c_k > 0`, `C_2 > 0`,
   `T_2 ≥ exp (exp (exp 200))` such that under `RiemannHypothesis`, for all `T ≥ T_2`,
   `c_k * (L_T T)^(-1/(2k)) * (L_2 T)^(-1) ≤ δ ≤ 1/2`, and `bfh73Bmid C_* * δ * L_T T ≤ V ≤ C_* L_T T`:
   `P_disc T {t | V < W_delta δ t} ≤ C_2 * Real.exp (-2 * k * V - 3 * L_2 T)`.
2. `bfh_lemma73_tail_integral_disc`: combining Case 1 (`BFHLemma73Case1`) and Case 2 yields
   `∫ V in (bfh73A0 k C_* * L_2 T)..(C_* * L_T T), (2 * k) * Real.exp (2 * k * V) * P_disc T {t | V < W_delta δ t} ≤ C_int`.
-/

set_option autoImplicit false

open scoped BigOperators ArithmeticFunction Classical
open Complex Real Finset MeasureTheory Set Filter
open MicroWindow.SeamC
open MicroWindow.LargeLambda
open HardGapBarrier1
open HardGapBarrier1.HadamardBFH
open HardGapBarrier1.LandauGonek
open HardGapBarrier1.HarperComb

namespace MultiscaleBulk.B2Collapse

noncomputable section


/-! ## 1. BFH Lemma 7.3 Case 2 (Discrete RH Dyadic Tail for `V ≥ B_mid δ L_T T`) -/

private lemma bfh73_case2_Qj_bound {k C_star K_sig C_dyad T δ V X_max C_M : ℝ} {J : ℕ}
    (hk : 1 / 2 < k) (hCs : 1 ≤ C_star) (hCM : 1 ≤ C_M)
    (hKsig_def : K_sig = 225 * 3000 * (8 * C_star + 1))
    (hCd_def : C_dyad = Real.log (256 * K_sig * (8 : ℝ) ^ 8) + 1)
    (hK_sig : 1 ≤ K_sig)
    (_hLT_pos : 0 < L_T T) (hL2_1 : 1 ≤ L_2 T) (hL2_huge : (10 ^ 26 : ℝ) ≤ L_2 T)
    (hδ_pos : 0 < δ) (hV_L214 : (L_2 T) ^ 14 ≤ V) (hV_pos : 0 < V) (hV_hi : V ≤ C_star * L_T T)
    (hJ_pos : (0 : ℝ) < (J : ℝ)) (hJ_le_4L2 : (J : ℝ) ≤ 4 * L_2 T)
    (hlogV_2kJ : C_dyad + 2 ≤ Real.log V - 2 * k * (J : ℝ))
    (hXmax_pos : 0 < X_max) (hXmax_gt1 : 1 < X_max) (hlogX_pos : 0 < Real.log X_max)
    (hlogX_910 : (9 / 10 : ℝ) * L_T T ≤ Real.log X_max)
    (hlogx_ge2 : 2 ≤ Real.log (X_max ^ ((J : ℝ) / V)))
    (hZ_le : Z_lam (δ * Real.log (X_max ^ ((J : ℝ) / V))) ≤ (J : ℝ) - 2)
    (hcommon_exp : -((V / (J : ℝ) - 1) * (Real.log V - C_dyad)) ≤ -2 * k * V - 4 * L_2 T)
    (hMomP : ∀ {S : Finset ℕ}, (∀ p ∈ S, Nat.Prime p) → ∀ {B q : ℕ}, 1 ≤ B →
      (∀ p ∈ S, p ≤ B) → ∀ coeff : ℕ → ℂ, 1 ≤ q → ((B ^ q : ℕ) : ℝ) ≤ X_max →
      E_disc T (fun t => ‖∑ p ∈ S, coeff p * (p : ℂ) ^ (-(((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I))‖ ^ (2 * q)) ≤
        C_M * (Nat.factorial q : ℝ) * (∑ p ∈ S, ‖coeff p‖ ^ 2 / (p : ℝ)) ^ q) :
    let x : ℝ := X_max ^ ((J : ℝ) / V)
    let y : ℕ → ℝ := fun m => X_max ^ ((m : ℝ) / V)
    ∀ j ∈ Finset.Ico 1 J,
      P_disc T {t ∈ Set.Icc T (2 * T) | V / (16 * (J : ℝ) * ((J - j : ℕ) : ℝ) ^ 2) <
        ‖∑ p ∈ primeIoc (y j) (y (j + 1)), c_prime x δ p * (p : ℂ) ^ (-(((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I))‖} ≤
      C_M * Real.exp (-2 * k * V - 4 * L_2 T) := by
  intro x y j hj
  have hlogx_eq : Real.log x = ((J : ℝ) / V) * Real.log X_max := Real.log_rpow hXmax_pos _
  obtain ⟨hj1, hjJ⟩ := Finset.mem_Ico.mp hj
  have hj1_pos : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) := by positivity
  have hj1_le_J : ((j + 1 : ℕ) : ℝ) ≤ (J : ℝ) := by exact_mod_cast hjJ
  have hJm_pos : (0 : ℝ) < ((J - j : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < J - j)
  set qj : ℕ := ⌊V / ((j + 1 : ℕ) : ℝ)⌋₊
  have hqj_ge1 : 1 ≤ qj := Nat.le_floor ((one_le_div hj1_pos).mpr (by
    have h2 : (L_2 T) ^ 2 ≤ (L_2 T) ^ 14 := pow_le_pow_right₀ hL2_1 (by norm_num : 2 ≤ 14)
    nlinarith only [hj1_le_J, hJ_le_4L2, hL2_huge, h2, hV_L214]))
  have hm := markov_prime_block_le (T := T) (C_M := C_M) (lam := V / (16 * (J : ℝ) * ((J - j : ℕ) : ℝ) ^ 2))
    (coeff := c_prime x δ) (X_max := X_max) (by linarith) (by positivity) hqj_ge1
    (primeIoc_prime (y j) (y (j + 1))) (fun h => P_disc_mono T h) (by unfold P_disc; simp)
    (fun f a ha hnn _ => markov_disc_Icc ha hnn) hMomP
    (fun {B} _ hB => by
      rcases hB with ⟨p, hp, rfl⟩
      have hp_le : (p : ℝ) ≤ y (j + 1) := le_trans (by exact_mod_cast (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).2)
        (Nat.floor_le (by positivity))
      calc ((p ^ qj : ℕ) : ℝ) = (p : ℝ) ^ qj := by push_cast; rfl
        _ ≤ (y (j + 1)) ^ qj := pow_le_pow_left₀ (Nat.cast_nonneg _) hp_le qj
        _ = X_max ^ ((((j + 1 : ℕ) : ℝ) * (qj : ℝ)) / V) := by
            dsimp only [y]; rw [← Real.rpow_natCast, ← Real.rpow_mul hXmax_pos.le]; congr 1; ring
        _ ≤ X_max ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hXmax_gt1.le ((div_le_one hV_pos).mpr (by
            have := mul_le_mul_of_nonneg_left (Nat.floor_le (div_nonneg hV_pos.le hj1_pos.le)) hj1_pos.le
            rwa [mul_div_cancel₀ _ hj1_pos.ne'] at this))
        _ = X_max := Real.rpow_one X_max)
  have hV_div_X : V / Real.log X_max ≤ 2 * C_star := by
    rw [div_le_iff₀ hlogX_pos]; nlinarith only [hV_hi, hlogX_910, hCs, _hLT_pos]
  have hZ_2J : Z_lam (δ * Real.log x) ≤ 2 * (J : ℝ) := by linarith
  have hsigj : ∑ p ∈ primeIoc (y j) (y (j + 1)), ‖c_prime x δ p‖ ^ 2 / (p : ℝ) ≤
      K_sig * ((J - j : ℕ) : ℝ) ^ 2 / ((j + 1 : ℕ) : ℝ) := by
    by_cases hy4 : Real.exp 4 ≤ y j
    · have hs := sigma_r_sq_le hXmax_gt1 hV_pos hδ_pos hj1 hjJ hZ_2J hy4
      have hj_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast hj1
      have h2 : 1 / (j : ℝ) ≤ 2 / ((j + 1 : ℕ) : ℝ) := by
        rw [div_le_div_iff₀ hj_pos hj1_pos]; push_cast; linarith [show (1 : ℝ) ≤ (j : ℝ) by exact_mod_cast hj1]
      have h3 : 32 * V / ((j : ℝ) * Real.log X_max) ≤ 128 * C_star / ((j + 1 : ℕ) : ℝ) := by
        rw [show 32 * V / ((j : ℝ) * Real.log X_max) = 32 * (V / Real.log X_max) * (1 / (j : ℝ)) by ring]
        have := mul_le_mul (mul_le_mul_of_nonneg_left hV_div_X (by norm_num : (0 : ℝ) ≤ 32)) h2 (by positivity) (by positivity)
        linarith [show 32 * (2 * C_star) * (2 / ((j + 1 : ℕ) : ℝ)) = 128 * C_star / ((j + 1 : ℕ) : ℝ) by ring]
      have hrat : 1 / (j : ℝ) + 32 * V / ((j : ℝ) * Real.log X_max) ≤ (2 + 128 * C_star) / ((j + 1 : ℕ) : ℝ) := by
        linarith [show (2 + 128 * C_star) / ((j + 1 : ℕ) : ℝ) = 2 / ((j + 1 : ℕ) : ℝ) + 128 * C_star / ((j + 1 : ℕ) : ℝ) by ring]
      have hks : 225 * (2 + 128 * C_star) ≤ K_sig := by rw [hKsig_def]; nlinarith
      calc _ ≤ (15 * ((J - j : ℕ) : ℝ)) ^ 2 * ((2 + 128 * C_star) / ((j + 1 : ℕ) : ℝ)) :=
            hs.trans (mul_le_mul_of_nonneg_left hrat (sq_nonneg _))
        _ = (225 * (2 + 128 * C_star)) * ((J - j : ℕ) : ℝ) ^ 2 / ((j + 1 : ℕ) : ℝ) := by ring
        _ ≤ K_sig * ((J - j : ℕ) : ℝ) ^ 2 / ((j + 1 : ℕ) : ℝ) :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hks (sq_nonneg _)) hj1_pos.le
    · push Not at hy4
      have hlyj : Real.log (y j) < 4 := by
        have := Real.log_lt_log (Real.rpow_pos_of_pos hXmax_pos _) hy4; rwa [Real.log_exp] at this
      have hj_lt : ((j : ℝ) / V) * Real.log X_max < 4 := by dsimp only [y] at hlyj; rwa [Real.log_rpow hXmax_pos] at hlyj
      have hj_bd : ((j + 1 : ℕ) : ℝ) ≤ 8 * C_star + 1 := by
        have h1 : (j : ℝ) < 4 * (V / Real.log X_max) := by
          rw [mul_div_assoc', lt_div_iff₀ hlogX_pos]
          rw [div_mul_eq_mul_div, div_lt_iff₀ hV_pos] at hj_lt
          linarith only [hj_lt]
        push_cast; linarith only [h1, hV_div_X]
      have hyj1_le : y (j + 1) ≤ 3000 := by
        have h1 : Real.log (y (j + 1)) ≤ 8 := by
          dsimp only [y]; rw [Real.log_rpow hXmax_pos]
          have hstep : (1 / V) * Real.log X_max ≤ ((j : ℝ) / V) * Real.log X_max :=
            mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by exact_mod_cast hj1) hV_pos.le) hlogX_pos.le
          push_cast; linarith [show (((j : ℝ) + 1) / V) * Real.log X_max = ((j : ℝ) / V) * Real.log X_max + (1 / V) * Real.log X_max by ring]
        have h2 : Real.exp 8 ≤ 3000 := by
          have h3 : (Real.exp 1) ^ 8 ≤ (2.72 : ℝ) ^ 8 := pow_le_pow_left₀ (Real.exp_pos 1).le (by linarith [Real.exp_one_lt_d9]) 8
          rw [← Real.exp_nat_mul] at h3; norm_num at h3 ⊢; linarith
        dsimp only [y]; rw [← Real.exp_log (Real.rpow_pos_of_pos hXmax_pos _)]
        exact (Real.exp_le_exp.mpr h1).trans h2
      have hterm : ∀ p ∈ primeIoc (y j) (y (j + 1)), ‖c_prime x δ p‖ ^ 2 / (p : ℝ) ≤ (15 * ((J - j : ℕ) : ℝ)) ^ 2 := fun p hp => by
        have hpr := primeIoc_prime _ _ p hp
        have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpr.pos
        have hIoc := Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1
        have hpy : y j < (p : ℝ) := (Nat.floor_lt (by positivity)).mp hIoc.1
        have hpx : (p : ℝ) ≤ x := (le_trans (by exact_mod_cast hIoc.2) (Nat.floor_le (by positivity))).trans
          (Real.rpow_le_rpow_of_exponent_le hXmax_gt1.le (div_le_div_of_nonneg_right hj1_le_J hV_pos.le))
        have h1mu : 1 - Real.log (p : ℝ) / Real.log x ≤ ((J - j : ℕ) : ℝ) / (J : ℝ) := by
          have hlp_gt : Real.log (y j) < Real.log (p : ℝ) := Real.log_lt_log (by positivity) hpy
          have hly : Real.log (y j) = ((j : ℝ) / V) * Real.log X_max := by dsimp only [y]; rw [Real.log_rpow hXmax_pos]
          have hu_gt : (j : ℝ) / (J : ℝ) < Real.log (p : ℝ) / Real.log x := by
            rw [div_lt_div_iff₀ hJ_pos (by linarith), hlogx_eq]; rw [hly] at hlp_gt
            have := mul_lt_mul_of_pos_right hlp_gt hJ_pos
            linarith [show (j : ℝ) * ((J : ℝ) / V * Real.log X_max) = ((j : ℝ) / V * Real.log X_max) * (J : ℝ) by ring]
          rw [Nat.cast_sub hjJ.le, sub_div, div_self hJ_pos.ne']; linarith
        have hu_le1 : Real.log (p : ℝ) / Real.log x ≤ 1 := (div_le_one (by linarith)).mpr (Real.log_le_log hp_pos hpx)
        have hb := (abs_b_delta_prime_add_one_le hpr hpx hδ_pos).2
        have hZ_nn : 0 ≤ Z_lam (δ * Real.log x) := Z_lam_nonneg (mul_pos hδ_pos (by linarith))
        have hm1 : (1 : ℝ) ≤ ((J - j : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ J - j)
        have hc_le : ‖c_prime x δ p‖ ≤ 15 * ((J - j : ℕ) : ℝ) := by
          unfold c_prime
          rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hp_pos _)]
          have hrp : (p : ℝ) ^ (-δ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hpr.one_le) (by linarith)
          have hprod : 2 * (Real.log (p : ℝ) / Real.log x) * (1 - Real.log (p : ℝ) / Real.log x) * Z_lam (δ * Real.log x) ≤
              4 * ((J - j : ℕ) : ℝ) := by
            have h1 : (Real.log (p : ℝ) / Real.log x) * (1 - Real.log (p : ℝ) / Real.log x) ≤ ((J - j : ℕ) : ℝ) / (J : ℝ) := by
              have := mul_le_mul hu_le1 h1mu (by linarith) zero_le_one; linarith
            have h2 := mul_le_mul (by linarith : 2 * ((Real.log (p : ℝ) / Real.log x) * (1 - Real.log (p : ℝ) / Real.log x)) ≤
              2 * (((J - j : ℕ) : ℝ) / (J : ℝ))) hZ_2J hZ_nn (by positivity)
            rw [show 2 * (((J - j : ℕ) : ℝ) / (J : ℝ)) * (2 * (J : ℝ)) = 4 * ((J - j : ℕ) : ℝ) by field_simp [hJ_pos.ne']; ring] at h2
            linarith [show 2 * (Real.log (p : ℝ) / Real.log x) * (1 - Real.log (p : ℝ) / Real.log x) * Z_lam (δ * Real.log x) =
              2 * ((Real.log (p : ℝ) / Real.log x) * (1 - Real.log (p : ℝ) / Real.log x)) * Z_lam (δ * Real.log x) by ring]
          calc |b_delta p x δ| * (p : ℝ) ^ (-δ) ≤ |b_delta p x δ| * 1 := mul_le_mul_of_nonneg_left hrp (abs_nonneg _)
            _ ≤ 15 * ((J - j : ℕ) : ℝ) := by rw [mul_one]; linarith
        exact (div_le_self (sq_nonneg _) (by exact_mod_cast hpr.one_le)).trans (pow_le_pow_left₀ (norm_nonneg _) hc_le 2)
      have hcard : ((primeIoc (y j) (y (j + 1))).card : ℝ) ≤ 3000 := by
        have hsub' : primeIoc (y j) (y (j + 1)) ⊆ Finset.Ioc 0 ⌊y (j + 1)⌋₊ := fun p hp =>
          Finset.mem_Ioc.mpr ⟨(primeIoc_prime _ _ p hp).pos, (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).2⟩
        have hc := Finset.card_le_card hsub'; rw [Nat.card_Ioc, tsub_zero] at hc
        exact (by exact_mod_cast hc : ((primeIoc (y j) (y (j + 1))).card : ℝ) ≤ (⌊y (j + 1)⌋₊ : ℝ)).trans
          ((Nat.floor_le (by positivity)).trans hyj1_le)
      calc _ ≤ 3000 * (15 * ((J - j : ℕ) : ℝ)) ^ 2 := by
            refine (Finset.sum_le_sum hterm).trans ?_
            rw [Finset.sum_const, nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right hcard (sq_nonneg _)
        _ ≤ K_sig * ((J - j : ℕ) : ℝ) ^ 2 / ((j + 1 : ℕ) : ℝ) := by
            rw [le_div_iff₀ hj1_pos]; rw [hKsig_def]
            have := mul_le_mul_of_nonneg_left hj_bd (show 0 ≤ 225 * 3000 * ((J - j : ℕ) : ℝ) ^ 2 by positivity)
            linarith [show 3000 * (15 * ((J - j : ℕ) : ℝ)) ^ 2 * ((j + 1 : ℕ) : ℝ) =
              225 * 3000 * ((J - j : ℕ) : ℝ) ^ 2 * ((j + 1 : ℕ) : ℝ) by ring]
  have hbasej : (qj : ℝ) * (∑ p ∈ primeIoc (y j) (y (j + 1)), ‖c_prime x δ p‖ ^ 2 / (p : ℝ)) /
      (V / (16 * (J : ℝ) * ((J - j : ℕ) : ℝ) ^ 2)) ^ 2 ≤
      Real.exp (-(((j + 1 : ℕ) : ℝ) + (Real.log V - (J : ℝ) - C_dyad))) := by
    have hJ_mul : (J : ℝ) ≤ ((j + 1 : ℕ) : ℝ) * ((J - j : ℕ) : ℝ) := by
      have hj1r : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj1
      have hJr : (j : ℝ) + 1 ≤ (J : ℝ) := by exact_mod_cast hjJ
      simpa [Nat.cast_sub hjJ.le] using (by nlinarith only [hj1r, hJr] : (J : ℝ) ≤ ((j : ℝ) + 1) * ((J : ℝ) - (j : ℝ)))
    have h1 : (qj : ℝ) * (∑ p ∈ primeIoc (y j) (y (j + 1)), ‖c_prime x δ p‖ ^ 2 / (p : ℝ)) /
        (V / (16 * (J : ℝ) * ((J - j : ℕ) : ℝ) ^ 2)) ^ 2 ≤ 256 * K_sig * ((J - j : ℕ) : ℝ) ^ 8 / V := by
      have hnum := mul_le_mul (Nat.floor_le (div_nonneg hV_pos.le hj1_pos.le)) hsigj
        (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
      have hrew : (V / ((j + 1 : ℕ) : ℝ)) * (K_sig * ((J - j : ℕ) : ℝ) ^ 2 / ((j + 1 : ℕ) : ℝ)) /
          (V / (16 * (J : ℝ) * ((J - j : ℕ) : ℝ) ^ 2)) ^ 2 =
          256 * K_sig * ((J : ℝ) ^ 2 / ((j + 1 : ℕ) : ℝ) ^ 2) * ((J - j : ℕ) : ℝ) ^ 6 / V := by
        field_simp [hV_pos.ne', hJ_pos.ne', hj1_pos.ne']; ring
      have hrat_sq : (J : ℝ) ^ 2 / ((j + 1 : ℕ) : ℝ) ^ 2 ≤ ((J - j : ℕ) : ℝ) ^ 2 := by
        rw [div_le_iff₀ (pow_pos hj1_pos 2), ← mul_pow, mul_comm]; exact pow_le_pow_left₀ hJ_pos.le hJ_mul 2
      calc _ ≤ (V / ((j + 1 : ℕ) : ℝ)) * (K_sig * ((J - j : ℕ) : ℝ) ^ 2 / ((j + 1 : ℕ) : ℝ)) /
            (V / (16 * (J : ℝ) * ((J - j : ℕ) : ℝ) ^ 2)) ^ 2 := div_le_div_of_nonneg_right hnum (sq_nonneg _)
        _ = 256 * K_sig * ((J : ℝ) ^ 2 / ((j + 1 : ℕ) : ℝ) ^ 2) * ((J - j : ℕ) : ℝ) ^ 6 / V := hrew
        _ ≤ 256 * K_sig * (((J - j : ℕ) : ℝ) ^ 2) * ((J - j : ℕ) : ℝ) ^ 6 / V :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrat_sq (by positivity)) (by positivity)) hV_pos.le
        _ = 256 * K_sig * ((J - j : ℕ) : ℝ) ^ 8 / V := by ring
    have hm8 : ((J - j : ℕ) : ℝ) ^ 8 ≤ (8 : ℝ) ^ 8 * Real.exp ((J - j : ℕ) : ℝ) := by
      have h1' : ((J - j : ℕ) : ℝ) / 8 ≤ Real.exp (((J - j : ℕ) : ℝ) / 8) := by
        linarith [Real.add_one_le_exp (((J - j : ℕ) : ℝ) / 8)]
      have h2' := pow_le_pow_left₀ (by positivity) h1' 8
      rw [div_pow, ← Real.exp_nat_mul, show (8 : ℕ) * (((J - j : ℕ) : ℝ) / 8) = ((J - j : ℕ) : ℝ) by push_cast; ring,
        div_le_iff₀ (by positivity)] at h2'; linarith
    have hexp_eq : 256 * K_sig * ((8 : ℝ) ^ 8 * Real.exp ((J - j : ℕ) : ℝ)) / V =
        Real.exp (-(((j + 1 : ℕ) : ℝ) + (Real.log V - (J : ℝ) - C_dyad))) := by
      rw [hCd_def]
      rw [show -(((j + 1 : ℕ) : ℝ) + (Real.log V - (J : ℝ) - (Real.log (256 * K_sig * (8 : ℝ) ^ 8) + 1))) =
        Real.log (256 * K_sig * (8 : ℝ) ^ 8) + ((J - j : ℕ) : ℝ) - Real.log V by
          rw [Nat.cast_sub hjJ.le]; push_cast; ring,
        Real.exp_sub, Real.exp_add, Real.exp_log (by positivity : (0 : ℝ) < 256 * K_sig * (8 : ℝ) ^ 8),
        Real.exp_log hV_pos]
      ring
    exact h1.trans ((div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hm8 (by positivity)) hV_pos.le).trans hexp_eq.le)
  have hpowj : ((qj : ℝ) * (∑ p ∈ primeIoc (y j) (y (j + 1)), ‖c_prime x δ p‖ ^ 2 / (p : ℝ)) /
      (V / (16 * (J : ℝ) * ((J - j : ℕ) : ℝ) ^ 2)) ^ 2) ^ qj ≤ Real.exp (-2 * k * V - 4 * L_2 T) := by
    have h1 := pow_le_pow_left₀ (by positivity) hbasej qj
    rw [← Real.exp_nat_mul] at h1
    have hdiff_nn : 0 ≤ Real.log V - (J : ℝ) - C_dyad := by nlinarith only [hlogV_2kJ, hk, hJ_pos]
    have hqj_j1 : V - (J : ℝ) ≤ (qj : ℝ) * ((j + 1 : ℕ) : ℝ) := by
      have hlt : V / ((j + 1 : ℕ) : ℝ) - 1 ≤ (qj : ℝ) := by linarith only [Nat.lt_floor_add_one (V / ((j + 1 : ℕ) : ℝ))]
      have hm' := mul_le_mul_of_nonneg_right hlt hj1_pos.le
      rw [sub_mul, div_mul_cancel₀ _ hj1_pos.ne', one_mul] at hm'; linarith only [hm', hj1_le_J]
    have hqj_J : V / (J : ℝ) - 1 ≤ (qj : ℝ) := by
      have hlt : V / ((j + 1 : ℕ) : ℝ) - 1 ≤ (qj : ℝ) := by linarith only [Nat.lt_floor_add_one (V / ((j + 1 : ℕ) : ℝ))]
      have hdiv : V / (J : ℝ) ≤ V / ((j + 1 : ℕ) : ℝ) := div_le_div_of_nonneg_left hV_pos.le hj1_pos hj1_le_J
      linarith only [hlt, hdiv]
    have hcancel : (V - (J : ℝ)) + (V / (J : ℝ) - 1) * (Real.log V - (J : ℝ) - C_dyad) =
        (V / (J : ℝ) - 1) * (Real.log V - C_dyad) := by field_simp [hJ_pos.ne']; ring
    have hexp_ge : (V / (J : ℝ) - 1) * (Real.log V - C_dyad) ≤
        (qj : ℝ) * (((j + 1 : ℕ) : ℝ) + (Real.log V - (J : ℝ) - C_dyad)) := by
      rw [mul_add, ← hcancel]
      exact add_le_add hqj_j1 (mul_le_mul_of_nonneg_right hqj_J hdiff_nn)
    exact h1.trans (Real.exp_le_exp.mpr (by linarith only [hexp_ge, hcommon_exp]))
  exact hm.trans (mul_le_mul_of_nonneg_left hpowj (by linarith only [hCM]))

/-- **BFH Lemma 7.3 Case 2 (Discrete RH Tail for `B_mid(C_*) δ L_T T ≤ V ≤ C_* L_T T`):**
Under `RiemannHypothesis`, for every `k > 1/2` and `C_* ≥ 1`, there exist `c_k > 0`, `C_2 > 0`,
and `T_2 ≥ exp (exp (exp 200))` such that uniformly for all `T ≥ T_2`,
`c_k * (L_T T)^(-1/(2k)) * (L_2 T)^(-1) ≤ δ ≤ 1/2`, and `bfh73Bmid C_* * δ * L_T T ≤ V ≤ C_* L_T T`:
`P_disc T {t | V < W_delta δ t} ≤ C_2 * Real.exp (-2 * k * V - 3 * L_2 T)`. -/
theorem bfh_lemma73_case2_disc {k C_star : ℝ} (hk : 1 / 2 < k) (hCs : 1 ≤ C_star) :
    ∃ c_k C_2 T_2 : ℝ, 1 ≤ c_k ∧ 0 < C_2 ∧ Real.exp (Real.exp (Real.exp 200)) ≤ T_2 ∧
      (RiemannHypothesis → ∀ {T δ V : ℝ}, T_2 ≤ T →
        c_k * (L_T T) ^ (-(1 / (2 * k))) * (L_2 T) ^ (-(1 : ℝ)) ≤ δ → δ ≤ 1 / 2 →
        bfh73Bmid C_star * δ * L_T T ≤ V → V ≤ C_star * L_T T →
        P_disc T {t | V < W_delta δ t} ≤ C_2 * Real.exp (-2 * k * V - 3 * L_2 T)) := by
  obtain ⟨C_U, hC_U, hU⟩ := W_delta_le_prime_sq_uniform
  obtain ⟨C_M, T_M, hCM, hTM, hMom⟩ := disc_bfm_moments_div_L4
  set η : ℝ := 1 - 1 / (2 * k)
  have hη : 0 < η := by dsimp only [η]; rw [sub_pos, div_lt_one (by linarith)]; linarith
  set K_sig : ℝ := 225 * 3000 * (8 * C_star + 1)
  have hK_sig : 1 ≤ K_sig := by dsimp only [K_sig]; nlinarith
  set C_dyad : ℝ := Real.log (256 * K_sig * (8 : ℝ) ^ 8) + 1
  have hCd_nn : 0 ≤ C_dyad := by
    dsimp only [C_dyad]
    have h1 : (1 : ℝ) ≤ 256 * K_sig * (8 : ℝ) ^ 8 := by nlinarith
    linarith [Real.log_nonneg h1]
  set c_k : ℝ := max 1 (2 * Real.exp (5 + (C_dyad + 2) / (2 * k)) * C_star ^ η / (η / (8 * k)) + 1)
  obtain ⟨T_η, _, hT_η⟩ := eventually_L2_pow_le_LT_rpow (by positivity : 0 < η / 2) 14
  set L2_req : ℝ := max (max (4 * (C_dyad + 2) / η + 100) (Real.log C_star + 100))
    (max (C_U + 1000) (Real.exp (2 * k + 4) + 1000))
  set T_2 : ℝ := max (max (max T_M T_η) (Real.exp (Real.exp (Real.exp 200)))) (Real.exp (Real.exp L2_req))
  refine ⟨c_k, 4 * C_M, T_2, le_max_left _ _, by positivity,
    (le_max_right _ _).trans (le_max_left _ _), fun hRH {T δ V} hT hδ_lo hδ_ub hV_lo hV_hi => ?_⟩
  have hTM_T : T_M ≤ T := (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans hT
  have hTη_T : T_η ≤ T := (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans hT
  have hT200 : Real.exp (Real.exp (Real.exp 200)) ≤ T := ((le_max_right _ _).trans (le_max_left _ _)).trans hT
  have hTL2 : Real.exp (Real.exp L2_req) ≤ T := (le_max_right _ _).trans hT
  obtain ⟨hT_pos, hLT_pos, hL2_pos, _, hL2_huge, _, hL2_31, _, _, _, _, _⟩ := large_lambda_tower_L3 hT200
  obtain ⟨hMomP, hMomSq⟩ := hMom hRH hTM_T
  have hL2_req_le : L2_req ≤ L_2 T := by
    have h1 : Real.exp L2_req ≤ Real.log T := by
      rw [← Real.log_exp (Real.exp L2_req)]; exact Real.log_le_log (Real.exp_pos _) hTL2
    unfold L_2; rw [← Real.log_exp L2_req]; exact Real.log_le_log (Real.exp_pos _) h1
  have hL2_14 : (L_2 T) ^ 14 ≤ (L_T T) ^ (η / 2) := hT_η hTη_T
  have hL2_1 : (1 : ℝ) ≤ L_2 T := by linarith only [hL2_huge]
  have hLT_1 : (1 : ℝ) ≤ L_T T := by
    have : L_2 T ≤ (L_2 T) ^ 31 := by simpa using pow_le_pow_right₀ hL2_1 (by norm_num : 1 ≤ 31)
    linarith only [hL2_huge, this, hL2_31]
  have hck_ge1 : 1 ≤ c_k := le_max_left _ _
  have hδ_pos : 0 < δ := lt_of_lt_of_le (by positivity) hδ_lo
  -- Show `δ * L_T T ≥ (L_T T)^η / L_2 T ≥ (L_T T)^(η/2) ≥ (L_2 T)^14`
  have hδLT_ge : (L_T T) ^ (η / 2) ≤ δ * L_T T := by
    have h1 : (L_T T) ^ η / L_2 T ≤ δ * L_T T := by
      have hmul := mul_le_mul_of_nonneg_right hδ_lo hLT_pos.le
      have h2 : (L_T T) ^ (-(1 / (2 * k))) * L_T T = (L_T T) ^ η := by
        conv_lhs => arg 2; rw [← Real.rpow_one (L_T T)]
        rw [← Real.rpow_add hLT_pos]; dsimp only [η]; congr 1; ring
      have h3 : 1 * (L_T T) ^ (-(1 / (2 * k))) * (L_2 T) ^ (-(1 : ℝ)) * L_T T ≤
          c_k * (L_T T) ^ (-(1 / (2 * k))) * (L_2 T) ^ (-(1 : ℝ)) * L_T T :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hck_ge1
          (Real.rpow_nonneg hLT_pos.le _)) (Real.rpow_nonneg hL2_pos.le _)) hLT_pos.le
      rw [one_mul, Real.rpow_neg_one] at h3
      rw [Real.rpow_neg_one] at hmul
      have h4 : (L_T T) ^ (-(1 / (2 * k))) * (L_2 T)⁻¹ * L_T T = (L_T T) ^ η / L_2 T := by
        rw [mul_right_comm, h2, div_eq_mul_inv]
      linarith only [hmul, h3, h4]
    have hL2_le_rpow : L_2 T ≤ (L_T T) ^ (η / 2) :=
      (by simpa using pow_le_pow_right₀ hL2_1 (by norm_num : 1 ≤ 14) : L_2 T ≤ (L_2 T) ^ 14).trans hL2_14
    have hsplit : (L_T T) ^ (η / 2) * (L_T T) ^ (η / 2) = (L_T T) ^ η := by
      rw [← Real.rpow_add hLT_pos]; congr 1; ring
    have hdiv : (L_T T) ^ (η / 2) ≤ (L_T T) ^ η / L_2 T := by
      rw [le_div_iff₀ hL2_pos, ← hsplit]
      exact mul_le_mul_of_nonneg_left hL2_le_rpow (Real.rpow_nonneg hLT_pos.le _)
    exact hdiv.trans h1
  have hBmid_ge1 : 1 ≤ bfh73Bmid C_star := by
    unfold bfh73Bmid; linarith [Real.add_one_le_exp (6 * C_star + 10)]
  have hV_rpow : (L_T T) ^ (η / 2) ≤ V := by
    calc (L_T T) ^ (η / 2) ≤ δ * L_T T := hδLT_ge
      _ ≤ bfh73Bmid C_star * (δ * L_T T) := le_mul_of_one_le_left (by positivity) hBmid_ge1
      _ = bfh73Bmid C_star * δ * L_T T := by ring
      _ ≤ V := hV_lo
  have hV_L214 : (L_2 T) ^ 14 ≤ V := hL2_14.trans hV_rpow
  have hV_pos : 0 < V := lt_of_lt_of_le (by positivity) hV_L214
  have hlogV_ge : (η / 2) * L_2 T ≤ Real.log V := by
    have := Real.log_le_log (Real.rpow_pos_of_pos hLT_pos _) hV_rpow
    rw [Real.log_rpow hLT_pos] at this; exact this
  have hlogV_le : Real.log V ≤ 2 * L_2 T := by
    have h1 : Real.log V ≤ Real.log (C_star * L_T T) := Real.log_le_log hV_pos hV_hi
    rw [Real.log_mul (by linarith) hLT_pos.ne'] at h1
    have h2 : Real.log C_star ≤ L_2 T := by
      have : Real.log C_star + 100 ≤ L2_req := (le_max_right _ _).trans (le_max_left _ _)
      linarith
    change Real.log V ≤ 2 * Real.log (L_T T)
    change Real.log C_star ≤ Real.log (L_T T) at h2
    linarith
  -- Set `u = V / (δ * L_T T) ≥ bfh73Bmid C_star`, `J = ⌈log u - log (log u) + 4⌉₊`, `X_max = T / (L_T T)^4`
  set u : ℝ := V / (δ * L_T T)
  have hu_ge : bfh73Bmid C_star ≤ u := (le_div_iff₀ (mul_pos hδ_pos hLT_pos)).mpr (by linarith)
  have hu_pos : 0 < u := lt_of_lt_of_le (bfh73Bmid_pos C_star) hu_ge
  have hlogu_ge : 6 * C_star + 10 ≤ Real.log u := by
    have := Real.log_le_log (bfh73Bmid_pos C_star) hu_ge
    unfold bfh73Bmid at this; rwa [Real.log_exp] at this
  have hlogu_pos : 0 < Real.log u := by linarith
  have hloglogu_pos : 0 < Real.log (Real.log u) := Real.log_pos (by linarith)
  have hloglogu_half : Real.log (Real.log u) ≤ Real.log u / 2 := log_le_half_self hlogu_pos
  have hu_le : u ≤ C_star * L_T T := by
    have h1 : 1 ≤ δ * L_T T := (one_le_pow₀ hL2_1).trans (hL2_14.trans hδLT_ge)
    exact (div_le_self hV_pos.le h1).trans hV_hi
  have hlogu_le : Real.log u ≤ 2 * L_2 T := by
    have h1 := Real.log_le_log hu_pos hu_le
    rw [Real.log_mul (by linarith) hLT_pos.ne'] at h1
    have h2 : Real.log C_star ≤ L_2 T := by
      have : Real.log C_star + 100 ≤ L2_req := (le_max_right _ _).trans (le_max_left _ _)
      linarith
    change Real.log u ≤ 2 * Real.log (L_T T)
    change Real.log C_star ≤ Real.log (L_T T) at h2
    linarith
  set J : ℕ := Nat.ceil (Real.log u - Real.log (Real.log u) + 4)
  have hJ_ge_real : Real.log u - Real.log (Real.log u) + 4 ≤ (J : ℝ) := Nat.le_ceil _
  have hJ_ge_half : Real.log u / 2 + 4 ≤ (J : ℝ) := by linarith
  have hJ_ge_3C : 3 * C_star + 9 ≤ (J : ℝ) := by linarith
  have hJ_ge10 : 10 ≤ J := by exact_mod_cast (by linarith : (10 : ℝ) ≤ (J : ℝ))
  have hJ_pos : (0 : ℝ) < (J : ℝ) := by positivity
  have hJ_le_real : (J : ℝ) ≤ Real.log u - Real.log (Real.log u) + 5 := by
    have hlt := Nat.ceil_lt_add_one (show 0 ≤ Real.log u - Real.log (Real.log u) + 4 by linarith)
    linarith
  have hJ_le_2logu : (J : ℝ) ≤ 2 * Real.log u := by linarith
  have hJ_le_4L2 : (J : ℝ) ≤ 4 * L_2 T := by linarith
  -- Key BFH `(7.15)` bound: `(δ L_T T) * J * exp J ≤ 2 e^5 V`
  have hJeJ : (δ * L_T T) * (J : ℝ) * Real.exp (J : ℝ) ≤ 2 * Real.exp 5 * V := by
    have heJ : Real.exp (J : ℝ) ≤ Real.exp 5 * (u / Real.log u) := by
      calc Real.exp (J : ℝ) ≤ Real.exp (Real.log u - Real.log (Real.log u) + 5) := Real.exp_le_exp.mpr hJ_le_real
        _ = Real.exp 5 * (Real.exp (Real.log u) / Real.exp (Real.log (Real.log u))) := by
            rw [Real.exp_add, Real.exp_sub]; ring
        _ = Real.exp 5 * (u / Real.log u) := by rw [Real.exp_log hu_pos, Real.exp_log hlogu_pos]
    have hprod : (J : ℝ) * Real.exp (J : ℝ) ≤ 2 * Real.exp 5 * u := by
      calc (J : ℝ) * Real.exp (J : ℝ) ≤ (2 * Real.log u) * (Real.exp 5 * (u / Real.log u)) :=
            mul_le_mul hJ_le_2logu heJ (Real.exp_pos _).le (by positivity)
        _ = 2 * Real.exp 5 * u := by field_simp [hlogu_pos.ne']
    have hmul := mul_le_mul_of_nonneg_left hprod (mul_pos hδ_pos hLT_pos).le
    have hu_cancel : (δ * L_T T) * (2 * Real.exp 5 * u) = 2 * Real.exp 5 * V := by
      dsimp only [u]; field_simp [hδ_pos.ne', hLT_pos.ne']
    linarith
  -- Deduce `log V - 2 * k * J ≥ C_dyad + 2` via `bfh73_logV_sub_2kJ_ge`!
  have hlogV_2kJ : C_dyad + 2 ≤ Real.log V - 2 * k * (J : ℝ) :=
    bfh73_logV_sub_2kJ_ge hk hCs hCd_nn hLT_pos hL2_pos hδ_pos hV_pos hV_hi
      hlogV_ge (by have : 4 * (C_dyad + 2) / η + 100 ≤ L2_req := (le_max_left _ _).trans (le_max_left _ _); linarith)
      hJeJ ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _)
        (Real.rpow_nonneg hLT_pos.le _)) (Real.rpow_nonneg hL2_pos.le _)).trans hδ_lo)
  -- Setup `X_max = T / (L_T T)^4` and `x = X_max ^ (J / V)`
  set X_max : ℝ := T / (L_T T) ^ 4
  have hXmax_pos : 0 < X_max := div_pos hT_pos (pow_pos hLT_pos 4)
  have hlogX_eq : Real.log X_max = L_T T - 4 * L_2 T := by
    dsimp only [X_max]; rw [Real.log_div hT_pos.ne' (pow_pos hLT_pos 4).ne', Real.log_pow]
    unfold L_T L_2; push_cast; ring
  have hlogX_910 : (9 / 10 : ℝ) * L_T T ≤ Real.log X_max := by
    rw [hlogX_eq]
    have h2 : (L_2 T) ^ 2 ≤ (L_2 T) ^ 31 := pow_le_pow_right₀ hL2_1 (by norm_num : 2 ≤ 31)
    nlinarith only [hL2_huge, h2, hL2_31]
  have hlogX_pos : 0 < Real.log X_max := by linarith
  have hXmax_gt1 : 1 < X_max := by
    rw [← Real.exp_zero, ← Real.exp_log hXmax_pos]; exact Real.exp_lt_exp.mpr hlogX_pos
  have hlogX_le_LT : Real.log X_max ≤ L_T T := by rw [hlogX_eq]; linarith
  have hLT_div_logX : L_T T / Real.log X_max ≤ 1 + 1 / (2 * (J : ℝ)) := by
    rw [div_le_iff₀ hlogX_pos]
    have h1 : 8 * (J : ℝ) * L_2 T ≤ Real.log X_max := by
      have h2 : (L_2 T) ^ 3 ≤ (L_2 T) ^ 31 := pow_le_pow_right₀ hL2_1 (by norm_num : 3 ≤ 31)
      have hsq : (L_2 T) ^ 2 * L_2 T = (L_2 T) ^ 3 := by ring
      have h32 : 8 * (J : ℝ) * L_2 T ≤ (9 / 10 : ℝ) * (L_2 T) ^ 3 := by nlinarith only [hJ_le_4L2, hL2_huge, hL2_pos, hsq]
      linarith only [h32, h2, hL2_31, hlogX_910]
    have h2 : 4 * L_2 T ≤ (1 / (2 * (J : ℝ))) * Real.log X_max := by
      rw [one_div, inv_mul_eq_div, le_div_iff₀ (by positivity)]; linarith
    rw [add_mul, one_mul]; linarith [hlogX_eq]
  set x : ℝ := X_max ^ ((J : ℝ) / V)
  have hlogx_eq : Real.log x = ((J : ℝ) / V) * Real.log X_max := Real.log_rpow hXmax_pos _
  have hlogx_ge2 : 2 ≤ Real.log x := by
    rw [hlogx_eq]
    have h1 : (3 * C_star) / (C_star * L_T T) ≤ (J : ℝ) / V :=
      div_le_div₀ (by linarith) (by linarith) hV_pos hV_hi
    have h2 : ((3 * C_star) / (C_star * L_T T)) * ((9 / 10 : ℝ) * L_T T) = 27 / 10 := by
      field_simp [(by linarith : C_star ≠ 0), hLT_pos.ne']; ring
    have h3 := mul_le_mul h1 hlogX_910 (by positivity) (by positivity)
    linarith
  have hx2 : 2 ≤ x := by
    have hx_pos : 0 < x := Real.rpow_pos_of_pos hXmax_pos _
    rw [← Real.exp_log hx_pos]
    exact (show (2 : ℝ) ≤ Real.exp 2 by linarith [Real.add_one_le_exp (2 : ℝ)]).trans (Real.exp_le_exp.mpr hlogx_ge2)
  have hx_le_T : x ≤ T := by
    have hJV1 : (J : ℝ) / V ≤ 1 := by
      rw [div_le_one hV_pos]
      have h2 : (L_2 T) ^ 2 ≤ (L_2 T) ^ 14 := pow_le_pow_right₀ hL2_1 (by norm_num : 2 ≤ 14)
      nlinarith only [hJ_le_4L2, hL2_huge, h2, hV_L214]
    have h1 : x ≤ X_max := by
      calc x = X_max ^ ((J : ℝ) / V) := rfl
        _ ≤ X_max ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hXmax_gt1.le hJV1
        _ = X_max := Real.rpow_one X_max
    exact h1.trans (div_le_self hT_pos.le (one_le_pow₀ hLT_1))
  -- Bound `Z_lam (δ * log x) ≤ J - 2`
  have hZ_le : Z_lam (δ * Real.log x) ≤ (J : ℝ) - 2 := by
    have hlam_ge : (9 / 20 : ℝ) * (Real.log u / u) ≤ δ * Real.log x := by
      rw [hlogx_eq]
      have h1 : (J : ℝ) / u * (9 / 10 : ℝ) ≤ δ * (((J : ℝ) / V) * Real.log X_max) := by
        have hm := mul_le_mul_of_nonneg_left hlogX_910 (show 0 ≤ δ * ((J : ℝ) / V) by positivity)
        have hrew : δ * ((J : ℝ) / V) * ((9 / 10 : ℝ) * L_T T) = (J : ℝ) / u * (9 / 10 : ℝ) := by
          dsimp only [u]; field_simp [hδ_pos.ne', hLT_pos.ne', hV_pos.ne']
        linarith [show δ * (((J : ℝ) / V) * Real.log X_max) = δ * ((J : ℝ) / V) * Real.log X_max by ring]
      have h2 : Real.log u / 2 ≤ (J : ℝ) := by linarith
      have h3 : (Real.log u / 2) / u * (9 / 10 : ℝ) ≤ (J : ℝ) / u * (9 / 10 : ℝ) :=
        mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right h2 hu_pos.le) (by norm_num)
      linarith [show (Real.log u / 2) / u * (9 / 10 : ℝ) = (9 / 20 : ℝ) * (Real.log u / u) by ring]
    have hZ1 := (Z_lam_anti (by positivity) hlam_ge).trans (Z_lam_le_log_one_add_inv (by positivity))
    have hinv : 1 / ((9 / 20 : ℝ) * (Real.log u / u)) = (20 / 9 : ℝ) * (u / Real.log u) := by
      field_simp [hu_pos.ne', hlogu_pos.ne']
    rw [hinv] at hZ1
    have hu_div_logu : 1 ≤ u / Real.log u := (one_le_div hlogu_pos).mpr (by linarith [Real.log_le_sub_one_of_pos hu_pos])
    have h4 : 1 + (20 / 9 : ℝ) * (u / Real.log u) ≤ 4 * (u / Real.log u) := by linarith
    have hlog4 : Real.log 4 ≤ 2 := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]; push_cast; linarith [Real.log_two_lt_d9]
    calc Z_lam (δ * Real.log x) ≤ Real.log (4 * (u / Real.log u)) :=
          hZ1.trans (Real.log_le_log (by positivity) h4)
      _ = Real.log 4 + (Real.log u - Real.log (Real.log u)) := by
          rw [Real.log_mul (by norm_num) (by positivity), Real.log_div hu_pos.ne' hlogu_pos.ne']
      _ ≤ (J : ℝ) - 2 := by linarith
  -- Dyadic partition of `P_x` into `Q_0` (`p ≤ y 1`) + `Q_j` (`y j < p ≤ y (j+1)`) + `Q_sq` split at `V^2`
  let y : ℕ → ℝ := fun m => X_max ^ ((m : ℝ) / V)
  have hCU_le : C_U ≤ L_2 T := by
    have : C_U + 1000 ≤ L2_req := (le_max_left _ _).trans (le_max_right _ _)
    linarith
  have he_le : Real.exp (2 * k + 4) ≤ L_2 T := by
    have : Real.exp (2 * k + 4) + 1000 ≤ L2_req := (le_max_right _ _).trans (le_max_right _ _)
    linarith
  have hsub := bfh73_case2_event_cover hRH hT200 hT_pos hLT_pos hL2_pos hL2_1 hL2_huge
    hδ_pos hδ_ub (hL2_14.trans hδLT_ge) hV_L214 hV_pos hlogV_le hJ_ge10 hJ_pos hJ_le_4L2
    hXmax_pos hXmax_gt1 hlogX_pos hLT_div_logX hx2 hx_le_T hlogx_ge2 hZ_le hCU_le hU
  have hQ0_bd := bfh73_case2_Q0_bound (by linarith : 0 < k) hCM hL2_pos hL2_1 hL2_huge
    hδ_pos hδ_ub hV_L214 hV_pos hJ_ge10 hJ_pos hJ_le_4L2 hXmax_pos hXmax_gt1 hlogX_pos
    hlogX_le_LT hlogx_ge2 hZ_le he_le hMomP
  -- Common exponent bound: `-(V / J - 1) * (log V - C_dyad) ≤ -2 * k * V - 4 * L_2 T`
  have hcommon_exp : -((V / (J : ℝ) - 1) * (Real.log V - C_dyad)) ≤ -2 * k * V - 4 * L_2 T := by
    have h3_14 : (L_2 T) ^ 3 ≤ (L_2 T) ^ 14 := pow_le_pow_right₀ hL2_1 (by norm_num : 3 ≤ 14)
    have hsq3 : (L_2 T) ^ 2 * L_2 T = (L_2 T) ^ 3 := by ring
    have hVJ_ge : 2 * L_2 T ≤ V / (J : ℝ) := by
      rw [le_div_iff₀ hJ_pos]
      have h8 : 2 * L_2 T * (J : ℝ) ≤ (L_2 T) ^ 3 := by nlinarith only [hJ_le_4L2, hL2_huge, hL2_pos, hsq3]
      linarith only [h8, h3_14, hV_L214]
    have h1 : (V / (J : ℝ) - 1) * (2 * k * (J : ℝ) + 2) ≤ (V / (J : ℝ) - 1) * (Real.log V - C_dyad) :=
      mul_le_mul_of_nonneg_left (by linarith only [hlogV_2kJ]) (by linarith only [hVJ_ge, hL2_huge])
    have h2 : (V / (J : ℝ) - 1) * (2 * k * (J : ℝ) + 2) = 2 * k * V + 2 * (V / (J : ℝ)) - 2 * k * (J : ℝ) - 2 := by
      field_simp [hJ_pos.ne']; ring
    have h3 : 2 * k * (J : ℝ) ≤ Real.log V := by linarith only [hlogV_2kJ, hCd_nn]
    have h4 : 4 * L_2 T + Real.log V + 2 ≤ 2 * (V / (J : ℝ)) := by
      rw [← mul_div_assoc, le_div_iff₀ hJ_pos]
      have h8 : (4 * L_2 T + Real.log V + 2) * (J : ℝ) ≤ (L_2 T) ^ 3 := by
        nlinarith only [hJ_le_4L2, hJ_pos, hlogV_le, hL2_huge, hL2_pos, hsq3]
      linarith only [h8, h3_14, hV_L214, hV_pos]
    linarith only [h1, h2, h3, h4]
  have hQsq_bd := bfh73_case2_Qsq_bound (k := k) hCM hCd_nn hL2_pos hL2_1 hL2_huge hδ_pos
    hV_L214 hV_pos (by nlinarith only [hlogV_ge, hη, hL2_pos]) hJ_pos hJ_le_4L2 hXmax_pos hXmax_gt1
    hlogx_ge2 hZ_le hcommon_exp hMomSq
  have hQj_bd := bfh73_case2_Qj_bound hk hCs hCM rfl rfl hK_sig hLT_pos hL2_1 hL2_huge
    hδ_pos hV_L214 hV_pos hV_hi hJ_pos hJ_le_4L2 hlogV_2kJ hXmax_pos hXmax_gt1 hlogX_pos
    hlogX_910 hlogx_ge2 hZ_le hcommon_exp hMomP
  -- Combine all blocks via union bound
  rw [← P_disc_inter_Icc_eq T {t | V < W_delta δ t}]
  simp only [Set.mem_ofPred_eq]
  have hunion1 := (P_disc_mono T hsub).trans (P_disc_union_le T _ _)
  have hunion2 := P_disc_union_le T
    {t ∈ Set.Icc T (2 * T) | V / (4 * (J : ℝ)) < ‖∑ p ∈ primeSet (y 1), c_prime x δ p * (p : ℂ) ^ (-(((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I))‖}
    {t ∈ Set.Icc T (2 * T) | V / (4 * (J : ℝ)) < ‖∑ p ∈ primeIoc (V ^ 2) (Real.sqrt x), c_primeSq x δ p * ((p ^ 2 : ℕ) : ℂ) ^ (-(((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I))‖}
  have hunion3 := finset_union_bound (fun h => P_disc_mono T h) (P_disc_union_le T) (by unfold P_disc; simp)
    (Finset.Ico 1 J) (fun j => {t ∈ Set.Icc T (2 * T) | V / (16 * (J : ℝ) * ((J - j : ℕ) : ℝ) ^ 2) <
      ‖∑ p ∈ primeIoc (y j) (y (j + 1)), c_prime x δ p * (p : ℂ) ^ (-(((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I))‖})
  have hsum_dyad : ∑ j ∈ Finset.Ico 1 J, P_disc T {t ∈ Set.Icc T (2 * T) | V / (16 * (J : ℝ) * ((J - j : ℕ) : ℝ) ^ 2) <
      ‖∑ p ∈ primeIoc (y j) (y (j + 1)), c_prime x δ p * (p : ℂ) ^ (-(((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I))‖} ≤
      C_M * Real.exp (-2 * k * V - 3 * L_2 T) := by
    calc _ ≤ ∑ _j ∈ Finset.Ico 1 J, C_M * Real.exp (-2 * k * V - 4 * L_2 T) := Finset.sum_le_sum hQj_bd
      _ = ((Finset.Ico 1 J).card : ℝ) * (C_M * Real.exp (-2 * k * V - 4 * L_2 T)) := by simp
      _ ≤ (J : ℝ) * (C_M * Real.exp (-2 * k * V - 4 * L_2 T)) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact_mod_cast (by rw [Nat.card_Ico]; omega : (Finset.Ico 1 J).card ≤ J)
      _ ≤ Real.exp (L_2 T) * (C_M * Real.exp (-2 * k * V - 4 * L_2 T)) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          have h1 : (J : ℝ) ≤ L_T T := by
            have h2 : (L_2 T) ^ 2 ≤ (L_2 T) ^ 31 := pow_le_pow_right₀ hL2_1 (by norm_num : 2 ≤ 31)
            nlinarith only [hJ_le_4L2, hL2_huge, h2, hL2_31]
          rwa [show Real.exp (L_2 T) = L_T T from Real.exp_log hLT_pos]
      _ = C_M * Real.exp (-2 * k * V - 3 * L_2 T) := by
          rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
  have hCM_exp_nn : 0 ≤ C_M * Real.exp (-2 * k * V - 3 * L_2 T) := by positivity
  calc P_disc T {t ∈ Set.Icc T (2 * T) | V < W_delta δ t}
      ≤ P_disc T ({t ∈ Set.Icc T (2 * T) | V / (4 * (J : ℝ)) < ‖∑ p ∈ primeSet (y 1), c_prime x δ p * (p : ℂ) ^ (-(((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I))‖} ∪
          {t ∈ Set.Icc T (2 * T) | V / (4 * (J : ℝ)) < ‖∑ p ∈ primeIoc (V ^ 2) (Real.sqrt x), c_primeSq x δ p * ((p ^ 2 : ℕ) : ℂ) ^ (-(((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I))‖}) +
        P_disc T (⋃ j ∈ Finset.Ico 1 J, {t ∈ Set.Icc T (2 * T) | V / (16 * (J : ℝ) * ((J - j : ℕ) : ℝ) ^ 2) <
          ‖∑ p ∈ primeIoc (y j) (y (j + 1)), c_prime x δ p * (p : ℂ) ^ (-(((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I))‖}) := hunion1
    _ ≤ (C_M * Real.exp (-2 * k * V - 3 * L_2 T) + C_M * Real.exp (-2 * k * V - 3 * L_2 T)) +
        C_M * Real.exp (-2 * k * V - 3 * L_2 T) :=
        add_le_add (hunion2.trans (add_le_add hQ0_bd hQsq_bd)) (hunion3.trans hsum_dyad)
    _ ≤ 4 * C_M * Real.exp (-2 * k * V - 3 * L_2 T) := by linarith only [hCM_exp_nn]

/-! ## 3. Integrated Discrete RH BFH Lemma 7.3 Tail Bound (`[A₀ L_2 T, C_* L_T T]`) -/

/-- **Headline Integrated Discrete RH BFH Lemma 7.3 Tail Bound (`k > 1/2`):**
Under `RiemannHypothesis`, for every `k > 1/2` and `C_* ≥ 1`, there exist `c_k ≥ 1`, `C_int > 0`,
and `T_tail ≥ exp (exp (exp 200))` such that uniformly for all `T ≥ T_tail` and
`c_k * (L_T T)^(-1/(2k)) * (L_2 T)^(-1) ≤ δ ≤ 1/2`:
`∫ V in (bfh73A0 k C_* * L_2 T)..(C_* * L_T T), (2 * k) * Real.exp (2 * k * V) * P_disc T {t | V < W_delta δ t} ≤ C_int`. -/
theorem bfh_lemma73_tail_integral_disc {k C_star : ℝ} (hk : 1 / 2 < k) (hCs : 1 ≤ C_star) :
    ∃ c_k C_int T_tail : ℝ, 1 ≤ c_k ∧ 0 < C_int ∧ Real.exp (Real.exp (Real.exp 200)) ≤ T_tail ∧
      (RiemannHypothesis → ∀ {T δ : ℝ}, T_tail ≤ T →
        c_k * (L_T T) ^ (-(1 / (2 * k))) * (L_2 T) ^ (-(1 : ℝ)) ≤ δ → δ ≤ 1 / 2 →
        ∫ V in (bfh73A0 k C_star * L_2 T)..(C_star * L_T T),
          (2 * k) * Real.exp (2 * k * V) * P_disc T {t | V < W_delta δ t} ≤ C_int) := by
  have hk_pos : 0 < k := by linarith
  obtain ⟨C_1, T_1, hC1, hT1, hcase1⟩ := bfh_lemma73_case1_disc hk_pos hCs
  obtain ⟨c_k, C_2, T_2, hck1, hC2, hT2, hcase2⟩ := bfh_lemma73_case2_disc hk hCs
  set η : ℝ := 1 - 1 / (2 * k)
  have hη : 0 < η := by dsimp only [η]; rw [sub_pos, div_lt_one (by linarith)]; linarith
  obtain ⟨T_η, _, hT_η⟩ := eventually_L2_pow_le_LT_rpow hη 1
  set L2_req : ℝ := max (bfh73A0 k C_star + 10) (2 * k * C_2 * C_star + 10)
  set T_tail : ℝ := max (max T_1 T_2) (max T_η (Real.exp (Real.exp L2_req)))
  refine ⟨c_k, k * C_1 + 1, T_tail, hck1, by positivity,
    hT1.trans ((le_max_left _ _).trans (le_max_left _ _)), fun hRH {T δ} hT hδ_lo hδ_ub => ?_⟩
  have hT1_T : T_1 ≤ T := ((le_max_left _ _).trans (le_max_left _ _)).trans hT
  have hT2_T : T_2 ≤ T := ((le_max_right _ _).trans (le_max_left _ _)).trans hT
  have hTη_T : T_η ≤ T := ((le_max_left _ _).trans (le_max_right _ _)).trans hT
  have hTL2 : Real.exp (Real.exp L2_req) ≤ T := ((le_max_right _ _).trans (le_max_right _ _)).trans hT
  have hT200 : Real.exp (Real.exp (Real.exp 200)) ≤ T := hT1.trans hT1_T
  obtain ⟨_, hLT_pos, hL2_pos, _, hL2_huge, _, hL2_31, _, _, _, _, _⟩ := large_lambda_tower_L3 hT200
  have hL2_req_le : L2_req ≤ L_2 T := by
    have h1 : Real.exp L2_req ≤ Real.log T := by
      rw [← Real.log_exp (Real.exp L2_req)]; exact Real.log_le_log (Real.exp_pos _) hTL2
    unfold L_2; rw [← Real.log_exp L2_req]; exact Real.log_le_log (Real.exp_pos _) h1
  have hδ_1LT : 1 / L_T T ≤ δ := by
    rw [div_le_iff₀ hLT_pos]
    have hmul := mul_le_mul_of_nonneg_right hδ_lo hLT_pos.le
    have h2 : (L_T T) ^ (-(1 / (2 * k))) * L_T T = (L_T T) ^ η := by
      conv_lhs => arg 2; rw [← Real.rpow_one (L_T T)]
      rw [← Real.rpow_add hLT_pos]; dsimp only [η]; congr 1; ring
    have h3 : 1 ≤ (L_T T) ^ η / L_2 T := (one_le_div hL2_pos).mpr (by simpa using hT_η hTη_T)
    have h4 : (L_T T) ^ η / L_2 T ≤ c_k * (L_T T) ^ (-(1 / (2 * k))) * (L_2 T) ^ (-(1 : ℝ)) * L_T T := by
      rw [Real.rpow_neg_one, div_eq_mul_inv, ← h2]
      have : 1 * ((L_T T) ^ (-(1 / (2 * k))) * L_T T * (L_2 T)⁻¹) ≤
          c_k * ((L_T T) ^ (-(1 / (2 * k))) * L_T T * (L_2 T)⁻¹) :=
        mul_le_mul_of_nonneg_right hck1 (by positivity)
      linarith
    linarith
  set M_lo : ℝ := bfh73A0 k C_star * L_2 T
  set M_hi : ℝ := C_star * L_T T
  have hM_order : M_lo ≤ M_hi := by
    have hA_le : bfh73A0 k C_star ≤ L_2 T := by linarith [le_max_left (bfh73A0 k C_star + 10) (2 * k * C_2 * C_star + 10), hL2_req_le]
    have h2 : (L_2 T) ^ 2 ≤ (L_2 T) ^ 31 := pow_le_pow_right₀ (by linarith only [hL2_huge] : (1 : ℝ) ≤ L_2 T) (by norm_num : 2 ≤ 31)
    nlinarith only [hA_le, h2, hL2_31, hCs, hL2_pos]
  set M_mid : ℝ := min M_hi (max M_lo (bfh73Bmid C_star * δ * L_T T))
  have hlo_mid : M_lo ≤ M_mid := le_min hM_order (le_max_left _ _)
  have hmid_hi : M_mid ≤ M_hi := min_le_left _ _
  have hf_anti : Antitone (fun V : ℝ => P_disc T {t | V < W_delta δ t}) := fun V₁ V₂ hV =>
    P_disc_mono T fun t ht => lt_of_le_of_lt hV ht
  have hf_nn : ∀ V : ℝ, 0 ≤ P_disc T {t | V < W_delta δ t} := fun V => P_disc_nonneg T _
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_exp_two_k_mul_antitone hk_pos hf_anti hf_nn M_lo M_mid)
    (intervalIntegrable_exp_two_k_mul_antitone hk_pos hf_anti hf_nn M_mid M_hi)]
  have hleft : ∫ V in M_lo..M_mid, (2 * k) * Real.exp (2 * k * V) * P_disc T {t | V < W_delta δ t} ≤ k * C_1 := by
    by_cases heq : M_lo = M_mid
    · rw [heq, intervalIntegral.integral_same]; positivity
    · have hlt : M_lo < M_mid := lt_of_le_of_ne hlo_mid heq
      have hmid_le_B : M_mid ≤ bfh73Bmid C_star * δ * L_T T := by
        have hlt2 : M_lo < max M_lo (bfh73Bmid C_star * δ * L_T T) := lt_of_lt_of_le hlt (min_le_right _ _)
        have hmax_eq : max M_lo (bfh73Bmid C_star * δ * L_T T) = bfh73Bmid C_star * δ * L_T T := by
          rcases le_total M_lo (bfh73Bmid C_star * δ * L_T T) with h | h
          · exact max_eq_right h
          · exfalso; rw [max_eq_left h] at hlt2; exact lt_irrefl _ hlt2
        exact (min_le_right _ _).trans hmax_eq.le
      have hpt : ∀ V ∈ Set.Icc M_lo M_mid,
          (2 * k) * Real.exp (2 * k * V) * P_disc T {t | V < W_delta δ t} ≤ (2 * k * C_1) * Real.exp (-2 * V) := fun V hV => by
        have hc1 := hcase1 hRH hT1_T hδ_1LT hδ_ub hV.1 (hV.2.trans hmid_le_B)
        calc _ ≤ (2 * k) * Real.exp (2 * k * V) * (C_1 * Real.exp (-(2 * k + 2) * V)) :=
              mul_le_mul_of_nonneg_left hc1 (by positivity)
          _ = (2 * k * C_1) * (Real.exp (2 * k * V) * Real.exp (-(2 * k + 2) * V)) := by ring
          _ = (2 * k * C_1) * Real.exp (-2 * V) := by rw [← Real.exp_add]; congr 2; ring
      have hcont : Continuous (fun V : ℝ => (2 * k * C_1) * Real.exp (-2 * V)) :=
        continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))
      have hint := intervalIntegral.integral_mono_on hlo_mid
        (intervalIntegrable_exp_two_k_mul_antitone hk_pos hf_anti hf_nn M_lo M_mid)
        (hcont.intervalIntegrable M_lo M_mid) hpt
      have hcomp : ∫ V in M_lo..M_mid, (2 * k * C_1) * Real.exp (-2 * V) =
          k * C_1 * (Real.exp (-2 * M_lo) - Real.exp (-2 * M_mid)) := by
        have hderiv : ∀ V ∈ Set.uIcc M_lo M_mid,
            HasDerivAt (fun x : ℝ => -(k * C_1) * Real.exp (-2 * x)) ((2 * k * C_1) * Real.exp (-2 * V)) V := fun V _ => by
          have hd : HasDerivAt (fun x : ℝ => -(k * C_1) * Real.exp (-2 * x))
              (-(k * C_1) * (Real.exp (-2 * V) * (-2 * 1))) V :=
            ((hasDerivAt_id V).const_mul (-2 : ℝ)).exp.const_mul (-(k * C_1))
          convert hd using 1; ring
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable M_lo M_mid)]
        ring
      have hA0_nn : 0 ≤ bfh73A0 k C_star := by linarith only [bfh73A0_ge_60 (k := k) (C_star := C_star), hk_pos]
      have hMlo_nn : 0 ≤ M_lo := mul_nonneg hA0_nn hL2_pos.le
      have hdiff_le : Real.exp (-2 * M_lo) - Real.exp (-2 * M_mid) ≤ 1 := by
        have h1 : Real.exp (-2 * M_lo) ≤ Real.exp 0 := Real.exp_le_exp.mpr (by linarith)
        linarith [Real.exp_zero, Real.exp_pos (-2 * M_mid)]
      calc _ ≤ k * C_1 * (Real.exp (-2 * M_lo) - Real.exp (-2 * M_mid)) := hcomp ▸ hint
        _ ≤ k * C_1 * 1 := mul_le_mul_of_nonneg_left hdiff_le (by positivity)
        _ = k * C_1 := mul_one _
  have hright : ∫ V in M_mid..M_hi, (2 * k) * Real.exp (2 * k * V) * P_disc T {t | V < W_delta δ t} ≤ 1 := by
    by_cases heq : M_mid = M_hi
    · rw [heq, intervalIntegral.integral_same]; norm_num
    · have hlt : M_mid < M_hi := lt_of_le_of_ne hmid_hi heq
      have hB_le_mid : bfh73Bmid C_star * δ * L_T T ≤ M_mid := by
        have hmin_eq : M_mid = max M_lo (bfh73Bmid C_star * δ * L_T T) := by
          rcases le_total M_hi (max M_lo (bfh73Bmid C_star * δ * L_T T)) with h | h
          · exfalso; dsimp only [M_mid] at hlt; rw [min_eq_left h] at hlt; exact lt_irrefl _ hlt
          · exact min_eq_right h
        rw [hmin_eq]; exact le_max_right _ _
      have hpt : ∀ V ∈ Set.Icc M_mid M_hi,
          (2 * k) * Real.exp (2 * k * V) * P_disc T {t | V < W_delta δ t} ≤ (2 * k * C_2) / (L_T T) ^ 3 := fun V hV => by
        have hc2 := hcase2 hRH hT2_T hδ_lo hδ_ub (hB_le_mid.trans hV.1) hV.2
        calc _ ≤ (2 * k) * Real.exp (2 * k * V) * (C_2 * Real.exp (-2 * k * V - 3 * L_2 T)) :=
              mul_le_mul_of_nonneg_left hc2 (by positivity)
          _ = (2 * k * C_2) * (Real.exp (2 * k * V) * Real.exp (-2 * k * V - 3 * L_2 T)) := by ring
          _ = (2 * k * C_2) * Real.exp (-(3 * L_2 T)) := by
              rw [← Real.exp_add]; congr 2; ring
          _ = (2 * k * C_2) / (L_T T) ^ 3 := by
              rw [Real.exp_neg, show 3 * L_2 T = (3 : ℕ) * L_2 T by push_cast; ring, Real.exp_nat_mul,
                show Real.exp (L_2 T) = L_T T from Real.exp_log hLT_pos, div_eq_mul_inv]
      have hint := intervalIntegral.integral_mono_on hmid_hi
        (intervalIntegrable_exp_two_k_mul_antitone hk_pos hf_anti hf_nn M_mid M_hi) intervalIntegrable_const hpt
      rw [intervalIntegral.integral_const, smul_eq_mul] at hint
      have hMmid_nn : 0 ≤ M_mid := le_trans (mul_nonneg (by linarith only [bfh73A0_ge_60 (k := k) (C_star := C_star), hk_pos]) hL2_pos.le) hlo_mid
      have hlen : M_hi - M_mid ≤ C_star * L_T T := by dsimp only [M_hi]; linarith
      have hbd : C_star * L_T T * ((2 * k * C_2) / (L_T T) ^ 3) ≤ 1 := by
        rw [show C_star * L_T T * ((2 * k * C_2) / (L_T T) ^ 3) = (2 * k * C_2 * C_star) / (L_T T) ^ 2 by field_simp [hLT_pos.ne'],
          div_le_one (pow_pos hLT_pos 2)]
        have h1 : 2 * k * C_2 * C_star ≤ L_2 T := by
          linarith [le_max_right (bfh73A0 k C_star + 10) (2 * k * C_2 * C_star + 10), hL2_req_le]
        have h2 : L_2 T ≤ L_T T := by
          have h3 : L_2 T ≤ (L_2 T) ^ 31 := by simpa using pow_le_pow_right₀ (by linarith only [hL2_huge] : (1 : ℝ) ≤ L_2 T) (by norm_num : 1 ≤ 31)
          linarith only [h3, hL2_31]
        nlinarith only [h1, h2, hL2_huge]
      exact hint.trans ((mul_le_mul_of_nonneg_right hlen (by positivity)).trans hbd)
  linarith

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Non-vacuity witness: `bfh_lemma73_tail_integral_disc` instantiates cleanly at `k = 1, C_* = 10`. -/
example : ∃ c_k C_int T_tail : ℝ, 1 ≤ c_k ∧ 0 < C_int ∧ Real.exp (Real.exp (Real.exp 200)) ≤ T_tail := by
  obtain ⟨c_k, C_int, T_tail, hck, hC, hT, _⟩ := bfh_lemma73_tail_integral_disc (k := 1) (C_star := 10) (by norm_num) (by norm_num)
  exact ⟨c_k, C_int, T_tail, hck, hC, hT⟩

end MultiscaleBulk.B2Collapse
