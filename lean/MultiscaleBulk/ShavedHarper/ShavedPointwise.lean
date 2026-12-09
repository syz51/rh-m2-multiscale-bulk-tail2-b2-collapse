/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import MultiscaleBulk.ShavedHarper.ShavedGoodEvent

/-!
# Shaved Unweighted-Partition Harper — Exhaustive 7-Branch Pointwise Majorant (`ShavedPointwise`)

100% pure-Mathlib (`Bucket B = 0`, zero `sorry`, zero custom axioms) exhaustive pointwise majorant
for the shaved unweighted-partition Harper method (`optimal-lambda closure` Theorem 3):
- Region 1: all `0 ≤ j ≤ K` satisfy `shGoodAt ... j s` -> unweighted `shSqMajorantAt ... K ∅ s`
  with exact `exp(2 k (C₂_bfh / β_K + C_const) + 1 / (50 β_K))`;
- Region 2 (`1 ≤ j ≤ K`, least failing level): splits into 2A (`shGBlk j`), 2B (`shTopPrimes j m`),
  2C-low (`shLowPrimes j n`), and 2C-B0 (`shB0LargeSet`), peeling only the colliding index set `S`;
- Region 3 (`j = 0`, `W_δ ≤ V_0`): homogeneous `shGBlk 0` and `shDPoly shB0LargeSet` powers;
- Region 4 (`j = 0`, `W_δ > V_0`): reuses `MultiscaleBulk.OptLambdaHarper.genReg4Majorant` verbatim!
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

/-- Master 7-branch shaved pointwise majorant: Region 1 (`T_hol`), Regions 2A/2B/2C-low/2C-B0,
Region 3 (`j = 0`, small `W_δ`), and Region 4 (`genReg4Majorant`). -/
def shMajorantTotal (k C₂_bfh C₂_grid C_const β_K r A_step M_w lam ε : ℝ) (K : ℕ) (T : ℝ)
    (s : ℂ) : ℝ :=
  -- Region 1: all `0 ≤ j ≤ K` good
  Real.exp (2 * k * (C₂_bfh / β_K + C_const) + 1 / (50 * β_K)) *
    shSqMajorantAt k β_K r A_step M_w lam ε K T K ∅ s +
  -- Region 2A: `‖shGBlk j‖ > A_j`
  (∑ j ∈ Finset.Icc 1 K,
    Real.exp (2 * k * (C₂_grid / genBeta β_K r K (j - 1) + C_const) + 1 / (50 * genBeta β_K r K (j - 1))) *
      shSqMajorantAt k β_K r A_step M_w lam ε K T (j - 1) ∅ s *
      (‖shGBlk β_K r K T j s‖ / genA β_K r A_step 1 K j) ^ (2 * genM β_K r ε K j)) +
  -- Region 2B: `‖shDPoly (shTopPrimes j m)‖ > shTopB j m`
  (∑ j ∈ Finset.Icc 1 K, ∑ m ∈ Finset.range (shTopMaxM r + 1),
    Real.exp (2 * k * (C₂_grid / genBeta β_K r K (j - 1) + C_const) +
        1 / (50 * genBeta β_K r K (j - 1)) + shPeelCost k β_K r A_step K (j - 1) (shTopIdx k r j m)) *
      shSqMajorantAt k β_K r A_step M_w lam ε K T (j - 1) (shTopIdx k r j m) s *
      (‖shDPoly (shTopPrimes β_K r K T k j m) (genCutoff β_K r K T j)
          (shiftDelta T lam (genBeta β_K r K j)) s‖ / shTopB k C₂_grid β_K r K j m) ^
        (2 * shTopQ k β_K r ε K j m)) +
  -- Region 2C-low: `‖shDPoly (shLowPrimes j n)‖ > shLowB j n`
  (∑ j ∈ Finset.Icc 1 K, ∑ n ∈ Finset.Icc 1 (shLowMaxN β_K r K j),
    Real.exp (2 * k * (C₂_grid / genBeta β_K r K (j - 1) + C_const) +
        1 / (50 * genBeta β_K r K (j - 1)) + shPeelCost k β_K r A_step K (j - 1) (shLowIdx β_K r K j n)) *
      shSqMajorantAt k β_K r A_step M_w lam ε K T (j - 1) (shLowIdx β_K r K j n) s *
      (‖shDPoly (shLowPrimes β_K r K T j n) (genCutoff β_K r K T j)
          (shiftDelta T lam (genBeta β_K r K j)) s‖ / shLowB k C₂_grid β_K r K j n) ^
        (2 * shLowQ β_K r ε K j n)) +
  -- Region 2C-B0: `‖shDPoly shB0LargeSet‖ > shB0B j`
  (∑ j ∈ Finset.Icc 1 K,
    Real.exp (2 * k * (C₂_grid / genBeta β_K r K (j - 1) + C_const) +
        1 / (50 * genBeta β_K r K (j - 1)) + shPeelCost k β_K r A_step K (j - 1) {0}) *
      shSqMajorantAt k β_K r A_step M_w lam ε K T (j - 1) {0} s *
      (‖shDPoly (shB0LargeSet β_K r K T) (genCutoff β_K r K T j)
          (shiftDelta T lam (genBeta β_K r K j)) s‖ / shB0B k β_K r K j) ^
        (2 * shB0Q β_K r ε K)) +
  -- Region 3: `j = 0`, `W_δ ≤ V_0`
  Real.exp (2 * k * genV0 C₂_grid β_K r K) *
    ((‖shGBlk β_K r K T 0 s‖ / genA β_K r A_step 1 K 0) ^ (2 * shB0Q β_K r ε K) +
     (‖shDPoly (shB0LargeSet β_K r K T) (genCutoff β_K r K T 0)
        (shiftDelta T lam (genBeta β_K r K 0)) s‖ / shB0B k β_K r K 0) ^ (2 * shB0Q β_K r ε K)) +
  -- Region 4: `j = 0`, `W_δ > V_0`
  genReg4Majorant k C₂_grid β_K r lam K T s

private lemma shSqMajorantAt_nonneg (k β_K r A_step M_w lam ε : ℝ) (K : ℕ) (T : ℝ) (ℓ : ℕ)
    (S : Finset ℕ) (s : ℂ) : 0 ≤ shSqMajorantAt k β_K r A_step M_w lam ε K T ℓ S s := by
  unfold shSqMajorantAt
  exact add_nonneg (add_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => by positivity))
    (Finset.sum_nonneg fun _ _ => by positivity)

/-- **Master Shaved 7-Branch Pointwise Majorant (`sh_harper_pointwise_majorant`):**
For ANY zero `γ` obeying the general-`λ` `BFH` prime+prime-square bound on `[genBetaMin lam T, β_K]`,
`exp(2 k W_delta (alpha0 T) γ) ≤ shMajorantTotal ... (1/2 + i γ)`. -/
theorem sh_harper_pointwise_majorant
    {k C₂_bfh C₂_grid C_const β_K r A_step M_w lam ε T γ : ℝ} {K : ℕ}
    (hk : 1 < k) (hC2_le : C₂_bfh ≤ C₂_grid) (hC2 : 1 ≤ C₂_grid) (hCconst : 0 ≤ C_const)
    (hβ : 0 < β_K) (hβ64 : β_K ≤ 1 / 64) (hr1 : 1 < r) (hr2 : r ≤ 2)
    (hA1 : 1 ≤ A_step) (hMw1 : 1 ≤ M_w) (hlam0 : 0 < lam) (hlam4 : lam ≤ 1 / 4)
    (hZ : Z_lam lam ≤ C₂_grid)
    (hβ_small : β_K ≤ (r - 1) ^ 2 / 4) (hT : 1000 ≤ T) (hL2 : 64 ≤ L_2 T)
    (hL_ratio : (2 / 3 : ℝ) * Real.log T ≤ L_T T)
    (hβ0_le : genBeta β_K r K 0 ≤ 1 / (L_2 T) ^ 2)
    (hβmin_le : genBetaMin lam T ≤ genBeta β_K r K 0) (hx_min : 4 ≤ T ^ genBetaMin lam T)
    (hx0_sp : 2 * (L_2 T) ^ 2 ≤ genCutoff β_K r K T 0)
    (hCconst_le : 16 * (C_const + 1) ≤ genV0 C₂_grid β_K r K)
    (hVmax_big : 3 * M_w * (Real.log T) ^ (3 / 4 : ℝ) + C_const ≤ C₂_grid / genBetaMin lam T)
    (hsmall_sp : (2 * Real.log (2 * (L_2 T) ^ 2) / Real.log (genCutoff β_K r K T 0)) *
      (10 + 2 * Z_lam lam) ≤ 1)
    (hm0_le : ((2 ^ sqStart (3 * k) : ℕ) : ℝ) ≤ 2 * (L_2 T) ^ 2)
    (hTiny_small : 408 * k * C₂_grid * (L_2 T) ^ 2 ≤ (1 / 500 : ℝ) * Real.log T)
    (hTopB_small : 4000 * k * C₂_grid ^ (-(1 / 2 : ℝ)) * Real.exp (k * C₂_grid + 20) * Real.sqrt β_K ≤ 1 / 500)
    (hLowB_small : 400 * k * C₂_grid * Real.exp (k * C₂_grid + 20) * Real.sqrt β_K ≤ 1 / 500)
    (hMw : ∀ lam_eff u, lam ≤ lam_eff → 0 < u → u ≤ 1 → |w_lambda lam_eff u| ≤ M_w)
    (hBFH : ∀ β : ℝ, genBetaMin lam T ≤ β → β ≤ β_K →
      W_delta (alpha0 T) γ ≤
        (P_x (T ^ β) (shiftDelta T lam β) (((1 / 2 : ℝ) : ℂ) + (γ : ℂ) * Complex.I) +
         Q_sq_x (T ^ β) (shiftDelta T lam β) (((1 / 2 : ℝ) : ℂ) + (γ : ℂ) * Complex.I)).re +
          C₂_bfh / β + C_const) :
    Real.exp (2 * k * W_delta (alpha0 T) γ) ≤
      shMajorantTotal k C₂_bfh C₂_grid C_const β_K r A_step M_w lam ε K T
        (((1 / 2 : ℝ) : ℂ) + (γ : ℂ) * Complex.I) := by
  set s : ℂ := ((1 / 2 : ℝ) : ℂ) + (γ : ℂ) * Complex.I
  have hx0_ge4 : 4 ≤ genCutoff β_K r K T 0 :=
    hx_min.trans (Real.rpow_le_rpow_of_exponent_le (by linarith) hβmin_le)
  have hnn1 : 0 ≤ Real.exp (2 * k * (C₂_bfh / β_K + C_const) + 1 / (50 * β_K)) *
      shSqMajorantAt k β_K r A_step M_w lam ε K T K ∅ s :=
    mul_nonneg (Real.exp_pos _).le (shSqMajorantAt_nonneg _ _ _ _ _ _ _ _ _ _ _ _)
  have hA_pos : ∀ i : ℕ, 0 < genA β_K r A_step 1 K i := fun i => by
    have := genBeta_pos hβ hr1 K i
    cases i with | zero => dsimp only [genA]; positivity | succ i => dsimp only [genA]; positivity
  have hTopB_pos : ∀ j m : ℕ, 0 < shTopB k C₂_grid β_K r K j m := fun j m => by
    have := genBeta_pos hβ hr1 K j
    cases m with | zero => dsimp only [shTopB]; positivity | succ m => dsimp only [shTopB]; positivity
  have hLowB_pos : ∀ j n : ℕ, 0 < shLowB k C₂_grid β_K r K j n := fun j n => by
    have := genBeta_pos hβ hr1 K j; unfold shLowB; positivity
  have hB0B_pos : ∀ j : ℕ, 0 < shB0B k β_K r K j := fun j => by
    have := genBeta_pos hβ hr1 K j; unfold shB0B; positivity
  have hnn2A : 0 ≤ ∑ j ∈ Finset.Icc 1 K,
      Real.exp (2 * k * (C₂_grid / genBeta β_K r K (j - 1) + C_const) + 1 / (50 * genBeta β_K r K (j - 1))) *
        shSqMajorantAt k β_K r A_step M_w lam ε K T (j - 1) ∅ s *
        (‖shGBlk β_K r K T j s‖ / genA β_K r A_step 1 K j) ^ (2 * genM β_K r ε K j) :=
    Finset.sum_nonneg fun j _ => mul_nonneg (mul_nonneg (Real.exp_pos _).le (shSqMajorantAt_nonneg _ _ _ _ _ _ _ _ _ _ _ _))
      (pow_nonneg (div_nonneg (norm_nonneg _) (hA_pos j).le) _)
  have hnn2B : 0 ≤ ∑ j ∈ Finset.Icc 1 K, ∑ m ∈ Finset.range (shTopMaxM r + 1),
      Real.exp (2 * k * (C₂_grid / genBeta β_K r K (j - 1) + C_const) +
          1 / (50 * genBeta β_K r K (j - 1)) + shPeelCost k β_K r A_step K (j - 1) (shTopIdx k r j m)) *
        shSqMajorantAt k β_K r A_step M_w lam ε K T (j - 1) (shTopIdx k r j m) s *
        (‖shDPoly (shTopPrimes β_K r K T k j m) (genCutoff β_K r K T j)
            (shiftDelta T lam (genBeta β_K r K j)) s‖ / shTopB k C₂_grid β_K r K j m) ^
          (2 * shTopQ k β_K r ε K j m) :=
    Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun m _ =>
      mul_nonneg (mul_nonneg (Real.exp_pos _).le (shSqMajorantAt_nonneg _ _ _ _ _ _ _ _ _ _ _ _))
        (pow_nonneg (div_nonneg (norm_nonneg _) (hTopB_pos j m).le) _)
  have hnn2Cl : 0 ≤ ∑ j ∈ Finset.Icc 1 K, ∑ n ∈ Finset.Icc 1 (shLowMaxN β_K r K j),
      Real.exp (2 * k * (C₂_grid / genBeta β_K r K (j - 1) + C_const) +
          1 / (50 * genBeta β_K r K (j - 1)) + shPeelCost k β_K r A_step K (j - 1) (shLowIdx β_K r K j n)) *
        shSqMajorantAt k β_K r A_step M_w lam ε K T (j - 1) (shLowIdx β_K r K j n) s *
        (‖shDPoly (shLowPrimes β_K r K T j n) (genCutoff β_K r K T j)
            (shiftDelta T lam (genBeta β_K r K j)) s‖ / shLowB k C₂_grid β_K r K j n) ^
          (2 * shLowQ β_K r ε K j n) :=
    Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun n _ =>
      mul_nonneg (mul_nonneg (Real.exp_pos _).le (shSqMajorantAt_nonneg _ _ _ _ _ _ _ _ _ _ _ _))
        (pow_nonneg (div_nonneg (norm_nonneg _) (hLowB_pos j n).le) _)
  have hnn2Cb : 0 ≤ ∑ j ∈ Finset.Icc 1 K,
      Real.exp (2 * k * (C₂_grid / genBeta β_K r K (j - 1) + C_const) +
          1 / (50 * genBeta β_K r K (j - 1)) + shPeelCost k β_K r A_step K (j - 1) {0}) *
        shSqMajorantAt k β_K r A_step M_w lam ε K T (j - 1) {0} s *
        (‖shDPoly (shB0LargeSet β_K r K T) (genCutoff β_K r K T j)
            (shiftDelta T lam (genBeta β_K r K j)) s‖ / shB0B k β_K r K j) ^ (2 * shB0Q β_K r ε K) :=
    Finset.sum_nonneg fun j _ => mul_nonneg (mul_nonneg (Real.exp_pos _).le (shSqMajorantAt_nonneg _ _ _ _ _ _ _ _ _ _ _ _))
      (pow_nonneg (div_nonneg (norm_nonneg _) (hB0B_pos j).le) _)
  have hnn3 : 0 ≤ Real.exp (2 * k * genV0 C₂_grid β_K r K) *
      ((‖shGBlk β_K r K T 0 s‖ / genA β_K r A_step 1 K 0) ^ (2 * shB0Q β_K r ε K) +
       (‖shDPoly (shB0LargeSet β_K r K T) (genCutoff β_K r K T 0)
          (shiftDelta T lam (genBeta β_K r K 0)) s‖ / shB0B k β_K r K 0) ^ (2 * shB0Q β_K r ε K)) :=
    mul_nonneg (Real.exp_pos _).le (add_nonneg (pow_nonneg (div_nonneg (norm_nonneg _) (hA_pos 0).le) _)
      (pow_nonneg (div_nonneg (norm_nonneg _) (hB0B_pos 0).le) _))
  have hnn4 : 0 ≤ genReg4Majorant k C₂_grid β_K r lam K T s := by
    unfold genReg4Majorant; exact Finset.sum_nonneg fun _ _ => by positivity
  have hstep_level : ∀ (ℓ : ℕ) (hℓK : ℓ ≤ K) (C_use : ℝ), C₂_bfh ≤ C_use →
      (∀ i ≤ ℓ, shGoodAt k C₂_grid β_K r A_step lam K T i s) →
      ∀ S : Finset ℕ, Real.exp (2 * k * W_delta (alpha0 T) γ) ≤
        Real.exp (2 * k * (C_use / genBeta β_K r K ℓ + C_const) +
            1 / (50 * genBeta β_K r K ℓ) + shPeelCost k β_K r A_step K ℓ S) *
          shSqMajorantAt k β_K r A_step M_w lam ε K T ℓ S s := by
    intro ℓ hℓK C_use hCuse hgood_le S
    have hβℓ_pos : 0 < genBeta β_K r K ℓ := genBeta_pos hβ hr1 K ℓ
    have hbfh_ℓ := hBFH (genBeta β_K r K ℓ) (hβmin_le.trans (genBeta_mono hβ hr1 K (Nat.zero_le ℓ)))
      (genBeta_le_top hβ hr1 K ℓ)
    have hG_good : ∀ i ≤ ℓ, ‖shGBlk β_K r K T i s‖ ≤ genA β_K r A_step 1 K i := fun i hi => by
      have hg := hgood_le i hi
      cases i with | zero => exact hg.1 | succ _ => exact hg.1
    have hD_bd := sh_D_sum_le_on_good hk hβ hβ64 hr1 hlam0 hlam4 hC2 hZ hT hL2 hL_ratio
      (by linarith) hℓK hTiny_small hTopB_small hLowB_small (hgood_le ℓ le_rfl)
    have hpeel := shG_peel_le (by linarith : 0 < k) S s hG_good
    have hsq := sh_sq_majorant_pointwise (k := k) (β_K := β_K) (r := r) (A_step := A_step) (M_w := M_w)
      (lam := lam) (ε := ε) (K := K) (ℓ := ℓ) (S := S) (by linarith) hβ (by linarith) hr1 hr2 hA1 hMw1
      hlam0 hβ_small hT hL2 hβ0_le hx0_ge4 hx0_sp hsmall_sp hm0_le hMw hℓK γ (fun i hi _ => hG_good i hi)
    have hCdiv : C₂_bfh / genBeta β_K r K ℓ ≤ C_use / genBeta β_K r K ℓ :=
      div_le_div_of_nonneg_right hCuse hβℓ_pos.le
    have hW_exp : 2 * k * W_delta (alpha0 T) γ ≤
        (2 * k * (C_use / genBeta β_K r K ℓ + C_const) + 1 / (50 * genBeta β_K r K ℓ) +
          shPeelCost k β_K r A_step K ℓ S) +
        2 * k * ((∑ i ∈ Finset.range (ℓ + 1),
            ∑ p ∈ shBlockFilt β_K r K T S 0 i, shUnwCoeff p * (p : ℂ) ^ (-s)) +
          Q_sq_x (genCutoff β_K r K T ℓ) (shiftDelta T lam (genBeta β_K r K ℓ)) s).re := by
      rw [Complex.add_re] at hbfh_ℓ ⊢
      have h1 := mul_le_mul_of_nonneg_left hbfh_ℓ (by positivity : 0 ≤ 2 * k)
      change 2 * k * W_delta (alpha0 T) γ ≤ _ at h1
      dsimp only [genCutoff] at hD_bd hsq ⊢
      nlinarith
    calc Real.exp (2 * k * W_delta (alpha0 T) γ)
        ≤ Real.exp ((2 * k * (C_use / genBeta β_K r K ℓ + C_const) + 1 / (50 * genBeta β_K r K ℓ) +
            shPeelCost k β_K r A_step K ℓ S) + _) := Real.exp_le_exp.mpr hW_exp
      _ = Real.exp (2 * k * (C_use / genBeta β_K r K ℓ + C_const) + 1 / (50 * genBeta β_K r K ℓ) +
            shPeelCost k β_K r A_step K ℓ S) * Real.exp _ := Real.exp_add _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left hsq (Real.exp_pos _).le
  by_cases hall : ∀ j ≤ K, shGoodAt k C₂_grid β_K r A_step lam K T j s
  · have h1 := hstep_level K le_rfl C₂_bfh le_rfl hall ∅
    have hpeel0 : shPeelCost k β_K r A_step K K ∅ = 0 := by unfold shPeelCost; simp
    have hβK_eq : genBeta β_K r K K = β_K := by unfold genBeta; simp
    rw [hpeel0, add_zero, hβK_eq] at h1
    unfold shMajorantTotal; linarith
  · push Not at hall
    set j := Nat.find hall
    have hj_spec : j ≤ K ∧ ¬shGoodAt k C₂_grid β_K r A_step lam K T j s := Nat.find_spec hall
    have hj_min : ∀ i < j, shGoodAt k C₂_grid β_K r A_step lam K T i s := fun i hi => by
      by_contra hnot; exact Nat.find_min hall hi ⟨by omega, hnot⟩
    cases hj0 : j with
    | zero =>
      have hfail0 : ¬shGoodAt k C₂_grid β_K r A_step lam K T 0 s := hj0 ▸ hj_spec.2
      by_cases hW_le : W_delta (alpha0 T) γ ≤ genV0 C₂_grid β_K r K
      · have hbr : 1 ≤ (‖shGBlk β_K r K T 0 s‖ / genA β_K r A_step 1 K 0) ^ (2 * shB0Q β_K r ε K) +
            (‖shDPoly (shB0LargeSet β_K r K T) (genCutoff β_K r K T 0)
              (shiftDelta T lam (genBeta β_K r K 0)) s‖ / shB0B k β_K r K 0) ^ (2 * shB0Q β_K r ε K) := by
          unfold shGoodAt at hfail0
          rw [not_and_or] at hfail0
          rcases hfail0 with hG | hD
          · push Not at hG
            have h1 : 1 ≤ (‖shGBlk β_K r K T 0 s‖ / genA β_K r A_step 1 K 0) ^ (2 * shB0Q β_K r ε K) :=
              one_le_pow₀ ((one_le_div (hA_pos 0)).mpr hG.le)
            have h2 : 0 ≤ (‖shDPoly (shB0LargeSet β_K r K T) (genCutoff β_K r K T 0)
                (shiftDelta T lam (genBeta β_K r K 0)) s‖ / shB0B k β_K r K 0) ^ (2 * shB0Q β_K r ε K) :=
              pow_nonneg (div_nonneg (norm_nonneg _) (hB0B_pos 0).le) _
            linarith
          · push Not at hD
            have h1 : 1 ≤ (‖shDPoly (shB0LargeSet β_K r K T) (genCutoff β_K r K T 0)
                (shiftDelta T lam (genBeta β_K r K 0)) s‖ / shB0B k β_K r K 0) ^ (2 * shB0Q β_K r ε K) :=
              one_le_pow₀ ((one_le_div (hB0B_pos 0)).mpr hD.le)
            have h2 : 0 ≤ (‖shGBlk β_K r K T 0 s‖ / genA β_K r A_step 1 K 0) ^ (2 * shB0Q β_K r ε K) :=
              pow_nonneg (div_nonneg (norm_nonneg _) (hA_pos 0).le) _
            linarith
        have h3 : Real.exp (2 * k * W_delta (alpha0 T) γ) ≤ Real.exp (2 * k * genV0 C₂_grid β_K r K) *
            ((‖shGBlk β_K r K T 0 s‖ / genA β_K r A_step 1 K 0) ^ (2 * shB0Q β_K r ε K) +
             (‖shDPoly (shB0LargeSet β_K r K T) (genCutoff β_K r K T 0)
                (shiftDelta T lam (genBeta β_K r K 0)) s‖ / shB0B k β_K r K 0) ^ (2 * shB0Q β_K r ε K)) :=
          (show Real.exp (2 * k * W_delta (alpha0 T) γ) ≤ Real.exp (2 * k * genV0 C₂_grid β_K r K) * 1 by
            rw [mul_one]; exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hW_le (by positivity))).trans
            (mul_le_mul_of_nonneg_left hbr (Real.exp_pos _).le)
        unfold shMajorantTotal; linarith
      · push Not at hW_le
        have h4 := sh_reg4_pointwise (k := k) (by linarith) hC2_le hC2 hCconst hβ hr1 hMw1 hlam0 (by linarith) hT hL2 hL_ratio
          hβmin_le hx_min hCconst_le hVmax_big hMw hBFH hW_le
        unfold shMajorantTotal; linarith
    | succ j' =>
      have hj_in : j' + 1 ∈ Finset.Icc 1 K := Finset.mem_Icc.mpr ⟨Nat.succ_pos _, by omega⟩
      have hgood_prev : ∀ i ≤ j', shGoodAt k C₂_grid β_K r A_step lam K T i s :=
        fun i hi => hj_min i (by omega)
      have hfail : ¬shGoodAt k C₂_grid β_K r A_step lam K T (j' + 1) s := hj0 ▸ hj_spec.2
      unfold shGoodAt at hfail
      by_cases h2A : genA β_K r A_step 1 K (j' + 1) < ‖shGBlk β_K r K T (j' + 1) s‖
      · have hbase := hstep_level j' (by omega) C₂_grid hC2_le hgood_prev ∅
        have hpeel0 : shPeelCost k β_K r A_step K j' ∅ = 0 := by unfold shPeelCost; simp
        rw [hpeel0, add_zero] at hbase
        have hrat : 1 ≤ (‖shGBlk β_K r K T (j' + 1) s‖ / genA β_K r A_step 1 K (j' + 1)) ^ (2 * genM β_K r ε K (j' + 1)) :=
          one_le_pow₀ ((one_le_div (hA_pos (j' + 1))).mpr h2A.le)
        have hterm := (hbase.trans_eq (mul_one _).symm).trans
          (mul_le_mul_of_nonneg_left hrat (mul_nonneg (Real.exp_pos _).le (shSqMajorantAt_nonneg _ _ _ _ _ _ _ _ _ _ _ _)))
        have hle := Finset.single_le_sum (f := fun j =>
          Real.exp (2 * k * (C₂_grid / genBeta β_K r K (j - 1) + C_const) + 1 / (50 * genBeta β_K r K (j - 1))) *
            shSqMajorantAt k β_K r A_step M_w lam ε K T (j - 1) ∅ s *
            (‖shGBlk β_K r K T j s‖ / genA β_K r A_step 1 K j) ^ (2 * genM β_K r ε K j))
          (fun j _ => mul_nonneg (mul_nonneg (Real.exp_pos _).le (shSqMajorantAt_nonneg _ _ _ _ _ _ _ _ _ _ _ _))
            (pow_nonneg (div_nonneg (norm_nonneg _) (hA_pos j).le) _)) hj_in
        have hsub_eq : j' + 1 - 1 = j' := Nat.add_sub_cancel j' 1
        rw [hsub_eq] at hle
        unfold shMajorantTotal; linarith
      · push Not at h2A
        by_cases h2Cb : shB0B k β_K r K (j' + 1) <
            ‖shDPoly (shB0LargeSet β_K r K T) (genCutoff β_K r K T (j' + 1))
              (shiftDelta T lam (genBeta β_K r K (j' + 1))) s‖
        · have hbase := hstep_level j' (by omega) C₂_grid hC2_le hgood_prev {0}
          have hrat : 1 ≤ (‖shDPoly (shB0LargeSet β_K r K T) (genCutoff β_K r K T (j' + 1))
              (shiftDelta T lam (genBeta β_K r K (j' + 1))) s‖ / shB0B k β_K r K (j' + 1)) ^ (2 * shB0Q β_K r ε K) :=
            one_le_pow₀ ((one_le_div (hB0B_pos (j' + 1))).mpr h2Cb.le)
          have hterm := (hbase.trans_eq (mul_one _).symm).trans
            (mul_le_mul_of_nonneg_left hrat (mul_nonneg (Real.exp_pos _).le (shSqMajorantAt_nonneg _ _ _ _ _ _ _ _ _ _ _ _)))
          have hle := Finset.single_le_sum (f := fun j =>
            Real.exp (2 * k * (C₂_grid / genBeta β_K r K (j - 1) + C_const) +
                1 / (50 * genBeta β_K r K (j - 1)) + shPeelCost k β_K r A_step K (j - 1) {0}) *
              shSqMajorantAt k β_K r A_step M_w lam ε K T (j - 1) {0} s *
              (‖shDPoly (shB0LargeSet β_K r K T) (genCutoff β_K r K T j)
                  (shiftDelta T lam (genBeta β_K r K j)) s‖ / shB0B k β_K r K j) ^ (2 * shB0Q β_K r ε K))
            (fun j _ => mul_nonneg (mul_nonneg (Real.exp_pos _).le (shSqMajorantAt_nonneg _ _ _ _ _ _ _ _ _ _ _ _))
              (pow_nonneg (div_nonneg (norm_nonneg _) (hB0B_pos j).le) _)) hj_in
          have hsub_eq : j' + 1 - 1 = j' := Nat.add_sub_cancel j' 1
          rw [hsub_eq] at hle
          unfold shMajorantTotal; linarith
        · push Not at h2Cb
          by_cases h2B : ∃ m ∈ Finset.range (shTopMaxM r + 1), shTopB k C₂_grid β_K r K (j' + 1) m <
              ‖shDPoly (shTopPrimes β_K r K T k (j' + 1) m) (genCutoff β_K r K T (j' + 1))
                (shiftDelta T lam (genBeta β_K r K (j' + 1))) s‖
          · obtain ⟨m, hm_in, hm_gt⟩ := h2B
            have hbase := hstep_level j' (by omega) C₂_grid hC2_le hgood_prev (shTopIdx k r (j' + 1) m)
            have hrat : 1 ≤ (‖shDPoly (shTopPrimes β_K r K T k (j' + 1) m) (genCutoff β_K r K T (j' + 1))
                (shiftDelta T lam (genBeta β_K r K (j' + 1))) s‖ / shTopB k C₂_grid β_K r K (j' + 1) m) ^
                (2 * shTopQ k β_K r ε K (j' + 1) m) :=
              one_le_pow₀ ((one_le_div (hTopB_pos (j' + 1) m)).mpr hm_gt.le)
            have hterm := (hbase.trans_eq (mul_one _).symm).trans
              (mul_le_mul_of_nonneg_left hrat (mul_nonneg (Real.exp_pos _).le (shSqMajorantAt_nonneg _ _ _ _ _ _ _ _ _ _ _ _)))
            have hle_m := Finset.single_le_sum (f := fun m' =>
              Real.exp (2 * k * (C₂_grid / genBeta β_K r K j' + C_const) +
                  1 / (50 * genBeta β_K r K j') + shPeelCost k β_K r A_step K j' (shTopIdx k r (j' + 1) m')) *
                shSqMajorantAt k β_K r A_step M_w lam ε K T j' (shTopIdx k r (j' + 1) m') s *
                (‖shDPoly (shTopPrimes β_K r K T k (j' + 1) m') (genCutoff β_K r K T (j' + 1))
                    (shiftDelta T lam (genBeta β_K r K (j' + 1))) s‖ / shTopB k C₂_grid β_K r K (j' + 1) m') ^
                  (2 * shTopQ k β_K r ε K (j' + 1) m'))
              (fun m' _ => mul_nonneg (mul_nonneg (Real.exp_pos _).le (shSqMajorantAt_nonneg _ _ _ _ _ _ _ _ _ _ _ _))
                (pow_nonneg (div_nonneg (norm_nonneg _) (hTopB_pos (j' + 1) m').le) _)) hm_in
            have hle_j := Finset.single_le_sum (f := fun j => ∑ m' ∈ Finset.range (shTopMaxM r + 1),
              Real.exp (2 * k * (C₂_grid / genBeta β_K r K (j - 1) + C_const) +
                  1 / (50 * genBeta β_K r K (j - 1)) + shPeelCost k β_K r A_step K (j - 1) (shTopIdx k r j m')) *
                shSqMajorantAt k β_K r A_step M_w lam ε K T (j - 1) (shTopIdx k r j m') s *
                (‖shDPoly (shTopPrimes β_K r K T k j m') (genCutoff β_K r K T j)
                    (shiftDelta T lam (genBeta β_K r K j)) s‖ / shTopB k C₂_grid β_K r K j m') ^
                  (2 * shTopQ k β_K r ε K j m'))
              (fun j _ => Finset.sum_nonneg fun m' _ =>
                mul_nonneg (mul_nonneg (Real.exp_pos _).le (shSqMajorantAt_nonneg _ _ _ _ _ _ _ _ _ _ _ _))
                  (pow_nonneg (div_nonneg (norm_nonneg _) (hTopB_pos j m').le) _)) hj_in
            have hsub_eq : j' + 1 - 1 = j' := Nat.add_sub_cancel j' 1
            rw [hsub_eq] at hle_j
            unfold shMajorantTotal; linarith
          · push Not at h2B
            have h2Cl : ∃ n ∈ Finset.Icc 1 (shLowMaxN β_K r K (j' + 1)), shLowB k C₂_grid β_K r K (j' + 1) n <
                ‖shDPoly (shLowPrimes β_K r K T (j' + 1) n) (genCutoff β_K r K T (j' + 1))
                  (shiftDelta T lam (genBeta β_K r K (j' + 1))) s‖ := by
              by_contra hnot; push Not at hnot; exact hfail ⟨h2A, h2Cb, h2B, hnot⟩
            obtain ⟨n, hn_in, hn_gt⟩ := h2Cl
            have hbase := hstep_level j' (by omega) C₂_grid hC2_le hgood_prev (shLowIdx β_K r K (j' + 1) n)
            have hrat : 1 ≤ (‖shDPoly (shLowPrimes β_K r K T (j' + 1) n) (genCutoff β_K r K T (j' + 1))
                (shiftDelta T lam (genBeta β_K r K (j' + 1))) s‖ / shLowB k C₂_grid β_K r K (j' + 1) n) ^
                (2 * shLowQ β_K r ε K (j' + 1) n) :=
              one_le_pow₀ ((one_le_div (hLowB_pos (j' + 1) n)).mpr hn_gt.le)
            have hterm := (hbase.trans_eq (mul_one _).symm).trans
              (mul_le_mul_of_nonneg_left hrat (mul_nonneg (Real.exp_pos _).le (shSqMajorantAt_nonneg _ _ _ _ _ _ _ _ _ _ _ _)))
            have hle_n := Finset.single_le_sum (f := fun n' =>
              Real.exp (2 * k * (C₂_grid / genBeta β_K r K j' + C_const) +
                  1 / (50 * genBeta β_K r K j') + shPeelCost k β_K r A_step K j' (shLowIdx β_K r K (j' + 1) n')) *
                shSqMajorantAt k β_K r A_step M_w lam ε K T j' (shLowIdx β_K r K (j' + 1) n') s *
                (‖shDPoly (shLowPrimes β_K r K T (j' + 1) n') (genCutoff β_K r K T (j' + 1))
                    (shiftDelta T lam (genBeta β_K r K (j' + 1))) s‖ / shLowB k C₂_grid β_K r K (j' + 1) n') ^
                  (2 * shLowQ β_K r ε K (j' + 1) n'))
              (fun n' _ => mul_nonneg (mul_nonneg (Real.exp_pos _).le (shSqMajorantAt_nonneg _ _ _ _ _ _ _ _ _ _ _ _))
                (pow_nonneg (div_nonneg (norm_nonneg _) (hLowB_pos (j' + 1) n').le) _)) hn_in
            have hle_j := Finset.single_le_sum (f := fun j => ∑ n' ∈ Finset.Icc 1 (shLowMaxN β_K r K j),
              Real.exp (2 * k * (C₂_grid / genBeta β_K r K (j - 1) + C_const) +
                  1 / (50 * genBeta β_K r K (j - 1)) + shPeelCost k β_K r A_step K (j - 1) (shLowIdx β_K r K j n')) *
                shSqMajorantAt k β_K r A_step M_w lam ε K T (j - 1) (shLowIdx β_K r K j n') s *
                (‖shDPoly (shLowPrimes β_K r K T j n') (genCutoff β_K r K T j)
                    (shiftDelta T lam (genBeta β_K r K j)) s‖ / shLowB k C₂_grid β_K r K j n') ^
                  (2 * shLowQ β_K r ε K j n'))
              (fun j _ => Finset.sum_nonneg fun n' _ =>
                mul_nonneg (mul_nonneg (Real.exp_pos _).le (shSqMajorantAt_nonneg _ _ _ _ _ _ _ _ _ _ _ _))
                  (pow_nonneg (div_nonneg (norm_nonneg _) (hLowB_pos j n').le) _)) hj_in
            have hsub_eq : j' + 1 - 1 = j' := Nat.add_sub_cancel j' 1
            rw [hsub_eq] at hle_j
            unfold shMajorantTotal; linarith

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Non-vacuity witness: `shMajorantTotal` is strictly nonnegative everywhere at `k = 2, K = 0`. -/
example (T : ℝ) (s : ℂ) :
    0 ≤ shMajorantTotal 2 10 10 1 (1 / 64) 2 10 10 (1 / 4) (1 / 16) 0 T s := by
  unfold shMajorantTotal genReg4Majorant
  have h1 : 0 ≤ shSqMajorantAt 2 (1 / 64) 2 10 10 (1 / 4) (1 / 16) 0 T 0 ∅ s :=
    shSqMajorantAt_nonneg _ _ _ _ _ _ _ _ _ _ _ _
  have hA0 : 0 ≤ genA (1 / 64) 2 10 1 0 0 := by
    dsimp only [genA]; exact mul_nonneg (by positivity) (Real.rpow_nonneg (genBeta_pos (by norm_num) (by norm_num) 0 0).le _)
  have hB0 : 0 ≤ shB0B 2 (1 / 64) 2 0 0 := by
    unfold shB0B; exact div_nonneg zero_le_one (by have := genBeta_pos (β_K := 1 / 64) (r := 2) (by norm_num) (by norm_num) 0 0; positivity)
  have h3 : 0 ≤ Real.exp (2 * 2 * genV0 10 (1 / 64) 2 0) *
      ((‖shGBlk (1 / 64) 2 0 T 0 s‖ / genA (1 / 64) 2 10 1 0 0) ^ (2 * shB0Q (1 / 64) 2 (1 / 16) 0) +
       (‖shDPoly (shB0LargeSet (1 / 64) 2 0 T) (genCutoff (1 / 64) 2 0 T 0)
          (shiftDelta T (1 / 4) (genBeta (1 / 64) 2 0 0)) s‖ / shB0B 2 (1 / 64) 2 0 0) ^ (2 * shB0Q (1 / 64) 2 (1 / 16) 0)) :=
    mul_nonneg (Real.exp_pos _).le (add_nonneg (pow_nonneg (div_nonneg (norm_nonneg _) hA0) _)
      (pow_nonneg (div_nonneg (norm_nonneg _) hB0) _))
  have h4 : 0 ≤ ∑ n ∈ Finset.Icc ⌊genV0 10 (1 / 64) 2 0⌋₊ ⌈genVMax 10 (1 / 4) T⌉₊,
      Real.exp (2 * 2 * ((n : ℝ) + 1)) *
        (‖dirichletPolyAt (⌊T ^ genReg4Beta 10 n⌋₊ ^ genReg4MP 10 n)
            (blockHomCoeff (primeSet (T ^ genReg4Beta 10 n)) (genReg4MP 10 n)
              (c_prime (T ^ genReg4Beta 10 n) (shiftDelta T (1 / 4) (genReg4Beta 10 n)))) s‖ ^ 2 /
            ((n : ℝ) / 4) ^ (2 * genReg4MP 10 n) +
          ‖dirichletPolyAt (⌊T ^ genReg4Beta 10 n⌋₊ ^ genReg4MQ 10 n)
            (sqHomCoeff (primeSet (Real.sqrt (T ^ genReg4Beta 10 n))) (genReg4MQ 10 n)
              (c_primeSq (T ^ genReg4Beta 10 n) (shiftDelta T (1 / 4) (genReg4Beta 10 n)))) s‖ ^ 2 /
            ((n : ℝ) / 4) ^ (2 * genReg4MQ 10 n)) :=
    Finset.sum_nonneg fun _ _ => by positivity
  simp only [Finset.Icc_eq_empty (by omega : ¬(1 ≤ 0)), Finset.sum_empty, add_zero]
  linarith [mul_nonneg (Real.exp_pos (2 * 2 * (10 / (1 / 64) + 1) + 1 / (50 * (1 / 64)))).le h1]

end MultiscaleBulk.ShavedHarper
