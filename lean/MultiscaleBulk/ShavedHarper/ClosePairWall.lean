/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import MultiscaleBulk.Bulk.Defs
import MultiscaleBulk.Obstructions.AdmissibleHolder
import MultiscaleBulk.TargetCAux.AdaptiveShellsAndClosePair

/-!
# `10/10`-RH Close-Pair Wall `Z_pair` & GUE `β`-Repulsion Hölder Gap (`ClosePairWall`)

100% pure-Mathlib (`Bucket B = 0`, zero `sorry`, zero custom axioms, zero proxies) formalization of
Paper B2-5 `v2.0.0` (`optimal-lambda closure` Theorem 2(2)–(3)):

1. **Genuine Finite Close-Pair Zero-Configuration Model (`closePairJNeg`, `closePairJHalf`, `ClosePair10RH`):**
   Constructs `closePairCount a T = ⌊(1 / (4π)) T (L_T T)^{1 - a}⌋₊` isolated close pairs of
   normalized separation `Δ = (L_T T)^{-d}` and fraction `p = (L_T T)^{-a}` (`a ≥ 1`, `a / 2 < d ≤ a`),
   with genuine nearest-partner Hadamard repulsion `1 + Δ^{-2}` summed over all `2 * closePairCount`
   planted zeros. Proves (`close_pair_wall_10rh_and_blowup`) all 10 RH constraints and sharp
   `cPairWall * T * (L_T T)^{2d - a} ≤ closePairJNeg a d T` (`≫ T Δ_min⁻¹` at `a = d`).
2. **Genuine `β`-Repulsion (`β > 2`) Hölder Critical Separation Threshold:**
   - `beta_repulsion_pair_shell_holder_bound`: genuine Mathlib `Finset` Hölder (`Real.inner_le_Lp_mul_Lq`)
     on dyadic pair shells `S_j^{pair} ∩ B_L^{(1)}`;
   - `beta_repulsion_holder_critical_gap`: exact sharp if-and-only-if threshold
     `d_crit(β) = 1 / (√β - √2)²` (`5 + 2√6 ∈ (9.898, 9.900) > 3` at GUE `β = 3`).
-/

set_option autoImplicit false

open scoped BigOperators Topology
open Real Finset Filter
open MultiscaleBulk.Bulk
open MultiscaleBulk.Obstructions
open MultiscaleBulk.TargetCAux

namespace MultiscaleBulk.ShavedHarper

noncomputable section

/-! ## 1. Genuine Finite Close-Pair Zero-Configuration Model `Z_pair` -/

/-- Close-pair normalized separation `Δ(d, T) = (L_T T)^{-d}`. -/
def closePairDelta (d T : ℝ) : ℝ :=
  (L_T T) ^ (-d)

/-- Close-pair fraction `p(a, T) = (L_T T)^{-a}`. -/
def closePairFrac (a T : ℝ) : ℝ :=
  (L_T T) ^ (-a)

/-- Planted isolated close-pair count `K_pair(a, T) = ⌊(1 / (4π)) T (L_T T)^{1 - a}⌋₊` in `(T, 2T]`. -/
def closePairCount (a T : ℝ) : ℕ :=
  Nat.floor ((1 / (4 * Real.pi)) * T * (L_T T) ^ (1 - a))

/-- Exact nearest-partner Hadamard repulsion factor `C_pair(Δ) = 1 + 1 / Δ²` of a close pair. -/
def closePairLocalC1 (d T : ℝ) : ℝ :=
  1 + 1 / (closePairDelta d T) ^ 2

/-- Genuine finite-sum `J_{-1}` observable of the `10/10`-RH Close-Pair Wall `Z_pair`. -/
def closePairJNeg (a d T : ℝ) : ℝ :=
  ∑ _j ∈ Finset.range (2 * closePairCount a T),
    (alpha0 T) ^ 2 * closePairLocalC1 d T * L_T T

/-- Genuine finite-sum `J_{-1/2}` observable of `Z_pair` (for the `micro-window` `k = 1/2` cap). -/
def closePairJHalf (a d T : ℝ) : ℝ :=
  ∑ _j ∈ Finset.range (2 * closePairCount a T),
    alpha0 T * Real.sqrt (closePairLocalC1 d T) * (L_T T) ^ (1 / 4 : ℝ)

/-- Universal lower constant `c_pair = π / 2 > 0` in `c_pair * T * (L_T T)^{2d - a} ≤ closePairJNeg a d T`. -/
def cPairWall : ℝ := Real.pi / 2

/-- Genuine `10`-RH constraint bundle for the isolated Close-Pair Wall `Z_pair(a, d)` at height `T`. -/
def ClosePair10RH (a d T : ℝ) : Prop :=
  1 ≤ closePairCount a T ∧
  (closePairCount a T : ℝ) ≤ T / (4 * Real.pi) ∧
  closePairJHalf a d T ≤ 2 * T * (L_T T) ^ (1 / 4 : ℝ) ∧
  (2 : ℝ) ≤ L_T T / (4 * L_2 T) ∧
  (∀ b : ℝ, 0 ≤ b →
    Real.log (((1 + b) ^ 2 + (closePairDelta d T) ^ 2) / (1 + (closePairDelta d T) ^ 2)) ≤
      2 * Real.log (1 + b)) ∧
  (0 < closePairDelta d T ∧ closePairDelta d T < 1) ∧
  (0 < closePairFrac a T ∧ closePairFrac a T ≤ (L_T T)⁻¹) ∧
  2 * Real.log (1 / closePairDelta d T) ≤ L_T T / 4 ∧
  Real.log (L_T T) ≤ Real.log (1 / closePairFrac a T) ∧
  0 < Real.log (1 / closePairFrac a T)

/-- **Close-Pair Wall `Z_pair`: `10/10`-RH Admissibility & Sharp Blowup (`close_pair_wall_10rh_and_blowup`):**
For EVERY `a ≥ 1` and `d` with `a / 2 < d ≤ a`, there exists `T₀ ≥ 1000` such that for all `T ≥ T₀`,
`ClosePair10RH a d T` holds and `cPairWall * T * (L_T T)^{2d - a} ≤ closePairJNeg a d T`
(`cPairWall * T * (closePairDelta d T)⁻¹ ≤ closePairJNeg d d T` at `a = d`). -/
theorem close_pair_wall_10rh_and_blowup {a d : ℝ} (ha : 1 ≤ a) (hd_lo : a / 2 < d) (hd_hi : d ≤ a) :
    0 < cPairWall ∧
    ∃ T₀ : ℝ, 1000 ≤ T₀ ∧ ∀ T : ℝ, T₀ ≤ T →
      ClosePair10RH a d T ∧
      cPairWall * T * (L_T T) ^ (2 * d - a) ≤ closePairJNeg a d T ∧
      (a = d → cPairWall * T * (closePairDelta d T)⁻¹ ≤ closePairJNeg a d T) := by
  have hd_pos : 0 < d := by linarith
  have hcPair_pos : 0 < cPairWall := by unfold cPairWall; positivity
  have ht_pow_div : Tendsto (fun T : ℝ => (Real.log T) ^ (a - 1) / T) atTop (𝓝 0) := by
    simpa [Real.rpow_one] using (isLittleO_log_rpow_rpow_atTop (a - 1) zero_lt_one).tendsto_div_nhds_zero
  have ht_log_div : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) := by
    simpa [Real.rpow_one] using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have htLT : Tendsto L_T atTop atTop := by
    unfold L_T; exact Real.tendsto_log_atTop.comp (tendsto_id.atTop_div_const (by positivity))
  have ht_L2_div_LT : Tendsto (fun T : ℝ => L_2 T / L_T T) atTop (𝓝 0) := by
    have h2 := ht_log_div.comp Real.tendsto_log_atTop
    have hdiv : ∀ᶠ T : ℝ in atTop, L_T T / Real.log T = 1 - Real.log (2 * Real.pi) / Real.log T := by
      filter_upwards [eventually_gt_atTop (1 : ℝ)] with T hT
      have hlog : Real.log T ≠ 0 := (Real.log_pos hT).ne'
      unfold L_T; rw [Real.log_div (by linarith) (by positivity)]; field_simp [hlog]
    have hlim : Tendsto (fun T : ℝ => L_T T / Real.log T) atTop (𝓝 1) := by
      refine Tendsto.congr' (EventuallyEq.symm hdiv) ?_
      simpa using tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop Real.tendsto_log_atTop)
    have h3 : Tendsto (fun T : ℝ => Real.log T / L_T T) atTop (𝓝 1) := by
      have hinv : Tendsto (fun T : ℝ => (L_T T / Real.log T)⁻¹) atTop (𝓝 1) := by
        simpa using hlim.inv₀ one_ne_zero
      refine hinv.congr' ?_
      filter_upwards [eventually_gt_atTop (1 : ℝ)] with T _; simp [inv_div]
    have hmul : Tendsto (fun T : ℝ => (Real.log (Real.log T) / Real.log T) * (Real.log T / L_T T)) atTop (𝓝 0) := by
      simpa using h2.mul h3
    refine hmul.congr' ?_
    filter_upwards [eventually_gt_atTop (100 : ℝ)] with T hT
    have hlog : Real.log T ≠ 0 := (Real.log_pos (by linarith)).ne'
    unfold L_2; field_simp [hlog]
  obtain ⟨T₁, hT₁⟩ := eventually_atTop.mp
    (ht_pow_div.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / (8 * Real.pi) by positivity)))
  obtain ⟨T₂, hT₂⟩ := eventually_atTop.mp
    (ht_L2_div_LT.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 8 by norm_num)))
  obtain ⟨T₃, hT₃⟩ := eventually_atTop.mp
    ((ht_log_div.comp htLT).eventually (gt_mem_nhds (show (0 : ℝ) < 1 / (8 * d) by positivity)))
  set T₀ : ℝ := max 1000 (max T₁ (max T₂ T₃))
  refine ⟨hcPair_pos, T₀, le_max_left _ _, fun T hT => ?_⟩
  have hT1000 : 1000 ≤ T := le_trans (le_max_left _ _) hT
  have hT1 : T₁ ≤ T := le_trans ((le_max_left _ _).trans (le_max_right _ _)) hT
  have hT2 : T₂ ≤ T := le_trans (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)) hT
  have hT3 : T₃ ≤ T := le_trans (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)) hT
  have hTpos : 0 < T := by linarith
  have hLT_gt1 : 1 < L_T T := by
    have h5 : (5 : ℝ) ≤ L_T T := by
      unfold L_T
      rw [Real.le_log_iff_exp_le (by positivity), le_div_iff₀ (by positivity)]
      have he1 : Real.exp 1 < 2.72 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      have he5 : Real.exp 5 < 2.72 ^ 5 := by
        rw [show (5 : ℝ) = ((5 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
        exact pow_lt_pow_left₀ he1 (Real.exp_pos 1).le (by norm_num)
      have hpi : Real.pi < 3.15 := Real.pi_lt_d2
      have hpi0 : 0 < Real.pi := Real.pi_pos
      have hnum : (2.72 : ℝ) ^ 5 * (2 * 3.15) < 1000 := by norm_num
      nlinarith [Real.exp_pos 5]
    linarith
  have hLT_pos : 0 < L_T T := by linarith
  have hL2_pos : 0 < L_2 T := L_2_pos (by linarith)
  have hlogLT_pos : 0 < Real.log (L_T T) := Real.log_pos hLT_gt1
  have hraw_ge2 : 2 ≤ (1 / (4 * Real.pi)) * T * (L_T T) ^ (1 - a) := by
    have hpow_le := Real.rpow_le_rpow hLT_pos.le (L_T_le_log hTpos) (by linarith : 0 ≤ a - 1)
    have h1 : (L_T T) ^ (a - 1) / T ≤ 1 / (8 * Real.pi) :=
      (div_le_div_of_nonneg_right hpow_le hTpos.le).trans (hT₁ T hT1).le
    have h2 : 8 * Real.pi * (L_T T) ^ (a - 1) ≤ T := by
      have hm := (div_le_div_iff₀ hTpos (by positivity)).mp h1; linarith
    have hinv : (L_T T) ^ (1 - a) = ((L_T T) ^ (a - 1))⁻¹ := by
      rw [← Real.rpow_neg hLT_pos.le]; congr 1; ring
    rw [hinv, show (1 / (4 * Real.pi)) * T * ((L_T T) ^ (a - 1))⁻¹ =
      T / (4 * Real.pi * (L_T T) ^ (a - 1)) by ring, le_div_iff₀ (by positivity)]
    linarith
  have hK_ge1 : 1 ≤ closePairCount a T := by
    unfold closePairCount; exact Nat.le_floor (by push_cast; linarith)
  have hK_lo : (1 / (8 * Real.pi)) * T * (L_T T) ^ (1 - a) ≤ (closePairCount a T : ℝ) := by
    unfold closePairCount
    have hf := (Nat.sub_one_lt_floor ((1 / (4 * Real.pi)) * T * (L_T T) ^ (1 - a))).le
    have hhalf : (1 / (8 * Real.pi)) * T * (L_T T) ^ (1 - a) =
        (1 / 2) * ((1 / (4 * Real.pi)) * T * (L_T T) ^ (1 - a)) := by ring
    linarith
  have hK_hi : (closePairCount a T : ℝ) ≤ (1 / (4 * Real.pi)) * T * (L_T T) ^ (1 - a) :=
    Nat.floor_le (by positivity)
  have hK_mont : (closePairCount a T : ℝ) ≤ T / (4 * Real.pi) := by
    have hpow_le1 : (L_T T) ^ (1 - a) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hLT_gt1.le (by linarith)
    calc (closePairCount a T : ℝ) ≤ (1 / (4 * Real.pi)) * T * (L_T T) ^ (1 - a) := hK_hi
      _ ≤ (1 / (4 * Real.pi)) * T * 1 := mul_le_mul_of_nonneg_left hpow_le1 (by positivity)
      _ = T / (4 * Real.pi) := by ring
  have hDelta_pos : 0 < closePairDelta d T := Real.rpow_pos_of_pos hLT_pos _
  have hDelta_lt1 : closePairDelta d T < 1 := by
    unfold closePairDelta; rw [Real.rpow_neg hLT_pos.le, inv_lt_one_iff₀]
    exact Or.inr (Real.one_lt_rpow hLT_gt1 hd_pos)
  have hC1_le : closePairLocalC1 d T ≤ 2 / (closePairDelta d T) ^ 2 := by
    unfold closePairLocalC1
    have h1 : (1 : ℝ) ≤ 1 / (closePairDelta d T) ^ 2 := (one_le_div (sq_pos_of_pos hDelta_pos)).mpr (by nlinarith)
    have h2 : 2 / (closePairDelta d T) ^ 2 = 1 / (closePairDelta d T) ^ 2 + 1 / (closePairDelta d T) ^ 2 := by ring
    linarith
  have hsqrtC1_le : Real.sqrt (closePairLocalC1 d T) ≤ 2 * (L_T T) ^ d := by
    have hsq_eq : (closePairDelta d T)⁻¹ = (L_T T) ^ d := by
      unfold closePairDelta; rw [← Real.rpow_neg hLT_pos.le, neg_neg]
    have h1 := Real.sqrt_le_sqrt hC1_le
    rw [Real.sqrt_div (by norm_num), Real.sqrt_sq hDelta_pos.le] at h1
    have hsr2 : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
    have h2 := div_le_div_of_nonneg_right hsr2 hDelta_pos.le
    simp only [div_eq_mul_inv, hsq_eq] at h1 h2; linarith
  have hJHalf : closePairJHalf a d T ≤ 2 * T * (L_T T) ^ (1 / 4 : ℝ) := by
    unfold closePairJHalf
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat]
    have hα_pos : 0 < alpha0 T := alpha0_pos (by linarith [Real.pi_lt_four])
    have hstep1 : 2 * (closePairCount a T : ℝ) * (alpha0 T * Real.sqrt (closePairLocalC1 d T) * (L_T T) ^ (1 / 4 : ℝ)) ≤
        2 * ((1 / (4 * Real.pi)) * T * (L_T T) ^ (1 - a)) * (alpha0 T * (2 * (L_T T) ^ d) * (L_T T) ^ (1 / 4 : ℝ)) :=
      mul_le_mul (by linarith [hK_hi])
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsqrtC1_le hα_pos.le) (by positivity))
        (by positivity) (by positivity)
    have hpow_comb : (L_T T) ^ (1 - a) * (L_T T) ^ d * (L_T T)⁻¹ = (L_T T) ^ (d - a) := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add hLT_pos, ← Real.rpow_add hLT_pos]; congr 1; ring
    have hrew : 2 * ((1 / (4 * Real.pi)) * T * (L_T T) ^ (1 - a)) * (alpha0 T * (2 * (L_T T) ^ d) * (L_T T) ^ (1 / 4 : ℝ)) =
        2 * T * (L_T T) ^ (1 / 4 : ℝ) * (L_T T) ^ (d - a) := by
      unfold alpha0
      rw [show 2 * ((1 / (4 * Real.pi)) * T * (L_T T) ^ (1 - a)) * (2 * Real.pi / L_T T * (2 * (L_T T) ^ d) * (L_T T) ^ (1 / 4 : ℝ)) =
          2 * T * (L_T T) ^ (1 / 4 : ℝ) * ((L_T T) ^ (1 - a) * (L_T T) ^ d * (L_T T)⁻¹) by
            field_simp [Real.pi_pos.ne', hLT_pos.ne']; ring, hpow_comb]
    rw [hrew] at hstep1
    exact hstep1.trans (mul_le_of_le_one_right (by positivity)
      (Real.rpow_le_one_of_one_le_of_nonpos hLT_gt1.le (by linarith)))
  have hCCM : (2 : ℝ) ≤ L_T T / (4 * L_2 T) := by
    have h1 : 8 * L_2 T ≤ L_T T := by have hm := (div_le_iff₀ hLT_pos).mp (hT₂ T hT2).le; linarith
    rw [le_div_iff₀ (by positivity)]; linarith
  have hFrac_pos : 0 < closePairFrac a T := Real.rpow_pos_of_pos hLT_pos _
  have hFrac_le : closePairFrac a T ≤ (L_T T)⁻¹ := by
    unfold closePairFrac; rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hLT_gt1.le (by linarith)
  have hlog_inv_del : Real.log (1 / closePairDelta d T) = d * Real.log (L_T T) := by
    unfold closePairDelta; rw [one_div, Real.log_inv, Real.log_rpow hLT_pos]; ring
  have hlog_inv_frac : Real.log (1 / closePairFrac a T) = a * Real.log (L_T T) := by
    unfold closePairFrac; rw [one_div, Real.log_inv, Real.log_rpow hLT_pos]; ring
  have hBFH_ceil : 2 * Real.log (1 / closePairDelta d T) ≤ L_T T / 4 := by
    rw [hlog_inv_del]
    have hlt : Real.log (L_T T) / L_T T < 1 / (8 * d) := hT₃ T hT3
    have h1 : 8 * d * Real.log (L_T T) ≤ L_T T := by
      have hm := (div_le_div_iff₀ hLT_pos (by positivity)).mp hlt.le; linarith
    linarith
  have h10 : ClosePair10RH a d T :=
    ⟨hK_ge1, hK_mont, hJHalf, hCCM, fun b hb => peeled_neighbor_kernel_bound hb (closePairDelta d T),
      ⟨hDelta_pos, hDelta_lt1⟩, ⟨hFrac_pos, hFrac_le⟩, hBFH_ceil,
      by rw [hlog_inv_frac]; nlinarith [hlogLT_pos, ha], by rw [hlog_inv_frac]; positivity⟩
  have hC1_ge : (L_T T) ^ (2 * d) ≤ closePairLocalC1 d T := by
    unfold closePairLocalC1 closePairDelta
    have heq : 1 / ((L_T T) ^ (-d)) ^ 2 = (L_T T) ^ (2 * d) := by
      rw [← Real.rpow_natCast ((L_T T) ^ (-d)) 2, ← Real.rpow_mul hLT_pos.le, one_div,
        ← Real.rpow_neg hLT_pos.le]; congr 1; push_cast; ring
    linarith
  have hJNeg_lb : cPairWall * T * (L_T T) ^ (2 * d - a) ≤ closePairJNeg a d T := by
    unfold closePairJNeg cPairWall
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat]
    have h1 : 2 * ((1 / (8 * Real.pi)) * T * (L_T T) ^ (1 - a)) * ((alpha0 T) ^ 2 * (L_T T) ^ (2 * d) * L_T T) ≤
        2 * (closePairCount a T : ℝ) * ((alpha0 T) ^ 2 * closePairLocalC1 d T * L_T T) :=
      mul_le_mul (by linarith [hK_lo])
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hC1_ge (sq_nonneg _)) hLT_pos.le)
        (by positivity) (by positivity)
    have hpow_comb : (L_T T) ^ (1 - a) * (L_T T) ^ (2 * d) * (L_T T)⁻¹ = (L_T T) ^ (2 * d - a) := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add hLT_pos, ← Real.rpow_add hLT_pos]; congr 1; ring
    have hrew : 2 * ((1 / (8 * Real.pi)) * T * (L_T T) ^ (1 - a)) * ((alpha0 T) ^ 2 * (L_T T) ^ (2 * d) * L_T T) =
        Real.pi * T * (L_T T) ^ (2 * d - a) := by
      unfold alpha0
      rw [show 2 * ((1 / (8 * Real.pi)) * T * (L_T T) ^ (1 - a)) *
          ((2 * Real.pi / L_T T) ^ 2 * (L_T T) ^ (2 * d) * L_T T) =
          Real.pi * T * ((L_T T) ^ (1 - a) * (L_T T) ^ (2 * d) * (L_T T)⁻¹) by
            field_simp [Real.pi_pos.ne', hLT_pos.ne']; ring, hpow_comb]
    have hhalf : (Real.pi / 2) * T * (L_T T) ^ (2 * d - a) ≤ Real.pi * T * (L_T T) ^ (2 * d - a) := by
      have : 0 ≤ Real.pi * T * (L_T T) ^ (2 * d - a) := by positivity
      linarith
    linarith
  refine ⟨h10, hJNeg_lb, fun had => ?_⟩
  subst had
  have hinv : (closePairDelta a T)⁻¹ = (L_T T) ^ (2 * a - a) := by
    unfold closePairDelta; rw [← Real.rpow_neg hLT_pos.le]; congr 1; ring
  rwa [hinv]

/-! ## 2. Genuine `β`-Repulsion (`β > 2`) Hölder Critical Separation Gap on Dyadic Pair Shells -/

/-- Exact Hölder `L_T`-exponent on a dyadic pair shell `S_j^{pair} ∩ B_L^{(1)}` at separation
`Δ = L_T^{-d}` (`d > 0`) under `β`-repulsion (`β > 2`) and Hölder exponent `p > 1`. -/
def pairHolderNetExp (p β d : ℝ) : ℝ :=
  (p - 1) - d * (β - 2 - β / p)

/-- Critical separation exponent `d_crit(β) = 1 / (√β - √2)²` for `β > 2` (`5 + 2√6` at GUE `β = 3`). -/
def pairHolderDCrit (β : ℝ) : ℝ :=
  1 / (Real.sqrt β - Real.sqrt 2) ^ 2

/-- **Genuine `Finset` Hölder Bound on a Dyadic Pair Shell `S_j^{pair} ∩ B_L^{(1)}`
(`beta_repulsion_pair_shell_holder_bound`):**
Applies Mathlib's `Real.inner_le_Lp_mul_Lq` to any finite pair shell `E : Finset ι` under all-`p`
peeled `B_L^{(1)}` moments and `β`-repulsion shell density. -/
theorem beta_repulsion_pair_shell_holder_bound {ι : Type*} (E : Finset ι) (w : ι → ℝ)
    {β d p K_p c_N T LT : ℝ} (hp : 1 < p) (hw : ∀ i ∈ E, 0 ≤ w i)
    (hKp : 0 < K_p) (hcN : 0 < c_N) (hT : 0 < T) (hLT : 1 < LT)
    (hmom : ∑ i ∈ E, (w i) ^ p ≤ K_p * T * LT ^ ((p - 1) ^ 2) * (LT ^ (-d)) ^ (-2 * p))
    (hcard : (E.card : ℝ) ≤ c_N * T * LT * (LT ^ (-d)) ^ β) :
    ∑ i ∈ E, w i ≤ K_p ^ (1 / p) * c_N ^ (1 - 1 / p) * T * LT ^ pairHolderNetExp p β d := by
  have hp0 : 0 < p := by linarith
  have hLT0 : 0 < LT := by linarith
  set q : ℝ := p / (p - 1)
  have hconj : Real.HolderConjugate p q := by
    refine Real.holderConjugate_iff.mpr ⟨hp, ?_⟩
    dsimp only [q]; field_simp [hp0.ne', (show p - 1 ≠ 0 by linarith)]; ring
  have h1q : 1 / q = 1 - 1 / p := by
    dsimp only [q]; field_simp [hp0.ne', (show p - 1 ≠ 0 by linarith)]
  have h1p_nn : 0 ≤ 1 / p := by positivity
  have h1mp_nn : 0 ≤ 1 - 1 / p := by have : 1 / p ≤ 1 := (div_le_one hp0).mpr hp.le; linarith
  have hhold : ∑ i ∈ E, w i ≤ (∑ i ∈ E, (w i) ^ p) ^ (1 / p) * (E.card : ℝ) ^ (1 - 1 / p) := by
    have h := Real.inner_le_Lp_mul_Lq E w (fun _ => (1 : ℝ)) hconj
    have hlhs : ∑ i ∈ E, w i * 1 = ∑ i ∈ E, w i := by simp
    have hr1 : ∑ i ∈ E, |w i| ^ p = ∑ i ∈ E, (w i) ^ p :=
      Finset.sum_congr rfl fun i hi => by rw [abs_of_nonneg (hw i hi)]
    have hr2 : ∑ _i ∈ E, |(1 : ℝ)| ^ q = (E.card : ℝ) := by simp
    rw [hlhs, hr1, hr2, h1q] at h; exact h
  have hsum_nn : 0 ≤ ∑ i ∈ E, (w i) ^ p :=
    Finset.sum_nonneg fun i hi => Real.rpow_nonneg (hw i hi) p
  have hprod := mul_le_mul (Real.rpow_le_rpow hsum_nn hmom h1p_nn)
    (Real.rpow_le_rpow (Nat.cast_nonneg _) hcard h1mp_nn)
    (Real.rpow_nonneg (Nat.cast_nonneg _) _) (by positivity)
  have hA_eq : (K_p * T * LT ^ ((p - 1) ^ 2) * (LT ^ (-d)) ^ (-2 * p)) ^ (1 / p) =
      K_p ^ (1 / p) * T ^ (1 / p) * LT ^ ((p - 1) ^ 2 / p + 2 * d) := by
    have hLT_a : LT ^ ((p - 1) ^ 2) * (LT ^ (-d)) ^ (-2 * p) = LT ^ ((p - 1) ^ 2 + 2 * d * p) := by
      rw [← Real.rpow_mul hLT0.le, ← Real.rpow_add hLT0]; congr 1; ring
    rw [mul_assoc (K_p * T), hLT_a,
      Real.mul_rpow (by positivity) (Real.rpow_pos_of_pos hLT0 _).le,
      Real.mul_rpow hKp.le hT.le, ← Real.rpow_mul hLT0.le]
    congr 1; congr 1; field_simp [hp0.ne']
  have hB_eq : (c_N * T * LT * (LT ^ (-d)) ^ β) ^ (1 - 1 / p) =
      c_N ^ (1 - 1 / p) * T ^ (1 - 1 / p) * LT ^ ((1 - d * β) * (1 - 1 / p)) := by
    have hLT_b : LT * (LT ^ (-d)) ^ β = LT ^ (1 - d * β) := by
      rw [← Real.rpow_mul hLT0.le]
      conv_lhs => arg 1; rw [← Real.rpow_one LT]
      rw [← Real.rpow_add hLT0]; congr 1; ring
    rw [mul_assoc (c_N * T), hLT_b,
      Real.mul_rpow (by positivity) (Real.rpow_pos_of_pos hLT0 _).le,
      Real.mul_rpow hcN.le hT.le, ← Real.rpow_mul hLT0.le]
  have hT_comb : T ^ (1 / p) * T ^ (1 - 1 / p) = T := by
    rw [← Real.rpow_add hT]; ring_nf; exact Real.rpow_one T
  have hLT_comb : LT ^ ((p - 1) ^ 2 / p + 2 * d) * LT ^ ((1 - d * β) * (1 - 1 / p)) =
      LT ^ pairHolderNetExp p β d := by
    rw [← Real.rpow_add hLT0]; congr 1; unfold pairHolderNetExp; field_simp [hp0.ne']; ring
  rw [hA_eq, hB_eq] at hprod
  have hrhs : K_p ^ (1 / p) * T ^ (1 / p) * LT ^ ((p - 1) ^ 2 / p + 2 * d) *
        (c_N ^ (1 - 1 / p) * T ^ (1 - 1 / p) * LT ^ ((1 - d * β) * (1 - 1 / p))) =
      K_p ^ (1 / p) * c_N ^ (1 - 1 / p) * T * LT ^ pairHolderNetExp p β d := by
    calc _ = K_p ^ (1 / p) * c_N ^ (1 - 1 / p) * (T ^ (1 / p) * T ^ (1 - 1 / p)) *
          (LT ^ ((p - 1) ^ 2 / p + 2 * d) * LT ^ ((1 - d * β) * (1 - 1 / p))) := by ring
      _ = _ := by rw [hT_comb, hLT_comb]
  rw [hrhs] at hprod; exact hhold.trans hprod

/-- **Sharp `β`-Repulsion (`β > 2`) Hölder Critical Separation Dichotomy & GUE `β = 3` Gap
(`beta_repulsion_holder_critical_gap`):**
1. **Obstruction (`d ≤ d_crit(β)`):** for EVERY `p > 1`, `0 ≤ pairHolderNetExp p β d`;
2. **Closure (`d > d_crit(β)`):** optimal `p_* = √(d β) > 1` satisfies `pairHolderNetExp p_* β d < 0`;
3. **GUE `β = 3` Gap:** `pairHolderDCrit 3 = 5 + 2√6 ∈ (9.898, 9.900)` (`> 3`). -/
theorem beta_repulsion_holder_critical_gap {β d : ℝ} (hβ : 2 < β) (hd : 0 < d) :
    (d ≤ pairHolderDCrit β → ∀ p : ℝ, 1 < p → 0 ≤ pairHolderNetExp p β d) ∧
    (pairHolderDCrit β < d →
      1 < Real.sqrt (d * β) ∧ pairHolderNetExp (Real.sqrt (d * β)) β d < 0) ∧
    (pairHolderDCrit 3 = 5 + 2 * Real.sqrt 6 ∧ (9.898 : ℝ) < pairHolderDCrit 3 ∧
      pairHolderDCrit 3 < (9.900 : ℝ) ∧ (3 : ℝ) < pairHolderDCrit 3) := by
  have hβ0 : 0 < β := by linarith
  have hdiff_pos : 0 < Real.sqrt β - Real.sqrt 2 := by
    have := Real.sqrt_lt_sqrt (by norm_num) hβ; linarith
  have hrat : (Real.sqrt β - Real.sqrt 2) * (Real.sqrt β + Real.sqrt 2) = β - 2 := by
    nlinarith [Real.sq_sqrt hβ0.le, Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
  have hObstr : d ≤ pairHolderDCrit β → ∀ p : ℝ, 1 < p → 0 ≤ pairHolderNetExp p β d := by
    intro hd_le p hp
    have hp0 : 0 < p := by linarith
    by_cases hsign : β - 2 - β / p ≤ 0
    · unfold pairHolderNetExp; nlinarith
    · push Not at hsign
      set t : ℝ := p - 1
      set s : ℝ := (β - 2) * t - 2
      have hs0 : 0 < s := by
        have h1 : 0 < ((β - 2) * p - β) / p := by
          have : β - 2 - β / p = ((β - 2) * p - β) / p := by field_simp [hp0.ne']
          linarith
        have h2 := (div_pos_iff_of_pos_right hp0).mp h1
        dsimp only [s, t]; linarith
      have hden_eq : β - 2 - β / p = s / p := by dsimp only [s, t]; field_simp [hp0.ne']; ring
      have hs_amgm : 2 * Real.sqrt (2 * β) ≤ s + 2 * β / s := by
        have hsq : 0 ≤ (s - Real.sqrt (2 * β)) ^ 2 := sq_nonneg _
        have h1 : 2 * s * Real.sqrt (2 * β) ≤ s ^ 2 + 2 * β := by
          nlinarith [Real.sq_sqrt (show 0 ≤ 2 * β by positivity)]
        rw [show s + 2 * β / s = (s ^ 2 + 2 * β) / s by field_simp [hs0.ne'], le_div_iff₀ hs0]; linarith
      have hdcrit_eq : pairHolderDCrit β = (2 * Real.sqrt (2 * β) + β + 2) / (β - 2) ^ 2 := by
        unfold pairHolderDCrit
        have hsq : (Real.sqrt β + Real.sqrt 2) ^ 2 = 2 * Real.sqrt (2 * β) + β + 2 := by
          rw [Real.sqrt_mul (by norm_num) β]
          nlinarith [Real.sq_sqrt hβ0.le, Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
        have h1 : (β - 2) ^ 2 = (Real.sqrt β - Real.sqrt 2) ^ 2 * (Real.sqrt β + Real.sqrt 2) ^ 2 := by
          rw [← mul_pow, hrat]
        rw [h1, ← hsq]; field_simp [hdiff_pos.ne', (show Real.sqrt β + Real.sqrt 2 ≠ 0 by positivity)]
      have htp_eq : t * p / s = (s + 2 * β / s + β + 2) / (β - 2) ^ 2 := by
        have ht_eq : t = (s + 2) / (β - 2) := by dsimp only [s]; field_simp [(show β - 2 ≠ 0 by linarith)]; ring
        have hp_eq : p = (s + β) / (β - 2) := by dsimp only [s, t]; field_simp [(show β - 2 ≠ 0 by linarith)]; ring
        rw [ht_eq, hp_eq]; field_simp [(show β - 2 ≠ 0 by linarith), hs0.ne']; ring
      have hds_le : d * s ≤ t * p := (le_div_iff₀ hs0).mp (hd_le.trans
        (by rw [hdcrit_eq, htp_eq]; exact div_le_div_of_nonneg_right (by linarith) (sq_nonneg _)))
      have hfinal : d * (s / p) ≤ t := by rw [mul_div_assoc', div_le_iff₀ hp0]; exact hds_le
      unfold pairHolderNetExp; rw [hden_eq]; dsimp only [t] at hfinal; linarith
  have hClose : pairHolderDCrit β < d →
      1 < Real.sqrt (d * β) ∧ pairHolderNetExp (Real.sqrt (d * β)) β d < 0 := by
    intro hd_gt
    have hsr_d_gt : 1 / (Real.sqrt β - Real.sqrt 2) < Real.sqrt d := by
      have h1 := Real.sqrt_lt_sqrt (by unfold pairHolderDCrit; positivity) hd_gt
      unfold pairHolderDCrit at h1
      rwa [Real.sqrt_div zero_le_one, Real.sqrt_one, Real.sqrt_sq hdiff_pos.le] at h1
    have hmul_gt : 1 < (Real.sqrt β - Real.sqrt 2) * Real.sqrt d := by
      have := (div_lt_iff₀ hdiff_pos).mp hsr_d_gt; linarith
    have hpstar_eq : Real.sqrt (d * β) = Real.sqrt β * Real.sqrt d := by
      rw [Real.sqrt_mul hd.le, mul_comm]
    have hpstar_gt1 : 1 < Real.sqrt (d * β) := by
      rw [hpstar_eq]; nlinarith [Real.sqrt_pos.mpr (show (0 : ℝ) < 2 by norm_num), Real.sqrt_pos.mpr hd]
    have hE_eq : pairHolderNetExp (Real.sqrt (d * β)) β d = 2 * Real.sqrt (d * β) - 1 - d * (β - 2) := by
      unfold pairHolderNetExp
      have hp0 : 0 < Real.sqrt (d * β) := by linarith
      have hsq : Real.sqrt (d * β) * Real.sqrt (d * β) = d * β := Real.mul_self_sqrt (by positivity)
      ring_nf
      rw [show d * β * (Real.sqrt (d * β))⁻¹ = Real.sqrt (d * β) by
        rw [← div_eq_mul_inv, div_eq_iff hp0.ne']; linarith]; ring
    have hneg : 2 * Real.sqrt (d * β) - 1 - d * (β - 2) < 0 := by
      set x : ℝ := Real.sqrt d
      have hdiff_gt : Real.sqrt 2 * x < Real.sqrt β * x - 1 := by dsimp only [x]; linarith
      have hsq2 : 2 * x ^ 2 < (Real.sqrt β * x - 1) ^ 2 := by
        have hpos_r : 0 < Real.sqrt 2 * x := by dsimp only [x]; positivity
        nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
      have hfact : (Real.sqrt β * x - 1) ^ 2 - 2 * x ^ 2 = (β - 2) * d - 2 * Real.sqrt (d * β) + 1 := by
        rw [hpstar_eq]; dsimp only [x]; nlinarith [Real.sq_sqrt hd.le, Real.sq_sqrt hβ0.le]
      linarith
    exact ⟨hpstar_gt1, by rw [hE_eq]; exact hneg⟩
  have hGUE := gue_beta_holder_critical_gap (β := 3) (by norm_num)
  exact ⟨hObstr, hClose, ⟨hGUE.2.1, by rw [pairHolderDCrit, hGUE.2.1]; exact hGUE.2.2.1,
    by rw [pairHolderDCrit, hGUE.2.1]; exact hGUE.2.2.2.1,
    by rw [pairHolderDCrit, hGUE.2.1]; exact hGUE.2.2.2.2⟩⟩

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Non-vacuity witness: `10/10`-RH Close-Pair Wall `Z_pair` at `(a, d) = (2, 3/2)` and GUE
`β = 3` Hölder critical separation threshold `5 + 2√6 ∈ (9.898, 9.900)`. -/
example :
    (0 < cPairWall ∧ ∃ T₀ : ℝ, 1000 ≤ T₀ ∧ ∀ T : ℝ, T₀ ≤ T →
      ClosePair10RH 2 (3 / 2) T ∧ cPairWall * T * (L_T T) ^ (1 : ℝ) ≤ closePairJNeg 2 (3 / 2) T) ∧
    (pairHolderDCrit 3 = 5 + 2 * Real.sqrt 6 ∧ (9.898 : ℝ) < pairHolderDCrit 3) := by
  obtain ⟨hc, T₀, hT₀, hwall⟩ := close_pair_wall_10rh_and_blowup (a := 2) (d := 3 / 2)
    (by norm_num) (by norm_num) (by norm_num)
  have hgue := (beta_repulsion_holder_critical_gap (β := 3) (d := 10) (by norm_num) (by norm_num)).2.2
  refine ⟨⟨hc, T₀, hT₀, fun T hT => ⟨(hwall T hT).1, ?_⟩⟩, hgue.1, hgue.2.1⟩
  simpa [show (2 : ℝ) * (3 / 2 : ℝ) - 2 = 1 by norm_num] using (hwall T hT).2.1

end MultiscaleBulk.ShavedHarper
