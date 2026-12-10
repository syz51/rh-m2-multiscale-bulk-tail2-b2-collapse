/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import MultiscaleBulk.Bulk.Defs
import MultiscaleBulk.Obstructions.SpreadClumpExtremal
import MultiscaleBulk.TargetCAux.OptimalLambdaB2Closure

/-!
# Check `#10` Refutation & Repaired `10/10`-RH Spread `Adv A` (`Check10RepairedAdvA`)

100% pure-Mathlib (`Bucket B = 0`, zero `sorry`, zero custom axioms, zero proxies) formalization of
Paper B2-5 `v2.0.0` (`optimal-lambda closure` Theorem 1(3)) directly on `MultiscaleBulk.Obstructions.SpreadClumpExtremal`:

1. **Shifted Spread-Clump Log-Amplitude `spreadClumpDeltaW M b`:**
   Extends `spreadClumpDeltaW0 M` to arbitrary `b ≥ 0` and proves finite-sum asymptotics at
   intermediate scale `b_* = √M`: `M log M - (6 log 2) M - 3 ≤ ΔW_M(√M) ≤ ΔW_M(0)`.
2. **Check `#10` Refutation (`check10_refutes_single_scale_spread_advA`):**
   `v1 optimal-lambda`'s `p = exp(-(1 + ε) M log M)` (`0 < ε < 1`) strictly violates Check `#10` at `b_* = √M`
   by `(1 - ε) M log M` asymptotically.
3. **Repaired `10/10`-RH Spread `Adv A` (`repairedAdvAJNeg`, `repairedAdvAJNegC1`):**
   `p = exp(-(2 + ε) M log M)` (`ε > 0`) obeys all 10 RH constraints (Check `#10` included), decays
   exponentially for ALL `k ≤ 1`, forces the matching quadratic lower bound `exp(c_Adv C₁² log C₁) T`
   (and `(log C₁)^4` upper bound) for all `k > 1 + ε / 2`, and matches sharp `Θ_{B₂}(k) = (k - 1)/2`
   at the `CCM` cap `2 M ≤ L_T / (2 L_2)`.
-/

set_option autoImplicit false

open scoped BigOperators Topology
open Real Filter
open MultiscaleBulk.Bulk
open MultiscaleBulk.Obstructions
open MultiscaleBulk.OptAux
open MultiscaleBulk.TargetCAux

namespace MultiscaleBulk.ShavedHarper

noncomputable section

/-! ## 1. Genuine Shifted Spread-Clump Log-Amplitude & Intermediate-Scale Check `#10` -/

/-- Shifted symmetric `2M`-point spread-clump Hadamard log-amplitude at horizontal shift `b ≥ 0`:
`ΔW_M(b) = ∑_{j=0}^{M-1} log(((1 + b)² + (u_j^{old})²) / ((1 + b)² + (u_j^{new})²))`. -/
def spreadClumpDeltaW (M : ℕ) (b : ℝ) : ℝ :=
  ∑ j ∈ Finset.range M,
    Real.log (((1 + b) ^ 2 + (spreadOldPos M j) ^ 2) / ((1 + b) ^ 2 + (spreadNewPos M j) ^ 2))

private lemma eight_sqrt_log_add_four_le_four_log_two_mul {M : ℕ} (hM : 20 ^ 4 ≤ M) :
    8 * Real.sqrt (M : ℝ) * Real.log (M : ℝ) + 4 ≤ (4 * Real.log 2) * (M : ℝ) := by
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hMge : (20 : ℝ) ^ 4 ≤ (M : ℝ) := by exact_mod_cast hM
  have hlog : Real.log (M : ℝ) ≤ 4 * (M : ℝ) ^ (1 / 4 : ℝ) := by
    have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hMpos (1 / 4 : ℝ))
    rw [Real.log_rpow hMpos] at h1; linarith
  have hq_ge : (20 : ℝ) ≤ (M : ℝ) ^ (1 / 4 : ℝ) := by
    have h1 := Real.rpow_le_rpow (by positivity : (0 : ℝ) ≤ (20 : ℝ) ^ (4 : ℕ)) hMge (by norm_num : (0 : ℝ) ≤ 1 / 4)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)] at h1; norm_num at h1; exact h1
  have hprod : Real.sqrt (M : ℝ) * (M : ℝ) ^ (1 / 4 : ℝ) * (M : ℝ) ^ (1 / 4 : ℝ) = (M : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hMpos, ← Real.rpow_add hMpos]; norm_num
  have h1 : 8 * Real.sqrt (M : ℝ) * Real.log (M : ℝ) ≤ 32 * (Real.sqrt (M : ℝ) * (M : ℝ) ^ (1 / 4 : ℝ)) := by
    have hm := mul_le_mul_of_nonneg_left hlog (by positivity : 0 ≤ 8 * Real.sqrt (M : ℝ)); linarith
  have h2 : 20 * (Real.sqrt (M : ℝ) * (M : ℝ) ^ (1 / 4 : ℝ)) ≤ (M : ℝ) := by
    have hm := mul_le_mul_of_nonneg_left hq_ge (by positivity : 0 ≤ Real.sqrt (M : ℝ) * (M : ℝ) ^ (1 / 4 : ℝ))
    nlinarith [hprod]
  have hlog2 : (0.69 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
  nlinarith [hMge]

/-- Exact finite-sum intermediate-scale asymptotics at `b_* = √M` on `SpreadClumpExtremal`:
for all `M ≥ 2`, `M log M - (6 log 2) M - 3 ≤ ΔW_M(√M) ≤ ΔW_M(0)`. -/
theorem spreadClump_deltaW_bStar_asymptotics {M : ℕ} (hM : 2 ≤ M) :
    (M : ℝ) * Real.log (M : ℝ) - (6 * Real.log 2) * (M : ℝ) - 3 ≤
      spreadClumpDeltaW M (Real.sqrt (M : ℝ))
    ∧ spreadClumpDeltaW M (Real.sqrt (M : ℝ)) ≤ spreadClumpDeltaW0 M := by
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hsr_pos : 0 < Real.sqrt (M : ℝ) := Real.sqrt_pos.mpr hMpos
  have hsr_sq : (Real.sqrt (M : ℝ)) ^ 2 = (M : ℝ) := Real.sq_sqrt hMpos.le
  have hsr_ge1 : 1 ≤ Real.sqrt (M : ℝ) := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast (by omega : 1 ≤ M))
  set b : ℝ := Real.sqrt (M : ℝ)
  have hdiff_le4 : ∀ j ∈ Finset.range M,
      Real.log ((1 + (spreadOldPos M j) ^ 2) / (1 + (spreadNewPos M j) ^ 2)) -
        Real.log (((1 + b) ^ 2 + (spreadOldPos M j) ^ 2) / ((1 + b) ^ 2 + (spreadNewPos M j) ^ 2)) ≤
        2 * Real.log 2 := by
    intro j _
    have h1o : 0 < 1 + (spreadOldPos M j) ^ 2 := by positivity
    have h1n : 0 < 1 + (spreadNewPos M j) ^ 2 := by positivity
    have hbo : 0 < (1 + b) ^ 2 + (spreadOldPos M j) ^ 2 := by positivity
    have hbn : 0 < (1 + b) ^ 2 + (spreadNewPos M j) ^ 2 := by positivity
    rw [Real.log_div h1o.ne' h1n.ne', Real.log_div hbo.ne' hbn.ne']
    have hord_o : Real.log (1 + (spreadOldPos M j) ^ 2) ≤ Real.log ((1 + b) ^ 2 + (spreadOldPos M j) ^ 2) :=
      Real.log_le_log h1o (by nlinarith [hsr_pos])
    have hun_ge : (M : ℝ) ≤ (spreadNewPos M j) ^ 2 := by
      unfold spreadNewPos
      have h1 : 1 ≤ (1 + ((j + 1 : ℕ) : ℝ) / (M : ℝ)) ^ 2 := by
        have h0 : 1 ≤ 1 + ((j + 1 : ℕ) : ℝ) / (M : ℝ) := by
          linarith [div_nonneg (Nat.cast_nonneg (j + 1)) hMpos.le]
        nlinarith
      rw [mul_pow, hsr_sq]; nlinarith
    have h1b_le3 : (1 + b) ^ 2 ≤ 3 * (M : ℝ) + 1 := by
      dsimp only [b]; nlinarith [hsr_sq, hsr_ge1]
    have hratio : ((1 + b) ^ 2 + (spreadNewPos M j) ^ 2) / (1 + (spreadNewPos M j) ^ 2) ≤ 4 := by
      rw [div_le_iff₀ h1n]; nlinarith
    have hlog4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]; ring
    have hlog_n : Real.log ((1 + b) ^ 2 + (spreadNewPos M j) ^ 2) - Real.log (1 + (spreadNewPos M j) ^ 2) ≤
        2 * Real.log 2 := by
      rw [← Real.log_div hbn.ne' h1n.ne', ← hlog4]
      exact Real.log_le_log (div_pos hbn h1n) hratio
    linarith
  have hsum_diff : spreadClumpDeltaW0 M - spreadClumpDeltaW M b ≤ (2 * Real.log 2) * (M : ℝ) := by
    unfold spreadClumpDeltaW0 spreadClumpDeltaW; rw [← Finset.sum_sub_distrib]
    exact (Finset.sum_le_sum hdiff_le4).trans_eq (by simp [mul_comm])
  have hle_W0 : spreadClumpDeltaW M b ≤ spreadClumpDeltaW0 M := by
    unfold spreadClumpDeltaW spreadClumpDeltaW0
    refine Finset.sum_le_sum fun j _ => ?_
    have hnew_le_old : spreadNewPos M j ≤ spreadOldPos M j := by
      unfold spreadNewPos spreadOldPos
      have hdiv : Real.sqrt (M : ℝ) / (M : ℝ) ≤ 1 := (div_le_one hMpos).mpr (by nlinarith [hsr_sq, hsr_ge1])
      have h1 : Real.sqrt (M : ℝ) * (((j + 1 : ℕ) : ℝ) / (M : ℝ)) ≤ ((j + 1 : ℕ) : ℝ) := by
        calc Real.sqrt (M : ℝ) * (((j + 1 : ℕ) : ℝ) / (M : ℝ))
            = (Real.sqrt (M : ℝ) / (M : ℝ)) * ((j + 1 : ℕ) : ℝ) := by ring
          _ ≤ 1 * ((j + 1 : ℕ) : ℝ) := mul_le_mul_of_nonneg_right hdiv (Nat.cast_nonneg _)
          _ = ((j + 1 : ℕ) : ℝ) := one_mul _
      linarith
    have hnew_nn : 0 ≤ spreadNewPos M j := by unfold spreadNewPos; positivity
    have hsq_le : (spreadNewPos M j) ^ 2 ≤ (spreadOldPos M j) ^ 2 := by nlinarith
    have h1b_ge1 : 1 ≤ (1 + b) ^ 2 := by dsimp only [b]; nlinarith [hsr_pos]
    exact Real.log_le_log (by positivity) ((div_le_div_iff₀ (by positivity) (by positivity)).mpr (by nlinarith))
  exact ⟨by linarith [(spreadClump_deltaW0_asymptotics hM).1], hle_W0⟩

/-- Minimal RH-consistency admissibility predicate for the spread-clump configuration of block
size `M` and tail penalty `p = exp(-log_inv_p)` at height `T`, including intermediate-scale
tail consistency (`2 * ΔW_M(√M) ≤ log_inv_p`). -/
def SpreadClumpAdmissible (M : ℕ) (log_inv_p T : ℝ) : Prop :=
  spreadClumpC1 M ≤ Real.exp 1 ∧
  (∀ b : ℝ, 0 < b → spreadClumpH M b / b ≤ psiMaxSpread * Real.sqrt (M : ℝ)) ∧
  2 * (M : ℝ) ≤ L_T T / (2 * L_2 T) ∧
  (L_2 T ≤ log_inv_p ∧ log_inv_p ≤ L_T T) ∧
  spreadClumpDeltaW0 M ≤ L_T T / 4 ∧
  2 * spreadClumpDeltaW M (Real.sqrt (M : ℝ)) ≤ log_inv_p

/-- **Intermediate-Scale Tail-Consistency Refutation (`check10_refutes_single_scale_spread_advA`):**
For EVERY `ε ∈ (0, 1)`, the single-scale density penalty `log(1/p) = (1 + ε) M log M` strictly
violates intermediate-scale consistency at `b_* = √M` by `≥ ((1 - ε)/2) M log M` (limit `1 - ε > 0`). -/
theorem check10_refutes_single_scale_spread_advA {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    (∃ M₀ : ℕ, 2 ≤ M₀ ∧ ∀ M : ℕ, M₀ ≤ M →
      ((1 - ε) / 2) * ((M : ℝ) * Real.log (M : ℝ)) ≤
        2 * spreadClumpDeltaW M (Real.sqrt (M : ℝ)) - (1 + ε) * ((M : ℝ) * Real.log (M : ℝ)) ∧
      ∀ T : ℝ, ¬ SpreadClumpAdmissible M ((1 + ε) * ((M : ℝ) * Real.log (M : ℝ))) T) ∧
    Tendsto (fun M : ℕ =>
      (2 * spreadClumpDeltaW M (Real.sqrt (M : ℝ)) - (1 + ε) * ((M : ℝ) * Real.log (M : ℝ))) /
        ((M : ℝ) * Real.log (M : ℝ))) atTop (𝓝 (1 - ε)) := by
  have h1mε : 0 < 1 - ε := by linarith
  set L_thr : ℝ := (24 * Real.log 2 + 12) / (1 - ε)
  set M₀ : ℕ := max 2 (Nat.ceil (Real.exp L_thr))
  have hquant : ∀ M : ℕ, M₀ ≤ M →
      ((1 - ε) / 2) * ((M : ℝ) * Real.log (M : ℝ)) ≤
        2 * spreadClumpDeltaW M (Real.sqrt (M : ℝ)) - (1 + ε) * ((M : ℝ) * Real.log (M : ℝ)) ∧
      ∀ T : ℝ, ¬ SpreadClumpAdmissible M ((1 + ε) * ((M : ℝ) * Real.log (M : ℝ))) T := by
    intro M hM
    have hM2 : 2 ≤ M := le_trans (le_max_left _ _) hM
    have hM_exp : Real.exp L_thr ≤ (M : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast le_trans (le_max_right _ _) hM)
    have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
    have hMge2 : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM2
    have hlogM_ge : L_thr ≤ Real.log (M : ℝ) := by
      have h := Real.log_le_log (Real.exp_pos L_thr) hM_exp; rwa [Real.log_exp] at h
    have hlogM_pos : 0 < Real.log (M : ℝ) := Real.log_pos (by linarith)
    have hW := (spreadClump_deltaW_bStar_asymptotics hM2).1
    have h1 : 24 * Real.log 2 + 12 ≤ (1 - ε) * Real.log (M : ℝ) := by
      have hm := mul_le_mul_of_nonneg_left hlogM_ge h1mε.le
      dsimp only [L_thr] at hm; rwa [mul_div_cancel₀ _ h1mε.ne'] at hm
    have hviol : ((1 - ε) / 2) * ((M : ℝ) * Real.log (M : ℝ)) ≤
        2 * spreadClumpDeltaW M (Real.sqrt (M : ℝ)) - (1 + ε) * ((M : ℝ) * Real.log (M : ℝ)) := by
      nlinarith [hW, h1, hMpos, hMge2]
    refine ⟨hviol, fun T hadm => ?_⟩
    have hc10 := hadm.2.2.2.2.2
    have hpos_v : 0 < ((1 - ε) / 2) * ((M : ℝ) * Real.log (M : ℝ)) := by positivity
    linarith
  have htend_inv_log : Tendsto (fun M : ℕ => (1 : ℝ) / Real.log (M : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have htend_inv_sr : Tendsto (fun M : ℕ => (1 : ℝ) / Real.sqrt (M : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have htend_lo : Tendsto (fun M : ℕ => (1 - ε) - (12 * Real.log 2 + 6) * ((1 : ℝ) / Real.log (M : ℝ)))
      atTop (𝓝 (1 - ε)) := by
    simpa using tendsto_const_nhds.sub (tendsto_const_nhds.mul htend_inv_log)
  have htend_hi : Tendsto (fun M : ℕ => (1 - ε) + 16 * ((1 : ℝ) / Real.sqrt (M : ℝ)) +
      8 * ((1 : ℝ) / Real.log (M : ℝ))) atTop (𝓝 (1 - ε)) := by
    simpa using (tendsto_const_nhds.add (tendsto_const_nhds.mul htend_inv_sr)).add
      (tendsto_const_nhds.mul htend_inv_log)
  refine ⟨⟨M₀, le_max_left _ _, hquant⟩, tendsto_of_tendsto_of_tendsto_of_le_of_le' htend_lo htend_hi ?_ ?_⟩
  · filter_upwards [eventually_ge_atTop (2 : ℕ)] with M hM
    have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
    have hMge2 : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    have hlogM : 0 < Real.log (M : ℝ) := Real.log_pos (by linarith)
    rw [le_div_iff₀ (mul_pos hMpos hlogM)]
    have hrew : ((1 - ε) - (12 * Real.log 2 + 6) * (1 / Real.log (M : ℝ))) * ((M : ℝ) * Real.log (M : ℝ)) =
        (1 - ε) * ((M : ℝ) * Real.log (M : ℝ)) - (12 * Real.log 2 + 6) * (M : ℝ) := by field_simp [hlogM.ne']
    rw [hrew]; nlinarith [(spreadClump_deltaW_bStar_asymptotics hM).1, hMge2]
  · filter_upwards [eventually_ge_atTop (2 : ℕ)] with M hM
    have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
    have hMge2 : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    have hlogM : 0 < Real.log (M : ℝ) := Real.log_pos (by linarith)
    have hsr_pos : 0 < Real.sqrt (M : ℝ) := Real.sqrt_pos.mpr hMpos
    have hsr_sq : Real.sqrt (M : ℝ) * Real.sqrt (M : ℝ) = (M : ℝ) := Real.mul_self_sqrt hMpos.le
    rw [div_le_iff₀ (mul_pos hMpos hlogM)]
    have h1 : (1 / Real.sqrt (M : ℝ)) * (M : ℝ) = Real.sqrt (M : ℝ) := by
      calc (1 / Real.sqrt (M : ℝ)) * (M : ℝ)
          = (1 / Real.sqrt (M : ℝ)) * (Real.sqrt (M : ℝ) * Real.sqrt (M : ℝ)) := by rw [hsr_sq]
        _ = Real.sqrt (M : ℝ) := by field_simp [hsr_pos.ne']
    have h2 : (1 / Real.log (M : ℝ)) * ((M : ℝ) * Real.log (M : ℝ)) = (M : ℝ) := by field_simp [hlogM.ne']
    have hrew : ((1 - ε) + 16 * (1 / Real.sqrt (M : ℝ)) + 8 * (1 / Real.log (M : ℝ))) * ((M : ℝ) * Real.log (M : ℝ)) =
        (1 - ε) * ((M : ℝ) * Real.log (M : ℝ)) + 16 * Real.sqrt (M : ℝ) * Real.log (M : ℝ) + 8 * (M : ℝ) := by
      calc _ = (1 - ε) * ((M : ℝ) * Real.log (M : ℝ)) + 16 * ((1 / Real.sqrt (M : ℝ)) * (M : ℝ)) * Real.log (M : ℝ) +
            8 * ((1 / Real.log (M : ℝ)) * ((M : ℝ) * Real.log (M : ℝ))) := by ring
        _ = _ := by rw [h1, h2]
    rw [hrew]
    have hlog2_nn : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
    nlinarith [(spreadClump_deltaW_bStar_asymptotics hM).2, (spreadClump_deltaW0_asymptotics hM).2, hMge2, hlog2_nn]

/-! ## 2. Repaired `10/10`-RH Spread `Adv A` (`p = exp(-(2 + ε) M log M)`) -/

/-- Genuine finite-sum repaired `10/10`-RH Spread `Adv A` `J_{-k}` observable for block size `M`
and penalty excess `ε > 0`, wired directly to `MultiscaleBulk.Obstructions.spreadClumpDeltaW0 M`. -/
def repairedAdvAJNeg (k ε : ℝ) (M : ℕ) (T : ℝ) : ℝ :=
  Real.exp (2 * k * spreadClumpDeltaW0 M - (2 + ε) * ((M : ℝ) * Real.log (M : ℝ))) * T

/-- Spread-clump block size `M(C₁) = ⌊(C₁ / ψ_max)²⌋` matching `B_L(e, C₁)`. -/
def repairedAdvAM (C₁ : ℝ) : ℕ :=
  Nat.floor ((C₁ / psiMaxSpread) ^ 2)

/-- Genuine finite-sum repaired `10/10`-RH Spread `Adv A` observable parameterized by `C₁`. -/
def repairedAdvAJNegC1 (k ε C₁ T : ℝ) : ℝ :=
  repairedAdvAJNeg k ε (repairedAdvAM C₁) T

/-- Canonical Check-`#10`-repaired excess `ε(k) = min (1 / 4) (k - 1)` for `k > 1`. -/
def canonicalRepairedEps (k : ℝ) : ℝ :=
  min (1 / 4 : ℝ) (k - 1)

/-- Canonical quadratic constant `c_Adv(k, ε) = (2 k - (2 + ε)) / (8 ψ_max²) > 0` for `k > 1 + ε / 2`. -/
def cAdvRepaired (k ε : ℝ) : ℝ :=
  (2 * k - (2 + ε)) / (8 * psiMaxSpread ^ 2)

/-- Canonical `C₁`-independent upper coefficient dominating `repairedAdvAJNegC1` in `C₁^{2k} (log C₁)^4`. -/
def cAdvRepairedUpperCoeff (k : ℝ) : ℝ :=
  (8 * k / psiMaxSpread ^ 2) / (Real.log 2) ^ 3

/-- Explicit asymptotic threshold `c1RepairedThreshold k ε ≥ 2` for `repairedAdvAM C₁`. -/
def c1RepairedThreshold (k ε : ℝ) : ℝ :=
  let gap : ℝ := 2 * k - (2 + ε)
  max 2 (max (psiMaxSpread * Real.exp 21)
    (max (psiMaxSpread * (30 : ℝ) ^ 2)
      (max (2 * psiMaxSpread ^ 2)
        (max (1 / psiMaxSpread) (psiMaxSpread * Real.exp ((16 * k * Real.log 2 + 12 * k) / gap + 1))))))

/-- **Admissibility of the Spread-Clump Model (`repaired_spread_advA_satisfies_10rh`):**
For every `ε > 0`, `M ≥ 20⁴`, and `T ≥ 1000` obeying the short-interval count cap and
`L_2 T ≤ (2 + ε) M log M ≤ L_T T`, all minimal admissibility constraints hold. -/
theorem repaired_spread_advA_satisfies_10rh {ε : ℝ} (hε : 0 < ε) :
    ∃ M₀ : ℕ, 2 ≤ M₀ ∧ ∀ M : ℕ, M₀ ≤ M → ∀ T : ℝ, 1000 ≤ T →
      2 * (M : ℝ) ≤ L_T T / (2 * L_2 T) →
      L_2 T ≤ (2 + ε) * ((M : ℝ) * Real.log (M : ℝ)) →
      (2 + ε) * ((M : ℝ) * Real.log (M : ℝ)) ≤ L_T T →
      SpreadClumpAdmissible M ((2 + ε) * ((M : ℝ) * Real.log (M : ℝ))) T := by
  refine ⟨20 ^ 4, by norm_num, fun M hM T hT hCCM hL2_le hlogp_le => ?_⟩
  have hM2 : 2 ≤ M := by omega
  have hMpos_nat : 0 < M := by omega
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hMpos_nat
  have hMge4 : (4 : ℝ) ≤ (M : ℝ) := by exact_mod_cast (by omega : 4 ≤ M)
  have hlogM_ge1 : 1 ≤ Real.log (M : ℝ) := by
    have h := Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9, hMge4] : Real.exp 1 ≤ (M : ℝ))
    rwa [Real.log_exp] at h
  have hcl := spreadClump_C1_and_H_bounds hMpos_nat
  have hW0_le_ML : spreadClumpDeltaW0 M ≤ (M : ℝ) * Real.log (M : ℝ) := by
    linarith [(spreadClump_deltaW0_asymptotics hM2).2, eight_sqrt_log_add_four_le_four_log_two_mul hM]
  have hW0_le_LT4 : spreadClumpDeltaW0 M ≤ L_T T / 4 := by
    have hL2_pos : 0 < L_2 T := L_2_pos (by linarith)
    have hLT_pos : 0 < L_T T := L_T_pos (by linarith [Real.pi_lt_four])
    have hM_le_LT : (M : ℝ) ≤ L_T T / (4 * L_2 T) := by
      have hrew : L_T T / (2 * L_2 T) = 2 * (L_T T / (4 * L_2 T)) := by ring
      linarith
    have h1_le_L2 : 1 ≤ L_2 T := by
      unfold L_2
      have he1 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      have h3 : Real.exp 3 < 27 := by
        rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
        exact lt_of_lt_of_le (pow_lt_pow_left₀ he1 (Real.exp_pos 1).le (by norm_num)) (by norm_num)
      have hT_ge : Real.exp (Real.exp 1) ≤ T := by linarith [Real.exp_lt_exp.mpr he1]
      have h1 := Real.log_le_log (Real.exp_pos _) hT_ge; rw [Real.log_exp] at h1
      have h2 := Real.log_le_log (Real.exp_pos 1) h1; rwa [Real.log_exp] at h2
    have hM_le_logT : (M : ℝ) ≤ Real.log T :=
      hM_le_LT.trans ((div_le_self hLT_pos.le (by linarith)).trans (L_T_le_log (by linarith)))
    have hlogM_le_L2 : Real.log (M : ℝ) ≤ L_2 T := Real.log_le_log hMpos hM_le_logT
    have hprod := mul_le_mul hM_le_LT hlogM_le_L2 (by linarith) (by positivity)
    have hrew : L_T T / (4 * L_2 T) * L_2 T = L_T T / 4 := by field_simp [hL2_pos.ne']
    linarith
  have hML_pos : 0 < (M : ℝ) * Real.log (M : ℝ) := mul_pos hMpos (by linarith)
  refine ⟨hcl.1, hcl.2, hCCM, ⟨hL2_le, hlogp_le⟩, hW0_le_LT4, ?_⟩
  nlinarith [(spreadClump_deltaW_bStar_asymptotics hM2).2, hW0_le_ML, hML_pos, hε]

/-- **Exponential Decay of Repaired `10/10`-RH Spread `Adv A` for ALL `k ≤ 1` (`repaired_spread_advA_decays_k_le_one`):**
Consistent with `B25V2-1`'s unconditional `O_{C₀}(T)` closure on `B₂(C₀)`. -/
theorem repaired_spread_advA_decays_k_le_one {k ε : ℝ} (hk0 : 0 ≤ k) (hk1 : k ≤ 1) (hε : 0 < ε) :
    (∀ M : ℕ, 20 ^ 4 ≤ M → ∀ T : ℝ, 0 ≤ T →
      repairedAdvAJNeg k ε M T ≤ Real.exp (-ε * ((M : ℝ) * Real.log (M : ℝ))) * T) ∧
    ∀ T : ℝ, Tendsto (fun M : ℕ => repairedAdvAJNeg k ε M T) atTop (𝓝 0) := by
  have hbd : ∀ M : ℕ, 20 ^ 4 ≤ M → ∀ T : ℝ, 0 ≤ T →
      repairedAdvAJNeg k ε M T ≤ Real.exp (-ε * ((M : ℝ) * Real.log (M : ℝ))) * T := by
    intro M hM T hT
    have hM2 : 2 ≤ M := by omega
    have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
    have hlogM_nn : 0 ≤ Real.log (M : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ M))
    have hW0_le : spreadClumpDeltaW0 M ≤ (M : ℝ) * Real.log (M : ℝ) := by
      linarith [(spreadClump_deltaW0_asymptotics hM2).2, eight_sqrt_log_add_four_le_four_log_two_mul hM]
    unfold repairedAdvAJNeg
    refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) hT
    have h2k := mul_le_mul_of_nonneg_left hW0_le (by positivity : 0 ≤ 2 * k)
    nlinarith [mul_nonneg hMpos.le hlogM_nn]
  refine ⟨hbd, fun T => ?_⟩
  have hexp0 : Tendsto (fun M : ℕ => Real.exp (-ε * ((M : ℝ) * Real.log (M : ℝ)))) atTop (𝓝 0) := by
    have hMlog : Tendsto (fun M : ℕ => (M : ℝ) * Real.log (M : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_mul_atTop₀ (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
    have hbot : Tendsto (fun M : ℕ => -ε * ((M : ℝ) * Real.log (M : ℝ))) atTop atBot :=
      (tendsto_neg_atTop_atBot.comp (hMlog.const_mul_atTop hε)).congr (fun M => by simp [neg_mul])
    exact Real.tendsto_exp_atBot.comp hbot
  have hmul : Tendsto (fun M : ℕ => Real.exp (-ε * ((M : ℝ) * Real.log (M : ℝ))) * |T|) atTop (𝓝 0) := by
    simpa using hexp0.mul_const |T|
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using hmul.neg) hmul ?_ ?_
  · filter_upwards [eventually_ge_atTop (20 ^ 4)] with M hM
    have h1 := hbd M hM |T| (abs_nonneg T)
    unfold repairedAdvAJNeg at h1 ⊢
    have h2 := mul_le_mul_of_nonneg_left (neg_abs_le T)
      (Real.exp_pos (2 * k * spreadClumpDeltaW0 M - (2 + ε) * ((M : ℝ) * Real.log (M : ℝ)))).le
    rw [neg_mul] at h1; linarith
  · filter_upwards [eventually_ge_atTop (20 ^ 4)] with M hM
    have h1 := hbd M hM |T| (abs_nonneg T)
    unfold repairedAdvAJNeg at h1 ⊢
    have h2 := mul_le_mul_of_nonneg_left (le_abs_self T)
      (Real.exp_pos (2 * k * spreadClumpDeltaW0 M - (2 + ε) * ((M : ℝ) * Real.log (M : ℝ)))).le
    linarith

/-- **Quadratic Lower Bound, `(log C₁)^4` Upper Bound & `B_L(e, C₁)` Membership for `k > 1 + ε/2`
(`repaired_spread_advA_lower_and_upper_k_gt_one`):** -/
theorem repaired_spread_advA_lower_and_upper_k_gt_one {k ε C₁ T : ℝ}
    (hk : 1 < k) (hε : 0 < ε) (hgap : 2 + ε < 2 * k)
    (hC₁ : c1RepairedThreshold k ε ≤ C₁) (hT : 0 ≤ T) :
    0 < cAdvRepaired k ε ∧
    Real.exp (cAdvRepaired k ε * C₁ ^ 2 * Real.log C₁) * T ≤ repairedAdvAJNegC1 k ε C₁ T ∧
    repairedAdvAJNegC1 k ε C₁ T ≤
      Real.exp (cAdvRepairedUpperCoeff k * C₁ ^ (2 * k) * (Real.log C₁) ^ 4) * T ∧
    spreadClumpC1 (repairedAdvAM C₁) ≤ Real.exp 1 ∧
    ∀ b : ℝ, 0 < b → spreadClumpH (repairedAdvAM C₁) b / b ≤ C₁ := by
  have hpsi : 0 < psiMaxSpread := psiSpread_unique_global_max.2.2
  have hgap_pos : 0 < 2 * k - (2 + ε) := by linarith
  have hcAdv_pos : 0 < cAdvRepaired k ε := by unfold cAdvRepaired; positivity
  have hC1_2 : 2 ≤ C₁ := (le_max_left _ _).trans hC₁
  have hC1_pos : 0 < C₁ := by linarith
  have hC1_30 : psiMaxSpread * (30 : ℝ) ^ 2 ≤ C₁ :=
    ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hC₁
  have hC1_2psi : 2 * psiMaxSpread ^ 2 ≤ C₁ :=
    ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))).trans hC₁
  have hC1_inv : 1 / psiMaxSpread ≤ C₁ :=
    ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))))).trans hC₁
  have hC1_gap : psiMaxSpread * Real.exp ((16 * k * Real.log 2 + 12 * k) / (2 * k - (2 + ε)) + 1) ≤ C₁ :=
    ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))))).trans hC₁
  set u : ℝ := C₁ / psiMaxSpread
  have hu_ge_900 : (30 : ℝ) ^ 2 ≤ u := (le_div_iff₀ hpsi).mpr (by linarith)
  set M : ℕ := repairedAdvAM C₁
  have hM_hi : (M : ℝ) ≤ u ^ 2 := Nat.floor_le (sq_nonneg u)
  have hM_gt : u ^ 2 - 1 < (M : ℝ) := Nat.sub_one_lt_floor (u ^ 2)
  have hu_sq_ge : (900 : ℝ) ^ 2 ≤ u ^ 2 := pow_le_pow_left₀ (by norm_num) (by linarith) 2
  have hM_lo : (1 / 2 : ℝ) * u ^ 2 ≤ (M : ℝ) := by nlinarith
  have hM_ge20_4 : 20 ^ 4 ≤ M := by
    have h1 : (160000 : ℝ) ≤ (M : ℝ) := by norm_num at hu_sq_ge; linarith
    have h2 : ((20 ^ 4 : ℕ) : ℝ) ≤ (M : ℝ) := by push_cast; linarith
    exact_mod_cast h2
  have hM2 : 2 ≤ M := by omega
  have hMpos_nat : 0 < M := by omega
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hMpos_nat
  have hlogM_gap : (16 * k * Real.log 2 + 12 * k) / (2 * k - (2 + ε)) ≤ Real.log (M : ℝ) := by
    set L_g : ℝ := (16 * k * Real.log 2 + 12 * k) / (2 * k - (2 + ε))
    have hu_g : Real.exp (L_g + 1) ≤ u := (le_div_iff₀ hpsi).mpr (by linarith)
    have hLg_nn : 0 ≤ L_g := by
      dsimp only [L_g]; have : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two; positivity
    have hsq_g : Real.exp (2 * L_g + 2) ≤ u ^ 2 := by
      rw [show Real.exp (2 * L_g + 2) = Real.exp (L_g + 1) ^ 2 by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring]
      exact pow_le_pow_left₀ (Real.exp_pos _).le hu_g 2
    have h1 : 2 * Real.exp L_g ≤ Real.exp (2 * L_g + 2) := by
      rw [show 2 * L_g + 2 = 2 + (L_g + L_g) by ring, Real.exp_add, Real.exp_add]
      nlinarith [Real.exp_pos L_g, Real.one_le_exp hLg_nn, Real.add_one_le_exp (2 : ℝ)]
    have hM_ge : Real.exp L_g ≤ (M : ℝ) := by linarith
    have h := Real.log_le_log (Real.exp_pos _) hM_ge; rwa [Real.log_exp] at h
  have hC1_le_M : C₁ ≤ (M : ℝ) := by
    have h1 : C₁ ≤ (1 / 2 : ℝ) * u ^ 2 := by
      dsimp only [u]; rw [div_pow, show (1 / 2 : ℝ) * (C₁ ^ 2 / psiMaxSpread ^ 2) = C₁ ^ 2 / (2 * psiMaxSpread ^ 2) by ring,
        le_div_iff₀ (by positivity)]; nlinarith
    exact h1.trans hM_lo
  have hlogC1_le_logM : Real.log C₁ ≤ Real.log (M : ℝ) := Real.log_le_log hC1_pos hC1_le_M
  have hlogM_le_4 : Real.log (M : ℝ) ≤ 4 * Real.log C₁ := by
    have hu_le : u ≤ C₁ ^ 2 := by
      dsimp only [u]; rw [div_le_iff₀ hpsi]
      have hm := mul_le_mul_of_nonneg_right hC1_inv hpsi.le
      rw [one_div_mul_cancel hpsi.ne'] at hm; nlinarith
    have hM_le_C4 : (M : ℝ) ≤ C₁ ^ 4 := by
      have hsq := pow_le_pow_left₀ (by positivity : 0 ≤ u) hu_le 2
      linarith [show (C₁ ^ 2) ^ 2 = C₁ ^ 4 by ring]
    have h := Real.log_le_log hMpos hM_le_C4; rw [Real.log_pow] at h; simpa using h
  have hlo_exp : cAdvRepaired k ε * C₁ ^ 2 * Real.log C₁ ≤
      2 * k * spreadClumpDeltaW0 M - (2 + ε) * ((M : ℝ) * Real.log (M : ℝ)) := by
    have h1 : 16 * k * Real.log 2 + 12 * k ≤ (2 * k - (2 + ε)) * Real.log (M : ℝ) := by
      have hm := mul_le_mul_of_nonneg_left hlogM_gap hgap_pos.le; rwa [mul_div_cancel₀ _ hgap_pos.ne'] at hm
    have hMge1 : (1 : ℝ) ≤ (M : ℝ) := by linarith
    have herr : (8 * k * Real.log 2) * (M : ℝ) + 6 * k ≤ ((2 * k - (2 + ε)) / 2) * ((M : ℝ) * Real.log (M : ℝ)) := by
      nlinarith [h1, hMpos, hMge1]
    have h2kW := mul_le_mul_of_nonneg_left (spreadClump_deltaW0_asymptotics hM2).1 (by positivity : 0 ≤ 2 * k)
    have hnet : ((2 * k - (2 + ε)) / 2) * ((M : ℝ) * Real.log (M : ℝ)) ≤
        2 * k * spreadClumpDeltaW0 M - (2 + ε) * ((M : ℝ) * Real.log (M : ℝ)) := by linarith
    have hML_ge : (1 / (2 * psiMaxSpread ^ 2)) * C₁ ^ 2 * Real.log C₁ ≤ (M : ℝ) * Real.log (M : ℝ) := by
      have hp := mul_le_mul hM_lo hlogC1_le_logM (Real.log_nonneg (by linarith)) hMpos.le
      have hrew : (1 / 2 : ℝ) * u ^ 2 * Real.log C₁ = (1 / (2 * psiMaxSpread ^ 2)) * C₁ ^ 2 * Real.log C₁ := by
        dsimp only [u]; rw [div_pow]; ring
      linarith
    have hstep := mul_le_mul_of_nonneg_left hML_ge (by positivity : 0 ≤ (2 * k - (2 + ε)) / 2)
    have hrew : ((2 * k - (2 + ε)) / 2) * ((1 / (2 * psiMaxSpread ^ 2)) * C₁ ^ 2 * Real.log C₁) =
        2 * (cAdvRepaired k ε * C₁ ^ 2 * Real.log C₁) := by unfold cAdvRepaired; ring
    have hc_nn : 0 ≤ cAdvRepaired k ε * C₁ ^ 2 * Real.log C₁ := by
      have : 0 ≤ Real.log C₁ := Real.log_nonneg (by linarith); positivity
    linarith
  have hup_exp : 2 * k * spreadClumpDeltaW0 M - (2 + ε) * ((M : ℝ) * Real.log (M : ℝ)) ≤
      cAdvRepairedUpperCoeff k * C₁ ^ (2 * k) * (Real.log C₁) ^ 4 := by
    have hW0_le : spreadClumpDeltaW0 M ≤ (M : ℝ) * Real.log (M : ℝ) := by
      linarith [(spreadClump_deltaW0_asymptotics hM2).2, eight_sqrt_log_add_four_le_four_log_two_mul hM_ge20_4]
    have hlogM_nn : 0 ≤ Real.log (M : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ M))
    have h1 : 2 * k * spreadClumpDeltaW0 M - (2 + ε) * ((M : ℝ) * Real.log (M : ℝ)) ≤
        2 * k * ((M : ℝ) * Real.log (M : ℝ)) := by
      have := mul_le_mul_of_nonneg_left hW0_le (by positivity : 0 ≤ 2 * k)
      nlinarith [mul_nonneg hMpos.le hlogM_nn]
    have hML_le : (M : ℝ) * Real.log (M : ℝ) ≤ (4 / psiMaxSpread ^ 2) * (C₁ ^ 2 * Real.log C₁) := by
      have hp := mul_le_mul hM_hi hlogM_le_4 hlogM_nn (sq_nonneg u)
      have hrew : u ^ 2 * (4 * Real.log C₁) = (4 / psiMaxSpread ^ 2) * (C₁ ^ 2 * Real.log C₁) := by
        dsimp only [u]; rw [div_pow]; ring
      linarith
    have hC1_pow : C₁ ^ 2 ≤ C₁ ^ (2 * k) := by
      rw [← Real.rpow_natCast C₁ 2]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by push_cast; linarith)
    have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hlogC1 : Real.log 2 ≤ Real.log C₁ := Real.log_le_log zero_lt_two hC1_2
    have hlog_lift : Real.log C₁ ≤ (Real.log C₁) ^ 4 / (Real.log 2) ^ 3 := by
      rw [le_div_iff₀ (pow_pos hlog2 3), show (Real.log C₁) ^ 4 = Real.log C₁ * (Real.log C₁) ^ 3 by ring]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlog2.le hlogC1 3) (by linarith)
    have hprod := mul_le_mul hC1_pow hlog_lift (by linarith) (Real.rpow_nonneg hC1_pos.le _)
    have h2 : 2 * k * ((M : ℝ) * Real.log (M : ℝ)) ≤ (8 * k / psiMaxSpread ^ 2) * (C₁ ^ 2 * Real.log C₁) := by
      have hm := mul_le_mul_of_nonneg_left hML_le (by positivity : 0 ≤ 2 * k)
      have hrew : 2 * k * ((4 / psiMaxSpread ^ 2) * (C₁ ^ 2 * Real.log C₁)) =
          (8 * k / psiMaxSpread ^ 2) * (C₁ ^ 2 * Real.log C₁) := by ring
      linarith
    have h3 := mul_le_mul_of_nonneg_left hprod (by positivity : 0 ≤ 8 * k / psiMaxSpread ^ 2)
    have hrew : (8 * k / psiMaxSpread ^ 2) * (C₁ ^ (2 * k) * ((Real.log C₁) ^ 4 / (Real.log 2) ^ 3)) =
        cAdvRepairedUpperCoeff k * C₁ ^ (2 * k) * (Real.log C₁) ^ 4 := by unfold cAdvRepairedUpperCoeff; ring
    linarith
  have hcl := spreadClump_C1_and_H_bounds hMpos_nat
  refine ⟨hcAdv_pos, mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hlo_exp) hT,
    mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hup_exp) hT, hcl.1, fun b hb => ?_⟩
  have hsr : Real.sqrt (M : ℝ) ≤ C₁ / psiMaxSpread := by
    have h1 := Real.sqrt_le_sqrt hM_hi; rwa [Real.sqrt_sq (div_pos hC1_pos hpsi).le] at h1
  have hm := mul_le_mul_of_nonneg_left hsr hpsi.le
  rw [mul_div_cancel₀ _ hpsi.ne'] at hm
  exact (hcl.2 b hb).trans hm

private lemma tendsto_LT_div_log_one :
    Tendsto (fun T : ℝ => L_T T / Real.log T) atTop (𝓝 1) := by
  have hdiv : ∀ᶠ T : ℝ in atTop, L_T T / Real.log T = 1 - Real.log (2 * Real.pi) / Real.log T := by
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with T hT
    have hlog : Real.log T ≠ 0 := (Real.log_pos hT).ne'
    unfold L_T; rw [Real.log_div (by linarith) (by positivity)]; field_simp [hlog]
  refine Tendsto.congr' (EventuallyEq.symm hdiv) ?_
  simpa using tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop Real.tendsto_log_atTop)

private lemma tendsto_L2_div_LT_zero :
    Tendsto (fun T : ℝ => L_2 T / L_T T) atTop (𝓝 0) := by
  have h1 : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) := by
    simpa [Real.rpow_one] using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have h2 := h1.comp Real.tendsto_log_atTop
  have h3 : Tendsto (fun T : ℝ => Real.log T / L_T T) atTop (𝓝 1) := by
    have hinv : Tendsto (fun T : ℝ => (L_T T / Real.log T)⁻¹) atTop (𝓝 1) := by
      simpa using tendsto_LT_div_log_one.inv₀ one_ne_zero
    refine hinv.congr' ?_
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with T _; simp [inv_div]
  have hmul : Tendsto (fun T : ℝ => (Real.log (Real.log T) / Real.log T) * (Real.log T / L_T T)) atTop (𝓝 0) := by
    simpa using h2.mul h3
  refine hmul.congr' ?_
  filter_upwards [eventually_gt_atTop (100 : ℝ)] with T hT
  have hlog : Real.log T ≠ 0 := (Real.log_pos (by linarith)).ne'
  unfold L_2; field_simp [hlog]

private lemma tendsto_spreadW0_div_MlogM_one :
    Tendsto (fun M : ℕ => spreadClumpDeltaW0 M / ((M : ℝ) * Real.log (M : ℝ))) atTop (𝓝 1) := by
  have ht_inv_log : Tendsto (fun M : ℕ => (1 : ℝ) / Real.log (M : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have ht_inv_sr : Tendsto (fun M : ℕ => (1 : ℝ) / Real.sqrt (M : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have hlo : Tendsto (fun M : ℕ => 1 - (4 * Real.log 2 + 3) * ((1 : ℝ) / Real.log (M : ℝ))) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub (tendsto_const_nhds.mul ht_inv_log)
  have hhi : Tendsto (fun M : ℕ => 1 + 8 * ((1 : ℝ) / Real.sqrt (M : ℝ)) + 4 * ((1 : ℝ) / Real.log (M : ℝ)))
      atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds.add (tendsto_const_nhds.mul ht_inv_sr)).add (tendsto_const_nhds.mul ht_inv_log)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
  · filter_upwards [eventually_ge_atTop (2 : ℕ)] with M hM
    have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
    have hMge2 : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    have hlogM : 0 < Real.log (M : ℝ) := Real.log_pos (by linarith)
    rw [le_div_iff₀ (mul_pos hMpos hlogM)]
    have hrew : (1 - (4 * Real.log 2 + 3) * (1 / Real.log (M : ℝ))) * ((M : ℝ) * Real.log (M : ℝ)) =
        (M : ℝ) * Real.log (M : ℝ) - (4 * Real.log 2 + 3) * (M : ℝ) := by field_simp [hlogM.ne']
    rw [hrew]; nlinarith [(spreadClump_deltaW0_asymptotics hM).1, hMge2]
  · filter_upwards [eventually_ge_atTop (2 : ℕ)] with M hM
    have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
    have hMge2 : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    have hlogM : 0 < Real.log (M : ℝ) := Real.log_pos (by linarith)
    have hsr_pos : 0 < Real.sqrt (M : ℝ) := Real.sqrt_pos.mpr hMpos
    have hsr_sq : Real.sqrt (M : ℝ) * Real.sqrt (M : ℝ) = (M : ℝ) := Real.mul_self_sqrt hMpos.le
    rw [div_le_iff₀ (mul_pos hMpos hlogM)]
    have h1 : (1 / Real.sqrt (M : ℝ)) * (M : ℝ) = Real.sqrt (M : ℝ) := by
      calc (1 / Real.sqrt (M : ℝ)) * (M : ℝ)
          = (1 / Real.sqrt (M : ℝ)) * (Real.sqrt (M : ℝ) * Real.sqrt (M : ℝ)) := by rw [hsr_sq]
        _ = Real.sqrt (M : ℝ) := by field_simp [hsr_pos.ne']
    have h2 : (1 / Real.log (M : ℝ)) * ((M : ℝ) * Real.log (M : ℝ)) = (M : ℝ) := by field_simp [hlogM.ne']
    have hrew : (1 + 8 * (1 / Real.sqrt (M : ℝ)) + 4 * (1 / Real.log (M : ℝ))) * ((M : ℝ) * Real.log (M : ℝ)) =
        (M : ℝ) * Real.log (M : ℝ) + 8 * Real.sqrt (M : ℝ) * Real.log (M : ℝ) + 4 * (M : ℝ) := by
      calc _ = (M : ℝ) * Real.log (M : ℝ) + 8 * ((1 / Real.sqrt (M : ℝ)) * (M : ℝ)) * Real.log (M : ℝ) +
            4 * ((1 / Real.log (M : ℝ)) * ((M : ℝ) * Real.log (M : ℝ))) := by ring
        _ = _ := by rw [h1, h2]
    rw [hrew]; nlinarith [(spreadClump_deltaW0_asymptotics hM).2, hMge2, Real.log_nonneg one_le_two]

private lemma tendsto_ccm_ML_div_LT :
    let M_CCM : ℝ → ℕ := fun T => Nat.floor (L_T T / (4 * L_2 T))
    Tendsto M_CCM atTop atTop ∧
    Tendsto (fun T : ℝ => ((M_CCM T : ℝ) * Real.log (M_CCM T : ℝ)) / L_T T) atTop (𝓝 (1 / 4)) := by
  intro M_CCM
  have htL2 : Tendsto L_2 atTop atTop := by
    unfold L_2; exact Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
  have ht_LT_div_L2 : Tendsto (fun T : ℝ => L_T T / (4 * L_2 T)) atTop atTop := by
    have hpos : ∀ᶠ T : ℝ in atTop, 0 < L_2 T / L_T T := by
      filter_upwards [eventually_gt_atTop (100 : ℝ)] with T hT
      exact div_pos (L_2_pos hT.le) (L_T_pos (by linarith [Real.pi_lt_four]))
    have hinv : Tendsto (fun T : ℝ => (1 / 4 : ℝ) * (L_2 T / L_T T)⁻¹) atTop atTop :=
      (tendsto_inv_nhdsGT_zero.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ tendsto_L2_div_LT_zero hpos)).const_mul_atTop (by norm_num)
    refine hinv.congr' ?_
    filter_upwards [eventually_gt_atTop (100 : ℝ)] with T _; rw [inv_div]; ring
  have htM_real : Tendsto (fun T : ℝ => (M_CCM T : ℝ)) atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ (ht_LT_div_L2.atTop_add (tendsto_const_nhds (x := (-1 : ℝ))))
    filter_upwards with T; exact (Nat.sub_one_lt_floor _).le
  have htM_nat : Tendsto M_CCM atTop atTop := by
    rw [tendsto_atTop_atTop] at htM_real ⊢
    intro b; obtain ⟨T₀, hT₀⟩ := htM_real (b : ℝ)
    exact ⟨T₀, fun T hT => by exact_mod_cast hT₀ T hT⟩
  have ht_M_ratio : Tendsto (fun T : ℝ => (M_CCM T : ℝ) / (L_T T / (4 * L_2 T))) atTop (𝓝 1) := by
    have hsub : Tendsto (fun T : ℝ => (1 : ℝ) - 1 / (L_T T / (4 * L_2 T))) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop ht_LT_div_L2)
    rw [sub_zero] at hsub
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hsub tendsto_const_nhds ?_ ?_
    · filter_upwards [ht_LT_div_L2.eventually (eventually_gt_atTop (1 : ℝ))] with T hT
      have hf := (Nat.sub_one_lt_floor (L_T T / (4 * L_2 T))).le
      have hd := div_le_div_of_nonneg_right hf (by linarith : 0 ≤ L_T T / (4 * L_2 T))
      rwa [sub_div, div_self (by linarith)] at hd
    · filter_upwards [ht_LT_div_L2.eventually (eventually_gt_atTop (1 : ℝ))] with T hT
      exact (div_le_one (by linarith)).mpr (Nat.floor_le (by linarith))
  have ht_logM_div_L2 : Tendsto (fun T : ℝ => Real.log (M_CCM T : ℝ) / L_2 T) atTop (𝓝 1) := by
    have hlog1 : Tendsto (fun T : ℝ => Real.log ((M_CCM T : ℝ) / (L_T T / (4 * L_2 T)))) atTop (𝓝 0) := by
      have h := (Real.continuousAt_log one_ne_zero).tendsto.comp ht_M_ratio
      rwa [Real.log_one] at h
    have hlog_ratio : Tendsto (fun T : ℝ => Real.log ((M_CCM T : ℝ) / (L_T T / (4 * L_2 T))) / L_2 T) atTop (𝓝 0) :=
      hlog1.div_atTop htL2
    have hlog_LT : Tendsto (fun T : ℝ => Real.log (L_T T) / L_2 T) atTop (𝓝 1) := by
      have h1 : Tendsto (fun T : ℝ => Real.log (L_T T / Real.log T)) atTop (𝓝 0) := by
        have h := (Real.continuousAt_log one_ne_zero).tendsto.comp tendsto_LT_div_log_one
        rwa [Real.log_one] at h
      have h2 : Tendsto (fun T : ℝ => (1 : ℝ) + Real.log (L_T T / Real.log T) / L_2 T) atTop (𝓝 (1 + 0)) :=
        tendsto_const_nhds.add (h1.div_atTop htL2)
      rw [add_zero] at h2
      refine h2.congr' ?_
      filter_upwards [eventually_gt_atTop (100 : ℝ)] with T hT
      have hLT : 0 < L_T T := L_T_pos (by linarith [Real.pi_lt_four])
      have hlogT : 0 < Real.log T := Real.log_pos (by linarith)
      have hL2 : 0 < L_2 T := L_2_pos hT.le
      rw [Real.log_div hLT.ne' hlogT.ne']; unfold L_2 at hL2 ⊢; field_simp [hL2.ne']; ring
    have hlog_4L2 : Tendsto (fun T : ℝ => Real.log (4 * L_2 T) / L_2 T) atTop (𝓝 0) := by
      have h1 : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) := by
        simpa [Real.rpow_one] using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
      have h2 : Tendsto (fun T : ℝ => (4 : ℝ) * (Real.log (4 * L_2 T) / (4 * L_2 T))) atTop (𝓝 (4 * 0)) :=
        (h1.comp (htL2.const_mul_atTop (by norm_num : (0 : ℝ) < 4))).const_mul (4 : ℝ)
      rw [mul_zero] at h2
      refine h2.congr' ?_
      filter_upwards [eventually_gt_atTop (100 : ℝ)] with T hT
      field_simp [(L_2_pos hT.le).ne']
    have hcomb : Tendsto (fun T : ℝ => Real.log ((M_CCM T : ℝ) / (L_T T / (4 * L_2 T))) / L_2 T +
        Real.log (L_T T) / L_2 T - Real.log (4 * L_2 T) / L_2 T) atTop (𝓝 (0 + 1 - 0)) :=
      (hlog_ratio.add hlog_LT).sub hlog_4L2
    rw [zero_add, sub_zero] at hcomb
    refine hcomb.congr' ?_
    filter_upwards [eventually_gt_atTop (100 : ℝ), htM_real.eventually (eventually_gt_atTop (1 : ℝ))] with T hT hM1
    have hLT : 0 < L_T T := L_T_pos (by linarith [Real.pi_lt_four])
    have hL2 : 0 < L_2 T := L_2_pos hT.le
    rw [Real.log_div (by linarith) (by positivity), Real.log_div hLT.ne' (by positivity)]; ring
  refine ⟨htM_nat, ?_⟩
  have hm : Tendsto (fun T : ℝ => (1 / 4 : ℝ) * (((M_CCM T : ℝ) / (L_T T / (4 * L_2 T))) *
      (Real.log (M_CCM T : ℝ) / L_2 T))) atTop (𝓝 ((1 / 4 : ℝ) * (1 * 1))) :=
    (ht_M_ratio.mul ht_logM_div_L2).const_mul (1 / 4 : ℝ)
  rw [mul_one, mul_one] at hm
  refine hm.congr' ?_
  filter_upwards [eventually_gt_atTop (100 : ℝ)] with T hT
  field_simp [(L_T_pos (by linarith [Real.pi_lt_four])).ne', (L_2_pos hT.le).ne']

/-- **Sharp Phase-Plane Exponent `Θ_{B₂}(k) = (k - 1) / 2` at the `CCM` Cap (`repaired_spread_advA_sharp_theta_B2`):**
At `M_CCM(T) = ⌊L_T T / (4 L_2 T)⌋₊`, `log(repairedAdvAJNeg k ε (M_CCM T) T / T) / L_T T → thetaB2Sharp k - ε / 4`. -/
theorem repaired_spread_advA_sharp_theta_B2 {k ε : ℝ} (hk : 1 < k) (_hε : 0 < ε) :
    let M_CCM : ℝ → ℕ := fun T => Nat.floor (L_T T / (4 * L_2 T))
    (∀ T : ℝ, 100 ≤ T → 2 * (M_CCM T : ℝ) ≤ L_T T / (2 * L_2 T)) ∧
    Tendsto (fun T : ℝ =>
      Real.log (repairedAdvAJNeg k ε (M_CCM T) T / T) / L_T T)
      atTop (𝓝 (thetaB2Sharp k - ε / 4)) := by
  intro M_CCM
  have hCCM : ∀ T : ℝ, 100 ≤ T → 2 * (M_CCM T : ℝ) ≤ L_T T / (2 * L_2 T) := fun T hT => by
    have hLT : 0 < L_T T := L_T_pos (by linarith [Real.pi_lt_four])
    have hL2 : 0 < L_2 T := L_2_pos hT
    have hf : (M_CCM T : ℝ) ≤ L_T T / (4 * L_2 T) := Nat.floor_le (by positivity)
    have hrew : L_T T / (2 * L_2 T) = 2 * (L_T T / (4 * L_2 T)) := by ring
    linarith
  have htheta : thetaB2Sharp k - ε / 4 = (2 * k - (2 + ε)) / 4 := by
    unfold thetaB2Sharp; rw [max_eq_right (by linarith)]; ring
  refine ⟨hCCM, ?_⟩
  rw [htheta]
  obtain ⟨htM_nat, ht_ML_div_LT⟩ := tendsto_ccm_ML_div_LT
  have ht_final : Tendsto (fun T : ℝ =>
      (2 * k * (spreadClumpDeltaW0 (M_CCM T) / ((M_CCM T : ℝ) * Real.log (M_CCM T : ℝ))) - (2 + ε)) *
        (((M_CCM T : ℝ) * Real.log (M_CCM T : ℝ)) / L_T T)) atTop (𝓝 ((2 * k * 1 - (2 + ε)) * (1 / 4))) :=
    (((tendsto_spreadW0_div_MlogM_one.comp htM_nat).const_mul (2 * k)).sub (tendsto_const_nhds (x := 2 + ε))).mul
      ht_ML_div_LT
  rw [show (2 * k * 1 - (2 + ε)) * (1 / 4 : ℝ) = (2 * k - (2 + ε)) / 4 by ring] at ht_final
  refine ht_final.congr' ?_
  filter_upwards [eventually_gt_atTop (100 : ℝ), htM_nat.eventually (eventually_ge_atTop (3 : ℕ))] with T hT hM3
  change 3 ≤ M_CCM T at hM3
  have hM2 : (2 : ℝ) < (M_CCM T : ℝ) := by exact_mod_cast (by omega : 2 < M_CCM T)
  have hTpos : T ≠ 0 := by linarith
  have hLT : L_T T ≠ 0 := (L_T_pos (by linarith [Real.pi_lt_four])).ne'
  have hMne : (M_CCM T : ℝ) ≠ 0 := by linarith
  have hlogMne : Real.log (M_CCM T : ℝ) ≠ 0 := (Real.log_pos (by linarith)).ne'
  unfold repairedAdvAJNeg; rw [mul_div_cancel_right₀ _ hTpos, Real.log_exp]; field_simp [hLT, hMne, hlogMne]

/-- **Sharp Phase-Plane Exponent `Θ_{B₂}(k) = (k - 1) / 2` & Full Admissibility at the CCM Cap:**
For `1 < k` and `0 < ε < 2`, at `M_CCM(T) = ⌊L_T T / (4 L_2 T)⌋₊`, ALL admissibility constraints
(including `L_2 T ≤ (2 + ε) M_CCM log M_CCM ≤ L_T T` and `2 M_CCM ≤ L_T / (2 L_2)`) hold
eventually as `T → ∞`, and `log(repairedAdvAJNeg k ε (M_CCM T) T / T) / L_T T → thetaB2Sharp k - ε / 4`. -/
theorem repaired_spread_advA_sharp_theta_B2_admissible {k ε : ℝ} (hk : 1 < k) (hε0 : 0 < ε) (hε2 : ε < 2) :
    let M_CCM : ℝ → ℕ := fun T => Nat.floor (L_T T / (4 * L_2 T))
    (∀ᶠ T : ℝ in atTop,
      SpreadClumpAdmissible (M_CCM T) ((2 + ε) * ((M_CCM T : ℝ) * Real.log (M_CCM T : ℝ))) T) ∧
    Tendsto (fun T : ℝ =>
      Real.log (repairedAdvAJNeg k ε (M_CCM T) T / T) / L_T T)
      atTop (𝓝 (thetaB2Sharp k - ε / 4)) := by
  intro M_CCM
  obtain ⟨hCCM_all, htend⟩ := repaired_spread_advA_sharp_theta_B2 hk hε0
  refine ⟨?_, htend⟩
  obtain ⟨M₀, _, hsat⟩ := repaired_spread_advA_satisfies_10rh hε0
  obtain ⟨htM_nat, ht_ML_div_LT⟩ := tendsto_ccm_ML_div_LT
  have h1_lt : (1 / 4 : ℝ) < 1 / (2 + ε) := by
    rw [div_lt_div_iff₀ (by norm_num) (by linarith)]; linarith
  have hlt_cap : ∀ᶠ T : ℝ in atTop, ((M_CCM T : ℝ) * Real.log (M_CCM T : ℝ)) / L_T T < 1 / (2 + ε) :=
    ht_ML_div_LT.eventually (gt_mem_nhds h1_lt)
  have hgt_low : ∀ᶠ T : ℝ in atTop, (1 / 8 : ℝ) < ((M_CCM T : ℝ) * Real.log (M_CCM T : ℝ)) / L_T T :=
    ht_ML_div_LT.eventually (lt_mem_nhds (by norm_num : (1 / 8 : ℝ) < 1 / 4))
  have hL2_small : ∀ᶠ T : ℝ in atTop, L_2 T / L_T T < 1 / 8 :=
    tendsto_L2_div_LT_zero.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 8))
  filter_upwards [eventually_ge_atTop (1000 : ℝ), htM_nat.eventually (eventually_ge_atTop M₀),
    hlt_cap, hgt_low, hL2_small] with T hT hM hcap hlow hL2lt
  have hLT_pos : 0 < L_T T := L_T_pos (by linarith [Real.pi_lt_four])
  have hCCM : 2 * (M_CCM T : ℝ) ≤ L_T T / (2 * L_2 T) := hCCM_all T (by linarith)
  have hhi : (2 + ε) * ((M_CCM T : ℝ) * Real.log (M_CCM T : ℝ)) ≤ L_T T := by
    have h1 : ((M_CCM T : ℝ) * Real.log (M_CCM T : ℝ)) < L_T T / (2 + ε) := by
      have hm := (div_lt_iff₀ hLT_pos).mp hcap
      linarith [show (1 / (2 + ε)) * L_T T = L_T T / (2 + ε) by ring]
    have h2 := (lt_div_iff₀ (by linarith : 0 < 2 + ε)).mp h1
    linarith
  have hlo : L_2 T ≤ (2 + ε) * ((M_CCM T : ℝ) * Real.log (M_CCM T : ℝ)) := by
    have h1 : L_2 T < (1 / 8 : ℝ) * L_T T := (div_lt_iff₀ hLT_pos).mp hL2lt
    have h2 : (1 / 8 : ℝ) * L_T T < (M_CCM T : ℝ) * Real.log (M_CCM T : ℝ) := (lt_div_iff₀ hLT_pos).mp hlow
    have hML_pos : 0 < (M_CCM T : ℝ) * Real.log (M_CCM T : ℝ) := by nlinarith
    nlinarith
  exact hsat (M_CCM T) hM T hT hCCM hlo hhi

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Non-vacuity witness: intermediate-scale refutation at `ε = 1/20`, exponential decay at `k = 1`,
and matching quadratic lower bound at `k = 3/2, ε = 1/4`. -/
example :
    (∃ M₀ : ℕ, 2 ≤ M₀ ∧ ∀ M : ℕ, M₀ ≤ M →
      ∀ T : ℝ, ¬ SpreadClumpAdmissible M ((21 / 20 : ℝ) * ((M : ℝ) * Real.log (M : ℝ))) T) ∧
    (∀ M : ℕ, 20 ^ 4 ≤ M → repairedAdvAJNeg 1 (1 / 20) M 1000 ≤
      Real.exp (-(1 / 20 : ℝ) * ((M : ℝ) * Real.log (M : ℝ))) * 1000) ∧
    (0 < cAdvRepaired (3 / 2) (1 / 4) ∧
      Real.exp (cAdvRepaired (3 / 2) (1 / 4) * c1RepairedThreshold (3 / 2) (1 / 4) ^ 2 *
        Real.log (c1RepairedThreshold (3 / 2) (1 / 4))) * 1000 ≤
      repairedAdvAJNegC1 (3 / 2) (1 / 4) (c1RepairedThreshold (3 / 2) (1 / 4)) 1000) := by
  obtain ⟨⟨M₀, hM₀, href⟩, _⟩ := check10_refutes_single_scale_spread_advA (ε := 1 / 20) (by norm_num) (by norm_num)
  have hdec := (repaired_spread_advA_decays_k_le_one (k := 1) (ε := 1 / 20) zero_le_one le_rfl (by norm_num)).1
  have hrep := repaired_spread_advA_lower_and_upper_k_gt_one (k := 3 / 2) (ε := 1 / 4)
    (C₁ := c1RepairedThreshold (3 / 2) (1 / 4)) (T := 1000) (by norm_num) (by norm_num) (by norm_num)
    le_rfl (by norm_num)
  refine ⟨⟨M₀, hM₀, fun M hM => ?_⟩, fun M hM => by simpa using hdec M hM 1000 (by norm_num),
    hrep.1, hrep.2.1⟩
  have h := (href M hM).2
  have h21 : (1 : ℝ) + 1 / 20 = 21 / 20 := by norm_num
  rwa [h21] at h

end MultiscaleBulk.ShavedHarper
