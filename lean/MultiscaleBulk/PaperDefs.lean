/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import MultiscaleBulk.Bulk.Defs
import HardGapBarrier1.T1_Defs
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic

/-!
# Proof-Free Core Definitions (`MultiscaleBulk.PaperDefs`)

Minimal, human-auditable definitions shared by the three proof-free comparator specifications
(`StatementOptB2`, `StatementShavedHarper`, `StatementWalls`), their matching zero-`sorry`
solutions, and `Headline.lean`. Every symbol is defined directly from Mathlib primitives and
`MultiscaleBulk.Bulk.Defs` (which wires `L_T`, `L_2`, `L_3`, `L_4`, `alpha0`, `b_max`,
`unfoldedGap`, `IsSimpleZero`, `logC1`, `C1`, `H_shift`, `B_2`, `B_L`, `B_W`, `B_Whit`,
`J_neg_subset`, `M_hor_subset`, and `M_hor_total` directly to Mathlib's `riemannZeta`,
`deriv riemannZeta`, and `Zeta23.zerosIn_finite` / `Zeta23.zeroMult`).
-/

set_option autoImplicit false

open scoped BigOperators Classical Real NNReal ENNReal Topology
open Complex Real Finset MeasureTheory Set Filter
open MultiscaleBulk.Bulk
open HardGapBarrier1 (w_lambda)
open MicroWindow.SeamC (primeSet)

namespace MultiscaleBulk.PaperDefs

noncomputable section

/-! ## 1. Peeled Bulk `B_2^{(r)}`, `B_{2q}` & Sharp `Θ_{B₂}` -/

/-- Peeled local repulsion bulk `B_2^{(r)}(C₀)`: simple nontrivial zeros `ρ₀` for which removing
a finite neighbor set `N` of total multiplicity `∑_{ρ ∈ N} m_ρ ≤ r` reduces the outer repulsion
log-sum below `log C₀`. -/
def B_2_peeled (T : ℝ) (r : ℕ) (C₀ : ℝ) : Set ℂ :=
  {ρ₀ | IsSimpleZero ρ₀ ∧
    ∃ N : Finset Zeta23.zetaZeroConfig.carrier,
      (∑ ρ ∈ N, Zeta23.zeroMult (ρ : ℂ)) ≤ r ∧
      (∑' ρ : Zeta23.zetaZeroConfig.carrier,
        if (ρ : ℂ) = ρ₀ ∨ ρ ∈ N then (0 : ℝ)
        else (Zeta23.zeroMult (ρ : ℂ) : ℝ) *
          Real.log (1 + (alpha0 T) ^ 2 / (ρ₀.im - (ρ : ℂ).im) ^ 2)) ≤ Real.log C₀}

/-- General `2q`-moment bulk `B_{2q}(C₀)` (`q ∈ (1/2, 1]`): simple nontrivial zeros `ρ₀` with
`∑_{ρ ≠ ρ₀} m_ρ |u(ρ₀, ρ)|^{-2q} ≤ C₀`. -/
def B_2q (T q C₀ : ℝ) : Set ℂ :=
  {ρ₀ | IsSimpleZero ρ₀ ∧
    Summable (fun ρ : Zeta23.zetaZeroConfig.carrier =>
      if (ρ : ℂ) = ρ₀ then (0 : ℝ)
      else (Zeta23.zeroMult (ρ : ℂ) : ℝ) * |unfoldedGap T ρ₀.im (ρ : ℂ).im| ^ (-(2 * q))) ∧
    (∑' ρ : Zeta23.zetaZeroConfig.carrier,
      if (ρ : ℂ) = ρ₀ then (0 : ℝ)
      else (Zeta23.zeroMult (ρ : ℂ) : ℝ) * |unfoldedGap T ρ₀.im (ρ : ℂ).im| ^ (-(2 * q))) ≤ C₀}

/-- Sharp `B_2(C₀)` phase-plane transition exponent `Θ_{B₂}(k) = max(0, (k - 1) / 2)`. -/
def thetaB2Sharp (k : ℝ) : ℝ :=
  max (0 : ℝ) ((k - 1) / 2)

/-! ## 2. Shaved `(log C₁)^4` Harper, `${}_2F_1` Weight & `L^1`-Variance Integral -/

/-- Threshold `exp(102)` for the shaved unweighted-partition Harper growing-`C₁(T)` ceiling. -/
def shC1Threshold : ℝ := Real.exp 102

/-- Growing `C₁(T)` ceiling `c_cap * L_3(T)^{1/(2k)} * L_4(T)^{-2/k}` under shaved Harper. -/
def shavedC1Grow (k c_cap T : ℝ) : ℝ :=
  c_cap * (L_3 T) ^ (1 / (2 * k)) * (L_4 T) ^ (-(2 / k))

/-- Gauss hypergeometric series `${}_2F_1(1, a; a + 1; q) = ∑_{n ≥ 0} (a / (a + n)) q^n`. -/
def hypgeom2F1_1 (a q : ℝ) : ℝ :=
  ∑' n : ℕ, (a / (a + (n : ℝ))) * q ^ n

/-- Finite `L^1`-variance excess integral `I(λ) = ∫_0^1 ((w_λ(u)² - 1) / u) du`. -/
def I_var (lam : ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..1, (w_lambda lam u ^ 2 - 1) / u

/-! ## 3. Spread-Clump Sharpness Configuration -/

/-- Spread-clump shift profile
`ψ(c) = (2 log(1 + c²/4) - log(1 + c²)) / c + 2 (arctan(2/c) - arctan(1/c))`. -/
def psiSpread (c : ℝ) : ℝ :=
  (2 * Real.log (1 + c ^ 2 / 4) - Real.log (1 + c ^ 2)) / c
    + 2 * (Real.arctan (2 / c) - Real.arctan (1 / c))

/-- Unique global maximizer `c_* = 2 √2` of `ψ(c)`. -/
def cStarSpread : ℝ := 2 * Real.sqrt 2

/-- Maximum spread-clump slope `ψ_max = ψ(2 √2)`. -/
def psiMaxSpread : ℝ := psiSpread cStarSpread

/-- Relocated unfolded positions `√M (1 + (j + 1) / M)` in the `M`-point spread-clump configuration. -/
def spreadNewPos (M j : ℕ) : ℝ :=
  Real.sqrt (M : ℝ) * (1 + ((j + 1 : ℕ) : ℝ) / (M : ℝ))

/-- Original unfolded positions `√M + (j + 1)` before relocation. -/
def spreadOldPos (M j : ℕ) : ℝ :=
  Real.sqrt (M : ℝ) + ((j + 1 : ℕ) : ℝ)

/-- Local repulsion product `C_*(1)` of the `M`-point spread-clump configuration. -/
def spreadClumpC1 (M : ℕ) : ℝ :=
  ∏ j ∈ Finset.range M, (1 + 1 / (spreadNewPos M j) ^ 2) ^ 2

/-- Shifted Hadamard contribution `H_cl(b)` of the `M`-point spread-clump configuration. -/
def spreadClumpH (M : ℕ) (b : ℝ) : ℝ :=
  ∑ j ∈ Finset.range M, Real.log (1 + b ^ 2 / (spreadNewPos M j) ^ 2)

/-- Potential drop `ΔW(0)` at the center of the `M`-point spread-clump configuration. -/
def spreadClumpDeltaW0 (M : ℕ) : ℝ :=
  ∑ j ∈ Finset.range M, Real.log ((1 + (spreadOldPos M j) ^ 2) / (1 + (spreadNewPos M j) ^ 2))

/-- Shifted symmetric `2M`-point spread-clump Hadamard log-amplitude at horizontal shift `b ≥ 0`. -/
def spreadClumpDeltaW (M : ℕ) (b : ℝ) : ℝ :=
  ∑ j ∈ Finset.range M,
    Real.log (((1 + b) ^ 2 + (spreadOldPos M j) ^ 2) / ((1 + b) ^ 2 + (spreadNewPos M j) ^ 2))

/-- Minimal RH-consistency admissibility predicate for the spread-clump configuration of block
size `M` and tail penalty `p = exp(-log_inv_p)` at height `T`:
1. `C_*(1) ≤ e` (`B_2(e)` local repulsion);
2. `∀ b > 0, H_cl(b) / b ≤ ψ_max √M` (uniform linear shift slope);
3. `2 M ≤ L_T / (2 L_2)` (Carneiro–Chandee–Milinovich short-interval count cap);
4. `L_2 ≤ log_inv_p ≤ L_T` (nontrivial rare-event density scale);
5. `ΔW_M(0) ≤ L_T / 4` (sub-ceiling `B_2` amplitude);
6. `2 ΔW_M(√M) ≤ log_inv_p` (intermediate-scale tail consistency at `b_* = √M`). -/
def SpreadClumpAdmissible (M : ℕ) (log_inv_p T : ℝ) : Prop :=
  spreadClumpC1 M ≤ Real.exp 1 ∧
  (∀ b : ℝ, 0 < b → spreadClumpH M b / b ≤ psiMaxSpread * Real.sqrt (M : ℝ)) ∧
  2 * (M : ℝ) ≤ L_T T / (2 * L_2 T) ∧
  (L_2 T ≤ log_inv_p ∧ log_inv_p ≤ L_T T) ∧
  spreadClumpDeltaW0 M ≤ L_T T / 4 ∧
  2 * spreadClumpDeltaW M (Real.sqrt (M : ℝ)) ≤ log_inv_p

/-- Discrete moment observable of the spread-clump model at block size `M` with penalty
`p = exp(-(2 + ε) M log M)`. -/
def spreadClumpJNeg (k ε : ℝ) (M : ℕ) (T : ℝ) : ℝ :=
  Real.exp (2 * k * spreadClumpDeltaW0 M - (2 + ε) * ((M : ℝ) * Real.log (M : ℝ))) * T

/-- Spread-clump block size `M(C₁) = ⌊(C₁ / ψ_max)²⌋` matching `B_L(e, C₁)`. -/
def spreadClumpM (C₁ : ℝ) : ℕ :=
  Nat.floor ((C₁ / psiMaxSpread) ^ 2)

/-- Spread-clump observable parameterized by `C₁`. -/
def spreadClumpJNegC1 (k ε C₁ T : ℝ) : ℝ :=
  spreadClumpJNeg k ε (spreadClumpM C₁) T

/-- Lower exponential coefficient `c_clump(k, ε) = (2k - (2 + ε)) / (8 ψ_max²)`. -/
def cSpreadClump (k ε : ℝ) : ℝ :=
  (2 * k - (2 + ε)) / (8 * psiMaxSpread ^ 2)

/-- Explicit asymptotic threshold `c1SpreadClumpThreshold k ε ≥ 2` for `spreadClumpM C₁`. -/
def c1SpreadClumpThreshold (k ε : ℝ) : ℝ :=
  let gap : ℝ := 2 * k - (2 + ε)
  max 2 (max (psiMaxSpread * Real.exp 21)
    (max (psiMaxSpread * (30 : ℝ) ^ 2)
      (max (2 * psiMaxSpread ^ 2)
        (max (1 / psiMaxSpread) (psiMaxSpread * Real.exp ((16 * k * Real.log 2 + 12 * k) / gap + 1))))))

/-! ## 4. Isolated Close-Pair Configuration `Z_pair` & `β`-Repulsion Hölder Gap -/

/-- Close-pair normalized separation `Δ(d, T) = (L_T T)^{-d}`. -/
def closePairDelta (d T : ℝ) : ℝ :=
  (L_T T) ^ (-d)

/-- Close-pair fraction `p(a, T) = (L_T T)^{-a}`. -/
def closePairFrac (a T : ℝ) : ℝ :=
  (L_T T) ^ (-a)

/-- Planted isolated close-pair count `K_pair(a, T) = ⌊(1 / (4π)) T (L_T T)^{1 - a}⌋₊` in `(T, 2T]`. -/
def closePairCount (a T : ℝ) : ℕ :=
  Nat.floor ((1 / (4 * Real.pi)) * T * (L_T T) ^ (1 - a))

/-- Nearest-partner Hadamard repulsion factor `C_pair(Δ) = 1 + 1 / Δ²` of a close pair. -/
def closePairLocalC1 (d T : ℝ) : ℝ :=
  1 + 1 / (closePairDelta d T) ^ 2

/-- Finite-sum `J_{-1}` observable of the isolated close-pair model `Z_pair`. -/
def closePairJNeg (a d T : ℝ) : ℝ :=
  ∑ _j ∈ Finset.range (2 * closePairCount a T),
    (alpha0 T) ^ 2 * closePairLocalC1 d T * L_T T

/-- Finite-sum `J_{-1/2}` observable of `Z_pair` (for the critical `k = 1/2` cap). -/
def closePairJHalf (a d T : ℝ) : ℝ :=
  ∑ _j ∈ Finset.range (2 * closePairCount a T),
    alpha0 T * Real.sqrt (closePairLocalC1 d T) * (L_T T) ^ (1 / 4 : ℝ)

/-- Universal lower constant `c_pair = π / 2 > 0` in `c_pair * T * (L_T T)^{2d - a} ≤ closePairJNeg a d T`. -/
def cPairWall : ℝ := Real.pi / 2

/-- Minimal non-redundant admissibility predicate for the isolated close-pair configuration
`Z_pair(a, d)` at height `T`:
1. `1 ≤ K_pair ≤ T / (4π)` (non-empty planted pair count within Montgomery density);
2. `0 < Δ < 1` (sub-mean pair spacing);
3. `0 < p ≤ L_T⁻¹` (sub-reciprocal pair fraction);
4. `J_{-1/2}^{pair} ≤ 2 T L_T^{1/4}` (critical `k = 1/2` moment consistency);
5. `2 log(1/Δ) ≤ L_T / 4` (sub-ceiling logarithmic drop). -/
def ClosePairAdmissible (a d T : ℝ) : Prop :=
  1 ≤ closePairCount a T ∧
  (closePairCount a T : ℝ) ≤ T / (4 * Real.pi) ∧
  (0 < closePairDelta d T ∧ closePairDelta d T < 1) ∧
  (0 < closePairFrac a T ∧ closePairFrac a T ≤ (L_T T)⁻¹) ∧
  closePairJHalf a d T ≤ 2 * T * (L_T T) ^ (1 / 4 : ℝ) ∧
  2 * Real.log (1 / closePairDelta d T) ≤ L_T T / 4

/-- Dyadic pair-shell Hölder net exponent `(p - 1) - d (β - 2 - β / p)`. -/
def pairHolderNetExp (p β d : ℝ) : ℝ :=
  (p - 1) - d * (β - 2 - β / p)

/-- Critical separation exponent `d_crit(β) = 1 / (√β - √2)²` for `β > 2` (`5 + 2√6` at GUE `β = 3`). -/
def pairHolderDCrit (β : ℝ) : ℝ :=
  1 / (Real.sqrt β - Real.sqrt 2) ^ 2

end

end MultiscaleBulk.PaperDefs
