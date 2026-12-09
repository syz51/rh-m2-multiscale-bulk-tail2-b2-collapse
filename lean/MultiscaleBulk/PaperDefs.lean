/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import MultiscaleBulk.Bulk.Defs
import HardGapBarrier1.T1_Defs
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Tactic

/-!
# Proof-Free Core Definitions (`MultiscaleBulk.PaperDefs`)

Minimal, human-auditable definitions shared by the four proof-free comparator specifications
(`StatementOptB2`, `StatementShavedHarper`, `StatementWalls`, `StatementObstructions`), their
matching zero-`sorry` solutions, and `Headline.lean`. Every symbol is defined directly from
Mathlib primitives and `MultiscaleBulk.Bulk.Defs` (which wires `L_T`, `L_2`, `L_3`, `L_4`,
`alpha0`, `b_max`, `unfoldedGap`, `IsSimpleZero`, `logC1`, `C1`, `H_shift`, `B_2`, `B_L`,
`B_W`, `B_Whit`, `J_neg_subset`, and `M_hor_subset` directly to Mathlib's `riemannZeta`,
`deriv riemannZeta`, and `Zeta23.zerosIn_finite` / `Zeta23.zeroMult`).
-/

set_option autoImplicit false

open scoped BigOperators Classical Real NNReal ENNReal Topology
open Complex Real Finset MeasureTheory ProbabilityTheory Set Filter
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

/-! ## 3. Spread-Clump Extremal, Check `#10` & Repaired `10/10`-RH Spread `Adv A` -/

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

/-- Ten-constraint RH admissibility bundle for Spread `Adv A` of block size `M` and tail penalty
`p = exp(-log_inv_p)` at height `T`, including Check `#10` (`2 * ΔW_M(√M) ≤ log_inv_p`). -/
def SpreadAdvA10RH (M : ℕ) (log_inv_p T : ℝ) : Prop :=
  spreadClumpC1 M ≤ Real.exp 1 ∧
  (∀ b : ℝ, 0 < b → spreadClumpH M b / b ≤ psiMaxSpread * Real.sqrt (M : ℝ)) ∧
  2 * (M : ℝ) ≤ L_T T / (2 * L_2 T) ∧
  log_inv_p ≤ L_T T ∧
  spreadClumpDeltaW0 M ≤ L_T T / 4 ∧
  spreadClumpDeltaW0 M ≤ log_inv_p ∧
  0 < log_inv_p ∧
  L_2 T ≤ log_inv_p ∧
  2 * Real.log (M : ℝ) ≤ log_inv_p ∧
  2 * spreadClumpDeltaW M (Real.sqrt (M : ℝ)) ≤ log_inv_p

/-- Repaired `10/10`-RH Spread `Adv A` discrete moment observable at block size `M`. -/
def repairedAdvAJNeg (k ε : ℝ) (M : ℕ) (T : ℝ) : ℝ :=
  Real.exp (2 * k * spreadClumpDeltaW0 M - (2 + ε) * ((M : ℝ) * Real.log (M : ℝ))) * T

/-- Spread-clump block size `M(C₁) = ⌊(C₁ / ψ_max)²⌋` matching `B_L(e, C₁)`. -/
def repairedAdvAM (C₁ : ℝ) : ℕ :=
  Nat.floor ((C₁ / psiMaxSpread) ^ 2)

/-- Repaired `10/10`-RH Spread `Adv A` observable parameterized by `C₁`. -/
def repairedAdvAJNegC1 (k ε C₁ T : ℝ) : ℝ :=
  repairedAdvAJNeg k ε (repairedAdvAM C₁) T

/-- Lower exponential coefficient `c_Adv(k, ε) = (2k - (2 + ε)) / (8 ψ_max²)`. -/
def cAdvRepaired (k ε : ℝ) : ℝ :=
  (2 * k - (2 + ε)) / (8 * psiMaxSpread ^ 2)

/-- `C₁`-independent upper coefficient dominating `repairedAdvAJNegC1` in `C₁^{2k} (log C₁)^4`. -/
def cAdvRepairedUpperCoeff (k : ℝ) : ℝ :=
  (8 * k / psiMaxSpread ^ 2) / (Real.log 2) ^ 3

/-- Explicit asymptotic threshold `c1RepairedThreshold k ε ≥ 2` for `repairedAdvAM C₁`. -/
def c1RepairedThreshold (k ε : ℝ) : ℝ :=
  let gap : ℝ := 2 * k - (2 + ε)
  max 2 (max (psiMaxSpread * Real.exp 21)
    (max (psiMaxSpread * (30 : ℝ) ^ 2)
      (max (2 * psiMaxSpread ^ 2)
        (max (1 / psiMaxSpread) (psiMaxSpread * Real.exp ((16 * k * Real.log 2 + 12 * k) / gap + 1))))))

/-! ## 4. `10/10`-RH Close-Pair Wall `Z_pair` & `β`-Repulsion Hölder Gap -/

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

/-- Finite-sum `J_{-1}` observable of the `10/10`-RH Close-Pair Wall `Z_pair`. -/
def closePairJNeg (a d T : ℝ) : ℝ :=
  ∑ _j ∈ Finset.range (2 * closePairCount a T),
    (alpha0 T) ^ 2 * closePairLocalC1 d T * L_T T

/-- Finite-sum `J_{-1/2}` observable of `Z_pair` (for the critical `k = 1/2` cap). -/
def closePairJHalf (a d T : ℝ) : ℝ :=
  ∑ _j ∈ Finset.range (2 * closePairCount a T),
    alpha0 T * Real.sqrt (closePairLocalC1 d T) * (L_T T) ^ (1 / 4 : ℝ)

/-- Universal lower constant `c_pair = π / 2 > 0` in `c_pair * T * (L_T T)^{2d - a} ≤ closePairJNeg a d T`. -/
def cPairWall : ℝ := Real.pi / 2

/-- Ten-constraint RH admissibility bundle for the isolated Close-Pair Wall `Z_pair(a, d)`. -/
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

/-- Dyadic pair-shell Hölder net exponent `(p - 1) - d (β - 2 - β / p)`. -/
def pairHolderNetExp (p β d : ℝ) : ℝ :=
  (p - 1) - d * (β - 2 - β / p)

/-- Critical separation exponent `d_crit(β) = 1 / (√β - √2)²` for `β > 2` (`5 + 2√6` at GUE `β = 3`). -/
def pairHolderDCrit (β : ℝ) : ℝ :=
  1 / (Real.sqrt β - Real.sqrt 2) ^ 2

/-! ## 5. Tail-1 Probabilistic Coupling Obstructions -/

/-- Standard normal probability measure `N(0, 1)` on `ℝ`. -/
def stdGauss : Measure ℝ := gaussianReal 0 1

instance : IsProbabilityMeasure stdGauss := by
  unfold stdGauss; infer_instance

/-- Standard normal density `φ(x) = (2π)^{-1/2} exp(-x² / 2)`. -/
def stdGaussPDF (x : ℝ) : ℝ := gaussianPDFReal 0 1 x

/-- Standard normal tail survival function `1 - Φ(x) = ∫_x^∞ φ(t) dt`. -/
def stdGaussTail (x : ℝ) : ℝ := ∫ t in Ioi x, stdGaussPDF t

/-- Gaussian-copula log-zeta component `G = √(L_2 / 2) (ρ Z₂ + √(1 - ρ²) Z₁)`. -/
def G_gc (L_2 ρ : ℝ) (p : ℝ × ℝ) : ℝ :=
  Real.sqrt (L_2 / 2) * (ρ * p.2 + Real.sqrt (1 - ρ ^ 2) * p.1)

/-- Gaussian-copula exponential repulsion component `E = -(1 / β) log(1 - Φ(Z₂))`. -/
def E_gc (β : ℝ) (p : ℝ × ℝ) : ℝ :=
  -(1 / β) * Real.log (stdGaussTail p.2)

/-- Conditional-shift / Radon–Nikodym exponential tilt moment ratio
`F_{k, β}(λ) = 𝔼[(1 - Φ(W + k √2 λ))^{-2k / β}]`. -/
def condShiftF (k β lam : ℝ) : ℝ :=
  ∫ w, (stdGaussTail (w + k * Real.sqrt 2 * lam)) ^ (-(2 * k / β)) ∂stdGauss

/-- Critical saddle-decoupling threshold `b_*(β) = (1 + √(2 / β))⁻¹`. -/
def bStar (β : ℝ) : ℝ := 1 / (1 + Real.sqrt (2 / β))

/-- Bulk contribution of the saddle-decoupled coupling on `{G ≤ b L_2}`. -/
def saddleDecoupledBulk (β b L_2 : ℝ) : ℝ :=
  Real.exp (-L_2) *
    ∫ z in Iic (b * Real.sqrt (2 * L_2)),
      Real.exp (Real.sqrt (2 * L_2) * z) * (stdGaussTail z) ^ (-(2 / β)) ∂stdGauss

end

end MultiscaleBulk.PaperDefs
