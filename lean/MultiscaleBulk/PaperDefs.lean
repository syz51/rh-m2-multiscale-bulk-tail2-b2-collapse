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
(`StatementBulk`, `StatementSharpWhitney`, `StatementB2Collapse`, `StatementObstructions`) and
their matching zero-`sorry` solutions. Every symbol is defined directly from Mathlib primitives
and `MultiscaleBulk.Bulk.Defs` (which wires `L_T`, `L_2`, `alpha0`, `b_max`, `C1`, `H_shift`,
`B_2`, `B_L`, `B_W`, `B_Whit`, `tail1_loc`, `tail2_shift`, `J_neg_subset`, `J_neg_total`,
`M_hor_subset`, and `M_hor_total` directly to Mathlib's `riemannZeta`, `deriv riemannZeta`,
and `Zeta23.zerosIn_finite` / `Zeta23.zeroMult`).
-/

set_option autoImplicit false

open scoped BigOperators Classical Real NNReal ENNReal Topology
open Complex Real Finset MeasureTheory ProbabilityTheory Set Filter
open MultiscaleBulk.Bulk
open HardGapBarrier1 (w_lambda)
open MicroWindow.SeamC (primeSet)

namespace MultiscaleBulk.PaperDefs

noncomputable section

/-! ## 1. Optimal-`λ` Compression, `${}_2F_1` Weight & `L^1`-Variance Integral -/

/-- Golden ratio `φ = (1 + √5) / 2`. -/
def goldenRatio : ℝ := (1 + Real.sqrt 5) / 2

/-- Fixed golden-ratio unit shift parameter `λ_unit = 2 log φ`. -/
def lamUnit : ℝ := 2 * Real.log goldenRatio

/-- General-`λ` prime-sum shift constant `C₂(λ; C₁) = (C₁ / (2π)) λ - log(1 - e^{-λ})`. -/
def C2OptLam (C₁ lam : ℝ) : ℝ :=
  (C₁ / (2 * Real.pi)) * lam - Real.log (1 - Real.exp (-lam))

/-- Unique global minimizer `λ_*(C₁) = log(1 + 2π / C₁)` of `λ ↦ C₂(λ; C₁)`. -/
def lamOpt (C₁ : ℝ) : ℝ :=
  Real.log (1 + 2 * Real.pi / C₁)

/-- Optimal-`λ` compressed constant `C₂^*(C₁) = C₂(λ_*(C₁); C₁)`. -/
def C2Opt (C₁ : ℝ) : ℝ :=
  C2OptLam C₁ (lamOpt C₁)

/-- Gauss hypergeometric series `${}_2F_1(1, a; a + 1; q) = ∑_{n ≥ 0} (a / (a + n)) q^n`. -/
def hypgeom2F1_1 (a q : ℝ) : ℝ :=
  ∑' n : ℕ, (a / (a + (n : ℝ))) * q ^ n

/-- Finite `L^1`-variance excess integral `I(λ) = ∫_0^1 ((w_λ(u)² - 1) / u) du`. -/
def I_var (lam : ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..1, (w_lambda lam u ^ 2 - 1) / u

/-! ## 2. Spread-Clump Extremal Profile & Admissible Hölder Envelope -/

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

/-- Hölder net exponent `f(p; L₂, Λ) = (p - 1) L₂ - Λ + Λ / p`. -/
def holderNetExp (p L₂ Λ : ℝ) : ℝ :=
  (p - 1) * L₂ - Λ + Λ / p

/-- Optimal Hölder exponent `p_* = √(Λ / L₂)`. -/
def holderPStar (L₂ Λ : ℝ) : ℝ :=
  Real.sqrt (Λ / L₂)

/-! ## 3. Fixed-Gap No-`B₂` Symmetric-Clump Contrast -/

/-- Exact fixed-gap phase-plane exponent `Θ(k, γ, θ_max) = max(0, k (1 - γ) - θ_max / 2)`. -/
def ThetaExp (k γ θmax : ℝ) : ℝ :=
  max 0 (k * (1 - γ) - θmax / 2)

/-- Finite-product symmetric `(2r + 1)`-clump ratio `R_{2r+1, δ₀}(u)`. -/
def symmetricClumpR (r : ℕ) (δ₀ u : ℝ) : ℝ :=
  ∏ j ∈ Finset.Icc (-(r : ℤ)) (r : ℤ),
    (δ₀ ^ 2 + (u - (j : ℝ)) ^ 2) / (δ₀ ^ 2 + (u - ((j : ℝ) / (2 * (r : ℝ))) * δ₀) ^ 2)

/-- Interior hole profile `g(λ) = 2 log λ + 2 - (1 + λ) log(1 + λ) - (1 - λ) log(1 - λ)`. -/
def holeProfile (lam : ℝ) : ℝ :=
  2 * Real.log lam + 2 - (1 + lam) * Real.log (1 + lam) - (1 - lam) * Real.log (1 - lam)

/-- Stationarity function `2 / λ - log((1 + λ) / (1 - λ))` for the interior hole peak. -/
def holeStatFunc (lam : ℝ) : ℝ :=
  2 / lam - Real.log ((1 + lam) / (1 - lam))

/-! ## 4. Tail-1 Obstructions: Surgical Pinching & Four-Coupling Measure Models -/

/-- Surgical saddle parameter `p_*(β) = β / (β - 2)`. -/
def pStarSurg (β : ℝ) : ℝ := β / (β - 2)

/-- Surgical pair-pinching density `p_surg = L_T^{-p_*²} L_2^{-1/2}`. -/
def pSurgFrac (β L_T L_2 : ℝ) : ℝ :=
  L_T ^ (-(pStarSurg β) ^ 2) * L_2 ^ (-(1 / 2 : ℝ))

/-- Surgical pinched spacing `η_* = p_surg^{1 / β}`. -/
def etaStarSurg (β L_T L_2 : ℝ) : ℝ :=
  (pSurgFrac β L_T L_2) ^ (1 / β)

/-- Spacing vector obtained by pinching pairs in `S` to `ηStar`. -/
def surgicalSpacings {N : ℕ} (d₀ : Fin N → ℝ) (S : Finset (Fin N)) (ηStar : ℝ) : Fin N → ℝ :=
  fun i => if i ∈ S then ηStar else d₀ i

/-- Standard normal probability measure `N(0, 1)` on `ℝ`. -/
def stdGauss : Measure ℝ := gaussianReal 0 1

instance : IsProbabilityMeasure stdGauss := by
  unfold stdGauss; infer_instance

/-- Standard normal density `φ(x) = (2π)^{-1/2} exp(-x² / 2)`. -/
def stdGaussPDF (x : ℝ) : ℝ := gaussianPDFReal 0 1 x

/-- Standard normal CDF `Φ(x) = ∫_{-∞}^x φ(t) dt`. -/
def stdGaussCDF (x : ℝ) : ℝ := ∫ t in Iic x, stdGaussPDF t

/-- Standard normal tail survival function `1 - Φ(x) = ∫_x^∞ φ(t) dt`. -/
def stdGaussTail (x : ℝ) : ℝ := ∫ t in Ioi x, stdGaussPDF t

/-- Gaussian-copula log-zeta component `G = √(L_2 / 2) (ρ Z₂ + √(1 - ρ²) Z₁)`. -/
def G_gc (L_2 ρ : ℝ) (p : ℝ × ℝ) : ℝ :=
  Real.sqrt (L_2 / 2) * (ρ * p.2 + Real.sqrt (1 - ρ ^ 2) * p.1)

/-- Gaussian-copula exponential repulsion component `E = -(1 / β) log(1 - Φ(Z₂))`. -/
def E_gc (β : ℝ) (p : ℝ × ℝ) : ℝ :=
  -(1 / β) * Real.log (stdGaussTail p.2)

/-- Girsanov-tilted moment ratio `F_{k, β}(λ) = 𝔼[(1 - Φ(W + k √2 λ))^{-2k / β}]`. -/
def girsanovTiltedF (k β lam : ℝ) : ℝ :=
  ∫ w, (stdGaussTail (w + k * Real.sqrt 2 * lam)) ^ (-(2 * k / β)) ∂stdGauss

/-- `χ₂²`-coupled Gaussian component `G`. -/
def G_chi2 (L_2 ρ : ℝ) (p : ℝ × ℝ × ℝ) : ℝ :=
  Real.sqrt (L_2 / 2) * (ρ * p.2.1 + Real.sqrt (1 - ρ ^ 2) * p.1)

/-- `χ₂²`-coupled exponential component `E = (Z₂² + Z₃²) / (2 β)`. -/
def E_chi2 (β : ℝ) (p : ℝ × ℝ × ℝ) : ℝ :=
  (p.2.1 ^ 2 + p.2.2 ^ 2) / (2 * β)

/-- Farlie–Gumbel–Morgenstern copula density `1 + θ (1 - 2 Φ(z)) (1 - 2 v)`. -/
def fgmDensity (θ : ℝ) (z v : ℝ) : ℝ :=
  1 + θ * (1 - 2 * stdGaussCDF z) * (1 - 2 * v)

/-- Critical saddle-decoupling threshold `b_*(β) = (1 + √(2 / β))⁻¹`. -/
def bStar (β : ℝ) : ℝ := 1 / (1 + Real.sqrt (2 / β))

/-- Bulk contribution of the saddle-decoupled coupling on `{G ≤ b L_2}`. -/
def saddleDecoupledBulk (β b L_2 : ℝ) : ℝ :=
  Real.exp (-L_2) *
    ∫ z in Iic (b * Real.sqrt (2 * L_2)),
      Real.exp (Real.sqrt (2 * L_2) * z) * (stdGaussTail z) ^ (-(2 / β)) ∂stdGauss

end

end MultiscaleBulk.PaperDefs
