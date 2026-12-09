/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.MeasureTheory.Integral.Prod
import MultiscaleBulk.Obstructions.GaussianTailAndMills
import MultiscaleBulk.CoreAux.PhasePlaneAndSaddle

set_option autoImplicit false

/-!
# Exact Gaussian-Copula Girsanov Law & `r_c^{GC}(β) = 0` (`MultiscaleBulk` Thm. 4(2))

Pure-Mathlib (`Bucket B = 0`, genuine `MeasureTheory` + `ProbabilityTheory.gaussianReal`)
formalization of Paper B2-5 Theorem 4(2) (`MultiscaleBulk` Thm. 4(2), Wave 29C `711` `P2-A`):

1. **Exact Girsanov Tilting Identity:** On `(ℝ × ℝ, stdGauss.prod stdGauss)` with
   `G = √(L₂ / 2) (ρ Y + √(1 - ρ²) X)` (`G ~ N(0, L₂ / 2)`) and `E = -(1 / β) log(1 - Φ(Y))`
   (`E ~ Exp(β)`, `β > 2 k`):
   `E[exp(2 k (G + E))] / E[exp(2 k G)] = E_W[(1 - Φ(W + k √2 λ))^{-2 k / β}]` (`λ = ρ √L₂`).
2. **Sharp Upper & Lower Asymptotic Bounds & `r_c^{GC}(β) = 0`:**
   - Exact exponential growth rate `log F_{k,β}(λ) / λ² → 2 k³ / (β - 2 k)` as `λ → +∞`;
   - Exact `O(T)` characterization for `ρ_n ≥ 0`: `F_{k,β}(ρ_n √L₂(n)) = O(1) ↔ ρ_n = O(L₂(n)^{-1/2})`,
     proving `r_c^{GC}(β) = 0`.
-/

namespace MultiscaleBulk.Obstructions

open MeasureTheory ProbabilityTheory Set Filter
open scoped Real NNReal ENNReal Topology
open MultiscaleBulk.CoreAux

/-- Gaussian-copula macro variable `G = √(L₂ / 2) (ρ Y + √(1 - ρ²) X)` on `ℝ × ℝ`. -/
noncomputable def G_gc (L_2 ρ : ℝ) (p : ℝ × ℝ) : ℝ :=
  Real.sqrt (L_2 / 2) * (ρ * p.2 + Real.sqrt (1 - ρ ^ 2) * p.1)

/-- Gaussian-copula exponential local variable `E = -(1 / β) log(1 - Φ(Y))` on `ℝ × ℝ`. -/
noncomputable def E_gc (β : ℝ) (p : ℝ × ℝ) : ℝ :=
  -(1 / β) * Real.log (stdGaussTail p.2)

/-- Girsanov-tilted expectation `F_{k, β}(λ) = E_W[(1 - Φ(W + k √2 λ))^{-2 k / β}]`. -/
noncomputable def girsanovTiltedF (k β lam : ℝ) : ℝ :=
  ∫ w, (stdGaussTail (w + k * Real.sqrt 2 * lam)) ^ (-(2 * k / β)) ∂stdGauss

/-- Exact MGF of `G_gc L_2 ρ`: `E[exp(2 k G)] = exp(k² L₂)`. -/
theorem gaussian_copula_G_mgf {L_2 ρ k : ℝ} (hL2 : 0 ≤ L_2) (hρ : |ρ| ≤ 1) :
    ∫ p, Real.exp (2 * k * G_gc L_2 ρ p) ∂(stdGauss.prod stdGauss) = Real.exp (k ^ 2 * L_2) := by
  have h1ρ : 0 ≤ 1 - ρ ^ 2 := by
    have : ρ ^ 2 ≤ 1 := by
      have := mul_self_le_mul_self (abs_nonneg ρ) hρ
      simpa [sq, sq_abs] using this
    linarith
  set a : ℝ := 2 * k * Real.sqrt (L_2 / 2) * Real.sqrt (1 - ρ ^ 2)
  set b : ℝ := 2 * k * Real.sqrt (L_2 / 2) * ρ
  have hsplit : ∀ p : ℝ × ℝ,
      Real.exp (2 * k * G_gc L_2 ρ p) = Real.exp (a * p.1) * Real.exp (b * p.2) := by
    intro p; rw [← Real.exp_add]; congr 1; unfold G_gc; dsimp [a, b]; ring
  simp_rw [hsplit]
  rw [integral_prod_mul (μ := stdGauss) (ν := stdGauss)
    (fun x => Real.exp (a * x)) (fun y => Real.exp (b * y))]
  have hmgf : ∀ t : ℝ, ∫ x, Real.exp (t * x) ∂stdGauss = Real.exp (t ^ 2 / 2) := by
    intro t
    have := congrFun (mgf_fun_id_gaussianReal (μ := 0) (v := 1)) t
    simpa [stdGauss, mgf] using this
  rw [hmgf a, hmgf b, ← Real.exp_add]
  congr 1
  have hsq1 : (Real.sqrt (L_2 / 2)) ^ 2 = L_2 / 2 := Real.sq_sqrt (by linarith)
  have hsq2 : (Real.sqrt (1 - ρ ^ 2)) ^ 2 = 1 - ρ ^ 2 := Real.sq_sqrt h1ρ
  dsimp [a, b]
  have h1 : (2 * k * Real.sqrt (L_2 / 2) * Real.sqrt (1 - ρ ^ 2)) ^ 2 =
      4 * k ^ 2 * (Real.sqrt (L_2 / 2)) ^ 2 * (Real.sqrt (1 - ρ ^ 2)) ^ 2 := by ring
  have h2 : (2 * k * Real.sqrt (L_2 / 2) * ρ) ^ 2 =
      4 * k ^ 2 * (Real.sqrt (L_2 / 2)) ^ 2 * ρ ^ 2 := by ring
  rw [h1, h2, hsq1, hsq2]; ring

/-- **Theorem 4(2a) (Exact Gaussian-Copula Girsanov Tilting Identity):**
For `L₂ ≥ 0`, `|ρ| ≤ 1`, `k > 0`, `β > 2 k`, with `λ = ρ √L₂`:
`E[exp(2 k (G + E))] / E[exp(2 k G)] = E_W[(1 - Φ(W + k √2 λ))^{-2 k / β}]`. -/
theorem gaussian_copula_girsanov_tilting_identity {L_2 ρ k β : ℝ}
    (hL2 : 0 ≤ L_2) (hρ : |ρ| ≤ 1) (hk : 0 < k) (hβ : 2 * k < β) :
    (∫ p, Real.exp (2 * k * (G_gc L_2 ρ p + E_gc β p)) ∂(stdGauss.prod stdGauss)) /
      (∫ p, Real.exp (2 * k * G_gc L_2 ρ p) ∂(stdGauss.prod stdGauss)) =
      girsanovTiltedF k β (ρ * Real.sqrt L_2) := by
  have h1ρ : 0 ≤ 1 - ρ ^ 2 := by
    have : ρ ^ 2 ≤ 1 := by
      have := mul_self_le_mul_self (abs_nonneg ρ) hρ
      simpa [sq, sq_abs] using this
    linarith
  have hβ_pos : 0 < β := by linarith
  set α : ℝ := 2 * k / β
  set lam : ℝ := ρ * Real.sqrt L_2
  set s : ℝ := k * Real.sqrt 2 * lam
  set a : ℝ := 2 * k * Real.sqrt (L_2 / 2) * Real.sqrt (1 - ρ ^ 2)
  have h2k_sqrt : 2 * k * Real.sqrt (L_2 / 2) * ρ = s := by
    dsimp [s, lam]
    have hsr : Real.sqrt (L_2 / 2) * Real.sqrt 2 = Real.sqrt L_2 := by
      rw [← Real.sqrt_mul (by linarith)]; congr 1; ring
    have h2 : (2 : ℝ) = Real.sqrt 2 * Real.sqrt 2 := (Real.mul_self_sqrt (by norm_num)).symm
    calc 2 * k * Real.sqrt (L_2 / 2) * ρ
        = (Real.sqrt 2 * Real.sqrt 2) * k * Real.sqrt (L_2 / 2) * ρ := by rw [← h2]
      _ = k * Real.sqrt 2 * (ρ * (Real.sqrt (L_2 / 2) * Real.sqrt 2)) := by ring
      _ = k * Real.sqrt 2 * (ρ * Real.sqrt L_2) := by rw [hsr]
  have hE_rew : ∀ y : ℝ, Real.exp (2 * k * E_gc β (0, y)) = (stdGaussTail y) ^ (-α) := by
    intro y; unfold E_gc; rw [Real.rpow_def_of_pos (stdGaussTail_pos y)]; congr 1; dsimp [α]; ring
  have hsplit : ∀ p : ℝ × ℝ,
      Real.exp (2 * k * (G_gc L_2 ρ p + E_gc β p)) =
        Real.exp (a * p.1) * (Real.exp (s * p.2) * (stdGaussTail p.2) ^ (-α)) := by
    intro p
    rw [mul_add, Real.exp_add, show E_gc β p = E_gc β (0, p.2) from rfl, hE_rew p.2]
    have hG : Real.exp (2 * k * G_gc L_2 ρ p) = Real.exp (a * p.1) * Real.exp (s * p.2) := by
      rw [← Real.exp_add]; congr 1; unfold G_gc
      calc 2 * k * (Real.sqrt (L_2 / 2) * (ρ * p.2 + Real.sqrt (1 - ρ ^ 2) * p.1))
          = (2 * k * Real.sqrt (L_2 / 2) * Real.sqrt (1 - ρ ^ 2)) * p.1 +
            (2 * k * Real.sqrt (L_2 / 2) * ρ) * p.2 := by ring
        _ = a * p.1 + s * p.2 := by rw [h2k_sqrt]
    rw [hG]; ring
  simp_rw [hsplit]
  rw [integral_prod_mul (μ := stdGauss) (ν := stdGauss)
    (fun x => Real.exp (a * x)) (fun y => Real.exp (s * y) * (stdGaussTail y) ^ (-α)),
    gaussian_copula_G_mgf hL2 hρ]
  have hmgf_a : ∫ x, Real.exp (a * x) ∂stdGauss = Real.exp (a ^ 2 / 2) := by
    have := congrFun (mgf_fun_id_gaussianReal (μ := 0) (v := 1)) a
    simpa [stdGauss, mgf] using this
  rw [hmgf_a]
  have ha_sq : a ^ 2 / 2 = k ^ 2 * L_2 - s ^ 2 / 2 := by
    have hsq1 : (Real.sqrt (L_2 / 2)) ^ 2 = L_2 / 2 := Real.sq_sqrt (by linarith)
    have hsq2 : (Real.sqrt (1 - ρ ^ 2)) ^ 2 = 1 - ρ ^ 2 := Real.sq_sqrt h1ρ
    have hsqL : (Real.sqrt L_2) ^ 2 = L_2 := Real.sq_sqrt hL2
    have hsq2n : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    dsimp [a, s, lam]
    have h1 : (2 * k * Real.sqrt (L_2 / 2) * Real.sqrt (1 - ρ ^ 2)) ^ 2 =
        4 * k ^ 2 * (Real.sqrt (L_2 / 2)) ^ 2 * (Real.sqrt (1 - ρ ^ 2)) ^ 2 := by ring
    have h2 : (k * Real.sqrt 2 * (ρ * Real.sqrt L_2)) ^ 2 =
        k ^ 2 * (Real.sqrt 2) ^ 2 * ρ ^ 2 * (Real.sqrt L_2) ^ 2 := by ring
    rw [h1, h2, hsq1, hsq2, hsq2n, hsqL]; ring
  have hy_int : Real.exp (-(s ^ 2 / 2)) *
      ∫ y, Real.exp (s * y) * (stdGaussTail y) ^ (-α) ∂stdGauss =
      girsanovTiltedF k β lam := by
    rw [integral_stdGauss_eq, ← integral_const_mul]
    unfold girsanovTiltedF
    rw [integral_stdGauss_eq]
    have hshift := integral_add_right_eq_self (μ := volume)
      (fun y => stdGaussPDF (y - s) * (stdGaussTail y) ^ (-α)) s
    have hident : ∀ y : ℝ,
        Real.exp (-(s ^ 2 / 2)) * (stdGaussPDF y * (Real.exp (s * y) * (stdGaussTail y) ^ (-α))) =
        stdGaussPDF (y - s) * (stdGaussTail y) ^ (-α) := by
      intro y
      rw [stdGaussPDF_eq, stdGaussPDF_eq]
      have he : Real.exp (-(s ^ 2 / 2)) * Real.exp (-y ^ 2 / 2) * Real.exp (s * y) =
          Real.exp (-(y - s) ^ 2 / 2) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      calc Real.exp (-(s ^ 2 / 2)) *
            ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-y ^ 2 / 2) *
              (Real.exp (s * y) * (stdGaussTail y) ^ (-α)))
          = (Real.sqrt (2 * Real.pi))⁻¹ *
            (Real.exp (-(s ^ 2 / 2)) * Real.exp (-y ^ 2 / 2) * Real.exp (s * y)) *
            (stdGaussTail y) ^ (-α) := by ring
        _ = (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(y - s) ^ 2 / 2) *
            (stdGaussTail y) ^ (-α) := by rw [he]
    simp_rw [hident]
    rw [← hshift]
    refine integral_congr_ae (ae_of_all _ fun w => ?_)
    simp only [add_sub_cancel_right]; rfl
  rw [ha_sq, sub_eq_add_neg, Real.exp_add]
  have hpos : Real.exp (k ^ 2 * L_2) ≠ 0 := (Real.exp_pos _).ne'
  calc Real.exp (k ^ 2 * L_2) * Real.exp (-(s ^ 2 / 2)) *
        (∫ y, Real.exp (s * y) * (stdGaussTail y) ^ (-α) ∂stdGauss) / Real.exp (k ^ 2 * L_2)
      = Real.exp (-(s ^ 2 / 2)) *
        (∫ y, Real.exp (s * y) * (stdGaussTail y) ^ (-α) ∂stdGauss) := by field_simp [hpos]
    _ = girsanovTiltedF k β lam := hy_int

/-- **Sharp Lower Bound on `F_{k, β}(λ)` (`λ > 0`):**
Exact exponential `exp((2 k³ / (β - 2 k)) λ²)` with exact polynomial prefactor
`(k √2 λ / (1 - 2 k / β))^{2 k / β}`. -/
theorem girsanovTiltedF_lower_bound {k β lam : ℝ} (hk : 0 < k) (hβ : 2 * k < β) (hlam : 0 < lam) :
    let α : ℝ := 2 * k / β
    let c_lo : ℝ := (Real.sqrt (2 * Real.pi))⁻¹ * (Real.sqrt (2 * Real.pi)) ^ α *
      Real.exp (-(1 - α) / 2)
    0 < c_lo ∧
    c_lo * (k * Real.sqrt 2 * lam / (1 - α)) ^ α *
        Real.exp ((2 * k ^ 3 / (β - 2 * k)) * lam ^ 2) ≤
      girsanovTiltedF k β lam := by
  dsimp only
  have hβ_pos : 0 < β := by linarith
  set α : ℝ := 2 * k / β
  have hα0 : 0 < α := div_pos (by linarith) hβ_pos
  have hα1 : α < 1 := (div_lt_one hβ_pos).mpr hβ
  have h1α : 0 < 1 - α := by linarith
  set c_lo : ℝ := (Real.sqrt (2 * Real.pi))⁻¹ * (Real.sqrt (2 * Real.pi)) ^ α *
    Real.exp (-(1 - α) / 2)
  refine ⟨by positivity, ?_⟩
  set s : ℝ := k * Real.sqrt 2 * lam
  have hs : 0 < s := by positivity
  set wstar : ℝ := α * s / (1 - α)
  have hexp_val : α * s ^ 2 / (2 * (1 - α)) = (2 * k ^ 3 / (β - 2 * k)) * lam ^ 2 := by
    have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have h1 : s ^ 2 = k ^ 2 * (Real.sqrt 2) ^ 2 * lam ^ 2 := by dsimp [s]; ring
    rw [h1, hsq2]; dsimp [α]
    have hβ2ne : β - 2 * k ≠ 0 := by linarith
    field_simp [hβ_pos.ne', hβ2ne]
  unfold girsanovTiltedF
  rw [integral_stdGauss_eq]
  have hint : Integrable (fun w => stdGaussPDF w * (stdGaussTail (w + s)) ^ (-α)) volume :=
    integrable_stdGauss_iff.mp (integrable_stdGaussTail_neg_rpow_shift hα0 hα1 s)
  have hsub : ∫ w in Icc wstar (wstar + 1), stdGaussPDF w * (stdGaussTail (w + s)) ^ (-α) ≤
      ∫ w, stdGaussPDF w * (stdGaussTail (w + s)) ^ (-α) :=
    setIntegral_le_integral hint (ae_of_all _ fun w =>
      mul_nonneg (stdGaussPDF_nonneg w) (Real.rpow_pos_of_pos (stdGaussTail_pos _) _).le)
  have hpt : ∀ w ∈ Icc wstar (wstar + 1),
      c_lo * (s / (1 - α)) ^ α * Real.exp ((2 * k ^ 3 / (β - 2 * k)) * lam ^ 2) ≤
        stdGaussPDF w * (stdGaussTail (w + s)) ^ (-α) := by
    intro w hw
    have hws_ge : s / (1 - α) ≤ w + s := by
      have hws : wstar + s = s / (1 - α) := by dsimp [wstar]; field_simp [h1α.ne']; ring
      linarith [hw.1]
    have hws_pos : 0 < w + s := lt_of_lt_of_le (div_pos hs h1α) hws_ge
    have hrpow : (stdGaussPDF (w + s) / (w + s)) ^ (-α) ≤ (stdGaussTail (w + s)) ^ (-α) :=
      Real.rpow_le_rpow_of_nonpos (stdGaussTail_pos _) (stdGaussTail_le_mills hws_pos) (by linarith)
    have hrew : stdGaussPDF w * (stdGaussPDF (w + s) / (w + s)) ^ (-α) =
        (Real.sqrt (2 * Real.pi))⁻¹ * (Real.sqrt (2 * Real.pi)) ^ α * (w + s) ^ α *
        Real.exp (-(1 - α) / 2 * (w - wstar) ^ 2) *
        Real.exp ((2 * k ^ 3 / (β - 2 * k)) * lam ^ 2) := by
      rw [stdGaussPDF_eq w, stdGaussPDF_eq (w + s)]
      have hdiv : ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(w + s) ^ 2 / 2)) / (w + s) =
          ((Real.sqrt (2 * Real.pi)) * (w + s))⁻¹ * Real.exp (-(w + s) ^ 2 / 2) := by
        rw [mul_inv, div_eq_mul_inv]; ring
      rw [hdiv, Real.mul_rpow (by positivity) (Real.exp_pos _).le,
        Real.inv_rpow (by positivity), Real.rpow_neg (by positivity), inv_inv,
        Real.mul_rpow (by positivity) hws_pos.le, ← Real.exp_mul]
      have hquad : -w ^ 2 / 2 + -(w + s) ^ 2 / 2 * -α =
          -(1 - α) / 2 * (w - wstar) ^ 2 + α * s ^ 2 / (2 * (1 - α)) := by
        dsimp [wstar]; field_simp [h1α.ne']; ring
      have he : Real.exp (-w ^ 2 / 2) * Real.exp (-(w + s) ^ 2 / 2 * -α) =
          Real.exp (-(1 - α) / 2 * (w - wstar) ^ 2) *
          Real.exp ((2 * k ^ 3 / (β - 2 * k)) * lam ^ 2) := by
        rw [← Real.exp_add, ← Real.exp_add, hquad, hexp_val]
      calc (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-w ^ 2 / 2) *
            ((Real.sqrt (2 * Real.pi)) ^ α * (w + s) ^ α * Real.exp (-(w + s) ^ 2 / 2 * -α))
          = (Real.sqrt (2 * Real.pi))⁻¹ * (Real.sqrt (2 * Real.pi)) ^ α * (w + s) ^ α *
            (Real.exp (-w ^ 2 / 2) * Real.exp (-(w + s) ^ 2 / 2 * -α)) := by ring
        _ = _ := by rw [he]; ring
    have hw_sq : (w - wstar) ^ 2 ≤ 1 := by
      have h0 : 0 ≤ w - wstar := by linarith [hw.1]
      have h1 : w - wstar ≤ 1 := by linarith [hw.2]
      nlinarith
    have hexp_ge : Real.exp (-(1 - α) / 2) ≤ Real.exp (-(1 - α) / 2 * (w - wstar) ^ 2) :=
      Real.exp_le_exp.mpr (by nlinarith)
    have hpow_ge : (s / (1 - α)) ^ α ≤ (w + s) ^ α :=
      Real.rpow_le_rpow (div_pos hs h1α).le hws_ge hα0.le
    have hstep1 : c_lo * (s / (1 - α)) ^ α * Real.exp ((2 * k ^ 3 / (β - 2 * k)) * lam ^ 2) ≤
        stdGaussPDF w * (stdGaussPDF (w + s) / (w + s)) ^ (-α) := by
      rw [hrew]; dsimp [c_lo]
      have hmul1 := mul_le_mul hpow_ge hexp_ge (Real.exp_pos _).le (Real.rpow_pos_of_pos hws_pos _).le
      have hmul2 := mul_le_mul_of_nonneg_left hmul1
        (by positivity : 0 ≤ (Real.sqrt (2 * Real.pi))⁻¹ * (Real.sqrt (2 * Real.pi)) ^ α)
      have hmul3 := mul_le_mul_of_nonneg_right hmul2
        (Real.exp_pos ((2 * k ^ 3 / (β - 2 * k)) * lam ^ 2)).le
      linarith
    exact le_trans hstep1 (mul_le_mul_of_nonneg_left hrpow (stdGaussPDF_nonneg w))
  have hint_lb : c_lo * (s / (1 - α)) ^ α * Real.exp ((2 * k ^ 3 / (β - 2 * k)) * lam ^ 2) ≤
      ∫ w in Icc wstar (wstar + 1), stdGaussPDF w * (stdGaussTail (w + s)) ^ (-α) := by
    have h := setIntegral_mono_on (integrableOn_const (by simp)) hint.integrableOn
      measurableSet_Icc hpt
    rw [setIntegral_const, Measure.real_def, Real.volume_Icc,
      ENNReal.toReal_ofReal (by linarith)] at h
    have hlen : wstar + 1 - wstar = 1 := by ring
    rw [hlen, one_smul] at h
    exact h
  exact le_trans hint_lb hsub

/-- **Sharp Upper Bound on `F_{k, β}(λ)` (`λ ≥ 0`):**
There exists `C_up > 0` depending only on `(k, β)` such that for ALL `λ ≥ 0`,
`F_{k, β}(λ) ≤ C_up * (1 + λ) * exp((2 k³ / (β - 2 k)) λ²)`. -/
theorem girsanovTiltedF_upper_bound {k β : ℝ} (hk : 0 < k) (hβ : 2 * k < β) :
    ∃ C_up > 0, ∀ lam : ℝ, 0 ≤ lam →
      girsanovTiltedF k β lam ≤
        C_up * (1 + lam) * Real.exp ((2 * k ^ 3 / (β - 2 * k)) * lam ^ 2) := by
  have hβ_pos : 0 < β := by linarith
  set α : ℝ := 2 * k / β
  have hα0 : 0 < α := div_pos (by linarith) hβ_pos
  have hα1 : α < 1 := (div_lt_one hβ_pos).mpr hβ
  have h1α : 0 < 1 - α := by linarith
  set δ : ℝ := (1 - α) / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  set I0 : ℝ := ∫ u : ℝ, Real.exp (-δ * u ^ 2)
  set I1 : ℝ := ∫ u : ℝ, |u| * Real.exp (-δ * u ^ 2)
  have hI0_int : Integrable (fun u : ℝ => Real.exp (-δ * u ^ 2)) volume :=
    integrable_exp_neg_mul_sq hδ
  have hI1_int : Integrable (fun u : ℝ => |u| * Real.exp (-δ * u ^ 2)) volume :=
    integrable_abs_mul_exp_neg_mul_sq hδ
  have hI0_nn : 0 ≤ I0 := integral_nonneg fun _ => (Real.exp_pos _).le
  have hI1_nn : 0 ≤ I1 := integral_nonneg fun _ => by positivity
  set K_lin : ℝ := k * Real.sqrt 2 / (1 - α)
  have hKlin : 0 < K_lin := by positivity
  set A_c : ℝ := (Real.sqrt (2 * Real.pi))⁻¹ * (2 * Real.sqrt (2 * Real.pi)) ^ α
  have hAc : 0 < A_c := by positivity
  set B_t1 : ℝ := (stdGaussTail 1) ^ (-α)
  have hBt1_pos : 0 < B_t1 := Real.rpow_pos_of_pos (stdGaussTail_pos 1) _
  set C_up : ℝ := B_t1 + A_c * ((1 + K_lin) * I0 + I1)
  have hCup_pos : 0 < C_up := by
    have h2 : 0 ≤ A_c * ((1 + K_lin) * I0 + I1) := by positivity
    linarith
  refine ⟨C_up, hCup_pos, fun lam hlam => ?_⟩
  set s : ℝ := k * Real.sqrt 2 * lam
  set wstar : ℝ := α * s / (1 - α)
  set rate : ℝ := 2 * k ^ 3 / (β - 2 * k)
  have hrate_nn : 0 ≤ rate := div_nonneg (by positivity) (by linarith)
  set E_lam : ℝ := Real.exp (rate * lam ^ 2)
  have hElam_ge1 : 1 ≤ E_lam := Real.one_le_exp (mul_nonneg hrate_nn (sq_nonneg lam))
  have hElam_pos : 0 < E_lam := Real.exp_pos _
  have hexp_val : α * s ^ 2 / (2 * (1 - α)) = rate * lam ^ 2 := by
    have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have h1 : s ^ 2 = k ^ 2 * (Real.sqrt 2) ^ 2 * lam ^ 2 := by dsimp [s]; ring
    rw [h1, hsq2]; dsimp [α, rate]
    have hβ2ne : β - 2 * k ≠ 0 := by linarith
    field_simp [hβ_pos.ne', hβ2ne]
  have hquad : ∀ w : ℝ, α * (w + s) ^ 2 / 2 - w ^ 2 / 2 =
      -δ * (w - wstar) ^ 2 + rate * lam ^ 2 := by
    intro w; rw [← hexp_val]; dsimp [δ, wstar]; field_simp [h1α.ne']; ring
  unfold girsanovTiltedF
  rw [integral_stdGauss_eq]
  have hint : Integrable (fun w => stdGaussPDF w * (stdGaussTail (w + s)) ^ (-α)) volume :=
    integrable_stdGauss_iff.mp (integrable_stdGaussTail_neg_rpow_shift hα0 hα1 s)
  have h1_int : Integrable (fun w => stdGaussPDF w * B_t1) volume :=
    integrable_stdGaussPDF.mul_const B_t1
  have h2_int : Integrable (fun w =>
      A_c * E_lam * ((1 + K_lin * lam) * Real.exp (-δ * (w - wstar) ^ 2) +
        |w - wstar| * Real.exp (-δ * (w - wstar) ^ 2))) volume :=
    (((hI0_int.const_mul (1 + K_lin * lam)).add hI1_int).comp_sub_right wstar).const_mul _
  have hle_dom : ∫ w, stdGaussPDF w * (stdGaussTail (w + s)) ^ (-α) ≤
      ∫ w, (stdGaussPDF w * B_t1 +
        A_c * E_lam * ((1 + K_lin * lam) * Real.exp (-δ * (w - wstar) ^ 2) +
          |w - wstar| * Real.exp (-δ * (w - wstar) ^ 2))) := by
    refine integral_mono hint (h1_int.add h2_int) fun w => ?_
    have hpt := stdGaussTail_neg_rpow_le hα0 (w + s)
    have hmul := mul_le_mul_of_nonneg_left hpt (stdGaussPDF_nonneg w)
    rw [mul_add] at hmul
    refine le_trans hmul (add_le_add le_rfl ?_)
    have hexp : stdGaussPDF w * ((2 * Real.sqrt (2 * Real.pi)) ^ α * (1 + |w + s|) ^ α *
        Real.exp (α * (w + s) ^ 2 / 2)) =
        A_c * E_lam * ((1 + |w + s|) ^ α * Real.exp (-δ * (w - wstar) ^ 2)) := by
      rw [stdGaussPDF_eq]
      have he : Real.exp (-w ^ 2 / 2) * Real.exp (α * (w + s) ^ 2 / 2) =
          E_lam * Real.exp (-δ * (w - wstar) ^ 2) := by
        dsimp [E_lam]; rw [← Real.exp_add, ← Real.exp_add]; congr 1; linarith [hquad w]
      dsimp [A_c]
      calc (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-w ^ 2 / 2) *
            ((2 * Real.sqrt (2 * Real.pi)) ^ α * (1 + |w + s|) ^ α *
              Real.exp (α * (w + s) ^ 2 / 2))
          = (Real.sqrt (2 * Real.pi))⁻¹ * (2 * Real.sqrt (2 * Real.pi)) ^ α *
            (1 + |w + s|) ^ α * (Real.exp (-w ^ 2 / 2) * Real.exp (α * (w + s) ^ 2 / 2)) := by ring
        _ = _ := by rw [he]; ring
    rw [hexp]
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg hAc.le hElam_pos.le)
    have hpow : (1 + |w + s|) ^ α ≤ 1 + |w + s| := by
      calc (1 + |w + s|) ^ α ≤ (1 + |w + s|) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith [abs_nonneg (w + s)]) hα1.le
        _ = 1 + |w + s| := Real.rpow_one _
    have hws_eq : wstar + s = K_lin * lam := by
      dsimp [wstar, K_lin, s]; field_simp [h1α.ne']; ring
    have htri : |w + s| ≤ K_lin * lam + |w - wstar| := by
      have h1 : w + s = (wstar + s) + (w - wstar) := by ring
      rw [h1, hws_eq]
      exact le_trans (abs_add_le _ _) (by rw [abs_of_nonneg (mul_nonneg hKlin.le hlam)])
    have hsum : (1 + |w + s|) ^ α ≤ (1 + K_lin * lam) + |w - wstar| := by linarith
    have hmul_e := mul_le_mul_of_nonneg_right hsum (Real.exp_pos (-δ * (w - wstar) ^ 2)).le
    rw [add_mul] at hmul_e
    exact hmul_e
  have heval : ∫ w, (stdGaussPDF w * B_t1 +
      A_c * E_lam * ((1 + K_lin * lam) * Real.exp (-δ * (w - wstar) ^ 2) +
        |w - wstar| * Real.exp (-δ * (w - wstar) ^ 2))) =
      B_t1 + A_c * E_lam * ((1 + K_lin * lam) * I0 + I1) := by
    rw [integral_add h1_int h2_int, integral_mul_const, integral_stdGaussPDF, one_mul,
      integral_const_mul]
    congr 2
    rw [integral_sub_right_eq_self (fun u => (1 + K_lin * lam) * Real.exp (-δ * u ^ 2) +
      |u| * Real.exp (-δ * u ^ 2)) wstar,
      integral_add (hI0_int.const_mul _) hI1_int, integral_const_mul]
  rw [heval] at hle_dom
  have hterm1 : B_t1 ≤ B_t1 * (1 + lam) * E_lam := by
    have h12 : 1 ≤ (1 + lam) * E_lam := by nlinarith
    have := mul_le_mul_of_nonneg_left h12 hBt1_pos.le
    linarith
  have hterm2 : (1 + K_lin * lam) * I0 + I1 ≤ ((1 + K_lin) * I0 + I1) * (1 + lam) := by
    have : 1 + K_lin * lam ≤ (1 + K_lin) * (1 + lam) := by nlinarith
    nlinarith
  have hterm2' : A_c * E_lam * ((1 + K_lin * lam) * I0 + I1) ≤
      A_c * ((1 + K_lin) * I0 + I1) * (1 + lam) * E_lam := by
    have := mul_le_mul_of_nonneg_left hterm2 (mul_nonneg hAc.le hElam_pos.le)
    linarith
  have hcomb : B_t1 + A_c * E_lam * ((1 + K_lin * lam) * I0 + I1) ≤
      C_up * (1 + lam) * E_lam := by
    have hadd := add_le_add hterm1 hterm2'
    calc B_t1 + A_c * E_lam * ((1 + K_lin * lam) * I0 + I1)
        ≤ B_t1 * (1 + lam) * E_lam + A_c * ((1 + K_lin) * I0 + I1) * (1 + lam) * E_lam := hadd
      _ = (B_t1 + A_c * ((1 + K_lin) * I0 + I1)) * (1 + lam) * E_lam := by ring
      _ = C_up * (1 + lam) * E_lam := rfl
  exact le_trans hle_dom hcomb

/-- **Theorem 4(2b) (Exact Exponential Law `r_c^{GC}(β) = 0` & `O(T) ↔ r(T) = O(L₂^{-1/2})`):**
For `k > 0`, `β > 2 k`:
1. Exact logarithmic growth rate: `log(F_{k, β}(λ)) / λ² → 2 k³ / (β - 2 k)` as `λ → +∞`;
2. Zero critical correlation `r_c^{GC}(β) = 0`: for every fixed `ρ > 0`, `F_{k, β}(ρ √L₂) → +∞`;
3. Exact `O(T)` threshold: for `λ_n ≥ 0`, `F_{k, β}(λ_n)` is bounded iff `λ_n` is bounded. -/
theorem gaussian_copula_rc_zero_and_O_T_iff {k β : ℝ} (hk : 0 < k) (hβ : 2 * k < β) :
    Tendsto (fun lam => Real.log (girsanovTiltedF k β lam) / lam ^ 2) atTop
      (𝓝 (2 * k ^ 3 / (β - 2 * k)))
    ∧ (∀ ρ : ℝ, 0 < ρ →
        Tendsto (fun L_2 => girsanovTiltedF k β (ρ * Real.sqrt L_2)) atTop atTop)
    ∧ (∀ lam : ℕ → ℝ, (∀ n, 0 ≤ lam n) →
        ((∃ M : ℝ, ∀ n, girsanovTiltedF k β (lam n) ≤ M) ↔
         (∃ C : ℝ, ∀ n, lam n ≤ C))) := by
  have hβ_pos : 0 < β := by linarith
  have hβ2_pos : 0 < β - 2 * k := by linarith
  set α : ℝ := 2 * k / β
  set rate : ℝ := 2 * k ^ 3 / (β - 2 * k)
  have hrate_pos : 0 < rate := by positivity
  have hα0 : 0 < α := div_pos (by linarith) hβ_pos
  have hα1 : α < 1 := (div_lt_one hβ_pos).mpr hβ
  have h1α : 0 < 1 - α := by linarith
  rcases girsanovTiltedF_upper_bound hk hβ with ⟨C_up, hCup, hup⟩
  set c_lo : ℝ := (Real.sqrt (2 * Real.pi))⁻¹ * (Real.sqrt (2 * Real.pi)) ^ α *
    Real.exp (-(1 - α) / 2)
  have hclo_pos : 0 < c_lo := by positivity
  set κ : ℝ := k * Real.sqrt 2 / (1 - α)
  have hκ_pos : 0 < κ := by positivity
  have hinv_sq : Tendsto (fun lam : ℝ => (lam ^ 2)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_pow_atTop (by norm_num : 2 ≠ 0))
  have hlog_tendsto : Tendsto (fun lam => Real.log (girsanovTiltedF k β lam) / lam ^ 2)
      atTop (𝓝 rate) := by
    have hlo_t : Tendsto (fun lam : ℝ => (Real.log (c_lo * κ ^ α) + α * Real.log lam) / lam ^ 2 + rate)
        atTop (𝓝 rate) := by
      have h1 : Tendsto (fun lam : ℝ => Real.log (c_lo * κ ^ α) / lam ^ 2) atTop (𝓝 0) := by
        simpa [div_eq_mul_inv] using hinv_sq.const_mul (Real.log (c_lo * κ ^ α))
      have h2 : Tendsto (fun lam : ℝ => Real.log lam / lam ^ 2) atTop (𝓝 0) := by
        have hlog1 : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) := by
          simpa [Real.rpow_one] using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
        have hmul := hlog1.mul tendsto_inv_atTop_zero
        simpa [div_eq_mul_inv, sq, mul_assoc] using hmul
      have h3 : Tendsto (fun lam : ℝ => (Real.log (c_lo * κ ^ α) + α * Real.log lam) / lam ^ 2)
          atTop (𝓝 0) := by
        have := h1.add (h2.const_mul α)
        simpa [add_div, mul_div_assoc] using this
      simpa using h3.add_const rate
    have hup_t : Tendsto (fun lam : ℝ => (Real.log C_up + Real.log (1 + lam)) / lam ^ 2 + rate)
        atTop (𝓝 rate) := by
      have h1 : Tendsto (fun lam : ℝ => Real.log C_up / lam ^ 2) atTop (𝓝 0) := by
        simpa [div_eq_mul_inv] using hinv_sq.const_mul (Real.log C_up)
      have h2 : Tendsto (fun lam : ℝ => Real.log (1 + lam) / lam ^ 2) atTop (𝓝 0) := by
        have hdom : Tendsto (fun lam : ℝ => (1 + lam) / lam ^ 2) atTop (𝓝 0) := by
          have ha : Tendsto (fun lam : ℝ => (1 : ℝ) / lam ^ 2) atTop (𝓝 0) := by
            simpa [one_div] using hinv_sq
          have hb : Tendsto (fun lam : ℝ => (1 : ℝ) / lam) atTop (𝓝 0) := by
            simpa [one_div] using tendsto_inv_atTop_zero
          have hc : Tendsto (fun lam : ℝ => (1 : ℝ) / lam ^ 2 + 1 / lam) atTop (𝓝 0) := by
            simpa using ha.add hb
          refine hc.congr' ?_
          filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
          field_simp [hx.ne']
        refine squeeze_zero' ?_ ?_ hdom
        · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
          exact div_nonneg (Real.log_nonneg (by linarith)) (sq_nonneg x)
        · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
          exact div_le_div_of_nonneg_right (le_trans (Real.log_le_sub_one_of_pos (by linarith))
            (by linarith)) (sq_nonneg x)
      have h3 : Tendsto (fun lam : ℝ => (Real.log C_up + Real.log (1 + lam)) / lam ^ 2)
          atTop (𝓝 0) := by
        simpa [add_div] using h1.add h2
      simpa using h3.add_const rate
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_t hup_t ?_ ?_
    · filter_upwards [eventually_gt_atTop (1 : ℝ)] with lam hlam
      have hlam_pos : 0 < lam := by linarith
      have hlb := (girsanovTiltedF_lower_bound hk hβ hlam_pos).2
      have hbase_pos : 0 < c_lo * (k * Real.sqrt 2 * lam / (1 - α)) ^ α *
          Real.exp (rate * lam ^ 2) := by positivity
      have hlog_le := Real.log_le_log hbase_pos hlb
      have hlog_eq : Real.log (c_lo * (k * Real.sqrt 2 * lam / (1 - α)) ^ α *
          Real.exp (rate * lam ^ 2)) =
          Real.log (c_lo * κ ^ α) + α * Real.log lam + rate * lam ^ 2 := by
        have hrew : k * Real.sqrt 2 * lam / (1 - α) = κ * lam := by dsimp [κ]; ring
        rw [hrew, Real.mul_rpow hκ_pos.le hlam_pos.le, ← mul_assoc,
          Real.log_mul (by positivity) (Real.exp_pos _).ne',
          Real.log_mul (by positivity) (Real.rpow_pos_of_pos hlam_pos _).ne',
          Real.log_rpow hlam_pos, Real.log_exp]
      rw [hlog_eq] at hlog_le
      have hdiv := div_le_div_of_nonneg_right hlog_le (sq_nonneg lam)
      have hsimp : (Real.log (c_lo * κ ^ α) + α * Real.log lam + rate * lam ^ 2) / lam ^ 2 =
          (Real.log (c_lo * κ ^ α) + α * Real.log lam) / lam ^ 2 + rate := by
        field_simp [hlam_pos.ne']
      linarith
    · filter_upwards [eventually_gt_atTop (1 : ℝ)] with lam hlam
      have hlam_pos : 0 < lam := by linarith
      have hlb := (girsanovTiltedF_lower_bound hk hβ hlam_pos).2
      have hF_pos : 0 < girsanovTiltedF k β lam := lt_of_lt_of_le (by positivity) hlb
      have hlog_le := Real.log_le_log hF_pos (hup lam hlam_pos.le)
      have hlog_eq : Real.log (C_up * (1 + lam) * Real.exp (rate * lam ^ 2)) =
          Real.log C_up + Real.log (1 + lam) + rate * lam ^ 2 := by
        rw [Real.log_mul (by positivity) (Real.exp_pos _).ne',
          Real.log_mul hCup.ne' (by linarith), Real.log_exp]
      rw [hlog_eq] at hlog_le
      have hdiv := div_le_div_of_nonneg_right hlog_le (sq_nonneg lam)
      have hsimp : (Real.log C_up + Real.log (1 + lam) + rate * lam ^ 2) / lam ^ 2 =
          (Real.log C_up + Real.log (1 + lam)) / lam ^ 2 + rate := by
        field_simp [hlam_pos.ne']
      linarith
  have hF_atTop : Tendsto (fun lam => girsanovTiltedF k β lam) atTop atTop := by
    have hlb_t : Tendsto (fun lam : ℝ => c_lo * (κ * 1) ^ α * Real.exp (rate * lam ^ 2))
        atTop atTop := by
      have h1 := (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).const_mul_atTop hrate_pos
      exact (Real.tendsto_exp_atTop.comp h1).const_mul_atTop (by positivity)
    refine tendsto_atTop_mono' atTop ?_ hlb_t
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with lam hlam
    have hlam_pos : 0 < lam := by linarith
    have hlb := (girsanovTiltedF_lower_bound hk hβ hlam_pos).2
    have hrew : k * Real.sqrt 2 * lam / (1 - α) = κ * lam := by dsimp [κ]; ring
    rw [hrew] at hlb
    have hmono : (κ * 1) ^ α ≤ (κ * lam) ^ α :=
      Real.rpow_le_rpow (by positivity) (by nlinarith) hα0.le
    exact le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmono hclo_pos.le)
      (Real.exp_pos _).le) hlb
  refine ⟨hlog_tendsto, ?_, ?_⟩
  · intro ρ hρ
    have hsr : Tendsto (fun L_2 : ℝ => ρ * Real.sqrt L_2) atTop atTop :=
      (tendsto_atTop_atTop.mpr fun b => ⟨max 0 b ^ 2, fun x hx => by
        have h1 : max 0 b ≤ Real.sqrt x := by
          rw [← Real.sqrt_sq (le_max_left 0 b)]; exact Real.sqrt_le_sqrt hx
        exact le_trans (le_max_right 0 b) h1⟩).const_mul_atTop hρ
    exact hF_atTop.comp hsr
  · intro lam hlam_nn
    constructor
    · rintro ⟨M, hM⟩
      rcases (tendsto_atTop_atTop.mp hF_atTop) (M + 1) with ⟨C, hC⟩
      refine ⟨max C 0, fun n => ?_⟩
      by_contra hgt; push Not at hgt
      have h1 := hC (lam n) (le_trans (le_max_left C 0) hgt.le)
      have h2 := hM n; linarith
    · rintro ⟨C, hC⟩
      set C0 := max C 0
      refine ⟨C_up * (1 + C0) * Real.exp (rate * C0 ^ 2), fun n => ?_⟩
      have hleC0 : lam n ≤ C0 := le_trans (hC n) (le_max_left C 0)
      have h1 := hup (lam n) (hlam_nn n)
      have h2 : 1 + lam n ≤ 1 + C0 := by linarith
      have h3 : (lam n) ^ 2 ≤ C0 ^ 2 := by nlinarith [hlam_nn n]
      have h4 : Real.exp (rate * (lam n) ^ 2) ≤ Real.exp (rate * C0 ^ 2) :=
        Real.exp_le_exp.mpr (by nlinarith)
      exact le_trans h1 (mul_le_mul (mul_le_mul_of_nonneg_left h2 hCup.le) h4
        (Real.exp_pos _).le (by positivity))

/-- Concrete non-vacuity witness for `GaussianCopulaGirsanov`:
exact GUE `β = 3, k = 1` Girsanov tilting identity at `L₂ = 4, ρ = 1/2` and positivity of
`F_{1, 3}(1)`. -/
example :
    (∫ p, Real.exp (2 * 1 * (G_gc 4 (1 / 2) p + E_gc 3 p)) ∂(stdGauss.prod stdGauss)) /
      (∫ p, Real.exp (2 * 1 * G_gc 4 (1 / 2) p) ∂(stdGauss.prod stdGauss)) =
      girsanovTiltedF 1 3 ((1 / 2) * Real.sqrt 4)
    ∧ 0 < girsanovTiltedF 1 3 1 := by
  have hlb := girsanovTiltedF_lower_bound (k := 1) (β := 3) (lam := 1)
    (by norm_num) (by norm_num) (by norm_num)
  exact ⟨gaussian_copula_girsanov_tilting_identity (by norm_num) (by norm_num)
    (by norm_num) (by norm_num),
    lt_of_lt_of_le (by have hc := hlb.1; positivity) hlb.2⟩

end MultiscaleBulk.Obstructions
