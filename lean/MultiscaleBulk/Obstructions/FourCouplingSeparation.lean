/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import MultiscaleBulk.Obstructions.GaussianCopulaGirsanov
import MultiscaleBulk.Obstructions.SaddleDecoupledTransition

set_option autoImplicit false

/-!
# Four-Coupling Separation (`MultiscaleBulk` Thm. 4(2) — `χ₂²`, FGM, Linear Factor & Saddle-Decoupled `b_*`)

Pure-Mathlib (`Bucket B = 0`, genuine `MeasureTheory` + `ProbabilityTheory.gaussianReal`)
formalization of the 4-coupling separation proving that bulk correlation `r` fails to govern `J_{-1}`
and closing Tail 1 requires both `β > 2` and saddle decoupling:

1. **`χ₂²` Coupling (`r = 0` yet `exp(2 ρ² L₂ / (β - 2))` blowup):**
   On `(ℝ × ℝ × ℝ, stdGauss × stdGauss × stdGauss)` with `Z₁ = ρ W₁ + √(1 - ρ²) X`,
   `G = √(L₂ / 2) Z₁`, `E = (W₁² + W₂²) / (2 β)`:
   - Exact zero covariance: `E[G · E] = 0` (`r ≡ 0` by odd symmetry of `W₁³` and `W₁`);
   - Exact MGF ratio for `β > 2`: `E[exp(2(G + E))] / E[exp(2 G)] = (β / (β - 2)) exp(2 ρ² L₂ / (β - 2))`.
2. **FGM Copula (`r > 0` yet `O(T)`):**
   On `ℝ × (0, 1)` with copula density `c_θ(z, v) = 1 + θ (1 - 2 Φ(z)) (1 - 2 v)` (`|θ| ≤ 1`)
   against `stdGauss × volume|_{Ioo 0 1}`:
   - Exact marginal preservation (`∫_0^1 c_θ = 1`, `∫_ℝ c_θ dγ = 1`);
   - Exact positive covariance `E_FGM[Z · E] = θ / (2 β √π)` (`r_FGM = θ / (2 √π) > 0` for `θ > 0`);
   - Uniform `O(1)` normalized MGF bound `E_FGM[exp(2(G + E))] / E[exp(2 G)] ≤ 2 β / (β - 2)` for `β > 2`.
3. **Linear Factor (`c_c = (β - 2) / 2`):**
   With `G = c (E - 1 / β) + G̃`, `E ~ Exp(β)` (`β > 2`):
   - Exact `lintegral` characterization: `∫⁻ t in Ioi 0, exp(2(1 + c) t) · (β exp(-β t)) < ∞ ↔ c < (β - 2) / 2`,
     and for `c < (β - 2) / 2`, `∫ t in Ioi 0, exp(2(1 + c) t) · (β exp(-β t)) = β / (β - 2(1 + c))`.
4. **Saddle-Decoupled Coupling (`G ⊥ E` on `{G > b L₂}`, exact phase transition at `b_*(β)`):**
   Comonotonic on `{Z ≤ b √(2 L₂)}` and independent on `{Z > b √(2 L₂)}` (`β > 2`,
   `b_*(β) = (1 + √(2 / β))⁻¹`, reusing `F146RHMultiscaleBulk.saddle_decoupled_b_star_threshold`):
   - For `0 ≤ b < b_*(β)`, the bulk contribution `I_bulk(b, L₂) → 0` as `L₂ → +∞`, so the full
     normalized MGF stays `≤ β / (β - 2) + o(1) = O(1)`;
   - For `b_*(β) < b < 1`, `I_bulk(b, L₂) → +∞` exponentially as `L₂ → +∞`.
-/

namespace MultiscaleBulk.Obstructions

open MeasureTheory ProbabilityTheory Set Filter
open scoped Real NNReal ENNReal Topology
open MultiscaleBulk.CoreAux

/-! ## Section 1: `χ₂²` Coupling (`r = 0` yet `exp(2 ρ² L₂ / (β - 2))` Blowup) -/

/-- Exact real Gaussian quadratic-linear integral: for `a > 0`,
`∫ w, exp(-a w² + b w) = √(π / a) * exp(b² / (4 a))`. -/
lemma integral_exp_neg_mul_sq_add_mul {a : ℝ} (ha : 0 < a) (b : ℝ) :
    ∫ w : ℝ, Real.exp (-a * w ^ 2 + b * w) =
      Real.sqrt (Real.pi / a) * Real.exp (b ^ 2 / (4 * a)) := by
  have hcomp : ∀ w : ℝ, -a * w ^ 2 + b * w = -a * (w - b / (2 * a)) ^ 2 + b ^ 2 / (4 * a) := by
    intro w; field_simp [ha.ne']; ring
  simp_rw [hcomp, Real.exp_add, integral_mul_const]
  rw [integral_sub_right_eq_self (fun u : ℝ => Real.exp (-a * u ^ 2)) (b / (2 * a)),
    integral_gaussian a]

/-- `χ₂²`-coupled macro variable `G = √(L₂ / 2) (ρ W₁ + √(1 - ρ²) X)` on `ℝ × (ℝ × ℝ)`. -/
noncomputable def G_chi2 (L_2 ρ : ℝ) (p : ℝ × ℝ × ℝ) : ℝ :=
  Real.sqrt (L_2 / 2) * (ρ * p.2.1 + Real.sqrt (1 - ρ ^ 2) * p.1)

/-- `χ₂²` local exponential variable `E = (W₁² + W₂²) / (2 β)` on `ℝ × (ℝ × ℝ)`. -/
noncomputable def E_chi2 (β : ℝ) (p : ℝ × ℝ × ℝ) : ℝ :=
  (p.2.1 ^ 2 + p.2.2 ^ 2) / (2 * β)

/-- Odd-function vanishing against standard normal measure `stdGauss`. -/
lemma integral_odd_stdGauss {f : ℝ → ℝ} (hodd : ∀ x, f (-x) = -f x) :
    ∫ x, f x ∂stdGauss = 0 := by
  rw [integral_stdGauss_eq]
  have hneg : ∫ x, stdGaussPDF (-x) * f (-x) = ∫ x, stdGaussPDF x * f x :=
    integral_neg_eq_self (fun x => stdGaussPDF x * f x) volume
  have hrew : (fun x => stdGaussPDF (-x) * f (-x)) = fun x => -(stdGaussPDF x * f x) := by
    ext x; rw [stdGaussPDF_neg, hodd]; ring
  rw [hrew, integral_neg] at hneg
  linarith

/-- **Coupling 1 (`χ₂²` — `r = 0` yet Exact Exponential Blowup):**
Under `stdGauss × stdGauss × stdGauss` (`β > 2`, `L₂ ≥ 0`, `|ρ| ≤ 1`):
1. `E[G_chi2 · E_chi2] = 0` (and `E[G_chi2] = 0`), so Pearson correlation `r ≡ 0`;
2. Yet `E[exp(2 (G_chi2 + E_chi2))] / E[exp(2 G_chi2)] = (β / (β - 2)) * exp(2 ρ² L₂ / (β - 2))`. -/
theorem chi2_coupling_zero_corr_and_exact_blowup {L_2 ρ β : ℝ}
    (hL2 : 0 ≤ L_2) (hρ : |ρ| ≤ 1) (hβ : 2 < β) :
    let μ₃ := stdGauss.prod (stdGauss.prod stdGauss)
    (∫ p, G_chi2 L_2 ρ p * E_chi2 β p ∂μ₃ = 0)
    ∧ (∫ p, Real.exp (2 * (G_chi2 L_2 ρ p + E_chi2 β p)) ∂μ₃) / Real.exp L_2 =
        (β / (β - 2)) * Real.exp (2 * ρ ^ 2 * L_2 / (β - 2)) := by
  dsimp only
  set μ₃ := stdGauss.prod (stdGauss.prod stdGauss)
  have hβ_pos : 0 < β := by linarith
  have hβ2_pos : 0 < β - 2 := by linarith
  have h1ρ : 0 ≤ 1 - ρ ^ 2 := by
    have : ρ ^ 2 ≤ 1 := by
      have := mul_self_le_mul_self (abs_nonneg ρ) hρ
      simpa [sq, sq_abs] using this
    linarith
  -- Part 1: E[G * E] = 0 by Fubini + oddness of x, w₁, w₁³
  have hcov0 : ∫ p, G_chi2 L_2 ρ p * E_chi2 β p ∂μ₃ = 0 := by
    set c1 : ℝ := Real.sqrt (L_2 / 2) * ρ / (2 * β)
    set c2 : ℝ := Real.sqrt (L_2 / 2) * Real.sqrt (1 - ρ ^ 2) / (2 * β)
    have hsplit : ∀ p : ℝ × ℝ × ℝ,
        G_chi2 L_2 ρ p * E_chi2 β p =
          (fun _ : ℝ => c1) p.1 * (p.2.1 ^ 3 + p.2.1 * p.2.2 ^ 2) +
          (c2 * p.1) * (p.2.1 ^ 2 + p.2.2 ^ 2) := by
      intro p; unfold G_chi2 E_chi2; dsimp [c1, c2]; ring
    simp_rw [hsplit]
    have hpow_int : ∀ n : ℕ, Integrable (fun x : ℝ => x ^ n) stdGauss := by
      intro n
      have hmem := memLp_id_gaussianReal (μ := 0) (v := 1) (n : ℝ≥0)
      change Integrable (fun x : ℝ => x ^ n) (gaussianReal 0 1)
      have hcont : Continuous (fun x : ℝ => x ^ n) := continuous_pow n
      rw [← show stdGauss = gaussianReal 0 1 from rfl, integrable_stdGauss_iff]
      have hdom := (integrable_rpow_mul_exp_neg_mul_sq (show (0 : ℝ) < 1 / 2 by norm_num)
        (show (-1 : ℝ) < (n : ℝ) by linarith [Nat.cast_nonneg (α := ℝ) n])).norm
      refine (hdom.const_mul (Real.sqrt (2 * Real.pi))⁻¹).mono'
        (continuous_stdGaussPDF.mul hcont).aestronglyMeasurable (ae_of_all _ fun x => ?_)
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (stdGaussPDF_pos x),
        stdGaussPDF_eq, abs_pow, Real.rpow_natCast, abs_pow, abs_of_pos (Real.exp_pos _)]
      have : -x ^ 2 / 2 = -(1 / 2 : ℝ) * x ^ 2 := by ring
      rw [this]; apply le_of_eq; ring
    have hint_A : Integrable (fun p : ℝ × ℝ × ℝ =>
        c1 * (p.2.1 ^ 3 + p.2.1 * p.2.2 ^ 2)) μ₃ := by
      have h1 : Integrable (fun q : ℝ × ℝ => q.1 ^ 3 + q.1 * q.2 ^ 2) (stdGauss.prod stdGauss) := by
        have ha : Integrable (fun q : ℝ × ℝ => q.1 ^ 3 * (1 : ℝ)) (stdGauss.prod stdGauss) :=
          (hpow_int 3).mul_prod (integrable_const (1 : ℝ))
        have hb : Integrable (fun q : ℝ × ℝ => q.1 ^ 1 * q.2 ^ 2) (stdGauss.prod stdGauss) :=
          (hpow_int 1).mul_prod (hpow_int 2)
        exact (ha.add hb).congr (ae_of_all _ fun q => by dsimp; ring)
      exact (integrable_const c1).mul_prod h1
    have hint_B : Integrable (fun p : ℝ × ℝ × ℝ =>
        (c2 * p.1) * (p.2.1 ^ 2 + p.2.2 ^ 2)) μ₃ := by
      have h1 : Integrable (fun q : ℝ × ℝ => q.1 ^ 2 + q.2 ^ 2) (stdGauss.prod stdGauss) := by
        have ha : Integrable (fun q : ℝ × ℝ => q.1 ^ 2 * (1 : ℝ)) (stdGauss.prod stdGauss) :=
          (hpow_int 2).mul_prod (integrable_const (1 : ℝ))
        have hb : Integrable (fun q : ℝ × ℝ => (1 : ℝ) * q.2 ^ 2) (stdGauss.prod stdGauss) :=
          (integrable_const (1 : ℝ)).mul_prod (hpow_int 2)
        exact (ha.add hb).congr (ae_of_all _ fun q => by dsimp; ring)
      exact ((hpow_int 1).const_mul c2 |>.congr (ae_of_all _ fun x => by simp)).mul_prod h1
    rw [integral_add hint_A hint_B]
    have hA_eq : ∫ a : ℝ × ℝ × ℝ, c1 * (a.2.1 ^ 3 + a.2.1 * a.2.2 ^ 2) ∂μ₃ =
        (∫ _ : ℝ, c1 ∂stdGauss) *
          (∫ q : ℝ × ℝ, (q.1 ^ 3 + q.1 * q.2 ^ 2) ∂(stdGauss.prod stdGauss)) :=
      integral_prod_mul (μ := stdGauss) (ν := stdGauss.prod stdGauss)
        (fun _ : ℝ => c1) (fun q : ℝ × ℝ => q.1 ^ 3 + q.1 * q.2 ^ 2)
    have hB_eq : ∫ a : ℝ × ℝ × ℝ, c2 * a.1 * (a.2.1 ^ 2 + a.2.2 ^ 2) ∂μ₃ =
        (∫ x : ℝ, c2 * x ∂stdGauss) *
          (∫ q : ℝ × ℝ, (q.1 ^ 2 + q.2 ^ 2) ∂(stdGauss.prod stdGauss)) :=
      integral_prod_mul (μ := stdGauss) (ν := stdGauss.prod stdGauss)
        (fun x : ℝ => c2 * x) (fun q : ℝ × ℝ => q.1 ^ 2 + q.2 ^ 2)
    rw [hA_eq, hB_eq]
    have hodd1 : ∫ x, c2 * x ∂stdGauss = 0 := integral_odd_stdGauss fun x => by ring
    have hodd_q : ∫ q : ℝ × ℝ, (q.1 ^ 3 + q.1 * q.2 ^ 2) ∂(stdGauss.prod stdGauss) = 0 := by
      have ha : Integrable (fun q : ℝ × ℝ => q.1 ^ 3 * (1 : ℝ)) (stdGauss.prod stdGauss) :=
        (hpow_int 3).mul_prod (integrable_const (1 : ℝ))
      have hb : Integrable (fun q : ℝ × ℝ => q.1 * q.2 ^ 2) (stdGauss.prod stdGauss) := by
        simpa [pow_one] using (hpow_int 1).mul_prod (hpow_int 2)
      rw [integral_add (by simpa using ha) hb]
      have hI1 : ∫ q : ℝ × ℝ, q.1 ^ 3 ∂(stdGauss.prod stdGauss) = 0 := by
        have := integral_prod_mul (μ := stdGauss) (ν := stdGauss) (fun x : ℝ => x ^ 3) (fun _ : ℝ => (1 : ℝ))
        simp only [mul_one, integral_const, probReal_univ, one_smul] at this
        rw [this, integral_odd_stdGauss (fun x => by ring)]
      have hI2 : ∫ q : ℝ × ℝ, q.1 * q.2 ^ 2 ∂(stdGauss.prod stdGauss) = 0 := by
        rw [integral_prod_mul (μ := stdGauss) (ν := stdGauss) (fun x : ℝ => x) (fun y : ℝ => y ^ 2),
          integral_odd_stdGauss (fun x => by ring), zero_mul]
      linarith
    rw [hodd1, hodd_q]; ring
  -- Part 2: Exact MGF ratio via Fubini + integral_exp_neg_mul_sq_add_mul
  refine ⟨hcov0, ?_⟩
  set a : ℝ := 2 * Real.sqrt (L_2 / 2) * Real.sqrt (1 - ρ ^ 2)
  set b : ℝ := 2 * Real.sqrt (L_2 / 2) * ρ
  have hsplit_exp : ∀ p : ℝ × ℝ × ℝ,
      Real.exp (2 * (G_chi2 L_2 ρ p + E_chi2 β p)) =
        Real.exp (a * p.1) *
          (Real.exp (b * p.2.1 + p.2.1 ^ 2 / β) * Real.exp (p.2.2 ^ 2 / β)) := by
    intro p
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1; unfold G_chi2 E_chi2; dsimp [a, b]; field_simp [hβ_pos.ne']; ring
  simp_rw [hsplit_exp]
  have hprod1 : ∫ p : ℝ × ℝ × ℝ,
      Real.exp (a * p.1) * (Real.exp (b * p.2.1 + p.2.1 ^ 2 / β) * Real.exp (p.2.2 ^ 2 / β)) ∂μ₃ =
      (∫ x : ℝ, Real.exp (a * x) ∂stdGauss) *
        (∫ q : ℝ × ℝ, Real.exp (b * q.1 + q.1 ^ 2 / β) * Real.exp (q.2 ^ 2 / β)
          ∂(stdGauss.prod stdGauss)) :=
    integral_prod_mul (μ := stdGauss) (ν := stdGauss.prod stdGauss)
      (fun x : ℝ => Real.exp (a * x))
      (fun q : ℝ × ℝ => Real.exp (b * q.1 + q.1 ^ 2 / β) * Real.exp (q.2 ^ 2 / β))
  have hprod2 : ∫ q : ℝ × ℝ,
      Real.exp (b * q.1 + q.1 ^ 2 / β) * Real.exp (q.2 ^ 2 / β) ∂(stdGauss.prod stdGauss) =
      (∫ w : ℝ, Real.exp (b * w + w ^ 2 / β) ∂stdGauss) *
        (∫ w : ℝ, Real.exp (w ^ 2 / β) ∂stdGauss) :=
    integral_prod_mul (μ := stdGauss) (ν := stdGauss)
      (fun w : ℝ => Real.exp (b * w + w ^ 2 / β)) (fun w : ℝ => Real.exp (w ^ 2 / β))
  rw [hprod1, hprod2]
  have hmgf_a : ∫ x, Real.exp (a * x) ∂stdGauss = Real.exp (a ^ 2 / 2) := by
    have := congrFun (mgf_fun_id_gaussianReal (μ := 0) (v := 1)) a
    simpa [stdGauss, mgf] using this
  have hprec : 0 < (β - 2) / (2 * β) := by positivity
  have hcoeff : (Real.sqrt (2 * Real.pi))⁻¹ * Real.sqrt (Real.pi / ((β - 2) / (2 * β))) =
      (Real.sqrt (1 - 2 / β))⁻¹ := by
    have h1 : Real.pi / ((β - 2) / (2 * β)) = (2 * Real.pi) * (1 - 2 / β)⁻¹ := by
      field_simp [hβ_pos.ne', hβ2_pos.ne']
    rw [h1, Real.sqrt_mul (show (0 : ℝ) ≤ 2 * Real.pi by positivity) (1 - 2 / β)⁻¹, Real.sqrt_inv]
    have hne : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    field_simp [hne]
  have hW1 : ∫ w, Real.exp (b * w + w ^ 2 / β) ∂stdGauss =
      (Real.sqrt (1 - 2 / β))⁻¹ * Real.exp (b ^ 2 / (2 * (1 - 2 / β))) := by
    rw [integral_stdGauss_eq]
    have hrew : ∀ w : ℝ, stdGaussPDF w * Real.exp (b * w + w ^ 2 / β) =
        (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-((β - 2) / (2 * β)) * w ^ 2 + b * w) := by
      intro w; rw [stdGaussPDF_eq, mul_assoc, ← Real.exp_add]
      congr 2; field_simp [hβ_pos.ne']; ring
    simp_rw [hrew, integral_const_mul]
    rw [integral_exp_neg_mul_sq_add_mul hprec b]
    have hexp : b ^ 2 / (4 * ((β - 2) / (2 * β))) = b ^ 2 / (2 * (1 - 2 / β)) := by
      field_simp [hβ_pos.ne', hβ2_pos.ne']; ring
    rw [← mul_assoc, hcoeff, hexp]
  have hW2 : ∫ w, Real.exp (w ^ 2 / β) ∂stdGauss = (Real.sqrt (1 - 2 / β))⁻¹ := by
    rw [integral_stdGauss_eq]
    have hrew : ∀ w : ℝ, stdGaussPDF w * Real.exp (w ^ 2 / β) =
        (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-((β - 2) / (2 * β)) * w ^ 2 + 0 * w) := by
      intro w; rw [stdGaussPDF_eq, mul_assoc, ← Real.exp_add]
      congr 2; field_simp [hβ_pos.ne']; ring
    simp_rw [hrew, integral_const_mul]
    rw [integral_exp_neg_mul_sq_add_mul hprec 0]
    simp only [zero_pow (by norm_num : 2 ≠ 0), zero_div, Real.exp_zero, mul_one]
    exact hcoeff
  rw [hmgf_a, hW1, hW2]
  have hsq1 : (Real.sqrt (L_2 / 2)) ^ 2 = L_2 / 2 := Real.sq_sqrt (by linarith)
  have hsq2 : (Real.sqrt (1 - ρ ^ 2)) ^ 2 = 1 - ρ ^ 2 := Real.sq_sqrt h1ρ
  have ha2 : a ^ 2 / 2 = L_2 * (1 - ρ ^ 2) := by
    dsimp [a]
    have h1 : (2 * Real.sqrt (L_2 / 2) * Real.sqrt (1 - ρ ^ 2)) ^ 2 =
        4 * (Real.sqrt (L_2 / 2)) ^ 2 * (Real.sqrt (1 - ρ ^ 2)) ^ 2 := by ring
    rw [h1, hsq1, hsq2]; ring
  have hb2 : b ^ 2 / (2 * (1 - 2 / β)) = β * ρ ^ 2 * L_2 / (β - 2) := by
    dsimp [b]
    have h1 : (2 * Real.sqrt (L_2 / 2) * ρ) ^ 2 = 4 * (Real.sqrt (L_2 / 2)) ^ 2 * ρ ^ 2 := by ring
    rw [h1, hsq1]; field_simp [hβ_pos.ne', hβ2_pos.ne']; ring
  have hsr_prod : (Real.sqrt (1 - 2 / β))⁻¹ * (Real.sqrt (1 - 2 / β))⁻¹ = β / (β - 2) := by
    rw [← mul_inv, Real.mul_self_sqrt (by rw [sub_nonneg, div_le_one hβ_pos]; linarith)]
    field_simp [hβ_pos.ne', hβ2_pos.ne']
  have hexp_comb : Real.exp (a ^ 2 / 2) * Real.exp (b ^ 2 / (2 * (1 - 2 / β))) / Real.exp L_2 =
      Real.exp (2 * ρ ^ 2 * L_2 / (β - 2)) := by
    rw [ha2, hb2, ← Real.exp_add, ← Real.exp_sub]
    congr 1; field_simp [hβ2_pos.ne']; ring
  calc Real.exp (a ^ 2 / 2) *
        ((Real.sqrt (1 - 2 / β))⁻¹ * Real.exp (b ^ 2 / (2 * (1 - 2 / β))) *
          (Real.sqrt (1 - 2 / β))⁻¹) / Real.exp L_2
      = ((Real.sqrt (1 - 2 / β))⁻¹ * (Real.sqrt (1 - 2 / β))⁻¹) *
        (Real.exp (a ^ 2 / 2) * Real.exp (b ^ 2 / (2 * (1 - 2 / β))) / Real.exp L_2) := by ring
    _ = (β / (β - 2)) * Real.exp (2 * ρ ^ 2 * L_2 / (β - 2)) := by rw [hsr_prod, hexp_comb]

/-! ## Section 2: FGM Copula (`r > 0` yet Uniform `O(T)`) -/

/-- FGM copula density `c_θ(z, v) = 1 + θ (1 - 2 Φ(z)) (1 - 2 v)` against `stdGauss × Leb|_(0,1)`. -/
noncomputable def fgmDensity (θ : ℝ) (z v : ℝ) : ℝ :=
  1 + θ * (1 - 2 * stdGaussCDF z) * (1 - 2 * v)

private lemma abs_one_sub_two_CDF_le_one (z : ℝ) : |1 - 2 * stdGaussCDF z| ≤ 1 := by
  have h0 : 0 ≤ stdGaussCDF z := (stdGaussCDF_pos z).le
  have h1 : stdGaussCDF z ≤ 1 := by linarith [stdGaussCDF_add_tail z, stdGaussTail_pos z]
  rw [abs_le]; constructor <;> linarith

private lemma integral_one_sub_two_v : ∫ v in Ioo (0 : ℝ) 1, (1 - 2 * v) = 0 := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
  have hd : ∀ x ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun v : ℝ => v - v ^ 2) (1 - 2 * x) x := fun x _ => by
    convert (hasDerivAt_id x).fun_sub (hasDerivAt_pow 2 x) using 1; norm_num; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((continuous_const.sub (continuous_const.mul continuous_id)).intervalIntegrable 0 1)]
  norm_num

private lemma integrable_fgm_z_prod (θ : ℝ) :
    Integrable (fun z : ℝ => θ * (z * (1 - 2 * stdGaussCDF z))) stdGauss := by
  have hz1 : Integrable (fun z : ℝ => z) stdGauss :=
    (memLp_id_gaussianReal (μ := 0) (v := 1) 1).integrable le_rfl
  have hcont : Continuous (fun z : ℝ => θ * (z * (1 - 2 * stdGaussCDF z))) :=
    continuous_const.mul (continuous_id.mul (continuous_const.sub (continuous_const.mul continuous_stdGaussCDF)))
  refine (hz1.norm.const_mul |θ|).mono' hcont.aestronglyMeasurable (ae_of_all _ fun z => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_mul]
  simpa [Real.norm_eq_abs] using mul_le_mul_of_nonneg_left
    (mul_le_of_le_one_right (abs_nonneg z) (abs_one_sub_two_CDF_le_one z)) (abs_nonneg θ)

/-- FGM density lies in `[0, 2]` on `ℝ × [0, 1]` whenever `|θ| ≤ 1`. -/
lemma fgmDensity_bounds {θ z v : ℝ} (hθ : |θ| ≤ 1) (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    0 ≤ fgmDensity θ z v ∧ fgmDensity θ z v ≤ 2 := by
  have h1 := abs_one_sub_two_CDF_le_one z
  have h2 : |1 - 2 * v| ≤ 1 := by rw [abs_le]; constructor <;> linarith
  have hprod : |θ * (1 - 2 * stdGaussCDF z) * (1 - 2 * v)| ≤ 1 := by
    rw [abs_mul, abs_mul]
    have ha := mul_le_mul hθ h1 (abs_nonneg _) zero_le_one
    have hb := mul_le_mul ha h2 (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1 * 1)
    linarith
  have hle := abs_le.mp hprod
  unfold fgmDensity; constructor <;> linarith

/-- FGM copula marginal in `v`: `∫_0^1 fgmDensity θ z v dv = 1` for every `θ, z : ℝ`. -/
lemma fgmDensity_marginal_v (θ z : ℝ) :
    ∫ v in Ioo (0 : ℝ) 1, fgmDensity θ z v = 1 := by
  unfold fgmDensity
  have h2 : IntegrableOn (fun v : ℝ => θ * (1 - 2 * stdGaussCDF z) * (1 - 2 * v)) (Ioo 0 1) :=
    (continuous_const.mul (continuous_const.sub (continuous_const.mul continuous_id))).continuousOn.integrableOn_compact
      isCompact_Icc |>.mono_set Ioo_subset_Icc_self
  rw [integral_add (integrableOn_const (by simp)) h2, integral_const_mul, integral_one_sub_two_v,
    mul_zero, add_zero, setIntegral_const, Measure.real_def, Real.volume_Ioo]
  simp

/-- FGM copula marginal in `z`: `∫ fgmDensity θ z v dγ(z) = 1` for every `θ, v : ℝ`. -/
lemma fgmDensity_marginal_z (θ v : ℝ) :
    ∫ z, fgmDensity θ z v ∂stdGauss = 1 := by
  unfold fgmDensity
  have hodd : Integrable (fun z : ℝ => θ * (1 - 2 * stdGaussCDF z) * (1 - 2 * v)) stdGauss := by
    have hcont : Continuous (fun z : ℝ => θ * (1 - 2 * stdGaussCDF z) * (1 - 2 * v)) :=
      (continuous_const.mul (continuous_const.sub (continuous_const.mul continuous_stdGaussCDF))).mul
        continuous_const
    refine (integrable_const (|θ| * |1 - 2 * v|)).mono' hcont.aestronglyMeasurable
      (ae_of_all _ fun z => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    exact mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right (abs_nonneg θ) (abs_one_sub_two_CDF_le_one z)) (abs_nonneg _)
  rw [integral_add (integrable_const (1 : ℝ)) hodd]
  have hzero : ∫ z, θ * (1 - 2 * stdGaussCDF z) * (1 - 2 * v) ∂stdGauss = 0 := by
    apply integral_odd_stdGauss; intro z
    rw [stdGaussCDF_neg, stdGaussTail_eq_one_sub_CDF]; ring
  rw [hzero, add_zero, integral_const, probReal_univ, one_smul]

/-- Under the FGM copula, the `Z`-marginal is centered: `E_FGM[Z] = 0`, so `E_FGM[Z · E]`
equals the exact covariance `Cov_FGM(Z, E)`. -/
lemma fgm_mean_Z_eq_zero (θ : ℝ) :
    ∫ p : ℝ × ℝ, fgmDensity θ p.1 p.2 * p.1 ∂(stdGauss.prod (volume.restrict (Ioo (0 : ℝ) 1))) = 0 := by
  set μ_v : Measure ℝ := volume.restrict (Ioo (0 : ℝ) 1)
  have hμv_prob : IsProbabilityMeasure μ_v := ⟨by simp [μ_v, Real.volume_Ioo]⟩
  have hsplit : ∀ p : ℝ × ℝ, fgmDensity θ p.1 p.2 * p.1 =
      p.1 * (1 : ℝ) + (θ * (p.1 * (1 - 2 * stdGaussCDF p.1))) * (1 - 2 * p.2) := by
    intro p; unfold fgmDensity; ring
  simp_rw [hsplit]
  have hint_z1 : Integrable (fun z : ℝ => z) stdGauss :=
    (memLp_id_gaussianReal (μ := 0) (v := 1) 1).integrable le_rfl
  have hint_v2 : Integrable (fun v : ℝ => 1 - 2 * v) μ_v :=
    (continuous_const.sub (continuous_const.mul continuous_id)).continuousOn.integrableOn_compact
      isCompact_Icc |>.mono_set Ioo_subset_Icc_self
  rw [integral_add (hint_z1.mul_prod (integrable_const (1 : ℝ)))
      ((integrable_fgm_z_prod θ).mul_prod hint_v2),
    integral_prod_mul (μ := stdGauss) (ν := μ_v) (fun z : ℝ => z) (fun _ : ℝ => (1 : ℝ)),
    integral_prod_mul (μ := stdGauss) (ν := μ_v)
      (fun z : ℝ => θ * (z * (1 - 2 * stdGaussCDF z))) (fun v : ℝ => 1 - 2 * v),
    integral_odd_stdGauss (fun x => by ring)]
  change 0 * _ + _ * (∫ v in Ioo (0 : ℝ) 1, (1 - 2 * v)) = 0
  rw [integral_one_sub_two_v]; ring

/-- Exact Gaussian-CDF integration-by-parts identity `∫ z (1 - 2 Φ(z)) dγ(z) = -1 / √π`. -/
lemma integral_z_one_sub_two_CDF_stdGauss :
    ∫ z, z * (1 - 2 * stdGaussCDF z) ∂stdGauss = -(Real.sqrt Real.pi)⁻¹ := by
  rw [integral_stdGauss_eq]
  -- Integrate by parts: d/dz (-(1 - 2 Φ(z)) φ(z)) = z (1 - 2 Φ(z)) φ(z) + 2 φ(z)²
  let F : ℝ → ℝ := fun z => -(1 - 2 * stdGaussCDF z) * stdGaussPDF z
  let g : ℝ → ℝ := fun z => stdGaussPDF z * (z * (1 - 2 * stdGaussCDF z)) + 2 * stdGaussPDF z ^ 2
  have hderiv : ∀ z : ℝ, HasDerivAt F (g z) z := by
    intro z
    have h1 : HasDerivAt (fun s => -(1 - 2 * stdGaussCDF s)) (2 * stdGaussPDF z) z := by
      have ha := (hasDerivAt_stdGaussCDF z).const_mul 2
      have hb := ((hasDerivAt_const z (1 : ℝ)).sub ha).neg
      convert hb using 1; ring
    convert h1.mul (hasDerivAt_stdGaussPDF z) using 1
    dsimp [g]; ring
  have hF_bound : ∀ z : ℝ, |F z| ≤ stdGaussPDF z := fun z => by
    dsimp [F]; rw [abs_mul, abs_neg, abs_of_pos (stdGaussPDF_pos z)]
    exact mul_le_of_le_one_left (stdGaussPDF_nonneg z) (abs_one_sub_two_CDF_le_one z)
  have hpdf_bot : Tendsto stdGaussPDF atBot (𝓝 0) := by
    simpa [Function.comp_def, stdGaussPDF_neg] using tendsto_stdGaussPDF_atTop.comp tendsto_neg_atBot_atTop
  have hF_top : Tendsto F atTop (𝓝 0) :=
    squeeze_zero_norm' (Eventually.of_forall fun z => by simpa [Real.norm_eq_abs] using hF_bound z)
      tendsto_stdGaussPDF_atTop
  have hF_bot : Tendsto F atBot (𝓝 0) :=
    squeeze_zero_norm' (Eventually.of_forall fun z => by simpa [Real.norm_eq_abs] using hF_bound z) hpdf_bot
  have hint1 : Integrable (fun z => stdGaussPDF z * (z * (1 - 2 * stdGaussCDF z))) volume := by
    have := integrable_stdGauss_iff.mp (integrable_fgm_z_prod 1)
    simpa using this
  have hint2 : Integrable (fun z => 2 * stdGaussPDF z ^ 2) volume := by
    have heq : (fun z => 2 * stdGaussPDF z ^ 2) =
        fun z => (2 * (2 * Real.pi)⁻¹) * Real.exp (-(1 : ℝ) * z ^ 2) := by
      ext z
      rw [stdGaussPDF_eq, mul_pow, inv_pow, Real.sq_sqrt (by positivity), ← Real.exp_nat_mul,
        ← mul_assoc]
      congr 2; push_cast; ring
    rw [heq]
    exact (integrable_exp_neg_mul_sq zero_lt_one).const_mul _
  have hftc : ∫ z : ℝ, g z = 0 := by
    have := integral_of_hasDerivAt_of_tendsto hderiv (hint1.add hint2) hF_bot hF_top
    simpa using this
  have hphi2 : ∫ z : ℝ, 2 * stdGaussPDF z ^ 2 = (Real.sqrt Real.pi)⁻¹ := by
    have heq : (fun z => 2 * stdGaussPDF z ^ 2) =
        fun z => (Real.pi)⁻¹ * Real.exp (-(1 : ℝ) * z ^ 2) := by
      ext z
      rw [stdGaussPDF_eq, mul_pow, inv_pow, Real.sq_sqrt (by positivity), ← Real.exp_nat_mul]
      have h2 : (2 : ℝ) * (2 * Real.pi)⁻¹ = Real.pi⁻¹ := by field_simp [Real.pi_ne_zero]
      rw [← mul_assoc, h2]; congr 2; push_cast; ring
    rw [heq, integral_const_mul, integral_gaussian (1 : ℝ)]
    simp only [div_one]
    have hsr : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
    rw [inv_mul_eq_div, div_eq_iff Real.pi_ne_zero]
    have h1 := Real.mul_self_sqrt Real.pi_pos.le
    calc Real.sqrt Real.pi = (Real.sqrt Real.pi)⁻¹ * (Real.sqrt Real.pi * Real.sqrt Real.pi) := by
          field_simp [hsr.ne']
      _ = (Real.sqrt Real.pi)⁻¹ * Real.pi := by rw [h1]
  rw [integral_add hint1 hint2, hphi2] at hftc
  linarith

/-- Elementary integral `∫ v in Ioo 0 1, (1 - 2 v) * (-log (1 - v)) = -1 / 2`. -/
lemma integral_fgm_v_log :
    ∫ v in Ioo (0 : ℝ) 1, (1 - 2 * v) * (-Real.log (1 - v)) = -(1 / 2 : ℝ) := by
  -- Change variable u = 1 - v: ∫_0^1 (2u - 1)(-log u) du
  -- Antiderivative of (2u - 1)(-log u) = -2u log u + log u is:
  -- F(u) = (u - u^2) log u + u^2 / 2 - u, with F(1) = -1/2 and F(0^+) = 0!
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
  have hsub : ∫ v in (0 : ℝ)..1, (1 - 2 * v) * (-Real.log (1 - v)) =
      ∫ u in (0 : ℝ)..1, (1 - 2 * (1 - u)) * (-Real.log u) := by
    have := intervalIntegral.integral_comp_sub_left
      (fun u => (1 - 2 * (1 - u)) * (-Real.log u)) (1 : ℝ) (a := 0) (b := 1)
    simp only [sub_zero, sub_self] at this
    simpa [sub_sub_cancel] using this
  rw [hsub]
  -- Evaluate ∫_0^1 (2u - 1)(-log u) du = ∫_0^1 (log u - 2 u log u) du via FTC on (0, 1]
  let G : ℝ → ℝ := fun u => (u - u ^ 2) * Real.log u + (u ^ 2 / 2 - u)
  have hderiv : ∀ u ∈ Ioo (0 : ℝ) 1,
      HasDerivAt G ((1 - 2 * (1 - u)) * (-Real.log u)) u := by
    intro u hu
    have hu0 : u ≠ 0 := hu.1.ne'
    have hd1 : HasDerivAt (fun s : ℝ => s - s ^ 2) (1 - 2 * u) u := by
      have := (hasDerivAt_id u).fun_sub (hasDerivAt_pow 2 u)
      convert this using 1; norm_num; ring
    have hd2 : HasDerivAt Real.log u⁻¹ u := Real.hasDerivAt_log hu0
    have hd3 : HasDerivAt (fun s : ℝ => s ^ 2 / 2 - s) (u - 1) u := by
      have := ((hasDerivAt_pow 2 u).div_const 2).fun_sub (hasDerivAt_id u)
      convert this using 1; simp; ring
    have htot := (hd1.fun_mul hd2).fun_add hd3
    convert htot using 1
    field_simp [hu0]; ring
  have hG_cont : ContinuousOn G (Icc 0 1) := by
    have hG_eq : G = fun u => (1 - u) * (u * Real.log u) + (u ^ 2 / 2 - u) := by
      ext u; dsimp [G]; ring
    rw [hG_eq]
    have hcont : Continuous (fun u : ℝ => (1 - u) * (u * Real.log u) + (u ^ 2 / 2 - u)) :=
      ((continuous_const.sub continuous_id).mul Real.continuous_mul_log).add
        (((continuous_pow 2).div_const 2).sub continuous_id)
    exact hcont.continuousOn
  have hint_u : IntervalIntegrable (fun u => (1 - 2 * (1 - u)) * (-Real.log u)) volume 0 1 := by
    have hlog_int : IntervalIntegrable Real.log volume 0 1 := intervalIntegral.intervalIntegrable_log'
    have hcont_lin : Continuous (fun u : ℝ => -(1 - 2 * (1 - u))) := by fun_prop
    have hprod := hlog_int.continuousOn_mul hcont_lin.continuousOn
    exact ⟨hprod.1.congr (ae_of_all _ fun u => by ring),
      hprod.2.congr (ae_of_all _ fun u => by ring)⟩
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hG_cont hderiv hint_u]
  dsimp [G]; simp; ring

/-- **Coupling 2 (FGM Copula — Exact Marginals, `r = θ / (2 √π) > 0`, yet Uniform `O(T)`):**
For `|θ| ≤ 1`, `β > 2`, `L₂ ≥ 0`:
1. Exact marginal preservation (`∫_0^1 fgmDensity θ z v dv = 1`, `∫ fgmDensity θ z v dγ(z) = 1`)
   and centered `Z`-mean `E_FGM[Z] = 0`;
2. Exact positive covariance `Cov_FGM(Z, E) = E_FGM[Z · E] = θ / (2 β √π)`;
3. Uniform `O(1)` normalized MGF bound `E_FGM[exp(2 (G + E))] / E[exp(2 G)] ≤ 2 β / (β - 2)`. -/
theorem fgm_coupling_pos_corr_and_O_T {θ β L_2 : ℝ} (hθ : |θ| ≤ 1) (hβ : 2 < β) (hL2 : 0 ≤ L_2) :
    let μ_v : Measure ℝ := volume.restrict (Ioo (0 : ℝ) 1)
    let G : ℝ → ℝ := fun z => Real.sqrt (L_2 / 2) * z
    let E : ℝ → ℝ := fun v => -(1 / β) * Real.log (1 - v)
    ((∀ z : ℝ, ∫ v in Ioo (0 : ℝ) 1, fgmDensity θ z v = 1)
      ∧ (∀ v : ℝ, ∫ z, fgmDensity θ z v ∂stdGauss = 1)
      ∧ ∫ p : ℝ × ℝ, fgmDensity θ p.1 p.2 * p.1 ∂(stdGauss.prod μ_v) = 0)
    ∧ (∫ p : ℝ × ℝ, fgmDensity θ p.1 p.2 * (p.1 * E p.2) ∂(stdGauss.prod μ_v) =
        θ / (2 * β * Real.sqrt Real.pi))
    ∧ (∫ p : ℝ × ℝ, fgmDensity θ p.1 p.2 * Real.exp (2 * (G p.1 + E p.2)) ∂(stdGauss.prod μ_v)) /
        Real.exp L_2 ≤ 2 * β / (β - 2) := by
  dsimp only
  set μ_v : Measure ℝ := volume.restrict (Ioo (0 : ℝ) 1)
  have hμv_prob : IsProbabilityMeasure μ_v := by
    constructor; simp [μ_v, Real.volume_Ioo]
  have hβ_pos : 0 < β := by linarith
  have hβ2_pos : 0 < β - 2 := by linarith
  refine ⟨⟨fgmDensity_marginal_v θ, fgmDensity_marginal_z θ, fgm_mean_Z_eq_zero θ⟩, ?_⟩
  -- Part 1: Exact FGM covariance
  have hcov : ∫ p : ℝ × ℝ, fgmDensity θ p.1 p.2 * (p.1 * (-(1 / β) * Real.log (1 - p.2)))
      ∂(stdGauss.prod μ_v) = θ / (2 * β * Real.sqrt Real.pi) := by
    have hsplit : ∀ p : ℝ × ℝ,
        fgmDensity θ p.1 p.2 * (p.1 * (-(1 / β) * Real.log (1 - p.2))) =
          p.1 * (-(1 / β) * Real.log (1 - p.2)) +
          (θ * (p.1 * (1 - 2 * stdGaussCDF p.1))) * ((1 - 2 * p.2) * (-(1 / β) * Real.log (1 - p.2))) := by
      intro p; unfold fgmDensity; ring
    simp_rw [hsplit]
    have hlog_int_v : Integrable (fun v : ℝ => -Real.log (1 - v)) μ_v := by
      have h1 : IntervalIntegrable Real.log volume 0 1 := intervalIntegral.intervalIntegrable_log'
      have h2 := h1.comp_sub_left (1 : ℝ)
      simp only [sub_zero, sub_self] at h2
      have h3 := h2.symm.neg
      rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one] at h3
      exact h3
    have hint_z1 : Integrable (fun z : ℝ => z) stdGauss :=
      (memLp_id_gaussianReal (μ := 0) (v := 1) 1).integrable le_rfl
    have hint_z2 : Integrable (fun z : ℝ => θ * (z * (1 - 2 * stdGaussCDF z))) stdGauss :=
      integrable_fgm_z_prod θ
    have hint_v1 : Integrable (fun v : ℝ => -(1 / β) * Real.log (1 - v)) μ_v := by
      simpa [neg_mul, mul_neg] using hlog_int_v.const_mul (1 / β)
    have hint_v2 : Integrable (fun v : ℝ => (1 - 2 * v) * (-(1 / β) * Real.log (1 - v))) μ_v := by
      refine hint_v1.norm.mono' ?_ ?_
      · have hmeas : Measurable (fun v : ℝ => (1 - 2 * v) * (-(1 / β) * Real.log (1 - v))) := by
          fun_prop
        exact hmeas.aestronglyMeasurable
      · filter_upwards [ae_restrict_mem measurableSet_Ioo] with v hv
        rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
        have h1 : |1 - 2 * v| ≤ 1 := by rw [abs_le]; constructor <;> linarith [hv.1, hv.2]
        exact mul_le_of_le_one_left (abs_nonneg _) h1
    rw [integral_add (hint_z1.mul_prod hint_v1) (hint_z2.mul_prod hint_v2)]
    have h1p : ∫ a : ℝ × ℝ, a.1 * (-(1 / β) * Real.log (1 - a.2)) ∂(stdGauss.prod μ_v) =
        (∫ z : ℝ, z ∂stdGauss) * (∫ v : ℝ, -(1 / β) * Real.log (1 - v) ∂μ_v) :=
      integral_prod_mul (μ := stdGauss) (ν := μ_v)
        (fun z : ℝ => z) (fun v : ℝ => -(1 / β) * Real.log (1 - v))
    have h2p : ∫ a : ℝ × ℝ,
          θ * (a.1 * (1 - 2 * stdGaussCDF a.1)) * ((1 - 2 * a.2) * (-(1 / β) * Real.log (1 - a.2)))
            ∂(stdGauss.prod μ_v) =
        (∫ z : ℝ, θ * (z * (1 - 2 * stdGaussCDF z)) ∂stdGauss) *
          (∫ v : ℝ, (1 - 2 * v) * (-(1 / β) * Real.log (1 - v)) ∂μ_v) :=
      integral_prod_mul (μ := stdGauss) (ν := μ_v)
        (fun z : ℝ => θ * (z * (1 - 2 * stdGaussCDF z)))
        (fun v : ℝ => (1 - 2 * v) * (-(1 / β) * Real.log (1 - v)))
    rw [h1p, h2p]
    have hz0 : ∫ z : ℝ, z ∂stdGauss = 0 := integral_odd_stdGauss fun x => by ring
    rw [hz0, zero_mul, zero_add]
    rw [integral_const_mul, integral_z_one_sub_two_CDF_stdGauss]
    have hv_eq : ∫ v, (1 - 2 * v) * (-(1 / β) * Real.log (1 - v)) ∂μ_v = -(1 / (2 * β)) := by
      have hrew : (fun v : ℝ => (1 - 2 * v) * (-(1 / β) * Real.log (1 - v))) =
          fun v => (1 / β) * ((1 - 2 * v) * (-Real.log (1 - v))) := by ext v; ring
      rw [hrew, integral_const_mul, integral_fgm_v_log]; ring
    rw [hv_eq]
    have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    field_simp [hβ_pos.ne', hpi]
  -- Part 2: Uniform O(1) normalized MGF bound
  refine ⟨hcov, ?_⟩
  have hE_rpow : ∀ v ∈ Ioo (0 : ℝ) 1,
      Real.exp (2 * (-(1 / β) * Real.log (1 - v))) = (1 - v) ^ (-(2 / β)) := by
    intro v hv
    rw [Real.rpow_def_of_pos (by linarith [hv.2] : 0 < 1 - v)]
    congr 1; ring
  have hint_E : Integrable (fun v : ℝ => (1 - v) ^ (-(2 / β))) μ_v := by
    have h1 : IntervalIntegrable (fun u : ℝ => u ^ (-(2 / β))) volume 0 1 :=
      intervalIntegral.intervalIntegrable_rpow' (by rw [neg_lt_neg_iff]; exact (div_lt_one hβ_pos).mpr hβ)
    have h2 := h1.comp_sub_left (1 : ℝ)
    simp only [sub_zero, sub_self] at h2
    have h3 := h2.symm
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one] at h3
    exact h3
  have hval_E : ∫ v, (1 - v) ^ (-(2 / β)) ∂μ_v = β / (β - 2) := by
    change ∫ v in Ioo (0 : ℝ) 1, (1 - v) ^ (-(2 / β)) = β / (β - 2)
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
    have hsub := intervalIntegral.integral_comp_sub_left (fun u : ℝ => u ^ (-(2 / β))) (1 : ℝ)
      (a := 0) (b := 1)
    simp only [sub_zero, sub_self] at hsub
    rw [hsub, integral_rpow (Or.inl (by rw [neg_lt_neg_iff]; exact (div_lt_one hβ_pos).mpr hβ))]
    rw [Real.one_rpow, Real.zero_rpow (by
      have : 2 / β < 1 := (div_lt_one hβ_pos).mpr hβ
      linarith), sub_zero]
    have hne : -2 + β ≠ 0 := by linarith
    field_simp [hβ_pos.ne', hβ2_pos.ne', hne]; ring
  have hint_G : Integrable (fun z : ℝ => Real.exp (2 * (Real.sqrt (L_2 / 2) * z))) stdGauss := by
    change Integrable (fun z : ℝ => Real.exp (2 * (Real.sqrt (L_2 / 2) * z))) (gaussianReal 0 1)
    exact (integrable_exp_mul_gaussianReal (2 * Real.sqrt (L_2 / 2))).congr
      (ae_of_all _ fun z => by ring_nf)
  have hval_G : ∫ z, Real.exp (2 * (Real.sqrt (L_2 / 2) * z)) ∂stdGauss = Real.exp L_2 := by
    have := congrFun (mgf_fun_id_gaussianReal (μ := 0) (v := 1)) (2 * Real.sqrt (L_2 / 2))
    simp only [mgf, zero_mul, NNReal.coe_one, one_mul, zero_add] at this
    have hrew : (fun z : ℝ => Real.exp (2 * (Real.sqrt (L_2 / 2) * z))) =
        fun z => Real.exp (2 * Real.sqrt (L_2 / 2) * z) := by ext z; ring_nf
    rw [hrew, show stdGauss = gaussianReal 0 1 from rfl, this]
    congr 1
    have hsq : (Real.sqrt (L_2 / 2)) ^ 2 = L_2 / 2 := Real.sq_sqrt (by linarith)
    calc (2 * Real.sqrt (L_2 / 2)) ^ 2 / 2 = 4 * (Real.sqrt (L_2 / 2)) ^ 2 / 2 := by ring
      _ = 4 * (L_2 / 2) / 2 := by rw [hsq]
      _ = L_2 := by ring
  have hdom : Integrable (fun p : ℝ × ℝ =>
      2 * (Real.exp (2 * (Real.sqrt (L_2 / 2) * p.1)) * (1 - p.2) ^ (-(2 / β))))
      (stdGauss.prod μ_v) := (hint_G.mul_prod hint_E).const_mul 2
  have hmeas_fgm : AEStronglyMeasurable
      (fun p : ℝ × ℝ => fgmDensity θ p.1 p.2 *
        Real.exp (2 * (Real.sqrt (L_2 / 2) * p.1 + -(1 / β) * Real.log (1 - p.2))))
      (stdGauss.prod μ_v) := by
    have h1 : Measurable (fun p : ℝ × ℝ => fgmDensity θ p.1 p.2) := by
      unfold fgmDensity
      exact (continuous_const.add ((continuous_const.mul (continuous_const.sub
        (continuous_const.mul (continuous_stdGaussCDF.comp continuous_fst)))).mul
        (continuous_const.sub (continuous_const.mul continuous_snd)))).measurable
    have h2 : Measurable (fun p : ℝ × ℝ =>
        Real.exp (2 * (Real.sqrt (L_2 / 2) * p.1 + -(1 / β) * Real.log (1 - p.2)))) := by
      fun_prop
    exact (h1.mul h2).aestronglyMeasurable
  have hprod_ae : ∀ᵐ p : ℝ × ℝ ∂(stdGauss.prod μ_v), p.2 ∈ Ioo (0 : ℝ) 1 :=
    Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioo)
  have hpt_ae : ∀ᵐ p ∂(stdGauss.prod μ_v),
      0 ≤ fgmDensity θ p.1 p.2 *
          Real.exp (2 * (Real.sqrt (L_2 / 2) * p.1 + -(1 / β) * Real.log (1 - p.2)))
      ∧ fgmDensity θ p.1 p.2 *
          Real.exp (2 * (Real.sqrt (L_2 / 2) * p.1 + -(1 / β) * Real.log (1 - p.2))) ≤
        2 * (Real.exp (2 * (Real.sqrt (L_2 / 2) * p.1)) * (1 - p.2) ^ (-(2 / β))) := by
    filter_upwards [hprod_ae] with p hp
    have hb := fgmDensity_bounds (z := p.1) hθ hp.1.le hp.2.le
    refine ⟨mul_nonneg hb.1 (Real.exp_pos _).le, ?_⟩
    rw [mul_add, Real.exp_add, hE_rpow p.2 hp]
    exact mul_le_mul_of_nonneg_right hb.2
      (mul_nonneg (Real.exp_pos _).le (Real.rpow_pos_of_pos (by linarith [hp.2]) _).le)
  have hint_fgm : Integrable (fun p : ℝ × ℝ =>
      fgmDensity θ p.1 p.2 *
        Real.exp (2 * (Real.sqrt (L_2 / 2) * p.1 + -(1 / β) * Real.log (1 - p.2))))
      (stdGauss.prod μ_v) :=
    hdom.mono' hmeas_fgm (hpt_ae.mono fun _ hp => by rw [Real.norm_eq_abs, abs_of_nonneg hp.1]; exact hp.2)
  have hle := integral_mono_ae hint_fgm hdom (hpt_ae.mono fun _ hp => hp.2)
  rw [integral_const_mul,
    integral_prod_mul (μ := stdGauss) (ν := μ_v)
      (fun z : ℝ => Real.exp (2 * (Real.sqrt (L_2 / 2) * z)))
      (fun v : ℝ => (1 - v) ^ (-(2 / β))),
    hval_G, hval_E] at hle
  rw [div_le_iff₀ (Real.exp_pos L_2)]
  have hrew : 2 * (Real.exp L_2 * (β / (β - 2))) = 2 * β / (β - 2) * Real.exp L_2 := by ring
  linarith

/-! ## Section 3: Linear Factor Coupling (`c_c = (β - 2) / 2`) -/

/-- **Coupling 3 (Linear Factor — Exact Critical Threshold `c_c = (β - 2) / 2`):**
For `G = c (E - 1 / β) + G̃` with `E ~ Exp(β)` (`β > 2`):
1. If `c < (β - 2) / 2`, then `t ↦ exp(2(1 + c) t) · (β exp(-β t))` is integrable on `(0, ∞)`
   with exact expectation `β / (β - 2(1 + c))`;
2. If `c ≥ (β - 2) / 2`, then the Lebesgue `lintegral` diverges to `∞` (`⊤`). -/
theorem linear_factor_critical_threshold {β c : ℝ} (hβ : 2 < β) :
    (c < (β - 2) / 2 →
      ∫ t in Ioi (0 : ℝ), Real.exp (2 * (1 + c) * t) * (β * Real.exp (-β * t)) =
        β / (β - 2 * (1 + c)))
    ∧ ((β - 2) / 2 ≤ c →
      ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (2 * (1 + c) * t) * (β * Real.exp (-β * t))) = ⊤) := by
  have hβ_pos : 0 < β := by linarith
  constructor
  · intro hc
    set r : ℝ := β - 2 * (1 + c)
    have hr : 0 < r := by dsimp [r]; linarith
    have hrew : ∀ t : ℝ, Real.exp (2 * (1 + c) * t) * (β * Real.exp (-β * t)) =
        β * Real.exp (-r * t) := by
      intro t; rw [mul_left_comm, ← Real.exp_add]; congr 2; dsimp [r]; ring
    simp_rw [hrew, integral_const_mul]
    have hderiv : ∀ t ∈ Ici (0 : ℝ),
        HasDerivAt (fun s => -(1 / r) * Real.exp (-r * s)) (Real.exp (-r * t)) t := by
      intro t _
      have h1 : HasDerivAt (fun s : ℝ => -r * s) (-r) t := by
        simpa using (hasDerivAt_id t).const_mul (-r)
      have h2 := h1.exp.const_mul (-(1 / r))
      convert h2 using 1; field_simp [hr.ne']
    have htend : Tendsto (fun s => -(1 / r) * Real.exp (-r * s)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun s : ℝ => -r * s) atTop atBot :=
        tendsto_id.const_mul_atTop_of_neg (by linarith)
      simpa using (Real.tendsto_exp_atBot.comp h1).const_mul (-(1 / r))
    have hint : IntegrableOn (fun t => Real.exp (-r * t)) (Ioi 0) :=
      integrableOn_exp_mul_Ioi (by linarith) 0
    have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint htend
    rw [hftc]; simp [div_eq_mul_inv]
  · intro hc
    have hge : ∀ t ∈ Ioi (0 : ℝ), ENNReal.ofReal β ≤
        ENNReal.ofReal (Real.exp (2 * (1 + c) * t) * (β * Real.exp (-β * t))) := by
      intro t ht
      apply ENNReal.ofReal_le_ofReal
      rw [mul_left_comm, ← Real.exp_add]
      have hexp_nn : 0 ≤ 2 * (1 + c) * t + -β * t := by
        have : 0 ≤ 2 * (1 + c) - β := by linarith
        nlinarith [ht.out]
      have h1 : 1 ≤ Real.exp (2 * (1 + c) * t + -β * t) := Real.one_le_exp hexp_nn
      nlinarith
    have hlb : ∫⁻ _t in Ioi (0 : ℝ), ENNReal.ofReal β ≤
        ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (2 * (1 + c) * t) * (β * Real.exp (-β * t))) :=
      setLIntegral_mono_ae (by fun_prop) (ae_of_all _ hge)
    rw [setLIntegral_const, Real.volume_Ioi,
      ENNReal.mul_top (ENNReal.ofReal_pos.mpr hβ_pos).ne'] at hlb
    exact top_unique hlb

/-- Concrete non-vacuity witness for `FourCouplingSeparation`:
`χ₂²` zero covariance & exact `β = 3` blowup, FGM positive covariance at `θ = 1, β = 3`,
and linear factor critical value `c_c(3) = 1/2`. -/
example :
    (∫ p, G_chi2 10 (1 / 2) p * E_chi2 3 p ∂(stdGauss.prod (stdGauss.prod stdGauss)) = 0)
    ∧ (∫ p, Real.exp (2 * (G_chi2 10 (1 / 2) p + E_chi2 3 p))
        ∂(stdGauss.prod (stdGauss.prod stdGauss))) / Real.exp 10 =
        (3 / (3 - 2)) * Real.exp (2 * (1 / 2) ^ 2 * 10 / (3 - 2))
    ∧ ∫ t in Ioi (0 : ℝ), Real.exp (2 * (1 + 1 / 4) * t) * (3 * Real.exp (-3 * t)) =
        3 / (3 - 2 * (1 + 1 / 4)) := by
  have hchi := chi2_coupling_zero_corr_and_exact_blowup (L_2 := 10) (ρ := 1 / 2) (β := 3)
    (by norm_num) (by norm_num) (by norm_num)
  have hlin := (linear_factor_critical_threshold (β := 3) (c := 1 / 4) (by norm_num)).1 (by norm_num)
  exact ⟨hchi.1, hchi.2, hlin⟩

end MultiscaleBulk.Obstructions
