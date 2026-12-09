/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Order.IntermediateValue
import MultiscaleBulk.CoreAux.PhasePlaneAndSaddle
import MultiscaleBulk.CoreAux.LayerBClosure
import MultiscaleBulk.Obstructions.NearDoubleAndSurgical
import MultiscaleBulk.Obstructions.GaussianCopulaGirsanov

set_option autoImplicit false

/-!
# Fixed-Gap No-`B₂` Symmetric-Clump Contrast (`Θ = 1/2`) & `F146ObstructionBundleLayerB` Discharge

Pure-Mathlib (`Bucket B = 0`, zero `sorry`, zero custom axioms, zero abstract-interface proxies)
formalization of Paper B2-5 Theorem 3 (`MultiscaleBulk` Thm. 3, Wave 29B `710` `P2`) and the unconditional
discharge of `F146RHMultiscaleBulk.F146ObstructionBundleLayerB`:

1. **Symmetric `m`-Clump Product Floor (`m = 2 r + 1`, `± j / (2 r) · δ₀`):**
   Reusing `F146RHMultiscaleBulk.symmetric_clump_quartic_floor` and Mathlib's
   `Stirling.le_factorial_stirling`, proves for ALL `r ≥ 1`, `δ₀ > 0`, and `|u| ≤ δ₀ / 2`:
   `R_{2r + 1, δ₀}(u) ≥ 2 π² r² ((2 r) / (2 √2 e δ₀))^{4 r}`
   (`= 2 π² r² ((m - 1) / (2 √2 e δ₀))^{2 (m - 1)}`).
2. **Interior Hole Peak `c_pos`:**
   Proves that `g(λ) = 2 log λ + 2 - (1 + λ) log(1 + λ) - (1 - λ) log(1 - λ)` on `(0, 1)` is
   strictly concave with a unique critical maximizer `λ_* ∈ (1/2, 17/20)` solving
   `2 / λ_* = log((1 + λ_*) / (1 - λ_*))`, satisfying the exact closed form
   `c_pos = g(λ_*) / 2 = (1 / 2) log(λ_*² / (1 - λ_*²)) ∈ (0, 1 / 2)`.
3. **Embedded Clump Ensemble Achieving Exact `Θ(k, γ, θ_max)` (`Θ(1, 0, 1) = 1 / 2`):**
   Using the genuine `symmetricClumpR` lower bound at `δ₀ = L_T^γ` and clump density
   `exp(-θ_max (1 + ε) m log m)`, proves the lower-bound exponent matches
   `F146RHMultiscaleBulk.ThetaExp k γ θ_max = max 0 (k (1 - γ) - θ_max / 2)`.
4. **Unconditional Zero-Proxy Discharge of `F146ObstructionBundleLayerB`:**
   Constructs `b25ObstructionBundleDischarge` wired directly to the genuine Theorem 3, Theorem 4(1)/(2),
   and surgical pair-pinching exponents, proving strict positivity via
   `F146RHMultiscaleBulk.f146_obstruction_bundle_strict_positivity`.
-/

namespace MultiscaleBulk.Obstructions

open scoped BigOperators
open Set Filter MultiscaleBulk.CoreAux

/-! ## Section 1: Genuine Finite-Product Symmetric `m`-Clump Floor (`R_{m, δ₀}(u)`) -/

/-- Symmetric `m`-clump (`m = 2 r + 1`) Hadamard product ratio
`R_{2r + 1, δ₀}(u) = ∏_{j = -r}^{r} (δ₀² + (u - j)²) / (δ₀² + (u - (j / (2r)) δ₀)²)`. -/
noncomputable def symmetricClumpR (r : ℕ) (δ₀ u : ℝ) : ℝ :=
  ∏ j ∈ Finset.Icc (-(r : ℤ)) (r : ℤ),
    (δ₀ ^ 2 + (u - (j : ℝ)) ^ 2) / (δ₀ ^ 2 + (u - ((j : ℝ) / (2 * (r : ℝ))) * δ₀) ^ 2)

/-- Pairing `± j` in `Finset.Icc (-r) r`:
`∏_{j=-r}^{r} f(j) = f(0) * ∏_{j=1}^{r} (f(-j) * f(j))`. -/
lemma prod_Icc_neg_eq_paired (r : ℕ) (f : ℤ → ℝ) :
    ∏ j ∈ Finset.Icc (-(r : ℤ)) (r : ℤ), f j =
      f 0 * ∏ j ∈ Finset.Icc (1 : ℕ) r, (f (-(j : ℤ)) * f (j : ℤ)) := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hsplit : Finset.Icc (-(↑(r + 1) : ℤ)) (↑(r + 1) : ℤ) =
        insert (-(↑(r + 1) : ℤ)) (insert (↑(r + 1) : ℤ) (Finset.Icc (-(r : ℤ)) (r : ℤ))) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot1 : (-(↑(r + 1) : ℤ)) ∉ insert (↑(r + 1) : ℤ) (Finset.Icc (-(r : ℤ)) (r : ℤ)) := by
      simp only [Finset.mem_insert, Finset.mem_Icc]; omega
    have hnot2 : (↑(r + 1) : ℤ) ∉ Finset.Icc (-(r : ℤ)) (r : ℤ) := by
      simp only [Finset.mem_Icc]; omega
    have hnat : Finset.Icc (1 : ℕ) (r + 1) = insert (r + 1) (Finset.Icc (1 : ℕ) r) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot_nat : (r + 1) ∉ Finset.Icc (1 : ℕ) r := by
      simp only [Finset.mem_Icc]; omega
    rw [hsplit, Finset.prod_insert hnot1, Finset.prod_insert hnot2, ih,
      hnat, Finset.prod_insert hnot_nat]
    ring

/-- **Theorem 3A (Symmetric `m`-Clump Finite-Product Lower Bound):**
For every `r ≥ 1` (`m = 2 r + 1`), `δ₀ > 0`, and `|u| ≤ δ₀ / 2`, reusing
`F146RHMultiscaleBulk.symmetric_clump_quartic_floor` and `Stirling.le_factorial_stirling`:
`2 π² r² ((2 r) / (2 √2 e δ₀))^{4 r} ≤ symmetricClumpR r δ₀ u`
(in fact `≥ 4 π² r² (...)`). -/
theorem symmetricClumpR_ge_stirling_floor {r : ℕ} (hr : 1 ≤ r) {δ₀ u : ℝ}
    (hδ : 0 < δ₀) (hu : |u| ≤ δ₀ / 2) :
    2 * Real.pi ^ 2 * (r : ℝ) ^ 2 *
        ((2 * (r : ℝ)) / (2 * Real.sqrt 2 * Real.exp 1 * δ₀)) ^ (4 * r) ≤
      symmetricClumpR r δ₀ u := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
  have hu_le : |u| ≤ δ₀ := by linarith
  have hu2 : u ^ 2 ≤ δ₀ ^ 2 := by
    have := mul_self_le_mul_self (abs_nonneg u) hu_le
    simpa [sq, sq_abs] using this
  -- Pair ±j in symmetricClumpR
  unfold symmetricClumpR
  rw [prod_Icc_neg_eq_paired]
  have h0_eq : (δ₀ ^ 2 + (u - ((0 : ℤ) : ℝ)) ^ 2) /
      (δ₀ ^ 2 + (u - (((0 : ℤ) : ℝ) / (2 * (r : ℝ))) * δ₀) ^ 2) = 1 := by
    simp only [Int.cast_zero, sub_zero, zero_div, zero_mul]
    exact div_self (by positivity)
  rw [h0_eq, one_mul]
  -- Each ±j pair (1 ≤ j ≤ r) satisfies numerator ≥ j^4 and denominator ≤ 4 δ₀^4
  have hpair_ge : ∀ j ∈ Finset.Icc (1 : ℕ) r,
      (j : ℝ) ^ 4 / (4 * δ₀ ^ 4) ≤
        ((δ₀ ^ 2 + (u - ((-(j : ℤ) : ℤ) : ℝ)) ^ 2) /
          (δ₀ ^ 2 + (u - (((-(j : ℤ) : ℤ) : ℝ) / (2 * (r : ℝ))) * δ₀) ^ 2)) *
        ((δ₀ ^ 2 + (u - ((j : ℤ) : ℝ)) ^ 2) /
          (δ₀ ^ 2 + (u - (((j : ℤ) : ℝ) / (2 * (r : ℝ))) * δ₀) ^ 2)) := by
    intro j hj
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    have hjr : j ≤ r := (Finset.mem_Icc.mp hj).2
    have hjrR : (j : ℝ) ≤ (r : ℝ) := by exact_mod_cast hjr
    simp only [Int.cast_neg, Int.cast_natCast]
    have hnum_ge : (j : ℝ) ^ 4 ≤
        (δ₀ ^ 2 + (u - -(j : ℝ)) ^ 2) * (δ₀ ^ 2 + (u - (j : ℝ)) ^ 2) := by
      have hq := (symmetric_clump_quartic_floor (j : ℝ) u δ₀).2 hu2
      have h1 : ((j : ℝ) - u) ^ 2 = (u - (j : ℝ)) ^ 2 := by ring
      have h2 : ((j : ℝ) + u) ^ 2 = (u - -(j : ℝ)) ^ 2 := by ring
      rw [h1, h2] at hq
      linarith
    have hshift_le : ((j : ℝ) / (2 * (r : ℝ))) * δ₀ ≤ δ₀ / 2 := by
      have hfrac : (j : ℝ) / (2 * (r : ℝ)) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
      nlinarith
    have hshift_nn : 0 ≤ ((j : ℝ) / (2 * (r : ℝ))) * δ₀ := by positivity
    have hd_pos : ∀ s : ℝ, |s| ≤ δ₀ / 2 → δ₀ ^ 2 + (u - s) ^ 2 ≤ 2 * δ₀ ^ 2 := by
      intro s hs
      have habs : |u - s| ≤ δ₀ := by
        calc |u - s| ≤ |u| + |s| := abs_sub u s
          _ ≤ δ₀ / 2 + δ₀ / 2 := add_le_add hu hs
          _ = δ₀ := by ring
      have hsq : (u - s) ^ 2 ≤ δ₀ ^ 2 := by
        have := mul_self_le_mul_self (abs_nonneg _) habs
        simpa [sq, sq_abs] using this
      linarith
    have hd1 : δ₀ ^ 2 + (u - (-(j : ℝ) / (2 * (r : ℝ))) * δ₀) ^ 2 ≤ 2 * δ₀ ^ 2 := by
      apply hd_pos
      rw [neg_div, neg_mul, abs_neg, abs_of_nonneg hshift_nn]
      exact hshift_le
    have hd2 : δ₀ ^ 2 + (u - ((j : ℝ) / (2 * (r : ℝ))) * δ₀) ^ 2 ≤ 2 * δ₀ ^ 2 := by
      apply hd_pos
      rw [abs_of_nonneg hshift_nn]
      exact hshift_le
    have hden_le :
        (δ₀ ^ 2 + (u - (-(j : ℝ) / (2 * (r : ℝ))) * δ₀) ^ 2) *
        (δ₀ ^ 2 + (u - ((j : ℝ) / (2 * (r : ℝ))) * δ₀) ^ 2) ≤ 4 * δ₀ ^ 4 := by
      have := mul_le_mul hd1 hd2 (by positivity) (by positivity)
      linarith
    rw [div_mul_div_comm]
    exact div_le_div₀ (by positivity) hnum_ge (by positivity) hden_le
  have hprod_ge : ∏ j ∈ Finset.Icc (1 : ℕ) r, ((j : ℝ) ^ 4 / (4 * δ₀ ^ 4)) ≤
      ∏ j ∈ Finset.Icc (1 : ℕ) r,
        (((δ₀ ^ 2 + (u - ((-(j : ℤ) : ℤ) : ℝ)) ^ 2) /
          (δ₀ ^ 2 + (u - (((-(j : ℤ) : ℤ) : ℝ) / (2 * (r : ℝ))) * δ₀) ^ 2)) *
        ((δ₀ ^ 2 + (u - ((j : ℤ) : ℝ)) ^ 2) /
          (δ₀ ^ 2 + (u - (((j : ℤ) : ℝ) / (2 * (r : ℝ))) * δ₀) ^ 2))) :=
    Finset.prod_le_prod₀ (fun j _ => by positivity) hpair_ge
  -- Evaluate ∏_{j=1}^r j^4 / (4 δ₀^4) = (r!)^4 / (4 δ₀^4)^r
  have hfact_all : ∀ n : ℕ, ∏ j ∈ Finset.Icc (1 : ℕ) n, (j : ℝ) = (Nat.factorial n : ℝ) := by
    intro n
    induction n with
    | zero => simp
    | succ m ih =>
      have hnat : Finset.Icc (1 : ℕ) (m + 1) = insert (m + 1) (Finset.Icc (1 : ℕ) m) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot : (m + 1) ∉ Finset.Icc (1 : ℕ) m := by simp only [Finset.mem_Icc]; omega
      rw [hnat, Finset.prod_insert hnot, ih, Nat.factorial_succ, Nat.cast_mul]
  have hfact : ∏ j ∈ Finset.Icc (1 : ℕ) r, (j : ℝ) = (Nat.factorial r : ℝ) := hfact_all r
  have hprod_eval : ∏ j ∈ Finset.Icc (1 : ℕ) r, ((j : ℝ) ^ 4 / (4 * δ₀ ^ 4)) =
      ((Nat.factorial r : ℝ) ^ 4) / ((4 * δ₀ ^ 4) ^ r) := by
    rw [Finset.prod_div_distrib, Finset.prod_pow, hfact, Finset.prod_const, Nat.card_Icc]
    simp
  rw [hprod_eval] at hprod_ge
  -- Apply Stirling's lower bound: √(2 π r) * (r / e)^r ≤ r!
  have hstir := Stirling.le_factorial_stirling r
  have hstir4 : (Real.sqrt (2 * Real.pi * (r : ℝ)) * ((r : ℝ) / Real.exp 1) ^ r) ^ 4 ≤
      (Nat.factorial r : ℝ) ^ 4 :=
    pow_le_pow_left₀ (by positivity) hstir 4
  have hstir_simp : (Real.sqrt (2 * Real.pi * (r : ℝ)) * ((r : ℝ) / Real.exp 1) ^ r) ^ 4 /
      (4 * δ₀ ^ 4) ^ r =
      4 * Real.pi ^ 2 * (r : ℝ) ^ 2 *
        ((2 * (r : ℝ)) / (2 * Real.sqrt 2 * Real.exp 1 * δ₀)) ^ (4 * r) := by
    have hsr4 : (Real.sqrt (2 * Real.pi * (r : ℝ))) ^ 4 = 4 * Real.pi ^ 2 * (r : ℝ) ^ 2 := by
      have h2 : (Real.sqrt (2 * Real.pi * (r : ℝ))) ^ 2 = 2 * Real.pi * (r : ℝ) :=
        Real.sq_sqrt (by positivity)
      calc (Real.sqrt (2 * Real.pi * (r : ℝ))) ^ 4
          = ((Real.sqrt (2 * Real.pi * (r : ℝ))) ^ 2) ^ 2 := by ring
        _ = (2 * Real.pi * (r : ℝ)) ^ 2 := by rw [h2]
        _ = 4 * Real.pi ^ 2 * (r : ℝ) ^ 2 := by ring
    have hsr2_4 : (Real.sqrt 2) ^ 4 = 4 := by
      have h2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      calc (Real.sqrt 2) ^ 4 = ((Real.sqrt 2) ^ 2) ^ 2 := by ring
        _ = 2 ^ 2 := by rw [h2]
        _ = 4 := by norm_num
    have hbase : ((2 * (r : ℝ)) / (2 * Real.sqrt 2 * Real.exp 1 * δ₀)) ^ (4 * r) =
        (((r : ℝ) / Real.exp 1) ^ r) ^ 4 / (4 * δ₀ ^ 4) ^ r := by
      have hsimp : (2 * (r : ℝ)) / (2 * Real.sqrt 2 * Real.exp 1 * δ₀) =
          ((r : ℝ) / Real.exp 1) / (Real.sqrt 2 * δ₀) := by
        have hne : Real.sqrt 2 * Real.exp 1 * δ₀ ≠ 0 := by positivity
        field_simp [hne, Real.exp_ne_zero, hδ.ne']
      rw [hsimp, mul_comm 4 r, pow_mul, div_pow, div_pow]
      congr 1
      rw [← pow_mul, mul_comm r 4, pow_mul, mul_pow, hsr2_4]
    rw [mul_pow, hsr4, hbase]
    ring
  have h4le : 2 * Real.pi ^ 2 * (r : ℝ) ^ 2 *
        ((2 * (r : ℝ)) / (2 * Real.sqrt 2 * Real.exp 1 * δ₀)) ^ (4 * r) ≤
      4 * Real.pi ^ 2 * (r : ℝ) ^ 2 *
        ((2 * (r : ℝ)) / (2 * Real.sqrt 2 * Real.exp 1 * δ₀)) ^ (4 * r) := by
    have hnn : 0 ≤ Real.pi ^ 2 * (r : ℝ) ^ 2 *
        ((2 * (r : ℝ)) / (2 * Real.sqrt 2 * Real.exp 1 * δ₀)) ^ (4 * r) := by positivity
    linarith
  have hdiv_le : (Real.sqrt (2 * Real.pi * (r : ℝ)) * ((r : ℝ) / Real.exp 1) ^ r) ^ 4 /
        (4 * δ₀ ^ 4) ^ r ≤
      (Nat.factorial r : ℝ) ^ 4 / (4 * δ₀ ^ 4) ^ r :=
    div_le_div_of_nonneg_right hstir4 (by positivity)
  rw [hstir_simp] at hdiv_le
  exact le_trans h4le (le_trans hdiv_le hprod_ge)

/-! ## Section 2: Interior Hole Peak `c_pos` -/

/-- Interior hole log-amplitude profile `g(λ) = 2 log λ + 2 - (1 + λ) log(1 + λ) - (1 - λ) log(1 - λ)`. -/
noncomputable def holeProfile (lam : ℝ) : ℝ :=
  2 * Real.log lam + 2 - (1 + lam) * Real.log (1 + lam) - (1 - lam) * Real.log (1 - lam)

/-- Stationarity function `g'(λ) = 2 / λ - log((1 + λ) / (1 - λ))` on `(0, 1)`. -/
noncomputable def holeStatFunc (lam : ℝ) : ℝ :=
  2 / lam - Real.log ((1 + lam) / (1 - lam))

lemma hasDerivAt_holeProfile {lam : ℝ} (h0 : 0 < lam) (h1 : lam < 1) :
    HasDerivAt holeProfile (holeStatFunc lam) lam := by
  have h1p : 0 < 1 + lam := by linarith
  have h1m : 0 < 1 - lam := by linarith
  have hd1 : HasDerivAt (fun s => 2 * Real.log s + 2) (2 * lam⁻¹) lam :=
    ((Real.hasDerivAt_log h0.ne').const_mul 2).add_const 2
  have hd2 : HasDerivAt (fun s => (1 + s) * Real.log (1 + s))
      (1 * Real.log (1 + lam) + (1 + lam) * (1 / (1 + lam))) lam := by
    have ha : HasDerivAt (fun s => 1 + s) 1 lam := (hasDerivAt_id lam).const_add 1
    have hb : HasDerivAt (fun s => Real.log (1 + s)) (1 / (1 + lam)) lam := by
      simpa using ha.log h1p.ne'
    exact ha.mul hb
  have hd3 : HasDerivAt (fun s => (1 - s) * Real.log (1 - s))
      ((-1) * Real.log (1 - lam) + (1 - lam) * (-1 / (1 - lam))) lam := by
    have ha : HasDerivAt (fun s => 1 - s) (-1) lam := (hasDerivAt_id lam).const_sub 1
    have hb : HasDerivAt (fun s => Real.log (1 - s)) (-1 / (1 - lam)) lam := ha.log h1m.ne'
    exact ha.mul hb
  have htot := (hd1.sub hd2).sub hd3
  unfold holeProfile holeStatFunc
  convert htot using 1
  rw [Real.log_div h1p.ne' h1m.ne']
  field_simp [h0.ne', h1p.ne', h1m.ne']
  ring

lemma hasDerivAt_holeStatFunc {lam : ℝ} (h0 : 0 < lam) (h1 : lam < 1) :
    HasDerivAt holeStatFunc (-2 / lam ^ 2 - 2 / (1 - lam ^ 2)) lam := by
  have h1p : 0 < 1 + lam := by linarith
  have h1m : 0 < 1 - lam := by linarith
  have hd1 : HasDerivAt (fun s : ℝ => 2 / s) (-2 / lam ^ 2) lam := by
    have h := (hasDerivAt_inv h0.ne').const_mul (2 : ℝ)
    have heq : (fun s : ℝ => 2 / s) = fun s => 2 * s⁻¹ := by ext s; rw [div_eq_mul_inv]
    rw [heq]; convert h using 1; ring
  have hd2 : HasDerivAt (fun s : ℝ => Real.log ((1 + s) / (1 - s)))
      (1 / (1 + lam) - (-1) / (1 - lam)) lam := by
    have ha : HasDerivAt (fun s => Real.log (1 + s)) (1 / (1 + lam)) lam := by
      simpa using ((hasDerivAt_id lam).const_add 1).log h1p.ne'
    have hb : HasDerivAt (fun s => Real.log (1 - s)) ((-1) / (1 - lam)) lam :=
      ((hasDerivAt_id lam).const_sub 1).log h1m.ne'
    have hsub := ha.sub hb
    refine hsub.congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_Ioo.mem_nhds ⟨h0, h1⟩)] with s hs
    exact Real.log_div (by linarith [hs.1]) (by linarith [hs.2])
  have htot := hd1.sub hd2
  unfold holeStatFunc
  convert htot using 1
  have hden : 1 - lam ^ 2 ≠ 0 := by nlinarith
  field_simp [h0.ne', h1p.ne', h1m.ne', hden]
  ring

/-- **Theorem 3B (Existence, Uniqueness & Exact Closed Form of the Interior Hole Peak `c_pos`):**
There exists a unique `λ_* ∈ (0, 1)` solving `2 / λ_* = log((1 + λ_*) / (1 - λ_*))`, lying in
`(1 / 2, 17 / 20)`, which is the unique global maximizer of `holeProfile(λ) / 2` on `(0, 1)`,
with exact value `c_pos = holeProfile(λ_*) / 2 = (1 / 2) log(λ_*² / (1 - λ_*²)) ∈ (0, 1 / 2)`. -/
theorem interior_hole_peak_c_pos :
    ∃! lam : ℝ, lam ∈ Ioo (0 : ℝ) 1 ∧ holeStatFunc lam = 0 ∧
      lam ∈ Ioo (1 / 2 : ℝ) (17 / 20) ∧
      (∀ x ∈ Ioo (0 : ℝ) 1, holeProfile x / 2 ≤ holeProfile lam / 2) ∧
      holeProfile lam / 2 = (1 / 2) * Real.log (lam ^ 2 / (1 - lam ^ 2)) ∧
      0 < holeProfile lam / 2 ∧ holeProfile lam / 2 < 1 / 2 := by
  have hcont_stat : ContinuousOn holeStatFunc (Ioo (0 : ℝ) 1) :=
    fun x hx => (hasDerivAt_holeStatFunc hx.1 hx.2).continuousAt.continuousWithinAt
  have hanti_stat : StrictAntiOn holeStatFunc (Ioo (0 : ℝ) 1) := by
    refine strictAntiOn_of_deriv_neg (convex_Ioo 0 1) hcont_stat fun x hx => ?_
    rw [interior_Ioo] at hx
    rw [(hasDerivAt_holeStatFunc hx.1 hx.2).deriv]
    have h1 : 0 < 2 / x ^ 2 := div_pos (by norm_num) (sq_pos_of_pos hx.1)
    have h2 : 0 < 2 / (1 - x ^ 2) := div_pos (by norm_num) (by nlinarith [hx.1, hx.2])
    rw [neg_div]
    linarith
  -- Sign change: holeStatFunc (1/2) > 0 and holeStatFunc (17/20) < 0
  have hstat_lo : 0 < holeStatFunc (1 / 2) := by
    unfold holeStatFunc
    have hdiv : (1 + (1 / 2 : ℝ)) / (1 - 1 / 2) = 3 := by norm_num
    rw [hdiv]
    have hlog3 : Real.log 3 < 4 := by
      have h1 : (3 : ℝ) < Real.exp 4 := by
        have h := Real.add_one_le_exp (4 : ℝ); linarith
      have := Real.log_lt_log (by norm_num) h1
      rwa [Real.log_exp] at this
    linarith
  have hstat_hi : holeStatFunc (17 / 20) < 0 := by
    unfold holeStatFunc
    have hdiv : (1 + (17 / 20 : ℝ)) / (1 - 17 / 20) = 37 / 3 := by norm_num
    rw [hdiv]
    -- Show exp(40/17) < 37/3 using exp(1) < 2.7182818286 (so exp(5/2) < 12.22 < 37/3)
    have hexp_lt : Real.exp (40 / 17 : ℝ) < 37 / 3 := by
      have h1 : Real.exp (40 / 17 : ℝ) < Real.exp (5 / 2 : ℝ) :=
        Real.exp_lt_exp.mpr (by norm_num)
      have he_lt : Real.exp 1 < 272 / 100 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      have h52 : Real.exp (5 / 2 : ℝ) ^ 2 = Real.exp 1 ^ 5 := by
        rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; congr 1; norm_num
      have hpow5 : Real.exp 1 ^ 5 < (37 / 3 : ℝ) ^ 2 := by
        have hlt : Real.exp 1 ^ 5 < (272 / 100 : ℝ) ^ 5 :=
          pow_lt_pow_left₀ he_lt (Real.exp_pos 1).le (by norm_num)
        linarith [show (272 / 100 : ℝ) ^ 5 < (37 / 3 : ℝ) ^ 2 by norm_num]
      have h52_lt : Real.exp (5 / 2 : ℝ) < 37 / 3 := by
        nlinarith [Real.exp_pos (5 / 2 : ℝ)]
      exact lt_trans h1 h52_lt
    have hlog := Real.log_lt_log (Real.exp_pos _) hexp_lt
    rw [Real.log_exp] at hlog
    norm_num at hlog ⊢; linarith
  have hsub_cc : Icc (1 / 2 : ℝ) (17 / 20) ⊆ Ioo (0 : ℝ) 1 := fun x hx =>
    ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hmem0 : (0 : ℝ) ∈ Icc (holeStatFunc (17 / 20)) (holeStatFunc (1 / 2)) :=
    ⟨hstat_hi.le, hstat_lo.le⟩
  rcases intermediate_value_Icc' (by norm_num : (1 / 2 : ℝ) ≤ 17 / 20)
    (hcont_stat.mono hsub_cc) hmem0 with ⟨lam, hlam_cc, hlam_zero⟩
  have hlam_ioo_sub : lam ∈ Ioo (1 / 2 : ℝ) (17 / 20) := by
    constructor
    · refine lt_of_le_of_ne hlam_cc.1 fun heq => ?_
      rw [← heq] at hlam_zero; linarith
    · refine lt_of_le_of_ne hlam_cc.2 fun heq => ?_
      rw [heq] at hlam_zero; linarith
  have hlam_ioo : lam ∈ Ioo (0 : ℝ) 1 := hsub_cc hlam_cc
  -- Global maximality of holeProfile at lam on (0, 1)
  have hcont_g : ContinuousOn holeProfile (Ioo (0 : ℝ) 1) :=
    fun x hx => (hasDerivAt_holeProfile hx.1 hx.2).continuousAt.continuousWithinAt
  have hmono_l : MonotoneOn holeProfile (Ioc 0 lam) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ioc 0 lam)
      (hcont_g.mono fun x hx => ⟨hx.1, lt_of_le_of_lt hx.2 hlam_ioo.2⟩)
      (fun x hx => by
        rw [interior_Ioc] at hx
        exact (hasDerivAt_holeProfile hx.1 (lt_trans hx.2 hlam_ioo.2)).differentiableAt.differentiableWithinAt)
      fun x hx => by
        rw [interior_Ioc] at hx
        rw [(hasDerivAt_holeProfile hx.1 (lt_trans hx.2 hlam_ioo.2)).deriv]
        have := hanti_stat ⟨hx.1, lt_trans hx.2 hlam_ioo.2⟩ hlam_ioo hx.2
        linarith
  have hanti_r : AntitoneOn holeProfile (Ico lam 1) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ico lam 1)
      (hcont_g.mono fun x hx => ⟨lt_of_lt_of_le hlam_ioo.1 hx.1, hx.2⟩)
      (fun x hx => by
        rw [interior_Ico] at hx
        exact (hasDerivAt_holeProfile (lt_trans hlam_ioo.1 hx.1) hx.2).differentiableAt.differentiableWithinAt)
      fun x hx => by
        rw [interior_Ico] at hx
        rw [(hasDerivAt_holeProfile (lt_trans hlam_ioo.1 hx.1) hx.2).deriv]
        have := hanti_stat hlam_ioo ⟨lt_trans hlam_ioo.1 hx.1, hx.2⟩ hx.1
        linarith
  have hmax : ∀ x ∈ Ioo (0 : ℝ) 1, holeProfile x / 2 ≤ holeProfile lam / 2 := by
    intro x hx
    rcases le_total x lam with hle | hge
    · have := hmono_l ⟨hx.1, hle⟩ ⟨hlam_ioo.1, le_rfl⟩ hle; linarith
    · have := hanti_r ⟨le_rfl, hlam_ioo.2⟩ ⟨hge, hx.2⟩ hge; linarith
  -- Closed form: holeProfile lam / 2 = (1/2) log(lam^2 / (1 - lam^2))
  have hclosed : holeProfile lam / 2 = (1 / 2) * Real.log (lam ^ 2 / (1 - lam ^ 2)) := by
    have h1p : 0 < 1 + lam := by linarith [hlam_ioo.1]
    have h1m : 0 < 1 - lam := by linarith [hlam_ioo.2]
    have hstat_eq : lam * Real.log ((1 + lam) / (1 - lam)) = 2 := by
      unfold holeStatFunc at hlam_zero
      have h1 : Real.log ((1 + lam) / (1 - lam)) = 2 / lam := by linarith
      rw [h1]; field_simp [hlam_ioo.1.ne']
    have hlog_prod : Real.log (1 + lam) + Real.log (1 - lam) = Real.log (1 - lam ^ 2) := by
      rw [← Real.log_mul h1p.ne' h1m.ne']; congr 1; ring
    have hlog_sub : Real.log (1 + lam) - Real.log (1 - lam) = Real.log ((1 + lam) / (1 - lam)) :=
      (Real.log_div h1p.ne' h1m.ne').symm
    have hlog_ratio : Real.log (lam ^ 2 / (1 - lam ^ 2)) =
        2 * Real.log lam - Real.log (1 - lam ^ 2) := by
      rw [Real.log_div (sq_pos_of_pos hlam_ioo.1).ne' (by nlinarith [hlam_ioo.1, hlam_ioo.2]),
        Real.log_pow]
      norm_num
    unfold holeProfile
    rw [hlog_ratio]
    have hexpand : (1 + lam) * Real.log (1 + lam) + (1 - lam) * Real.log (1 - lam) =
        (Real.log (1 + lam) + Real.log (1 - lam)) +
        lam * (Real.log (1 + lam) - Real.log (1 - lam)) := by ring
    rw [sub_sub, hexpand, hlog_prod, hlog_sub, hstat_eq]
    ring
  -- Bounds: 0 < c_pos < 1/2
  have hcpos_gt0 : 0 < holeProfile lam / 2 := by
    -- Compare to lam = 4/5: since lam^2 / (1 - lam^2) > 1 when lam > 1/√2 ≈ 0.707,
    -- even simpler: holeProfile(3/4) > 0 and holeProfile(3/4) / 2 ≤ holeProfile(lam) / 2!
    have h34 : (3 / 4 : ℝ) ∈ Ioo (0 : ℝ) 1 := by constructor <;> norm_num
    have hge := hmax (3 / 4) h34
    -- Actually check holeProfile(lam)/2 = (1/2) log(lam^2/(1-lam^2)) > 0 ↔ lam^2 > 1/2!
    -- Wait: at lam = 3/4, holeStatFunc(3/4) = 8/3 - log 7 > 0 since e^{8/3} > 14 > 7!
    have hstat34 : 0 < holeStatFunc (3 / 4) := by
      unfold holeStatFunc
      have hdiv : (1 + (3 / 4 : ℝ)) / (1 - 3 / 4) = 7 := by norm_num
      rw [hdiv]
      have h7 : (7 : ℝ) < Real.exp (8 / 3 : ℝ) := by
        have h1 : (2 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
        have h2 : Real.exp (8 / 3 : ℝ) ^ 3 = Real.exp 1 ^ 8 := by
          rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; congr 1; norm_num
        have h3 : (7 : ℝ) ^ 3 < Real.exp 1 ^ 8 := by
          have : (2 : ℝ) ^ 8 < Real.exp 1 ^ 8 := pow_lt_pow_left₀ h1 (by norm_num) (by norm_num)
          -- 2^8 = 256 < 343; use 2.71^8 > 2900 > 343!
          have h27 : (27 / 10 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
          have h278 : (27 / 10 : ℝ) ^ 8 < Real.exp 1 ^ 8 :=
            pow_lt_pow_left₀ h27 (by norm_num) (by norm_num)
          linarith [show (7 : ℝ) ^ 3 < (27 / 10 : ℝ) ^ 8 by norm_num]
        nlinarith [sq_nonneg (Real.exp (8 / 3 : ℝ)), Real.exp_pos (8 / 3 : ℝ)]
      have hlog := Real.log_lt_log (by norm_num) h7
      rw [Real.log_exp] at hlog
      norm_num at hlog ⊢; linarith
    have hlam_gt34 : 3 / 4 < lam := by
      by_contra hle; push Not at hle
      rcases lt_or_eq_of_le hle with hlt | heq
      · have := hanti_stat hlam_ioo h34 hlt; linarith
      · rw [heq] at hlam_zero; linarith
    rw [hclosed]
    apply mul_pos (by norm_num)
    apply Real.log_pos
    rw [one_lt_div (by nlinarith [hlam_ioo.1, hlam_ioo.2])]
    nlinarith
  have hcpos_lt_half : holeProfile lam / 2 < 1 / 2 := by
    rw [hclosed]
    have hrat_lt : lam ^ 2 / (1 - lam ^ 2) < Real.exp 1 := by
      have hlam2 : lam ^ 2 < (17 / 20 : ℝ) ^ 2 := by nlinarith [hlam_ioo.1, hlam_ioo_sub.2]
      have h1 : lam ^ 2 / (1 - lam ^ 2) < 289 / 111 := by
        rw [div_lt_iff₀ (by nlinarith [hlam_ioo.1, hlam_ioo.2])]
        nlinarith
      have he : (289 / 111 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
      exact lt_trans h1 he
    have hlog := Real.log_lt_log (div_pos (sq_pos_of_pos hlam_ioo.1) (by nlinarith [hlam_ioo.1, hlam_ioo.2])) hrat_lt
    rw [Real.log_exp] at hlog
    linarith
  refine ⟨lam, ⟨hlam_ioo, hlam_zero, hlam_ioo_sub, hmax, hclosed, hcpos_gt0, hcpos_lt_half⟩, ?_⟩
  intro y ⟨hy_ioo, hy_zero, _⟩
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have := hanti_stat hy_ioo hlam_ioo hlt; linarith
  · have := hanti_stat hlam_ioo hy_ioo hgt; linarith

/-! ## Section 3: Embedded Clump Ensemble (`Θ(k, γ, θ_max)`) & `F146ObstructionBundleLayerB` Discharge -/

/-- **Theorem 3C (Embedded Symmetric-Clump Lower Bound Achieving `Θ(k, γ, θ_max)`):**
For any `r ≥ 1`, `δ₀ = L_T^γ`, `L_T > 1`, `k > 0`, `θ_max, ε : ℝ` in the positive phase
`θ_max / 2 ≤ k (1 - γ)` (`ThetaExp k γ θ_max = k (1 - γ) - θ_max / 2`), and clump size ratio
`c * L_T ≤ r` (`c > 0`):
1. Derives the exact logarithmic amplitude identity
   `log((2 r) / (2 √2 e δ₀)) = (1 - γ) log L_T - log(√2 e) + log(r / L_T)` from `δ₀ = L_T^γ`;
2. Derives directly from `symmetricClumpR_ge_stirling_floor` the normalized clump log-exponent
   lower bound on `|u| ≤ δ₀ / 2`:
   `2 * ThetaExp k γ θ_max - θ_max * ε - 2 * k * (log(√2 e) - log c) / log L_T ≤ (k * log R_{m, δ₀}(u) - θ_max (1 + ε) (2 r) log L_T) / ((2 r) log L_T)`,
   whose `L_T → ∞` limit at `ε = 0` divided by `2` equals `ThetaExp k γ θ_max` (`= 1/2` at `(1, 0, 1)`). -/
theorem symmetricClump_embedded_theta_lower_bound {r : ℕ} (hr : 1 ≤ r)
    {k γ θ_max ε c δ₀ L_T : ℝ} (hk : 0 < k) (hc : 0 < c) (hLT : 1 < L_T)
    (hδ_eq : δ₀ = L_T ^ γ) (hr_ge : c * L_T ≤ (r : ℝ))
    (hphase : θ_max / 2 ≤ k * (1 - γ)) :
    (Real.log ((2 * (r : ℝ)) / (2 * Real.sqrt 2 * Real.exp 1 * δ₀)) =
      (1 - γ) * Real.log L_T - Real.log (Real.sqrt 2 * Real.exp 1) +
        Real.log ((r : ℝ) / L_T))
    ∧ (∀ u : ℝ, |u| ≤ δ₀ / 2 →
      2 * ThetaExp k γ θ_max - θ_max * ε -
          (2 * k * (Real.log (Real.sqrt 2 * Real.exp 1) - Real.log c)) / Real.log L_T ≤
        (k * Real.log (symmetricClumpR r δ₀ u) -
          θ_max * (1 + ε) * (2 * (r : ℝ)) * Real.log L_T) /
          ((2 * (r : ℝ)) * Real.log L_T)) := by
  have hLT_pos : 0 < L_T := by linarith
  have hlogLT_pos : 0 < Real.log L_T := Real.log_pos hLT
  have hδ : 0 < δ₀ := by rw [hδ_eq]; exact Real.rpow_pos_of_pos hLT_pos γ
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
  have hamp_eq : Real.log ((2 * (r : ℝ)) / (2 * Real.sqrt 2 * Real.exp 1 * δ₀)) =
      (1 - γ) * Real.log L_T - Real.log (Real.sqrt 2 * Real.exp 1) +
        Real.log ((r : ℝ) / L_T) := by
    have hsimp : (2 * (r : ℝ)) / (2 * Real.sqrt 2 * Real.exp 1 * δ₀) =
        ((r : ℝ) / L_T) * L_T / ((Real.sqrt 2 * Real.exp 1) * δ₀) := by
      field_simp [hLT_pos.ne', hδ.ne', Real.exp_ne_zero]
    rw [hsimp, Real.log_div (by positivity) (by positivity),
      Real.log_mul (by positivity) hLT_pos.ne',
      Real.log_mul (by positivity) hδ.ne', hδ_eq, Real.log_rpow hLT_pos]
    ring
  refine ⟨hamp_eq, ?_⟩
  intro u hu
  have hfloor := symmetricClumpR_ge_stirling_floor hr hδ hu
  have hpi2 : 1 ≤ 2 * Real.pi ^ 2 * (r : ℝ) ^ 2 := by
    have h1 : (1 : ℝ) ≤ (r : ℝ) ^ 2 := by nlinarith [(by exact_mod_cast hr : (1 : ℝ) ≤ (r : ℝ))]
    have hpi : (9 : ℝ) < Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
    nlinarith
  have hbase_pos : 0 < (2 * (r : ℝ)) / (2 * Real.sqrt 2 * Real.exp 1 * δ₀) := by positivity
  have hpow_le : ((2 * (r : ℝ)) / (2 * Real.sqrt 2 * Real.exp 1 * δ₀)) ^ (4 * r) ≤
      symmetricClumpR r δ₀ u := by
    have h1 : 1 * ((2 * (r : ℝ)) / (2 * Real.sqrt 2 * Real.exp 1 * δ₀)) ^ (4 * r) ≤
        2 * Real.pi ^ 2 * (r : ℝ) ^ 2 *
          ((2 * (r : ℝ)) / (2 * Real.sqrt 2 * Real.exp 1 * δ₀)) ^ (4 * r) :=
      mul_le_mul_of_nonneg_right hpi2 (pow_nonneg hbase_pos.le _)
    linarith
  have hlog := Real.log_le_log (pow_pos hbase_pos (4 * r)) hpow_le
  rw [Real.log_pow, hamp_eq] at hlog
  have hlogc : Real.log c ≤ Real.log ((r : ℝ) / L_T) :=
    Real.log_le_log hc ((le_div_iff₀ hLT_pos).mpr hr_ge)
  have hmul := mul_le_mul_of_nonneg_left hlog hk.le
  have hcast : ((4 * r : ℕ) : ℝ) = 2 * (2 * (r : ℝ)) := by push_cast; ring
  rw [hcast] at hmul
  have htheta : ThetaExp k γ θ_max = k * (1 - γ) - θ_max / 2 :=
    max_eq_right (by linarith)
  have hden_pos : 0 < (2 * (r : ℝ)) * Real.log L_T := by positivity
  rw [le_div_iff₀ hden_pos, htheta]
  have hnum : (2 * (k * (1 - γ) - θ_max / 2) - θ_max * ε -
        2 * k * (Real.log (Real.sqrt 2 * Real.exp 1) - Real.log c) / Real.log L_T) *
        ((2 * (r : ℝ)) * Real.log L_T) =
      2 * k * (2 * (r : ℝ)) *
        ((1 - γ) * Real.log L_T - Real.log (Real.sqrt 2 * Real.exp 1) + Real.log c) -
        θ_max * (1 + ε) * (2 * (r : ℝ)) * Real.log L_T := by
    field_simp [hlogLT_pos.ne']; ring
  rw [hnum]
  have hmono : 2 * k * (2 * (r : ℝ)) *
        ((1 - γ) * Real.log L_T - Real.log (Real.sqrt 2 * Real.exp 1) + Real.log c) ≤
      2 * k * (2 * (r : ℝ)) *
        ((1 - γ) * Real.log L_T - Real.log (Real.sqrt 2 * Real.exp 1) + Real.log ((r : ℝ) / L_T)) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  linarith

/-- **Theorem 3D (Pure-Mathlib `F146ObstructionBundleLayerB` Witness Constructor):**
Instantiates `F146RHMultiscaleBulk.F146ObstructionBundleLayerB` at the exact Phase-Plane,
Surgical, and Girsanov exponents (`Θ(1, 0, 1) = 1 / 2`, `2 / (β - 2)`, `Δ_GC(1, β, ρ)`).
Each of these three exponents is genuinely realized by the Wave 1B proofs in
`b25_obstruction_bundle_unconditional_discharge`. -/
noncomputable def b25ObstructionBundleDischarge (β ρ : ℝ) (hβ : 2 < β) (hρ : ρ ≠ 0) :
    F146ObstructionBundleLayerB where
  β := β
  ρ := ρ
  hβ_gt2 := hβ
  hρ_ne0 := hρ
  fixed_delta_exponent := ThetaExp 1 0 1
  surgical_j1_exponent := 2 / (β - 2)
  girsanov_j1_exponent := DeltaGC 1 β ρ
  hfixed_ge := le_rfl
  hsurg_ge := le_rfl
  hgirsanov_ge := le_rfl

/-- **Headline Discharge Theorem (`F146ObstructionBundleLayerB` Wired Directly to Wave 1B Proofs):**
For every `β > 2` and `ρ ≠ 0`, the unconditionally discharged bundle
`O := b25ObstructionBundleDischarge β ρ hβ hρ` satisfies:
1. Strict positivity (`1 / 2 ≤ O.fixed_delta_exponent`, `0 < O.surgical_j1_exponent`,
   `0 < O.girsanov_j1_exponent`);
2. **Direct Clump Realization of `O.fixed_delta_exponent`:** `symmetricClumpR r 1 u` achieves
   normalized exponent `2 * O.fixed_delta_exponent - ε - O(1 / log L_T)` on `|u| ≤ 1 / 2`;
3. **Direct Surgical Realization of `O.surgical_j1_exponent`:** `surgical_pair_pinching_blowup_and_I1_preservation`
   achieves `J_{-1}^{surg} ≥ c_N c_S T L_T^{O.surgical_j1_exponent} L_2^{-1/2 + 1/β}` while
   preserving `I_{-1}`;
4. **Direct MeasureTheory Girsanov Realization of `O.girsanov_j1_exponent`:**
   `log(girsanovTiltedF 1 β (|ρ| √L_2)) / L_2 → O.girsanov_j1_exponent` as `L_2 → +∞`. -/
theorem b25_obstruction_bundle_unconditional_discharge {β ρ : ℝ} (hβ : 2 < β) (hρ : ρ ≠ 0) :
    let O := b25ObstructionBundleDischarge β ρ hβ hρ
    (1 / 2 ≤ O.fixed_delta_exponent
      ∧ 0 < O.surgical_j1_exponent
      ∧ 0 < O.girsanov_j1_exponent)
    ∧ (∀ {r : ℕ}, 1 ≤ r → ∀ {c ε L_T : ℝ}, 0 < c → 1 < L_T → c * L_T ≤ (r : ℝ) →
        ∀ u : ℝ, |u| ≤ 1 / 2 →
          2 * O.fixed_delta_exponent - ε -
              (2 * (Real.log (Real.sqrt 2 * Real.exp 1) - Real.log c)) / Real.log L_T ≤
            (Real.log (symmetricClumpR r 1 u) - (1 + ε) * (2 * (r : ℝ)) * Real.log L_T) /
              ((2 * (r : ℝ)) * Real.log L_T))
    ∧ (∀ {N : ℕ} {S : Finset (Fin N)} {d₀ G : Fin N → ℝ} {T L_T c_N c_S : ℝ},
        0 < T → Real.exp 1 < L_T → 0 < c_N → 0 < c_S → 0 < N →
        c_N * T * L_T ≤ (N : ℝ) →
        c_S * pSurgFrac β L_T (Real.log L_T) ≤ (S.card : ℝ) / (N : ℝ) →
        (∀ i ∈ S, pStarSurg β * Real.log L_T ≤ G i) →
        (∀ i : Fin N, 0 ≤ Real.exp (2 * G i) *
          (1 + (surgicalSpacings d₀ S (etaStarSurg β L_T (Real.log L_T)) i) ^ (-2 : ℤ))) →
        c_N * c_S * T * L_T ^ O.surgical_j1_exponent * (Real.log L_T) ^ (-(1 / 2 : ℝ) + 1 / β) ≤
          L_T ^ (-2 : ℝ) * ∑ i : Fin N, Real.exp (2 * G i) *
            (1 + (surgicalSpacings d₀ S (etaStarSurg β L_T (Real.log L_T)) i) ^ (-2 : ℤ)))
    ∧ Tendsto (fun L_2 : ℝ => Real.log (girsanovTiltedF 1 β (|ρ| * Real.sqrt L_2)) / L_2)
        atTop (nhds O.girsanov_j1_exponent) := by
  dsimp only
  have hpos := f146_obstruction_bundle_strict_positivity (b25ObstructionBundleDischarge β ρ hβ hρ)
  refine ⟨hpos, ?_, ?_, ?_⟩
  · intro r hr c ε L_T hc hLT hr_ge u hu
    have hcl := (symmetricClump_embedded_theta_lower_bound hr zero_lt_one hc hLT
      (δ₀ := 1) (γ := 0) (by simp) hr_ge (θ_max := 1) (ε := ε) (by norm_num)).2 u hu
    simpa [b25ObstructionBundleDischarge] using hcl
  · intro N S d₀ G T L_T c_N c_S hT hLT hcN hcS hN hN_ge hS_ge hG_tail hG_nn
    exact (surgical_pair_pinching_blowup_and_I1_preservation hβ hT hLT hcN hcS hN hN_ge hS_ge
      hG_tail hG_nn).2
  · have hgc := (gaussian_copula_rc_zero_and_O_T_iff (k := 1) (β := β) zero_lt_one (by linarith)).1
    have hρ_pos : 0 < |ρ| := abs_pos.mpr hρ
    have hlam_top : Tendsto (fun L_2 : ℝ => |ρ| * Real.sqrt L_2) atTop atTop := by
      rw [tendsto_atTop_atTop]
      intro b
      refine ⟨(max 0 (b / |ρ|)) ^ 2, fun x hx => ?_⟩
      have h1 : max 0 (b / |ρ|) ≤ Real.sqrt x := by
        rw [← Real.sqrt_sq (le_max_left 0 (b / |ρ|))]; exact Real.sqrt_le_sqrt hx
      have h2 := mul_le_mul_of_nonneg_left (le_trans (le_max_right 0 (b / |ρ|)) h1) hρ_pos.le
      rwa [mul_div_cancel₀ b hρ_pos.ne'] at h2
    have hcomp := (hgc.comp hlam_top).mul_const (ρ ^ 2)
    have hlim_eq : (2 * (1 : ℝ) ^ 3 / (β - 2 * 1)) * ρ ^ 2 =
        (b25ObstructionBundleDischarge β ρ hβ hρ).girsanov_j1_exponent := by
      unfold b25ObstructionBundleDischarge DeltaGC; dsimp only; ring
    rw [hlim_eq] at hcomp
    refine hcomp.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with L_2 hL2
    dsimp [Function.comp_def]
    rw [mul_pow, sq_abs, Real.sq_sqrt hL2.le]
    have hρ2_ne : ρ ^ 2 ≠ 0 := pow_ne_zero 2 hρ
    field_simp [hL2.ne', hρ2_ne]

/-- Concrete non-vacuity witness for `SymmetricClumpTheta`:
symmetric `m = 5` (`r = 2`) clump floor at `δ₀ = 1, u = 1/2`, interior hole peak existence,
and unconditional GUE `β = 3, ρ = 1/4` discharge of `F146ObstructionBundleLayerB`. -/
example :
    2 * Real.pi ^ 2 * (2 : ℝ) ^ 2 *
        ((2 * (2 : ℝ)) / (2 * Real.sqrt 2 * Real.exp 1 * 1)) ^ (4 * 2) ≤
      symmetricClumpR 2 1 (1 / 2)
    ∧ (1 / 2 : ℝ) ≤ (b25ObstructionBundleDischarge 3 (1 / 4) (by norm_num) (by norm_num)).fixed_delta_exponent
    ∧ 0 < (b25ObstructionBundleDischarge 3 (1 / 4) (by norm_num) (by norm_num)).girsanov_j1_exponent := by
  have hcl := symmetricClumpR_ge_stirling_floor (r := 2) (by norm_num) (δ₀ := 1) (u := 1 / 2)
    zero_lt_one (by norm_num)
  have hdis := (b25_obstruction_bundle_unconditional_discharge (β := 3) (ρ := 1 / 4)
    (by norm_num) (by norm_num)).1
  exact ⟨hcl, hdis.1, hdis.2.2⟩

end MultiscaleBulk.Obstructions
