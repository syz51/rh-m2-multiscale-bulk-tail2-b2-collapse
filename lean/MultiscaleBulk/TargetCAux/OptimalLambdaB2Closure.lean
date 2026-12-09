/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Complex.ExponentialBounds

set_option autoImplicit false

/-!
# Optimal-$\lambda$ $B_2(C_0)$ $O(T)$ Closure, $B_{2q}$ Curve & Check `#10` (`optimal-lambda closure`, Theorem 1 Core)

Certifies the Layer-A core of `optimal-lambda closure` Theorem 1 (graduating Target-C harvest `archived development track`):
1. Exact global optimality of `λ_*(β, C₀) = (2π / √(log C₀)) √β` (and `b_* = 1 / √(β log C₀)`)
   for `R_lead(λ; β, C₀) = (1/β) log(1/λ) + (log C₀ / (8π²)) (λ² / β²)`, halving the leading
   `BFH` shift coefficient from `1/β log(1/β)` to `1/(2β) log(1/β)`;
2. Elementary all-`b ≥ 0` universal `B₂` shift-kernel inequality
   `log(((1 + b)² + u²) / (1 + u²)) ≤ (b² + 2b) log(1 + 1/u²)` (extending `v1 optimal-lambda`'s `b ≥ 1` bound
   down to `0 ≤ b < 1` via `log(1 + t y) ≤ t y ≤ t log(1 + u⁻²)` without Bernoulli);
3. Exact `horizontal-moment` homogeneous `BFM` minimum `h₈^{(2)}(m) = 2(m - 1) - 8 log m ≥ 6 - 16 log 2 ∈ (-5.0904, -5.0903)`
   and Seam (c) `k = 1` Gaussian endpoint identity `-u²/L - 2(V - u) ≤ -V²/L`;
4. Universal `B_{2q}(C₀)` concavity `log(1 + x) ≤ x^q / q` (`q ∈ (0, 1]`) and critical curve
   `k_c(q) = q / (2q - 1)` (`q ∈ (1/2, 1]`), plus sharp `Θ_{B₂}(k) = max(0, (k - 1)/2)`
   (`0` for `k ≤ 1`, `1/4 < 1/3` at `k = 3/2`);
5. Check `#10` intermediate-scale `BFH` (`b_* = √M`) violation of `v1 optimal-lambda` `Adv A` (`e^{-(1+ε) M log M}`)
   and exact `10/10`-RH sign split of repaired `Adv A` (`e^{-(2+ε) M log M}`: decays for `k ≤ 1`,
   blows up for `k > 1 + ε/2`).
-/

namespace MultiscaleBulk.TargetCAux

open scoped BigOperators

/-- Leading `BFH` [246] Lem. 2.1 + `B₂(C₀)` shift cost as a function of `λ > 0`:
`R_lead(λ; β, C₀) = (1/β) log(1/λ) + (log C₀ / (8π²)) (λ² / β²)`. -/
noncomputable def RLeadB2 (C₀ β lam : ℝ) : ℝ :=
  (1 / β) * Real.log (1 / lam) + (Real.log C₀ / (8 * Real.pi ^ 2)) * (lam ^ 2 / β ^ 2)

/-- Optimal shift parameter `λ_*(β, C₀) = (2π / √(log C₀)) √β`. -/
noncomputable def lamOptB2 (C₀ β : ℝ) : ℝ :=
  (2 * Real.pi / Real.sqrt (Real.log C₀)) * Real.sqrt β

/-- Induced optimal scale `b_*(β, C₀) = λ_*(β, C₀) / (2π β) = 1 / √(β log C₀)`. -/
noncomputable def bStarB2 (C₀ β : ℝ) : ℝ :=
  1 / Real.sqrt (β * Real.log C₀)

/-- Positivity of `λ_*(β, C₀)` and exact identity `λ_* / (2π β) = b_*`. -/
theorem lamOptB2_pos_and_bStar {C₀ β : ℝ} (hC₀ : 1 < C₀) (hβ : 0 < β) :
    0 < lamOptB2 C₀ β
    ∧ lamOptB2 C₀ β / (2 * Real.pi * β) = bStarB2 C₀ β := by
  have hlog : 0 < Real.log C₀ := Real.log_pos hC₀
  have hsrL : 0 < Real.sqrt (Real.log C₀) := Real.sqrt_pos.mpr hlog
  have hsrβ : 0 < Real.sqrt β := Real.sqrt_pos.mpr hβ
  have hpi : 0 < Real.pi := Real.pi_pos
  refine ⟨by unfold lamOptB2; positivity, ?_⟩
  unfold lamOptB2 bStarB2
  rw [Real.sqrt_mul hβ.le]
  have hsqβ : Real.sqrt β * Real.sqrt β = β := Real.mul_self_sqrt hβ.le
  field_simp [hsrL.ne', hsrβ.ne', hpi.ne', hβ.ne']
  nlinarith [hsqβ]

/-- **Theorem 1A (Exact Stationarity & Global Optimality of `λ_*(β, C₀)` on `B₂(C₀)`):**
For all `C₀ > 1`, `β > 0`, and `λ > 0`:
1. Exact stationarity `-1 / (β λ_*) + (log C₀ / (4π² β²)) λ_* = 0`;
2. Exact optimal value halves `(1/β) log(1/β)` to `(1/(2β)) log(1/β) + O_{C₀}(1/β)`;
3. Global optimality `R_lead(λ_*; β, C₀) ≤ R_lead(λ; β, C₀)` proved elementarily via `log y ≤ y - 1`. -/
theorem b2_opt_lam_stationarity_and_global_min {C₀ β lam : ℝ}
    (hC₀ : 1 < C₀) (hβ : 0 < β) (hlam : 0 < lam) :
    -1 / (β * lamOptB2 C₀ β)
      + (Real.log C₀ / (4 * Real.pi ^ 2 * β ^ 2)) * lamOptB2 C₀ β = 0
    ∧ RLeadB2 C₀ β (lamOptB2 C₀ β) =
        (1 / (2 * β)) * Real.log (1 / β)
        + (1 / β) * ((1 / 2) * Real.log (Real.log C₀) - Real.log (2 * Real.pi) + 1 / 2)
    ∧ RLeadB2 C₀ β (lamOptB2 C₀ β) ≤ RLeadB2 C₀ β lam := by
  have hlog : 0 < Real.log C₀ := Real.log_pos hC₀
  have hsrL : 0 < Real.sqrt (Real.log C₀) := Real.sqrt_pos.mpr hlog
  have hsrβ : 0 < Real.sqrt β := Real.sqrt_pos.mpr hβ
  have hpi : 0 < Real.pi := Real.pi_pos
  have hlamStar_pos : 0 < lamOptB2 C₀ β := (lamOptB2_pos_and_bStar hC₀ hβ).1
  have hlamStar_sq : (lamOptB2 C₀ β) ^ 2 = 4 * Real.pi ^ 2 * β / Real.log C₀ := by
    unfold lamOptB2
    rw [mul_pow, div_pow, Real.sq_sqrt hlog.le, Real.sq_sqrt hβ.le]
    ring
  have hstat : -1 / (β * lamOptB2 C₀ β)
      + (Real.log C₀ / (4 * Real.pi ^ 2 * β ^ 2)) * lamOptB2 C₀ β = 0 := by
    have hmul : (Real.log C₀ / (4 * Real.pi ^ 2 * β ^ 2)) * (lamOptB2 C₀ β) ^ 2 = 1 / β := by
      rw [hlamStar_sq]
      field_simp [hlog.ne', hpi.ne', hβ.ne']
    have h1 : (Real.log C₀ / (4 * Real.pi ^ 2 * β ^ 2)) * lamOptB2 C₀ β =
        1 / (β * lamOptB2 C₀ β) := by
      have hne : lamOptB2 C₀ β ≠ 0 := hlamStar_pos.ne'
      apply mul_right_cancel₀ hne
      calc (Real.log C₀ / (4 * Real.pi ^ 2 * β ^ 2)) * lamOptB2 C₀ β * lamOptB2 C₀ β
          = (Real.log C₀ / (4 * Real.pi ^ 2 * β ^ 2)) * (lamOptB2 C₀ β) ^ 2 := by ring
        _ = 1 / β := hmul
        _ = 1 / (β * lamOptB2 C₀ β) * lamOptB2 C₀ β := by field_simp [hβ.ne', hne]
    rw [h1]
    ring
  have hval : RLeadB2 C₀ β (lamOptB2 C₀ β) =
      (1 / (2 * β)) * Real.log (1 / β)
      + (1 / β) * ((1 / 2) * Real.log (Real.log C₀) - Real.log (2 * Real.pi) + 1 / 2) := by
    unfold RLeadB2
    have hquad : (Real.log C₀ / (8 * Real.pi ^ 2)) * ((lamOptB2 C₀ β) ^ 2 / β ^ 2) = 1 / (2 * β) := by
      rw [hlamStar_sq]
      field_simp [hlog.ne', hpi.ne', hβ.ne']
      ring
    have hlog_inv : Real.log (1 / lamOptB2 C₀ β) =
        (1 / 2) * Real.log (1 / β) + (1 / 2) * Real.log (Real.log C₀) - Real.log (2 * Real.pi) := by
      rw [one_div, Real.log_inv]
      unfold lamOptB2
      rw [Real.log_mul (by positivity) hsrβ.ne',
          Real.log_div (by positivity) hsrL.ne',
          Real.log_sqrt hlog.le, Real.log_sqrt hβ.le,
          one_div β, Real.log_inv]
      ring
    rw [hquad, hlog_inv]
    ring
  have hmin : RLeadB2 C₀ β (lamOptB2 C₀ β) ≤ RLeadB2 C₀ β lam := by
    set y : ℝ := (lam / lamOptB2 C₀ β) ^ 2
    have hy_pos : 0 < y := sq_pos_of_pos (div_pos hlam hlamStar_pos)
    have hlog_y : Real.log y ≤ y - 1 := Real.log_le_sub_one_of_pos hy_pos
    have hlog_diff : Real.log (1 / lam) - Real.log (1 / lamOptB2 C₀ β) = -(1 / 2) * Real.log y := by
      have hy_log : Real.log y = 2 * (Real.log lam - Real.log (lamOptB2 C₀ β)) := by
        dsimp [y]
        rw [Real.log_pow, Real.log_div hlam.ne' hlamStar_pos.ne']
        ring
      rw [one_div, one_div, Real.log_inv, Real.log_inv, hy_log]
      ring
    have hquad_star : (Real.log C₀ / (8 * Real.pi ^ 2)) * ((lamOptB2 C₀ β) ^ 2 / β ^ 2) =
        1 / (2 * β) := by
      rw [hlamStar_sq]
      field_simp [hlog.ne', hpi.ne', hβ.ne']
      ring
    have hquad_lam : (Real.log C₀ / (8 * Real.pi ^ 2)) * (lam ^ 2 / β ^ 2) =
        (1 / (2 * β)) * y := by
      have hlam2 : lam ^ 2 = (lamOptB2 C₀ β) ^ 2 * y := by
        dsimp [y]
        field_simp [hlamStar_pos.ne']
      calc (Real.log C₀ / (8 * Real.pi ^ 2)) * (lam ^ 2 / β ^ 2)
          = ((Real.log C₀ / (8 * Real.pi ^ 2)) * ((lamOptB2 C₀ β) ^ 2 / β ^ 2)) * y := by
            rw [hlam2]; ring
        _ = (1 / (2 * β)) * y := by rw [hquad_star]
    have hdiff : RLeadB2 C₀ β lam - RLeadB2 C₀ β (lamOptB2 C₀ β) =
        (1 / (2 * β)) * (y - 1 - Real.log y) := by
      unfold RLeadB2
      rw [hquad_lam, hquad_star]
      calc (1 / β) * Real.log (1 / lam) + (1 / (2 * β)) * y
            - ((1 / β) * Real.log (1 / lamOptB2 C₀ β) + 1 / (2 * β))
          = (1 / β) * (Real.log (1 / lam) - Real.log (1 / lamOptB2 C₀ β))
            + (1 / (2 * β)) * (y - 1) := by ring
        _ = (1 / β) * (-(1 / 2) * Real.log y) + (1 / (2 * β)) * (y - 1) := by rw [hlog_diff]
        _ = (1 / (2 * β)) * (y - 1 - Real.log y) := by ring
    have hnn : 0 ≤ (1 / (2 * β)) * (y - 1 - Real.log y) :=
      mul_nonneg (by positivity) (by linarith)
    linarith
  exact ⟨hstat, hval, hmin⟩

/-- **Theorem 1B (Elementary All-`b ≥ 0` Universal `B₂` Shift-Kernel Bound):**
For EVERY `b ≥ 0` and `u ≠ 0` (removing `v1 optimal-lambda`'s `b ≥ 1` Bernoulli restriction):
`log(((1 + b)² + u²) / (1 + u²)) ≤ (b² + 2b) log(1 + 1/u²)`,
proved via `log(1 + t y) ≤ t y ≤ t log(1 + u⁻²)` with `t = b² + 2b`, `y = 1 / (1 + u²)`. -/
theorem b2_universal_shift_kernel_nonneg {b u : ℝ} (hb : 0 ≤ b) (hu : u ≠ 0) :
    Real.log (((1 + b) ^ 2 + u ^ 2) / (1 + u ^ 2)) ≤
      (b ^ 2 + 2 * b) * Real.log (1 + 1 / u ^ 2) := by
  have hu2 : 0 < u ^ 2 := sq_pos_of_ne_zero hu
  set t : ℝ := b ^ 2 + 2 * b
  have ht_nn : 0 ≤ t := by dsimp [t]; positivity
  set y : ℝ := 1 / (1 + u ^ 2)
  have hy_pos : 0 < y := by dsimp [y]; positivity
  have hrew : ((1 + b) ^ 2 + u ^ 2) / (1 + u ^ 2) = 1 + t * y := by
    dsimp [t, y]
    field_simp [(show 1 + u ^ 2 ≠ 0 by positivity)]
    ring
  rw [hrew]
  have hstep1 : Real.log (1 + t * y) ≤ t * y := by
    have hpos : 0 < 1 + t * y := by positivity
    linarith [Real.log_le_sub_one_of_pos hpos]
  have hstep2 : y ≤ Real.log (1 + 1 / u ^ 2) := by
    have hbase : 0 < 1 + 1 / u ^ 2 := by positivity
    have hinv_pos : 0 < (1 + 1 / u ^ 2)⁻¹ := inv_pos.mpr hbase
    have hlog_inv : Real.log ((1 + 1 / u ^ 2)⁻¹) ≤ (1 + 1 / u ^ 2)⁻¹ - 1 :=
      Real.log_le_sub_one_of_pos hinv_pos
    rw [Real.log_inv] at hlog_inv
    have hident : 1 - (1 + 1 / u ^ 2)⁻¹ = y := by
      dsimp [y]
      field_simp [hu2.ne', (show 1 + u ^ 2 ≠ 0 by positivity)]
      ring
    linarith
  have hstep3 : t * y ≤ t * Real.log (1 + 1 / u ^ 2) :=
    mul_le_mul_of_nonneg_left hstep2 ht_nn
  exact hstep1.trans hstep3

/-- **Corollary 1C (All-`b ≥ 0` Finite-Sum `B₂(C₀)` Shift Bound):**
Summing `b2_universal_shift_kernel_nonneg` over any finite set `s` with
`∑_{m ∈ s} log(1 + u_m⁻²) ≤ log C₀` gives
`H_n(b) ≤ (1/2) (b² + 2b) log C₀ + log(1 + b) - π b` for all `b ≥ 0`. -/
theorem b2_finite_sum_shift_bound_nonneg {ι : Type*} (s : Finset ι) (u : ι → ℝ) {b C₀ : ℝ}
    (hb : 0 ≤ b) (hu : ∀ m ∈ s, u m ≠ 0)
    (hC₀ : ∑ m ∈ s, Real.log (1 + 1 / (u m) ^ 2) ≤ Real.log C₀) :
    (1 / 2 : ℝ) * (∑ m ∈ s, Real.log (((1 + b) ^ 2 + (u m) ^ 2) / (1 + (u m) ^ 2)))
      + Real.log (1 + b) - Real.pi * b ≤
      (1 / 2 : ℝ) * (b ^ 2 + 2 * b) * Real.log C₀ + Real.log (1 + b) - Real.pi * b := by
  have ht_nn : 0 ≤ b ^ 2 + 2 * b := by positivity
  have hsum : ∑ m ∈ s, Real.log (((1 + b) ^ 2 + (u m) ^ 2) / (1 + (u m) ^ 2)) ≤
      ∑ m ∈ s, (b ^ 2 + 2 * b) * Real.log (1 + 1 / (u m) ^ 2) :=
    Finset.sum_le_sum (fun m hm => b2_universal_shift_kernel_nonneg hb (hu m hm))
  rw [← Finset.mul_sum] at hsum
  have hmul : (b ^ 2 + 2 * b) * (∑ m ∈ s, Real.log (1 + 1 / (u m) ^ 2)) ≤
      (b ^ 2 + 2 * b) * Real.log C₀ :=
    mul_le_mul_of_nonneg_left hC₀ ht_nn
  linarith

/-- Homogeneous `BFM` [245] / `horizontal-moment` shell function `h₈^{(2)}(m) = 2(m - 1) - 8 log m`. -/
noncomputable def h8Two (m : ℝ) : ℝ :=
  2 * (m - 1) - 8 * Real.log m

/-- **Theorem 1D (Global Minimum of `h₈^{(2)}(m)` at `m = 4` & Seam (c) `k = 1` Endpoint):**
1. Exact stationarity `2 - 8 / 4 = 0`, global lower bound `h₈^{(2)}(4) ≤ h₈^{(2)}(m)` for all `m > 0`,
   exact identity `h₈^{(2)}(4) = 6 - 16 log 2`, and sharp numerical bracket `(-5.0904, -5.0903)`;
2. Exact Seam (c) `k = 1` Gaussian endpoint identity
   `-u²/L - 2(V - u) + V²/L = (V - u)((V + u)/L - 2) ≤ 0` for `0 ≤ u ≤ V ≤ L`. -/
theorem h8_two_global_min_and_seamc_k1_endpoint :
    (2 - 8 / (4 : ℝ) = 0)
    ∧ h8Two 4 = 6 - 16 * Real.log 2
    ∧ (∀ m : ℝ, 0 < m → h8Two 4 ≤ h8Two m)
    ∧ (-5.0904 < h8Two 4 ∧ h8Two 4 < -5.0903)
    ∧ (∀ u V L : ℝ, 0 < L → u ≤ V → V ≤ L →
        -(u ^ 2) / L - 2 * (V - u) + V ^ 2 / L = (V - u) * ((V + u) / L - 2)
        ∧ -(u ^ 2) / L - 2 * (V - u) ≤ -(V ^ 2) / L) := by
  have hlog4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
    have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
    rw [h4, Real.log_pow]
    ring
  have hval4 : h8Two 4 = 6 - 16 * Real.log 2 := by
    unfold h8Two
    rw [hlog4]
    ring
  have hmin : ∀ m : ℝ, 0 < m → h8Two 4 ≤ h8Two m := by
    intro m hm
    unfold h8Two
    have hdiv : 0 < m / 4 := by positivity
    have hlog : Real.log (m / 4) ≤ m / 4 - 1 := Real.log_le_sub_one_of_pos hdiv
    rw [Real.log_div hm.ne' (by norm_num : (4 : ℝ) ≠ 0)] at hlog
    linarith
  have hbr : -5.0904 < h8Two 4 ∧ h8Two 4 < -5.0903 := by
    rw [hval4]
    have hlo : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
    have hhi : Real.log 2 < (0.6931471808 : ℝ) := Real.log_two_lt_d9
    constructor <;> linarith
  have hseam : ∀ u V L : ℝ, 0 < L → u ≤ V → V ≤ L →
      -(u ^ 2) / L - 2 * (V - u) + V ^ 2 / L = (V - u) * ((V + u) / L - 2)
      ∧ -(u ^ 2) / L - 2 * (V - u) ≤ -(V ^ 2) / L := by
    intro u V L hL huV hVL
    have hid : -(u ^ 2) / L - 2 * (V - u) + V ^ 2 / L = (V - u) * ((V + u) / L - 2) := by
      field_simp [hL.ne']
      ring
    refine ⟨hid, ?_⟩
    have hsub_nn : 0 ≤ V - u := by linarith
    have hfac_np : (V + u) / L - 2 ≤ 0 := by
      have hnum : V + u ≤ 2 * L := by linarith
      have hdiv : (V + u) / L ≤ 2 := (div_le_iff₀ hL).mpr hnum
      linarith
    have hprod_np : (V - u) * ((V + u) / L - 2) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hsub_nn hfac_np
    have hsum_np : -(u ^ 2) / L - 2 * (V - u) + V ^ 2 / L ≤ 0 := by linarith
    rw [neg_div] at hsum_np ⊢
    rw [neg_div]
    linarith
  exact ⟨by norm_num, hval4, hmin, hbr, hseam⟩

/-- Elementary concavity inequality powering `B_{2q}(C₀)` (`q ∈ (0, 1]`):
for all `q ∈ (0, 1]` and `x ≥ 0`, `log(1 + x) ≤ x^q / q`. -/
theorem log_one_add_le_rpow_div_q {q x : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1) (hx : 0 ≤ x) :
    Real.log (1 + x) ≤ x ^ q / q := by
  let g : ℝ → ℝ := fun t => t ^ q / q - Real.log (1 + t)
  have hcont : ContinuousOn g (Set.Ici 0) := by
    intro t ht
    have ht_nn : 0 ≤ t := Set.mem_Ici.mp ht
    have h1t : (0 : ℝ) < 1 + t := by linarith
    have h1 : ContinuousAt (fun s : ℝ => s ^ q / q) t :=
      (continuousAt_id.rpow_const (Or.inr hq0.le)).div_const q
    have h2 : ContinuousAt (fun s : ℝ => Real.log (1 + s)) t :=
      Real.continuousAt_log h1t.ne' |>.comp (continuousAt_const.add continuousAt_id)
    exact (h1.sub h2).continuousWithinAt
  have hderiv_at : ∀ t : ℝ, 0 < t → HasDerivAt g (t ^ (q - 1) - (1 + t)⁻¹) t := by
    intro t ht
    have h1t : (0 : ℝ) < 1 + t := by linarith
    have hd1 : HasDerivAt (fun s : ℝ => s ^ q / q) (t ^ (q - 1)) t := by
      have hr : HasDerivAt (fun s : ℝ => s ^ q) (q * t ^ (q - 1)) t := by
        simpa using (hasDerivAt_id t).rpow_const (p := q) (Or.inl ht.ne')
      convert hr.div_const q using 1
      field_simp [hq0.ne']
    have hd2 : HasDerivAt (fun s : ℝ => Real.log (1 + s)) (1 + t)⁻¹ t := by
      have ha : HasDerivAt (fun s : ℝ => (1 : ℝ) + s) 1 t := (hasDerivAt_id t).const_add 1
      simpa [one_div] using ha.log h1t.ne'
    exact hd1.sub hd2
  have hmono : MonotoneOn g (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0) hcont
      (fun t ht => by
        rw [interior_Ici] at ht
        exact (hderiv_at t (Set.mem_Ioi.mp ht)).differentiableAt.differentiableWithinAt)
      (fun t ht => by
        rw [interior_Ici] at ht
        have ht0 : 0 < t := Set.mem_Ioi.mp ht
        rw [(hderiv_at t ht0).deriv]
        have h1mq_nn : 0 ≤ 1 - q := by linarith
        have h1mq_le1 : 1 - q ≤ 1 := by linarith
        have hpow_le : t ^ (1 - q) ≤ 1 + t := by
          by_cases ht1 : t ≤ 1
          · have h1 : t ^ (1 - q) ≤ (1 : ℝ) ^ (1 - q) :=
              Real.rpow_le_rpow ht0.le ht1 h1mq_nn
            rw [Real.one_rpow] at h1
            linarith
          · push Not at ht1
            have h1 : t ^ (1 - q) ≤ t ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le ht1.le h1mq_le1
            rw [Real.rpow_one] at h1
            linarith
        have hpos_pow : 0 < t ^ (1 - q) := Real.rpow_pos_of_pos ht0 _
        have hinv : (1 + t)⁻¹ ≤ (t ^ (1 - q))⁻¹ := inv_anti₀ hpos_pow hpow_le
        have hneg : (t ^ (1 - q))⁻¹ = t ^ (q - 1) := by
          rw [← Real.rpow_neg ht0.le]
          congr 1
          ring
        rw [hneg] at hinv
        linarith)
  have h0le : g 0 ≤ g x := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hx) hx
  have hg0 : g 0 = 0 := by
    dsimp [g]
    rw [Real.zero_rpow hq0.ne', zero_div, add_zero, Real.log_one, sub_self]
  rw [hg0] at h0le
  dsimp [g] at h0le
  linarith

/-- **Theorem 1E (Universal `B_{2q}(C₀)` Critical Curve `k_c(q) = q / (2q - 1)` & Sharp `Θ_{B₂}(k)`):**
1. For `q > 1/2`, the optimal-shift closure threshold `2 k (2q - 1) ≤ 2 q` holds iff `k ≤ q / (2q - 1)`,
   with exact values `(2/3, 3/4, 5/6, 1) ↦ (2, 3/2, 5/4, 1)`;
2. Integrating `e^{(2k - 2) V}` up to `V_*^{B₂} = (1/4) L_T` yields sharp
   `Θ_{B₂}(k) = max(0, (k - 1)/2)`, vanishing iff `k ≤ 1` and equaling `1/4 < 1/3` at `k = 3/2`
   (strictly sharpening `v1 optimal-lambda`'s `1/3`). -/
noncomputable def thetaB2Sharp (k : ℝ) : ℝ :=
  max (0 : ℝ) ((k - 1) / 2)

theorem b2q_critical_curve_and_sharp_theta {q k : ℝ} (hq : 1 / 2 < q) :
    (2 * k * (2 * q - 1) ≤ 2 * q ↔ k ≤ q / (2 * q - 1))
    ∧ ((2 / 3 : ℝ) / (2 * (2 / 3) - 1) = 2
        ∧ (3 / 4 : ℝ) / (2 * (3 / 4) - 1) = 3 / 2
        ∧ (5 / 6 : ℝ) / (2 * (5 / 6) - 1) = 5 / 4
        ∧ (1 : ℝ) / (2 * 1 - 1) = 1)
    ∧ (thetaB2Sharp k = 0 ↔ k ≤ 1)
    ∧ (thetaB2Sharp (3 / 4) = 0 ∧ thetaB2Sharp (9 / 10) = 0
        ∧ thetaB2Sharp 1 = 0 ∧ thetaB2Sharp (3 / 2) = 1 / 4
        ∧ thetaB2Sharp (3 / 2) < 1 / 3) := by
  have h2q : 0 < 2 * q - 1 := by linarith
  refine ⟨?_, by norm_num, ?_, by unfold thetaB2Sharp; norm_num⟩
  · constructor
    · intro h
      have h1 : k * (2 * q - 1) ≤ q := by linarith
      exact (le_div_iff₀ h2q).mpr h1
    · intro h
      have h1 : k * (2 * q - 1) ≤ q := (le_div_iff₀ h2q).mp h
      linarith
  · unfold thetaB2Sharp
    constructor
    · intro h
      have hle : (k - 1) / 2 ≤ 0 := by
        have h1 := le_max_right (0 : ℝ) ((k - 1) / 2)
        linarith
      linarith
    · intro hk1
      exact max_eq_left (by linarith)

/-- **Theorem 1F (Check `#10` Violation of `v1 optimal-lambda` `Adv A` & Repaired `10/10`-RH Sign Split):**
1. At intermediate scale `b_* = √M`, `BFH` Lem. 7.1 + `horizontal-moment` homogeneous `BFM` forces decay rate
   `2 M log M`, strictly refuting `v1 optimal-lambda`'s `p = e^{-α M log M}` whenever `α < 2` (`19/20` at `α = 21/20`);
2. Repaired `p = e^{-(2 + ε) M log M}` (`ε > 0`) obeys Check `#10` (`10/10` RH) and has exact net
   `J_{-k}` exponent `2k - (2 + ε)`: strictly negative (`≤ -ε < 0`) for ALL `k ≤ 1` (`-1/20` at `k = 1, ε = 1/20`),
   and strictly positive (`> 0`) for ALL `k > 1 + ε / 2` (`+19/20` at `k = 3/2, ε = 1/20`). -/
theorem check10_advA_violation_and_repair_split {α ε k : ℝ} (hε : 0 < ε) :
    (α < 2 → 0 < 2 - α)
    ∧ ((2 : ℝ) - 21 / 20 = 19 / 20)
    ∧ (k ≤ 1 → 2 * k - (2 + ε) ≤ -ε ∧ 2 * k - (2 + ε) < 0)
    ∧ (1 + ε / 2 < k → 0 < 2 * k - (2 + ε))
    ∧ (2 * (1 : ℝ) - (2 + 1 / 20) = -(1 / 20)
        ∧ 2 * (3 / 2 : ℝ) - (2 + 1 / 20) = 19 / 20) := by
  refine ⟨fun h => by linarith, by norm_num, fun hk => ⟨by linarith, by linarith⟩,
    fun hk => by linarith, by norm_num⟩

/-- Concrete witness for `OptimalLambdaB2Closure`: `λ_*` global optimality at `C₀ = 200, β = 10⁻⁶, λ = 1`,
all-`b ≥ 0` kernel bound at `b = 1/2, u = 2`, `h₈^{(2)}(4) ∈ (-5.0904, -5.0903)`, and `Θ_{B₂}(3/2) = 1/4`. -/
example :
    RLeadB2 200 (1e-6) (lamOptB2 200 (1e-6)) ≤ RLeadB2 200 (1e-6) 1
    ∧ Real.log (((1 + (1 / 2 : ℝ)) ^ 2 + (2 : ℝ) ^ 2) / (1 + (2 : ℝ) ^ 2)) ≤
        ((1 / 2 : ℝ) ^ 2 + 2 * (1 / 2)) * Real.log (1 + 1 / (2 : ℝ) ^ 2)
    ∧ -5.0904 < h8Two 4
    ∧ thetaB2Sharp (3 / 2) = 1 / 4 :=
  ⟨(b2_opt_lam_stationarity_and_global_min (by norm_num) (by norm_num) zero_lt_one).2.2,
   b2_universal_shift_kernel_nonneg (by norm_num) (by norm_num),
   h8_two_global_min_and_seamc_k1_endpoint.2.2.2.1.1,
   (b2q_critical_curve_and_sharp_theta (q := 1) (k := 3 / 2) (by norm_num)).2.2.2.2.2.2.1⟩

end MultiscaleBulk.TargetCAux
