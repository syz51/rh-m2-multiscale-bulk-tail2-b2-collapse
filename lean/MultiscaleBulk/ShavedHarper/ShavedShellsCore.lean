/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import MultiscaleBulk.OptLambdaHarper.GenHarperBounds
import MultiscaleBulk.OptLambdaHarper.Weight2F1AndVariance

/-!
# Shaved Unweighted-Partition Harper — Top-Shell Cancellation & Dyadic Partition (`ShavedShellsCore`)

100% pure-Mathlib (`Bucket B = 0`, zero `sorry`, zero custom axioms) core shell definitions and
disjoint dyadic partition powering `optimal-lambda closure` Theorem 3's polylog shaving `(log C₁)^8 → (log C₁)^4`:

1. **Top-Shell Weight Cancellation (`abs_one_sub_w_lambda_le`, `top_shell_diff_integral_le`):**
   From `MultiscaleBulk.OptLambdaHarper.w_lambda_bfh_lemma22`, proves `|1 - w_λ(u)| ≤ 2 u (1 - u) log(1/λ) + 15 u`
   and certifies `C₂ * ∫_{1 - 1/C₂}^1 (w_λ(u) - 1)² / u du ≤ 600`.
2. **Unweighted Prime Blocks `shGBlk` & Difference Shells (`shTopPrimes`, `shLowPrimes`, `shB0LargeSet`):**
   Decomposes `P_x x_j δ_j s` exactly into unweighted `shGBlk` plus disjoint difference shells
   (`shTinySet`, `shB0LargeSet`, `shTopPrimes`, `shLowPrimes`) via `P_x_eq_shG_add_shD_decomp`.
-/

set_option autoImplicit false

open scoped BigOperators Classical
open Complex Real Finset MeasureTheory Set
open MultiscaleBulk.Bulk
open MultiscaleBulk.OptLambdaHarper
open HardGapBarrier1
open HardGapBarrier1.HadamardBFH
open HardGapBarrier1.HarperComb
open MicroWindow.SeamC
  (c_prime P_x primeSet primeSet_prime Z_lam Z_lam_nonneg b_delta_prime_mul_rpow)

namespace MultiscaleBulk.ShavedHarper

noncomputable section

/-! ## 1. Top-Shell `w_lambda` Difference Bound & Cancellation Integral -/

/-- Exact weight-difference bound from `BFH` Lem. 2.2 (`Weight2F1Core.w_lambda_bfh_lemma22`):
for `0 < lam_eff ≤ 1` and `0 < u ≤ 1`,
`|1 - w_lambda lam_eff u| ≤ 2 * u * (1 - u) * Real.log (1 / lam_eff) + 15 * u`. -/
lemma abs_one_sub_w_lambda_le {lam_eff u : ℝ} (hlam0 : 0 < lam_eff) (hlam1 : lam_eff ≤ 1)
    (hu0 : 0 < u) (hu1 : u ≤ 1) :
    |1 - w_lambda lam_eff u| ≤ 2 * u * (1 - u) * Real.log (1 / lam_eff) + 15 * u := by
  have h := w_lambda_bfh_lemma22 hlam0 hlam1 hu0 hu1
  have hL_nn : 0 ≤ Real.log (1 / lam_eff) := Real.log_nonneg ((one_le_div hlam0).mpr hlam1)
  have hterm_nn : 0 ≤ 2 * u * (1 - u) * Real.log (1 / lam_eff) := by
    have h1u : 0 ≤ 1 - u := by linarith
    positivity
  have hsplit : 1 - w_lambda lam_eff u =
      -(w_lambda lam_eff u - (1 + 2 * u * (1 - u) * Real.log (1 / lam_eff))) -
        2 * u * (1 - u) * Real.log (1 / lam_eff) := by ring
  rw [hsplit]
  have htri := abs_sub (-(w_lambda lam_eff u - (1 + 2 * u * (1 - u) * Real.log (1 / lam_eff))))
    (2 * u * (1 - u) * Real.log (1 / lam_eff))
  rw [abs_neg, abs_of_nonneg hterm_nn] at htri
  linarith

/-- **Top-Shell Integral Cancellation (`top_shell_diff_integral_le`):**
For `0 < lam ≤ 1 / 2` and `2 ≤ C₂` with `log(1/lam) ≤ C₂`, the top-shell `L²`-excess integral
cancels `log(1/lam) ≈ C₂` completely:
`C₂ * ∫ u in (1 - 1 / C₂)..1, (w_lambda lam u - 1)² / u ≤ 600`. -/
theorem top_shell_diff_integral_le {lam C₂ : ℝ} (hlam0 : 0 < lam) (hlam1 : lam ≤ 1 / 2)
    (hC2 : 2 ≤ C₂) (hL : Real.log (1 / lam) ≤ C₂) :
    C₂ * ∫ u in (1 - 1 / C₂)..1, (w_lambda lam u - 1) ^ 2 / u ≤ 600 := by
  have hC2_pos : 0 < C₂ := by linarith
  have hlo_ge_half : (1 / 2 : ℝ) ≤ 1 - 1 / C₂ := by
    have : 1 / C₂ ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hC2
    linarith
  have hle : 1 - 1 / C₂ ≤ 1 := by linarith [one_div_pos.mpr hC2_pos]
  have hcont_h : ContinuousOn (h_var_ext lam) (Set.Icc (0 : ℝ) 1) :=
    continuousOn_of_lipschitzOn_Icc (by positivity) (h_var_ext_bounds_and_lip hlam0 hlam1).2
  have hw_nn : ∀ u : ℝ, 0 < u → u ≤ 1 → 0 ≤ w_lambda lam u := fun u hu0 hu1 => by
    rw [w_lambda_eq_2F1 hlam0 hu0 hu1]
    have hq0 : 0 < Real.exp (-lam) := Real.exp_pos _
    have hq1 : Real.exp (-lam) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    have hem2_le1 : Real.exp (-(2 * lam * (1 - u))) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    have hf1 : 0 ≤ hypgeom2F1_1 (u + 1) (Real.exp (-lam)) :=
      tsum_nonneg fun n => by positivity
    have hf2 : 0 ≤ hypgeom2F1_1 (2 - u) (Real.exp (-lam)) :=
      tsum_nonneg fun n => mul_nonneg (div_nonneg (by linarith) (by linarith [Nat.cast_nonneg (α := ℝ) n])) (by positivity)
    have ht1 : 0 ≤ (1 - Real.exp (-(2 * lam * (1 - u)))) / (1 - Real.exp (-lam)) :=
      div_nonneg (by linarith) (by linarith)
    have ht2 : 0 ≤ (1 - u) / (u + 1) * Real.exp (-lam) * hypgeom2F1_1 (u + 1) (Real.exp (-lam)) := by
      have : 0 ≤ 1 - u := by linarith
      positivity
    have ht3 : 0 ≤ Real.exp (-(2 * lam * (1 - u))) * ((1 - u) / (2 - u)) * hypgeom2F1_1 (2 - u) (Real.exp (-lam)) :=
      mul_nonneg (mul_nonneg (Real.exp_pos _).le (div_nonneg (by linarith) (by linarith))) hf2
    refine mul_nonneg (Real.exp_pos _).le ?_
    nlinarith
  have hsub_Icc : Set.Icc (1 - 1 / C₂) 1 ⊆ Set.Icc (0 : ℝ) 1 := fun u hu => ⟨by linarith [hu.1], hu.2⟩
  let g : ℝ → ℝ := fun u => (Real.sqrt (1 + u * h_var_ext lam u) - 1) ^ 2 / u
  have hcont : ContinuousOn g (Set.Icc (1 - 1 / C₂) 1) := by
    refine ContinuousOn.div
      (((continuousOn_const.add (continuousOn_id.mul (hcont_h.mono hsub_Icc))).sqrt.sub
        continuousOn_const).pow 2)
      continuousOn_id fun u hu => by linarith [hu.1]
  have hg_eq : ∀ u ∈ Set.Ioc (1 - 1 / C₂) 1, (w_lambda lam u - 1) ^ 2 / u = g u := fun u hu => by
    have hu0 : 0 < u := by linarith [hu.1]
    have hsq : 1 + u * h_var_ext lam u = (w_lambda lam u) ^ 2 := by
      rw [h_var_ext_eq_div hlam0 hu0 hu.2]; field_simp [hu0.ne']; ring
    dsimp only [g]; rw [hsq, Real.sqrt_sq (hw_nn u hu0 hu.2)]
  have heq_ext : ∫ u in (1 - 1 / C₂)..1, (w_lambda lam u - 1) ^ 2 / u =
      ∫ u in (1 - 1 / C₂)..1, g u := by
    rw [intervalIntegral.integral_of_le hle, intervalIntegral.integral_of_le hle]
    exact setIntegral_congr_fun measurableSet_Ioc hg_eq
  rw [heq_ext]
  have hpt : ∀ u ∈ Set.Ioc (1 - 1 / C₂) 1, g u ≤ 578 := by
    intro u hu
    have hu0 : 0 < u := by linarith [hu.1]
    rw [← hg_eq u hu]
    have habs := abs_one_sub_w_lambda_le hlam0 (by linarith) hu0 hu.2
    rw [abs_sub_comm] at habs
    have h1u : 1 - u ≤ 1 / C₂ := by linarith [hu.1]
    have hprod : 2 * u * (1 - u) * Real.log (1 / lam) ≤ 2 := by
      have hL_nn : 0 ≤ Real.log (1 / lam) := Real.log_nonneg ((one_le_div hlam0).mpr (by linarith))
      have h1 : (1 - u) * Real.log (1 / lam) ≤ (1 / C₂) * C₂ :=
        mul_le_mul h1u hL hL_nn (by positivity)
      rw [one_div_mul_cancel hC2_pos.ne'] at h1
      nlinarith [hu.2]
    have h17 : |w_lambda lam u - 1| ≤ 17 := by nlinarith [hu.2]
    have hsq : (w_lambda lam u - 1) ^ 2 ≤ 289 := by
      have := pow_le_pow_left₀ (abs_nonneg _) h17 2
      rw [sq_abs] at this; norm_num at this; exact this
    have hu_half : (1 / 2 : ℝ) ≤ u := by linarith [hu.1]
    rw [div_le_iff₀ hu0]; nlinarith
  have hint : ∫ u in (1 - 1 / C₂)..1, g u ≤ 578 / C₂ := by
    rw [intervalIntegral.integral_of_le hle]
    calc ∫ u in Set.Ioc (1 - 1 / C₂) 1, g u
        ≤ ∫ _u in Set.Ioc (1 - 1 / C₂) 1, (578 : ℝ) :=
          setIntegral_mono_on (hcont.intervalIntegrable_of_Icc hle).1 intervalIntegrable_const.1 measurableSet_Ioc hpt
      _ = 578 * (1 - (1 - 1 / C₂)) := by
          rw [← intervalIntegral.integral_of_le hle, intervalIntegral.integral_const, smul_eq_mul]; ring
      _ = 578 / C₂ := by ring
  have hm := mul_le_mul_of_nonneg_left hint hC2_pos.le
  rw [mul_div_cancel₀ _ hC2_pos.ne'] at hm
  linarith

/-! ## 2. Effective `λ_eff ≤ 1`, Unweighted Prime Blocks `shGBlk` & Difference Coefficient `shDiffCoeff` -/

private lemma shiftDelta_mul_log_le_one {T lam β : ℝ} (hT : 1000 ≤ T) (hlam0 : 0 < lam)
    (hlam4 : lam ≤ 1 / 4) (hβ0 : 0 < β) (hβ64 : β ≤ 1 / 64)
    (hL_ratio : (2 / 3 : ℝ) * Real.log T ≤ L_T T) :
    shiftDelta T lam β * Real.log (T ^ β) ≤ 1 := by
  have hTpos : 0 < T := by linarith
  have hLT : 0 < L_T T := L_T_pos (by linarith [Real.pi_lt_four])
  have hlogT_nn : 0 ≤ Real.log T := Real.log_nonneg (by linarith)
  rw [Real.log_rpow hTpos]
  unfold shiftDelta alpha0
  have hrew : (1 + lam / (2 * Real.pi * β)) * (2 * Real.pi / L_T T) * (β * Real.log T) =
      (2 * Real.pi * β + lam) * (Real.log T / L_T T) := by
    field_simp [Real.pi_pos.ne', hβ0.ne', hLT.ne']
  rw [hrew]
  have h1 : 2 * Real.pi * β + lam ≤ 3 / 8 := by nlinarith [Real.pi_lt_four]
  have h2 : Real.log T / L_T T ≤ 3 / 2 := (div_le_iff₀ hLT).mpr (by linarith)
  nlinarith [div_nonneg hlogT_nn hLT.le]

/-- Unweighted prime coefficient `cUnw p = -1` (constant magnitude `1`, independent of `C₂`). -/
def shUnwCoeff : ℕ → ℂ := fun _ => (-1 : ℂ)

/-- Weight-excess difference coefficient `d_ℓ(p) = c_prime x δ p + 1 = 1 - w_{λ_eff}(u_p)`. -/
def shDiffCoeff (x δ : ℝ) (p : ℕ) : ℂ :=
  c_prime x δ p + 1

/-- Unweighted block sum `G_blk(i, s) = ∑_{p ∈ B_i} (-1) p^{-s}`. -/
def shGBlk (β_K r : ℝ) (K : ℕ) (T : ℝ) (i : ℕ) (s : ℂ) : ℂ :=
  ∑ p ∈ genBlock β_K r K T i, shUnwCoeff p * (p : ℂ) ^ (-s)

/-- Difference polynomial on any finite prime set `P`: `D(P, s) = ∑_{p ∈ P} (c_prime x δ p + 1) p^{-s}`. -/
def shDPoly (P : Finset ℕ) (x δ : ℝ) (s : ℂ) : ℂ :=
  ∑ p ∈ P, shDiffCoeff x δ p * (p : ℂ) ^ (-s)

/-- Pointwise bound on `‖shDiffCoeff (T^β) (shiftDelta T lam β) p‖` via `abs_one_sub_w_lambda_le`. -/
lemma norm_shDiffCoeff_le {T lam β C₂ : ℝ} {p : ℕ} (hT : 1000 ≤ T) (hlam0 : 0 < lam)
    (hlam4 : lam ≤ 1 / 4) (hβ0 : 0 < β) (hβ64 : β ≤ 1 / 64) (hx2 : 2 ≤ T ^ β)
    (hL_ratio : (2 / 3 : ℝ) * Real.log T ≤ L_T T) (hZ : Z_lam lam ≤ C₂)
    (hp : Nat.Prime p) (hpx : (p : ℝ) ≤ T ^ β) :
    let u := Real.log (p : ℝ) / Real.log (T ^ β)
    ‖shDiffCoeff (T ^ β) (shiftDelta T lam β) p‖ ≤ 2 * u * (1 - u) * C₂ + 15 * u := by
  intro u
  have hlogx : 0 < Real.log (T ^ β) := Real.log_pos (by linarith)
  have hlp : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast hp.one_lt)
  have hu0 : 0 < u := div_pos hlp hlogx
  have hu1 : u ≤ 1 := (div_le_one hlogx).mpr (Real.log_le_log (by exact_mod_cast hp.pos) hpx)
  have hle_eff := lam_le_shiftDelta_mul_log hT hlam0 hβ0
  have h1_eff := shiftDelta_mul_log_le_one hT hlam0 hlam4 hβ0 hβ64 hL_ratio
  have hlog_le : Real.log (1 / (shiftDelta T lam β * Real.log (T ^ β))) ≤ C₂ := by
    have h1 : Real.log (1 / (shiftDelta T lam β * Real.log (T ^ β))) ≤ Real.log (1 / lam) :=
      Real.log_le_log (one_div_pos.mpr (lt_of_lt_of_le hlam0 hle_eff))
        (one_div_le_one_div_of_le hlam0 hle_eff)
    have h2 : Real.log (1 / lam) ≤ Z_lam lam := by linarith [(Z_lam_sub_log_inv_bounds hlam0).1]
    linarith
  unfold shDiffCoeff c_prime
  rw [b_delta_prime_mul_rpow hp hpx]
  have hrew : (((-w_lambda (shiftDelta T lam β * Real.log (T ^ β)) u : ℝ) : ℂ) + 1) =
      (((1 - w_lambda (shiftDelta T lam β * Real.log (T ^ β)) u : ℝ) : ℂ)) := by push_cast; ring
  change ‖(((-w_lambda (shiftDelta T lam β * Real.log (T ^ β)) u : ℝ) : ℂ) + 1)‖ ≤ _
  rw [hrew, Complex.norm_real, Real.norm_eq_abs]
  have habs := abs_one_sub_w_lambda_le (lt_of_lt_of_le hlam0 hle_eff) h1_eff hu0 hu1
  have hu1_nn : 0 ≤ 2 * u * (1 - u) := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left hlog_le hu1_nn]

/-! ## 3. Exact Disjoint Dyadic Shell Partition of `primeSet (genCutoff β_K r K T j)` -/

/-- Number of grid steps `d_half = ⌊log 2 / log r⌋₊` such that `r^d ≤ 2`. -/
def shHalfSteps (r : ℝ) : ℕ :=
  Nat.floor (Real.log 2 / Real.log r)

/-- Base top-shell block width `s₀(k) = ⌈2 k⌉₊`. -/
def shTopWidth (k : ℝ) : ℕ :=
  Nat.ceil (2 * k)

/-- Number of dyadic top shells `m ∈ {0, ..., shTopMaxM r}` covering `j - i ≤ shHalfSteps r`. -/
def shTopMaxM (r : ℝ) : ℕ :=
  Nat.clog 2 (shHalfSteps r + 1) + 1

/-- Block-index set `I_m(j)` for the `m`-th top dyadic shell (`0 ≤ m ≤ shTopMaxM r`). -/
def shTopIdx (k r : ℝ) (j : ℕ) : ℕ → Finset ℕ
  | 0 => (Finset.Icc 1 j).filter (fun i => j - i < min (shTopWidth k) (shHalfSteps r + 1))
  | m + 1 => (Finset.Icc 1 j).filter (fun i =>
      2 ^ m * shTopWidth k ≤ j - i ∧ j - i < min (2 ^ (m + 1) * shTopWidth k) (shHalfSteps r + 1))

/-- Prime set of the `m`-th top dyadic shell at level `j`. -/
def shTopPrimes (β_K r : ℝ) (K : ℕ) (T k : ℝ) (j m : ℕ) : Finset ℕ :=
  (shTopIdx k r j m).biUnion (genBlock β_K r K T)

/-- Number of lower dyadic shells `n ∈ {1, ..., shLowMaxN}` covering `β_i ≤ β_j / 2`. -/
def shLowMaxN (β_K r : ℝ) (K j : ℕ) : ℕ :=
  Nat.clog 2 (Nat.ceil (genBeta β_K r K j / genBeta β_K r K 0) + 1) + 1

/-- Block-index set `U_n(j)` (`n ≥ 1`) for the `n`-th lower dyadic shell (`β_j / 2^{n+1} < β_i ≤ β_j / 2^n`). -/
def shLowIdx (β_K r : ℝ) (K j n : ℕ) : Finset ℕ :=
  (Finset.Icc 1 j).filter (fun i =>
    shHalfSteps r < j - i ∧
    genBeta β_K r K j / (2 : ℝ) ^ (n + 1) < genBeta β_K r K i ∧
    genBeta β_K r K i ≤ genBeta β_K r K j / (2 : ℝ) ^ n)

/-- Prime set of the `n`-th lower dyadic shell at level `j`. -/
def shLowPrimes (β_K r : ℝ) (K : ℕ) (T : ℝ) (j n : ℕ) : Finset ℕ :=
  (shLowIdx β_K r K j n).biUnion (genBlock β_K r K T)

/-- Tiny primes `p ≤ 2 (L_2 T)²` inside block `0` (bounded deterministically by triangle inequality). -/
def shTinySet (β_K r : ℝ) (K : ℕ) (T : ℝ) : Finset ℕ :=
  (genBlock β_K r K T 0).filter (fun p => (p : ℝ) ≤ 2 * (L_2 T) ^ 2)

/-- Remaining block-`0` primes `2 (L_2 T)² < p ≤ x_0` (disjoint from all small prime-square shells). -/
def shB0LargeSet (β_K r : ℝ) (K : ℕ) (T : ℝ) : Finset ℕ :=
  (genBlock β_K r K T 0).filter (fun p => 2 * (L_2 T) ^ 2 < (p : ℝ))

/-- Exact step count bound `r ^ (shHalfSteps r) ≤ 2 < r ^ (shHalfSteps r + 1)`. -/
lemma r_pow_shHalfSteps_bounds {r : ℝ} (hr1 : 1 < r) :
    r ^ shHalfSteps r ≤ 2 ∧ 2 < r ^ (shHalfSteps r + 1) := by
  have hlogr : 0 < Real.log r := Real.log_pos hr1
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hq_nn : 0 ≤ Real.log 2 / Real.log r := div_nonneg hlog2.le hlogr.le
  constructor
  · rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by linarith), ← Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    apply Real.exp_le_exp.mpr
    have hfl := Nat.floor_le hq_nn
    have hm := mul_le_mul_of_nonneg_left hfl hlogr.le
    rwa [mul_div_cancel₀ _ hlogr.ne'] at hm
  · rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by linarith), ← Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    apply Real.exp_lt_exp.mpr
    have hlt := Nat.lt_floor_add_one (Real.log 2 / Real.log r)
    have hm := mul_lt_mul_of_pos_left hlt hlogr
    rw [mul_div_cancel₀ _ hlogr.ne'] at hm
    unfold shHalfSteps
    simpa [Nat.cast_add, Nat.cast_one] using hm

/-- Exact level-`0` decomposition `P_x x_0 δ_0 s = G_blk(0) + D(shTinySet) + D(shB0LargeSet)`. -/
lemma P_x_zero_eq_shG_add_shD {β_K r lam T : ℝ} {K : ℕ}
    (hβ : 0 < β_K) (hr1 : 1 < r) (hT : 1000 ≤ T) (hx0 : 2 ≤ genCutoff β_K r K T 0) (s : ℂ) :
    let x := genCutoff β_K r K T 0
    let δ := shiftDelta T lam (genBeta β_K r K 0)
    P_x x δ s = shGBlk β_K r K T 0 s + shDPoly (shTinySet β_K r K T) x δ s +
      shDPoly (shB0LargeSet β_K r K T) x δ s := by
  intro x δ
  have hP := P_x_eq_sum_genF (lam := lam) hβ hr1 (by linarith) K hx0 0 s
  rw [Finset.sum_range_one] at hP
  have hsplit : genF β_K r lam K T 0 0 s =
      shGBlk β_K r K T 0 s + shDPoly (genBlock β_K r K T 0) x δ s := by
    unfold genF shGBlk shDPoly shUnwCoeff shDiffCoeff
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have hB0 : shDPoly (genBlock β_K r K T 0) x δ s =
      shDPoly (shTinySet β_K r K T) x δ s + shDPoly (shB0LargeSet β_K r K T) x δ s := by
    unfold shDPoly shTinySet shB0LargeSet
    have hnot : (genBlock β_K r K T 0).filter (fun p : ℕ => ¬((p : ℝ) ≤ 2 * (L_2 T) ^ 2)) =
        (genBlock β_K r K T 0).filter (fun p : ℕ => 2 * (L_2 T) ^ 2 < (p : ℝ)) := by
      congr 1; ext p; exact not_le
    rw [← hnot, Finset.sum_filter_add_sum_filter_not]
  rw [hP, hsplit, hB0, add_assoc]

/-- Exact decomposition of `P_x` into unweighted `shGBlk` sum plus tiny, `B_0^{>}`, top-shell,
and lower-shell difference polynomials for every `1 ≤ j ≤ K`! -/
theorem P_x_eq_shG_add_shD_decomp {β_K r lam k T : ℝ} {K j : ℕ}
    (hk : 1 < k) (hβ : 0 < β_K) (hr1 : 1 < r) (hT : 1000 ≤ T)
    (hx0 : 2 ≤ genCutoff β_K r K T 0) (_hj1 : 1 ≤ j) (hjK : j ≤ K) (s : ℂ) :
    let x := genCutoff β_K r K T j
    let δ := shiftDelta T lam (genBeta β_K r K j)
    P_x x δ s =
      (∑ i ∈ Finset.range (j + 1), shGBlk β_K r K T i s) +
      shDPoly (shTinySet β_K r K T) x δ s +
      shDPoly (shB0LargeSet β_K r K T) x δ s +
      (∑ m ∈ Finset.range (shTopMaxM r + 1), shDPoly (shTopPrimes β_K r K T k j m) x δ s) +
      (∑ n ∈ Finset.Icc 1 (shLowMaxN β_K r K j), shDPoly (shLowPrimes β_K r K T j n) x δ s) := by
  intro x δ
  have hT1 : (1 : ℝ) ≤ T := by linarith
  have hP_split : P_x x δ s =
      (∑ i ∈ Finset.range (j + 1), shGBlk β_K r K T i s) +
      ∑ i ∈ Finset.range (j + 1), shDPoly (genBlock β_K r K T i) x δ s := by
    rw [P_x_eq_sum_genF hβ hr1 hT1 K hx0 j s, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold genF shGBlk shDPoly shUnwCoeff shDiffCoeff
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [hP_split]
  have hrange_split : ∑ i ∈ Finset.range (j + 1), shDPoly (genBlock β_K r K T i) x δ s =
      shDPoly (genBlock β_K r K T 0) x δ s +
      ∑ i ∈ Finset.Icc 1 j, shDPoly (genBlock β_K r K T i) x δ s := by
    rw [Finset.sum_range_succ', add_comm]
    congr 1
    have heq : (Finset.range j).image (fun i => i + 1) = Finset.Icc 1 j := by
      ext a; simp only [Finset.mem_image, Finset.mem_range, Finset.mem_Icc]
      exact ⟨fun ⟨i, hi, heq'⟩ => ⟨by omega, by omega⟩, fun ⟨h1, h2⟩ => ⟨a - 1, by omega, by omega⟩⟩
    rw [← heq, Finset.sum_image (fun _ _ _ _ h => by omega)]
  have hB0_split : shDPoly (genBlock β_K r K T 0) x δ s =
      shDPoly (shTinySet β_K r K T) x δ s + shDPoly (shB0LargeSet β_K r K T) x δ s := by
    unfold shDPoly shTinySet shB0LargeSet
    have hnot : (genBlock β_K r K T 0).filter (fun p : ℕ => ¬((p : ℝ) ≤ 2 * (L_2 T) ^ 2)) =
        (genBlock β_K r K T 0).filter (fun p : ℕ => 2 * (L_2 T) ^ 2 < (p : ℝ)) := by
      congr 1; ext p; exact not_le
    rw [← hnot, Finset.sum_filter_add_sum_filter_not]
  have hIcc_split : ∑ i ∈ Finset.Icc 1 j, shDPoly (genBlock β_K r K T i) x δ s =
      (∑ i ∈ (Finset.Icc 1 j).filter (fun i => j - i ≤ shHalfSteps r), shDPoly (genBlock β_K r K T i) x δ s) +
      (∑ i ∈ (Finset.Icc 1 j).filter (fun i => shHalfSteps r < j - i), shDPoly (genBlock β_K r K T i) x δ s) := by
    have hnot : (Finset.Icc 1 j).filter (fun i => ¬(j - i ≤ shHalfSteps r)) =
        (Finset.Icc 1 j).filter (fun i => shHalfSteps r < j - i) := by
      congr 1; ext i; exact Nat.not_le
    rw [← hnot, Finset.sum_filter_add_sum_filter_not]
  have htop_part : (∑ m ∈ Finset.range (shTopMaxM r + 1), shDPoly (shTopPrimes β_K r K T k j m) x δ s) =
      ∑ i ∈ (Finset.Icc 1 j).filter (fun i => j - i ≤ shHalfSteps r), shDPoly (genBlock β_K r K T i) x δ s := by
    have hbio : ∀ m, shDPoly (shTopPrimes β_K r K T k j m) x δ s =
        ∑ i ∈ shTopIdx k r j m, shDPoly (genBlock β_K r K T i) x δ s := fun m => by
      unfold shDPoly shTopPrimes
      exact Finset.sum_biUnion fun i₁ _ i₂ _ hne => genBlock_disjoint hβ hr1 hT1 K i₁ i₂ hne
    simp_rw [hbio]
    rw [← Finset.sum_biUnion]
    · congr 1
      ext i
      simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter, Finset.mem_Icc]
      constructor
      · rintro ⟨m, _, hm⟩
        cases m with
        | zero => simp only [shTopIdx, Finset.mem_filter, Finset.mem_Icc] at hm; exact ⟨hm.1, by omega⟩
        | succ m => simp only [shTopIdx, Finset.mem_filter, Finset.mem_Icc] at hm; exact ⟨hm.1, by omega⟩
      · rintro ⟨⟨hi1, hij⟩, hle⟩
        have hs0 : 1 ≤ shTopWidth k := Nat.one_le_iff_ne_zero.mpr (by unfold shTopWidth; positivity)
        by_cases h0 : j - i < shTopWidth k
        · refine ⟨0, Nat.succ_pos _, ?_⟩
          simp only [shTopIdx, Finset.mem_filter, Finset.mem_Icc]; exact ⟨⟨hi1, hij⟩, by omega⟩
        · push Not at h0
          set q := (j - i) / shTopWidth k
          have hq1 : 1 ≤ q := Nat.div_pos h0 hs0
          set m := Nat.log 2 q
          have hm_lo : 2 ^ m ≤ q := Nat.pow_log_le_self 2 (by omega)
          have hm_hi : q < 2 ^ (m + 1) := Nat.lt_pow_succ_log_self one_lt_two q
          have hm_le_max : m + 1 < shTopMaxM r + 1 := by
            unfold shTopMaxM
            have hq_le : q ≤ shHalfSteps r + 1 := (Nat.div_le_self _ _).trans (by omega)
            have hlog_le : m ≤ Nat.clog 2 (shHalfSteps r + 1) := by
              by_contra hgt; push Not at hgt
              have h1 : shHalfSteps r + 1 ≤ 2 ^ Nat.clog 2 (shHalfSteps r + 1) := Nat.le_pow_clog one_lt_two _
              have h2 : 2 ^ Nat.clog 2 (shHalfSteps r + 1) < 2 ^ m := Nat.pow_lt_pow_right one_lt_two hgt
              omega
            omega
          refine ⟨m + 1, hm_le_max, ?_⟩
          simp only [shTopIdx, Finset.mem_filter, Finset.mem_Icc]
          have hmul_lo : 2 ^ m * shTopWidth k ≤ j - i :=
            (Nat.mul_le_mul_right (shTopWidth k) hm_lo).trans (Nat.div_mul_le_self _ _)
          have hmul_hi : j - i < 2 ^ (m + 1) * shTopWidth k := by
            simpa [mul_comm] using Nat.lt_mul_of_div_lt hm_hi hs0
          exact ⟨⟨hi1, hij⟩, hmul_lo, by omega⟩
    · intro m₁ _ m₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro i hi₁ hi₂
      cases m₁ with
      | zero =>
        cases m₂ with
        | zero => exact hne rfl
        | succ m₂ =>
          simp only [shTopIdx, Finset.mem_filter] at hi₁ hi₂
          have := Nat.le_mul_of_pos_left (shTopWidth k) (Nat.one_le_pow m₂ 2 (by omega))
          omega
      | succ m₁ =>
        cases m₂ with
        | zero =>
          simp only [shTopIdx, Finset.mem_filter] at hi₁ hi₂
          have := Nat.le_mul_of_pos_left (shTopWidth k) (Nat.one_le_pow m₁ 2 (by omega))
          omega
        | succ m₂ =>
          simp only [shTopIdx, Finset.mem_filter] at hi₁ hi₂
          rcases Nat.lt_or_gt_of_ne (fun h => hne (congrArg Nat.succ h)) with hlt | hgt
          · have := Nat.mul_le_mul_right (shTopWidth k) (Nat.pow_le_pow_right (by norm_num) (by omega) : 2 ^ (m₁ + 1) ≤ 2 ^ m₂)
            omega
          · have := Nat.mul_le_mul_right (shTopWidth k) (Nat.pow_le_pow_right (by norm_num) (by omega) : 2 ^ (m₂ + 1) ≤ 2 ^ m₁)
            omega
  have hlow_part : (∑ n ∈ Finset.Icc 1 (shLowMaxN β_K r K j), shDPoly (shLowPrimes β_K r K T j n) x δ s) =
      ∑ i ∈ (Finset.Icc 1 j).filter (fun i => shHalfSteps r < j - i), shDPoly (genBlock β_K r K T i) x δ s := by
    have hbio : ∀ n, shDPoly (shLowPrimes β_K r K T j n) x δ s =
        ∑ i ∈ shLowIdx β_K r K j n, shDPoly (genBlock β_K r K T i) x δ s := fun n => by
      unfold shDPoly shLowPrimes
      exact Finset.sum_biUnion fun i₁ _ i₂ _ hne => genBlock_disjoint hβ hr1 hT1 K i₁ i₂ hne
    simp_rw [hbio]
    rw [← Finset.sum_biUnion]
    · congr 1
      ext i
      simp only [Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_filter, shLowIdx]
      constructor
      · rintro ⟨n, _, ⟨hIcc, hgt, _, _⟩⟩; exact ⟨hIcc, hgt⟩
      · rintro ⟨⟨hi1, hij⟩, hgt⟩
        have hβi_pos : 0 < genBeta β_K r K i := genBeta_pos hβ hr1 K i
        have hβj_pos : 0 < genBeta β_K r K j := genBeta_pos hβ hr1 K j
        have hβ0_pos : 0 < genBeta β_K r K 0 := genBeta_pos hβ hr1 K 0
        have hrat_eq : genBeta β_K r K j / genBeta β_K r K i = r ^ (j - i) := by
          rw [genBeta_ratio hr1 hij hjK, Real.rpow_neg (by linarith), Real.rpow_natCast]
          field_simp [hβj_pos.ne', (pow_pos (by linarith : 0 < r) (j - i)).ne']
        have hrat_gt2 : 2 < genBeta β_K r K j / genBeta β_K r K i := by
          rw [hrat_eq]
          exact lt_of_lt_of_le (r_pow_shHalfSteps_bounds hr1).2 (pow_le_pow_right₀ hr1.le (by omega))
        set R : ℝ := genBeta β_K r K j / genBeta β_K r K i
        have hR_ge2 : 2 ≤ ⌊R⌋₊ := Nat.le_floor (by norm_num; linarith)
        set n := Nat.log 2 ⌊R⌋₊
        have hn1 : 1 ≤ n := by
          have : 1 = Nat.log 2 2 := by norm_num
          rw [this]; exact Nat.log_mono_right hR_ge2
        have h2n_le : (2 : ℝ) ^ n ≤ R := by
          have h1 : (2 ^ n : ℕ) ≤ ⌊R⌋₊ := Nat.pow_log_le_self 2 (by omega)
          exact (by exact_mod_cast h1 : (2 : ℝ) ^ n ≤ (⌊R⌋₊ : ℝ)).trans (Nat.floor_le (by positivity))
        have hR_lt : R < (2 : ℝ) ^ (n + 1) := by
          have h1 : ⌊R⌋₊ + 1 ≤ 2 ^ (n + 1) := Nat.lt_pow_succ_log_self one_lt_two ⌊R⌋₊
          have h2 : R < (⌊R⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one R
          have h3 : (⌊R⌋₊ : ℝ) + 1 ≤ (2 : ℝ) ^ (n + 1) := by exact_mod_cast h1
          linarith
        have hR_le_max : R ≤ genBeta β_K r K j / genBeta β_K r K 0 :=
          div_le_div_of_nonneg_left hβj_pos.le hβ0_pos (genBeta_mono hβ hr1 K (Nat.zero_le i))
        have hn_le : n ≤ shLowMaxN β_K r K j := by
          unfold shLowMaxN
          have hfl_le : ⌊R⌋₊ ≤ Nat.ceil (genBeta β_K r K j / genBeta β_K r K 0) + 1 := by
            have h1 : (⌊R⌋₊ : ℝ) ≤ (Nat.ceil (genBeta β_K r K j / genBeta β_K r K 0) : ℝ) + 1 := by
              linarith [Nat.floor_le (by positivity : 0 ≤ R), Nat.le_ceil (genBeta β_K r K j / genBeta β_K r K 0)]
            exact_mod_cast h1
          by_contra hgt'; push Not at hgt'
          have h1 : Nat.ceil (genBeta β_K r K j / genBeta β_K r K 0) + 1 ≤
              2 ^ Nat.clog 2 (Nat.ceil (genBeta β_K r K j / genBeta β_K r K 0) + 1) :=
            Nat.le_pow_clog one_lt_two _
          have h2 : 2 ^ Nat.clog 2 (Nat.ceil (genBeta β_K r K j / genBeta β_K r K 0) + 1) < 2 ^ n :=
            Nat.pow_lt_pow_right one_lt_two (by omega)
          have h3 : 2 ^ n ≤ ⌊R⌋₊ := Nat.pow_log_le_self 2 (by omega)
          omega
        refine ⟨n, ⟨hn1, hn_le⟩, ⟨hi1, hij⟩, hgt, ?_, ?_⟩
        · rw [div_lt_iff₀ (by positivity)]
          have hm := (div_lt_iff₀ hβi_pos).mp hR_lt; linarith
        · rw [le_div_iff₀ (by positivity)]
          have hm := (le_div_iff₀ hβi_pos).mp h2n_le; linarith
    · intro n₁ _ n₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro i hi₁ hi₂
      simp only [shLowIdx, Finset.mem_filter] at hi₁ hi₂
      have hβj_pos : 0 < genBeta β_K r K j := genBeta_pos hβ hr1 K j
      rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
      · have hp : (2 : ℝ) ^ (n₁ + 1) ≤ (2 : ℝ) ^ n₂ := pow_le_pow_right₀ (by norm_num) (by omega)
        have hd := div_le_div_of_nonneg_left hβj_pos.le (by positivity) hp
        linarith [hi₁.2.2.1, hi₂.2.2.2]
      · have hp : (2 : ℝ) ^ (n₂ + 1) ≤ (2 : ℝ) ^ n₁ := pow_le_pow_right₀ (by norm_num) (by omega)
        have hd := div_le_div_of_nonneg_left hβj_pos.le (by positivity) hp
        linarith [hi₂.2.2.1, hi₁.2.2.2]
  rw [hrange_split, hB0_split, hIcc_split, htop_part, hlow_part]; ring

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Non-vacuity witness: top-shell `L²`-excess cancellation at `lam = 1/4, C₂ = 2` and
exact weight-difference bound at `lam = 1/4, u = 1/2`. -/
example :
    (2 : ℝ) * ∫ u in (1 - 1 / (2 : ℝ))..1, (w_lambda (1 / 4) u - 1) ^ 2 / u ≤ 600 ∧
    |1 - w_lambda (1 / 4) (1 / 2)| ≤ 2 * (1 / 2 : ℝ) * (1 - 1 / 2) * Real.log (1 / (1 / 4 : ℝ)) + 15 * (1 / 2) := by
  have hlog4 : Real.log (1 / (1 / 4 : ℝ)) ≤ 2 := by
    rw [show (1 : ℝ) / (1 / 4 : ℝ) = 4 by norm_num]
    have h4 : (4 : ℝ) ≤ Real.exp 2 := by
      have he2 : (2.7 : ℝ) ^ 2 < Real.exp 2 := by
        rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
        exact pow_lt_pow_left₀ (lt_trans (by norm_num) Real.exp_one_gt_d9) (by norm_num) (by norm_num)
      linarith
    have h := Real.log_le_log (by norm_num) h4; rwa [Real.log_exp] at h
  exact ⟨top_shell_diff_integral_le (by norm_num) (by norm_num) le_rfl hlog4,
    abs_one_sub_w_lambda_le (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end MultiscaleBulk.ShavedHarper
