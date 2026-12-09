/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import MultiscaleBulk.OptAux.SpreadAdvAAndB2Collapse

set_option autoImplicit false

/-!
# Spread-Clump Exact Integral `ψ(c)`, Global Maximizer `c_* = 2 √2` & Riemann/Log Helpers

Pure-Mathlib (`Bucket B = 0`) analytic core for `SpreadClumpExtremal` (`OptLambdaHarper` Thm. 1(4)):
1. Exact `intervalIntegral` evaluation `(1 / c) ∫₁² log(1 + c² / t²) dt = psiSpread c` (`c > 0`);
2. Exact derivative `psiSpread'(c) = -(2 log(1 + c²/4) - log(1 + c²)) / c²` and proof that
   `c_* = 2 √2` is the unique global maximizer on `(0, ∞)` with
   `ψ_max = 2 (arctan(1 / √2) - arctan(1 / (2 √2)))`;
3. Right-Riemann integral comparison on `[1, 2]` and finite-sum `log` integral bounds.
-/

namespace MultiscaleBulk.Obstructions

open scoped BigOperators
open MeasureTheory Set MultiscaleBulk.OptAux

/-- Exact value of the spread-clump maximum `ψ_max = 2 (arctan(1 / √2) - arctan(1 / (2 √2)))`. -/
noncomputable def psiMaxSpread : ℝ := psiSpread cStarSpread

lemma psiMaxSpread_eq :
    psiMaxSpread = 2 * (Real.arctan (1 / Real.sqrt 2) - Real.arctan (1 / (2 * Real.sqrt 2))) :=
  spread_advA_c_star_exact_stationarity.2.2.2.2.2

/-- **Theorem 2A (Exact `intervalIntegral` Evaluation of `ψ(c)`):**
For every `c > 0`, `(1 / c) * ∫ t in (1 : ℝ)..2, log(1 + c² / t²) = psiSpread c`. -/
theorem intervalIntegral_psiSpread_eq {c : ℝ} (hc : 0 < c) :
    (1 / c) * ∫ t in (1 : ℝ)..2, Real.log (1 + c ^ 2 / t ^ 2) = psiSpread c := by
  let F : ℝ → ℝ := fun t => t * Real.log (1 + c ^ 2 / t ^ 2) + 2 * c * Real.arctan (t / c)
  have hderiv : ∀ t ∈ uIcc (1 : ℝ) 2, HasDerivAt F (Real.log (1 + c ^ 2 / t ^ 2)) t := by
    intro t ht
    rw [uIcc_of_le (by norm_num : (1 : ℝ) ≤ 2)] at ht
    have ht_pos : 0 < t := by linarith [ht.1]
    have ht2_pos : 0 < t ^ 2 := sq_pos_of_pos ht_pos
    have h1_pos : 0 < 1 + c ^ 2 / t ^ 2 := by positivity
    have hdiv : HasDerivAt (fun s : ℝ => 1 + c ^ 2 / s ^ 2) (-(2 * c ^ 2 / t ^ 3)) t := by
      have hp : HasDerivAt (fun s : ℝ => s ^ 2) (2 * t) t := by simpa using hasDerivAt_pow 2 t
      have hq := (hasDerivAt_const t (c ^ 2)).div hp ht2_pos.ne'
      have ha := (hasDerivAt_const t (1 : ℝ)).add hq
      convert ha using 1
      field_simp [ht_pos.ne']; ring
    have hlog : HasDerivAt (fun s : ℝ => Real.log (1 + c ^ 2 / s ^ 2))
        (-(2 * c ^ 2 / t ^ 3) / (1 + c ^ 2 / t ^ 2)) t := hdiv.log h1_pos.ne'
    have hterm1 : HasDerivAt (fun s : ℝ => s * Real.log (1 + c ^ 2 / s ^ 2))
        (1 * Real.log (1 + c ^ 2 / t ^ 2) + t * (-(2 * c ^ 2 / t ^ 3) / (1 + c ^ 2 / t ^ 2))) t :=
      (hasDerivAt_id t).mul hlog
    have harc : HasDerivAt (fun s : ℝ => 2 * c * Real.arctan (s / c))
        (2 * c * (1 / (1 + (t / c) ^ 2) * (1 / c))) t := by
      have ha : HasDerivAt (fun s : ℝ => s / c) (1 / c) t := by
        simpa using (hasDerivAt_id t).div_const c
      have hb : HasDerivAt (fun s : ℝ => Real.arctan (s / c)) (1 / (1 + (t / c) ^ 2) * (1 / c)) t := by
        simpa [Function.comp_def] using (Real.hasDerivAt_arctan (t / c)).comp t ha
      exact hb.const_mul (2 * c)
    have htot := hterm1.add harc
    convert htot using 1
    have hden1 : t ^ 2 + c ^ 2 ≠ 0 := by positivity
    field_simp [ht_pos.ne', hc.ne', hden1]
    ring
  have hcont : ContinuousOn (fun t : ℝ => Real.log (1 + c ^ 2 / t ^ 2)) (uIcc 1 2) := by
    rw [uIcc_of_le (by norm_num : (1 : ℝ) ≤ 2)]
    refine ContinuousOn.log ?_ fun t ht => by
      have : 0 < t := by linarith [ht.1]
      positivity
    refine continuousOn_const.add (continuousOn_const.div (continuousOn_id.pow 2) ?_)
    intro t ht; exact (sq_pos_of_pos (by linarith [ht.1] : 0 < t)).ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
  dsimp [F]
  unfold psiSpread
  have h4 : (2 : ℝ) ^ 2 = 4 := by norm_num
  have h1 : (1 : ℝ) ^ 2 = 1 := by norm_num
  rw [h4, h1, div_one]
  field_simp [hc.ne']
  ring

/-- Exact derivative of `psiSpread` on `(0, ∞)`:
`psiSpread'(c) = -(2 log(1 + c² / 4) - log(1 + c²)) / c²`. -/
theorem hasDerivAt_psiSpread {c : ℝ} (hc : 0 < c) :
    HasDerivAt psiSpread (-(2 * Real.log (1 + c ^ 2 / 4) - Real.log (1 + c ^ 2)) / c ^ 2) c := by
  have h1_pos : 0 < 1 + c ^ 2 / 4 := by positivity
  have h2_pos : 0 < 1 + c ^ 2 := by positivity
  have hd_num : HasDerivAt (fun s : ℝ => 2 * Real.log (1 + s ^ 2 / 4) - Real.log (1 + s ^ 2))
      (2 * ((c / 2) / (1 + c ^ 2 / 4)) - (2 * c) / (1 + c ^ 2)) c := by
    have ha : HasDerivAt (fun s : ℝ => 1 + s ^ 2 / 4) (c / 2) c := by
      have h1 : HasDerivAt (fun s : ℝ => s ^ 2 / 4) (2 * c / 4) c := by
        simpa using (hasDerivAt_pow 2 c).div_const (4 : ℝ)
      convert h1.const_add (1 : ℝ) using 1; ring
    have hb : HasDerivAt (fun s : ℝ => 1 + s ^ 2) (2 * c) c := by
      simpa using (hasDerivAt_pow 2 c).const_add (1 : ℝ)
    exact ((ha.log h1_pos.ne').const_mul 2).sub (hb.log h2_pos.ne')
  have hd_q : HasDerivAt (fun s : ℝ => (2 * Real.log (1 + s ^ 2 / 4) - Real.log (1 + s ^ 2)) / s)
      (((2 * ((c / 2) / (1 + c ^ 2 / 4)) - (2 * c) / (1 + c ^ 2)) * c -
        (2 * Real.log (1 + c ^ 2 / 4) - Real.log (1 + c ^ 2)) * 1) / c ^ 2) c :=
    hd_num.div (hasDerivAt_id c) hc.ne'
  have hd_arc : ∀ a : ℝ, HasDerivAt (fun s : ℝ => Real.arctan (a / s))
      (1 / (1 + (a / c) ^ 2) * (-a / c ^ 2)) c := by
    intro a
    have ha : HasDerivAt (fun s : ℝ => a / s) (-a / c ^ 2) c := by
      have h1 := (hasDerivAt_inv hc.ne').const_mul a
      have heq : (fun s : ℝ => a / s) = fun s => a * s⁻¹ := by ext s; rw [div_eq_mul_inv]
      rw [heq]; convert h1 using 1; ring
    exact (Real.hasDerivAt_arctan (a / c)).comp c ha
  have hd_arc2 := ((hd_arc 2).sub (hd_arc 1)).const_mul (2 : ℝ)
  have htot := hd_q.add hd_arc2
  unfold psiSpread
  convert htot using 1
  have hden1 : c ^ 2 + 4 ≠ 0 := by positivity
  have hden2 : c ^ 2 + 1 ≠ 0 := by positivity
  field_simp [hc.ne', hden1, hden2]
  ring

/-- **Theorem 2B (`c_* = 2 √2` is the Unique Global Maximizer of `ψ` on `(0, ∞)`):**
For every `c > 0`, `psiSpread c ≤ psiMaxSpread`, with strict inequality whenever `c ≠ cStarSpread`. -/
theorem psiSpread_unique_global_max :
    (∀ c : ℝ, 0 < c → psiSpread c ≤ psiMaxSpread)
    ∧ (∀ c : ℝ, 0 < c → c ≠ cStarSpread → psiSpread c < psiMaxSpread)
    ∧ 0 < psiMaxSpread := by
  have hst := spread_advA_c_star_exact_stationarity
  have hcstar_pos : 0 < cStarSpread := hst.1
  have hcont : ContinuousOn psiSpread (Ioi 0) :=
    fun c hc => (hasDerivAt_psiSpread hc).continuousAt.continuousWithinAt
  have hmono_left : StrictMonoOn psiSpread (Ioc 0 cStarSpread) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioc 0 cStarSpread)
      (hcont.mono fun c hc => hc.1) fun c hc => ?_
    rw [interior_Ioc] at hc
    rw [(hasDerivAt_psiSpread hc.1).deriv]
    have hneg := hst.2.2.2.1 c hc.1 hc.2
    exact div_pos (by linarith) (sq_pos_of_pos hc.1)
  have hanti_right : StrictAntiOn psiSpread (Ici cStarSpread) := by
    refine strictAntiOn_of_deriv_neg (convex_Ici cStarSpread)
      (hcont.mono fun c hc => lt_of_lt_of_le hcstar_pos hc) fun c hc => ?_
    rw [interior_Ici] at hc
    have hc_pos : 0 < c := lt_trans hcstar_pos hc
    rw [(hasDerivAt_psiSpread hc_pos).deriv]
    have hpos := hst.2.2.2.2.1 c hc
    exact div_neg_of_neg_of_pos (by linarith) (sq_pos_of_pos hc_pos)
  have hstrict : ∀ c : ℝ, 0 < c → c ≠ cStarSpread → psiSpread c < psiMaxSpread := by
    intro c hc hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hmono_left ⟨hc, hlt.le⟩ ⟨hcstar_pos, le_rfl⟩ hlt
    · exact hanti_right (Set.mem_Ici.mpr le_rfl) hgt.le hgt
  have hle : ∀ c : ℝ, 0 < c → psiSpread c ≤ psiMaxSpread := by
    intro c hc
    by_cases h : c = cStarSpread
    · subst h; exact le_rfl
    · exact (hstrict c hc h).le
  have hpos : 0 < psiMaxSpread := by
    rw [psiMaxSpread_eq]
    have hsr2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    have hlt : 1 / (2 * Real.sqrt 2) < 1 / Real.sqrt 2 := by
      rw [div_lt_div_iff₀ (by positivity) hsr2]; linarith
    have harc := Real.arctan_strictMono hlt
    linarith
  exact ⟨hle, hstrict, hpos⟩

/-- Right-Riemann comparison for an antitone continuous function on `[1, 2]`:
`(1 / M) ∑_{j=0}^{M-1} f(1 + (j + 1) / M) ≤ ∫ t in (1 : ℝ)..2, f t`. -/
lemma right_riemann_sum_le_integral_Icc_1_2 {f : ℝ → ℝ} {M : ℕ} (hM : 0 < M)
    (hanti : AntitoneOn f (Icc 1 2)) (hcont : ContinuousOn f (Icc 1 2)) :
    (1 / (M : ℝ)) * ∑ j ∈ Finset.range M, f (1 + ((j + 1 : ℕ) : ℝ) / (M : ℝ)) ≤
      ∫ t in (1 : ℝ)..2, f t := by
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  let pt : ℕ → ℝ := fun k => 1 + (k : ℝ) / (M : ℝ)
  have hstep : ∀ k ∈ Finset.range M,
      (1 / (M : ℝ)) * f (pt (k + 1)) ≤ ∫ t in pt k..pt (k + 1), f t := by
    intro k hk
    have hk_lt : k < M := Finset.mem_range.mp hk
    have hle : pt k ≤ pt (k + 1) := by
      dsimp [pt]
      exact add_le_add le_rfl (div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ k) hMpos.le)
    have hsub : Icc (pt k) (pt (k + 1)) ⊆ Icc (1 : ℝ) 2 := by
      intro t ht
      constructor
      · have : 1 ≤ pt k := by dsimp [pt]; linarith [div_nonneg (Nat.cast_nonneg k) hMpos.le]
        linarith [ht.1]
      · have hnum : ((k + 1 : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast hk_lt
        have h2 : pt (k + 1) ≤ 2 := by dsimp [pt]; linarith [(div_le_one hMpos).mpr hnum]
        linarith [ht.2]
    have hint_f : IntervalIntegrable f volume (pt k) (pt (k + 1)) :=
      (hcont.mono (by rw [uIcc_of_le hle]; exact hsub)).intervalIntegrable
    have hmono := intervalIntegral.integral_mono_on hle intervalIntegrable_const hint_f fun t ht =>
      hanti (hsub ht) (hsub ⟨hle, le_rfl⟩) ht.2
    rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
    have hlen : pt (k + 1) - pt k = 1 / (M : ℝ) := by
      dsimp [pt]; push_cast; field_simp [hMpos.ne']; ring
    rw [hlen] at hmono
    exact hmono
  have hsum_le := Finset.sum_le_sum hstep
  rw [← Finset.mul_sum] at hsum_le
  have htele : ∑ k ∈ Finset.range M, ∫ t in pt k..pt (k + 1), f t =
      ∫ t in pt 0..pt M, f t := by
    refine intervalIntegral.sum_integral_adjacent_intervals fun k hk => ?_
    have hle : pt k ≤ pt (k + 1) := by
      dsimp [pt]
      exact add_le_add le_rfl (div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ k) hMpos.le)
    have hsub : Icc (pt k) (pt (k + 1)) ⊆ Icc (1 : ℝ) 2 := by
      intro t ht; constructor
      · have : 1 ≤ pt k := by dsimp [pt]; linarith [div_nonneg (Nat.cast_nonneg k) hMpos.le]
        linarith [ht.1]
      · have hnum : ((k + 1 : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast hk
        have : pt (k + 1) ≤ 2 := by dsimp [pt]; linarith [(div_le_one hMpos).mpr hnum]
        linarith [ht.2]
    exact (hcont.mono (by rw [uIcc_of_le hle]; exact hsub)).intervalIntegrable
  have hpt0 : pt 0 = 1 := by dsimp [pt]; simp
  have hptM : pt M = 2 := by dsimp [pt]; rw [div_self hMpos.ne']; ring
  rw [htele, hpt0, hptM] at hsum_le
  exact hsum_le

/-- Elementary logarithm sum comparison: for every `M ≥ 1`,
`M log M - M + 1 ≤ ∑_{j=0}^{M-1} log(j + 1) ≤ M log M - M + 1 + log M`. -/
lemma sum_log_nat_bounds {M : ℕ} (hM : 0 < M) :
    (M : ℝ) * Real.log (M : ℝ) - (M : ℝ) + 1 ≤
      ∑ j ∈ Finset.range M, Real.log ((j + 1 : ℕ) : ℝ)
    ∧ ∑ j ∈ Finset.range M, Real.log ((j + 1 : ℕ) : ℝ) ≤
      (M : ℝ) * Real.log (M : ℝ) - (M : ℝ) + 1 + Real.log (M : ℝ) := by
  have hsub_int : ∀ k : ℕ, 0 < k →
      Real.log (k : ℝ) ≤ ∫ t in (k : ℝ)..((k + 1 : ℕ) : ℝ), Real.log t
      ∧ ∫ t in (k : ℝ)..((k + 1 : ℕ) : ℝ), Real.log t ≤ Real.log ((k + 1 : ℕ) : ℝ) := by
    intro k hk
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
    have hle : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ k
    have hcont : ContinuousOn Real.log (Icc (k : ℝ) ((k + 1 : ℕ) : ℝ)) :=
      Real.continuousOn_log.mono fun t ht => (by linarith [ht.1] : 0 < t).ne'
    have hint : IntervalIntegrable Real.log volume (k : ℝ) ((k + 1 : ℕ) : ℝ) :=
      (hcont.mono (by rw [uIcc_of_le hle])).intervalIntegrable
    have hlen : ((k + 1 : ℕ) : ℝ) - (k : ℝ) = 1 := by push_cast; ring
    constructor
    · have h := intervalIntegral.integral_mono_on hle intervalIntegrable_const hint fun t ht =>
        Real.log_le_log hk_pos ht.1
      rw [intervalIntegral.integral_const, hlen, one_smul] at h; exact h
    · have h := intervalIntegral.integral_mono_on hle hint intervalIntegrable_const fun t ht =>
        Real.log_le_log (by linarith [ht.1]) ht.2
      rw [intervalIntegral.integral_const, hlen, one_smul] at h; exact h
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hM.ne'
  clear hM
  induction m with
  | zero => simp
  | succ m ih =>
    have h1 := hsub_int (m + 1) (Nat.succ_pos m)
    have hint_step : ∫ t in ((m + 1 : ℕ) : ℝ)..((m + 2 : ℕ) : ℝ), Real.log t =
        (((m + 2 : ℕ) : ℝ) * Real.log ((m + 2 : ℕ) : ℝ) - ((m + 2 : ℕ) : ℝ)) -
        (((m + 1 : ℕ) : ℝ) * Real.log ((m + 1 : ℕ) : ℝ) - ((m + 1 : ℕ) : ℝ)) := by
      rw [integral_log]; ring
    rw [hint_step] at h1
    rw [Finset.sum_range_succ]
    constructor <;> linarith [ih.1, ih.2, h1.1, h1.2]

/-- Elementary `log(1 + j / M)` sum bounds on `[1, 2]`:
`M (2 log 2 - 1) ≤ ∑_{j=0}^{M-1} log(1 + (j + 1) / M) ≤ M (2 log 2 - 1) + log 2`. -/
lemma sum_log_one_add_div_bounds {M : ℕ} (hM : 0 < M) :
    (M : ℝ) * (2 * Real.log 2 - 1) ≤
      ∑ j ∈ Finset.range M, Real.log (1 + ((j + 1 : ℕ) : ℝ) / (M : ℝ))
    ∧ ∑ j ∈ Finset.range M, Real.log (1 + ((j + 1 : ℕ) : ℝ) / (M : ℝ)) ≤
      (M : ℝ) * (2 * Real.log 2 - 1) + Real.log 2 := by
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hint_12 : ∫ t in (1 : ℝ)..2, Real.log t = 2 * Real.log 2 - 1 := by
    rw [integral_log]; simp; ring
  let pt : ℕ → ℝ := fun k => 1 + (k : ℝ) / (M : ℝ)
  have hstep : ∀ k ∈ Finset.range M,
      (1 / (M : ℝ)) * Real.log (pt k) ≤ ∫ t in pt k..pt (k + 1), Real.log t
      ∧ ∫ t in pt k..pt (k + 1), Real.log t ≤ (1 / (M : ℝ)) * Real.log (pt (k + 1)) := by
    intro k _
    have hle : pt k ≤ pt (k + 1) := by
      dsimp [pt]
      exact add_le_add le_rfl (div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ k) hMpos.le)
    have hptk_ge1 : 1 ≤ pt k := by dsimp [pt]; linarith [div_nonneg (Nat.cast_nonneg k) hMpos.le]
    have hcont : ContinuousOn Real.log (uIcc (pt k) (pt (k + 1))) := by
      rw [uIcc_of_le hle]
      exact Real.continuousOn_log.mono fun t ht => (by linarith [ht.1] : 0 < t).ne'
    have hlen : pt (k + 1) - pt k = 1 / (M : ℝ) := by
      dsimp [pt]; push_cast; field_simp [hMpos.ne']; ring
    constructor
    · have h := intervalIntegral.integral_mono_on hle (intervalIntegrable_const (μ := volume))
        hcont.intervalIntegrable fun t ht => Real.log_le_log (by linarith) ht.1
      rw [intervalIntegral.integral_const, hlen, smul_eq_mul] at h; exact h
    · have h := intervalIntegral.integral_mono_on hle hcont.intervalIntegrable
        (intervalIntegrable_const (μ := volume)) fun t ht => Real.log_le_log (by linarith [ht.1]) ht.2
      rw [intervalIntegral.integral_const, hlen, smul_eq_mul] at h; exact h
  have htele : ∑ k ∈ Finset.range M, ∫ t in pt k..pt (k + 1), Real.log t = 2 * Real.log 2 - 1 := by
    rw [intervalIntegral.sum_integral_adjacent_intervals (μ := volume) fun k _ => ?_]
    · have hpt0 : pt 0 = 1 := by dsimp [pt]; simp
      have hptM : pt M = 2 := by dsimp [pt]; rw [div_self hMpos.ne']; ring
      rw [hpt0, hptM, hint_12]
    · have hle : pt k ≤ pt (k + 1) := by
        dsimp [pt]
        exact add_le_add le_rfl (div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ k) hMpos.le)
      have hptk_ge1 : 1 ≤ pt k := by dsimp [pt]; linarith [div_nonneg (Nat.cast_nonneg k) hMpos.le]
      exact (Real.continuousOn_log.mono (by
        rw [uIcc_of_le hle]; exact fun t ht => (by linarith [ht.1] : 0 < t).ne')).intervalIntegrable
  have hlo : 2 * Real.log 2 - 1 ≤
      (1 / (M : ℝ)) * ∑ k ∈ Finset.range M, Real.log (pt (k + 1)) := by
    rw [← htele, Finset.mul_sum]
    exact Finset.sum_le_sum fun k hk => (hstep k hk).2
  have hhi : (1 / (M : ℝ)) * ∑ k ∈ Finset.range M, Real.log (pt k) ≤ 2 * Real.log 2 - 1 := by
    rw [← htele, Finset.mul_sum]
    exact Finset.sum_le_sum fun k hk => (hstep k hk).1
  have hshift : ∑ k ∈ Finset.range M, Real.log (pt (k + 1)) -
      ∑ k ∈ Finset.range M, Real.log (pt k) = Real.log 2 := by
    have htele2 := Finset.sum_range_sub (fun k => Real.log (pt k)) M
    have hpt0 : pt 0 = 1 := by dsimp [pt]; simp
    have hptM : pt M = 2 := by dsimp [pt]; rw [div_self hMpos.ne']; ring
    rw [Finset.sum_sub_distrib] at htele2
    rw [htele2, hptM, hpt0, Real.log_one, sub_zero]
  constructor
  · have := mul_le_mul_of_nonneg_left hlo hMpos.le
    rw [← mul_assoc, mul_one_div_cancel hMpos.ne', one_mul] at this
    exact this
  · have := mul_le_mul_of_nonneg_left hhi hMpos.le
    rw [← mul_assoc, mul_one_div_cancel hMpos.ne', one_mul] at this
    linarith

/-- Concrete witness for `SpreadClumpIntegral`: exact `intervalIntegral` evaluation at `c = 2`
and strict global maximality `psiSpread 2 < psiMaxSpread`. -/
example :
    (1 / (2 : ℝ)) * ∫ t in (1 : ℝ)..2, Real.log (1 + (2 : ℝ) ^ 2 / t ^ 2) = psiSpread 2
    ∧ psiSpread 2 < psiMaxSpread := by
  have hne : (2 : ℝ) ≠ cStarSpread := by
    intro h
    have hsq := congrArg (fun x : ℝ => x ^ 2) h
    have h8 := spread_advA_c_star_exact_stationarity.2.1
    norm_num at hsq; linarith
  exact ⟨intervalIntegral_psiSpread_eq (by norm_num),
    psiSpread_unique_global_max.2.1 2 (by norm_num) hne⟩

end MultiscaleBulk.Obstructions
