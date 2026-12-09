/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import MultiscaleBulk.Obstructions.GaussianTailAndMills
import MultiscaleBulk.CoreAux.PhasePlaneAndSaddle
import Mathlib.Analysis.Real.Pi.Bounds

set_option autoImplicit false

/-!
# Saddle-Decoupled Coupling Exact Phase Transition `b_*(β)` (`MultiscaleBulk` Thm. 4(2))

Pure-Mathlib (`Bucket B = 0`, genuine `MeasureTheory` + `ProbabilityTheory.gaussianReal`)
formalization of Coupling 4 in Paper B2-5 Theorem 4(2) (`MultiscaleBulk` Thm. 4(2), Wave 29C `711` `P2-B`):

Comonotonic `(G, E)` on the bulk `{G ≤ b L₂}` (`Z ≤ b √(2 L₂)`) and independent `G ⊥ E` on the
saddle tail `{G > b L₂}` (`β > 2`, reusing `F146RHMultiscaleBulk.saddle_decoupled_b_star_threshold`):
1. **Subcritical `0 ≤ b < b_*(β) = (1 + √(2 / β))⁻¹`:** the bulk integral `I_bulk(β, b, L₂) → 0`
   exponentially as `L₂ → +∞`, so adding the independent tail `≤ β / (β - 2)` yields `O(T)`;
2. **Supercritical `b_*(β) < b < 1`:** `I_bulk(β, b, L₂) → +∞` exponentially as `L₂ → +∞`.
-/

namespace MultiscaleBulk.Obstructions

open MeasureTheory ProbabilityTheory Set Filter
open scoped Real NNReal ENNReal Topology
open MultiscaleBulk.CoreAux

/-- Bulk comonotonic integral `I_bulk(β, b, L₂)` on `{Z ≤ b √(2 L₂)}` normalized by `e^{L₂}`:
`e^{-L₂} ∫_{z ≤ b √(2 L₂)} exp(√(2 L₂) z) (1 - Φ(z))^{-2 / β} dγ(z)`. -/
noncomputable def saddleDecoupledBulk (β b L_2 : ℝ) : ℝ :=
  Real.exp (-L_2) *
    ∫ z in Iic (b * Real.sqrt (2 * L_2)),
      Real.exp (Real.sqrt (2 * L_2) * z) * (stdGaussTail z) ^ (-(2 / β)) ∂stdGauss

private lemma integrableOn_saddle_bulk {β b L_2 : ℝ} (hβ : 2 < β) (hL2 : 0 ≤ L_2) :
    IntegrableOn (fun z => stdGaussPDF z * (Real.exp (Real.sqrt (2 * L_2) * z) *
      (stdGaussTail z) ^ (-(2 / β)))) (Iic (b * Real.sqrt (2 * L_2))) volume := by
  have hβ_pos : 0 < β := by linarith
  set α : ℝ := 2 / β
  have hα0 : 0 < α := div_pos (by norm_num) hβ_pos
  have hα1 : α < 1 := (div_lt_one hβ_pos).mpr hβ
  have h1 := integrable_stdGauss_iff.mp
    (integrable_stdGaussTail_neg_rpow_shift hα0 hα1 (Real.sqrt (2 * L_2)))
  have h2 := h1.comp_sub_right (Real.sqrt (2 * L_2))
  have h3 : Integrable (fun z => Real.exp L_2 * (stdGaussPDF (z - Real.sqrt (2 * L_2)) *
      (stdGaussTail z) ^ (-α))) volume := by
    refine (h2.const_mul (Real.exp L_2)).congr (ae_of_all _ fun z => ?_)
    simp only [sub_add_cancel]
  have heq : (fun z => stdGaussPDF z * (Real.exp (Real.sqrt (2 * L_2) * z) *
      (stdGaussTail z) ^ (-α))) =
      fun z => Real.exp L_2 * (stdGaussPDF (z - Real.sqrt (2 * L_2)) * (stdGaussTail z) ^ (-α)) := by
    ext z
    rw [stdGaussPDF_eq z, stdGaussPDF_eq (z - Real.sqrt (2 * L_2))]
    have hsq : (Real.sqrt (2 * L_2)) ^ 2 = 2 * L_2 := Real.sq_sqrt (by linarith)
    have he : Real.exp (-z ^ 2 / 2) * Real.exp (Real.sqrt (2 * L_2) * z) =
        Real.exp L_2 * Real.exp (-(z - Real.sqrt (2 * L_2)) ^ 2 / 2) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1
      have h1 : (z - Real.sqrt (2 * L_2)) ^ 2 =
          z ^ 2 - 2 * Real.sqrt (2 * L_2) * z + (Real.sqrt (2 * L_2)) ^ 2 := by ring
      rw [h1, hsq]; ring
    calc (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-z ^ 2 / 2) *
          (Real.exp (Real.sqrt (2 * L_2) * z) * (stdGaussTail z) ^ (-α))
        = (Real.sqrt (2 * Real.pi))⁻¹ *
          (Real.exp (-z ^ 2 / 2) * Real.exp (Real.sqrt (2 * L_2) * z)) *
          (stdGaussTail z) ^ (-α) := by ring
      _ = (Real.sqrt (2 * Real.pi))⁻¹ *
          (Real.exp L_2 * Real.exp (-(z - Real.sqrt (2 * L_2)) ^ 2 / 2)) *
          (stdGaussTail z) ^ (-α) := by rw [he]
      _ = _ := by ring
  rw [heq]; exact h3.integrableOn

/-- **Coupling 4 (Saddle-Decoupled Exact Phase Transition at `b_*(β) = (1 + √(2 / β))⁻¹`):**
For `β > 2`:
1. **Subcritical `0 ≤ b < b_*(β)`:** `I_bulk(β, b, L₂) → 0` as `L₂ → +∞`;
2. **Supercritical `b_*(β) < b < 1`:** `I_bulk(β, b, L₂) → +∞` as `L₂ → +∞`. -/
private lemma saddle_decoupled_subcritical {β b : ℝ} (hβ : 2 < β) (hb0 : 0 ≤ b)
    (hblt : b < bStar β) :
    Tendsto (fun L_2 => saddleDecoupledBulk β b L_2) atTop (𝓝 0) := by
  have hβ_pos : 0 < β := by linarith
  have hth := saddle_decoupled_b_star_threshold hβ
  set α : ℝ := 2 / β
  have hα0 : 0 < α := div_pos (by norm_num) hβ_pos
  have hα1 : α < 1 := (div_lt_one hβ_pos).mpr hβ
  have hb1 : b ≤ 1 := le_trans hblt.le hth.2.1.le
  set η : ℝ := (1 - b) ^ 2 - 2 * b ^ 2 / β
  have hη_pos : 0 < η := by
    have hneg := (hth.2.2.2 b hb0 hb1).mpr hblt
    dsimp [η]; linarith
  set C_sub : ℝ := (stdGaussTail 1) ^ (-α) +
    (Real.sqrt (2 * Real.pi))⁻¹ * (2 * Real.sqrt (2 * Real.pi)) ^ α
  have hCsub_pos : 0 < C_sub := by
    have h1 : 0 < (stdGaussTail 1) ^ (-α) := Real.rpow_pos_of_pos (stdGaussTail_pos 1) _
    have h2 : 0 ≤ (Real.sqrt (2 * Real.pi))⁻¹ * (2 * Real.sqrt (2 * Real.pi)) ^ α := by positivity
    linarith
  have hup_tendsto : Tendsto (fun L_2 : ℝ =>
      C_sub * ((1 + Real.sqrt (2 * L_2)) * Real.sqrt (2 * L_2) * Real.exp (-η * L_2)))
      atTop (𝓝 0) := by
    have hdom_t : Tendsto (fun L_2 : ℝ => (4 * L_2) * Real.exp (-η * L_2)) atTop (𝓝 0) := by
      have ha : Tendsto (fun y : ℝ => y * Real.exp (-y)) atTop (𝓝 0) := by
        simpa using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
      have hb : Tendsto (fun L_2 : ℝ => η * L_2) atTop atTop :=
        tendsto_id.const_mul_atTop hη_pos
      have hc : Tendsto (fun L_2 : ℝ => (4 / η) * ((η * L_2) * Real.exp (-(η * L_2)))) atTop (𝓝 0) := by
        simpa [Function.comp_def] using (ha.comp hb).const_mul (4 / η)
      refine hc.congr fun L_2 => ?_
      field_simp [hη_pos.ne']
    have ht : Tendsto (fun L_2 : ℝ =>
        (1 + Real.sqrt (2 * L_2)) * Real.sqrt (2 * L_2) * Real.exp (-η * L_2)) atTop (𝓝 0) := by
      refine squeeze_zero' ?_ ?_ hdom_t
      · filter_upwards [eventually_ge_atTop (1 : ℝ)] with L_2 hL2; positivity
      · filter_upwards [eventually_ge_atTop (1 : ℝ)] with L_2 hL2
        apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
        have hsr_ge1 : 1 ≤ Real.sqrt (2 * L_2) := by
          rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith)
        have hsq : (Real.sqrt (2 * L_2)) ^ 2 = 2 * L_2 := Real.sq_sqrt (by linarith)
        nlinarith
    simpa using ht.const_mul C_sub
  refine squeeze_zero' ?_ ?_ hup_tendsto
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with L_2 _
    unfold saddleDecoupledBulk
    apply mul_nonneg (Real.exp_pos _).le
    exact setIntegral_nonneg measurableSet_Iic fun z _ =>
      mul_nonneg (Real.exp_pos _).le (Real.rpow_pos_of_pos (stdGaussTail_pos z) _).le
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with L_2 hL2
    have hL2_pos : 0 < L_2 := by linarith
    set S : ℝ := Real.sqrt (2 * L_2)
    have hS_pos : 0 < S := Real.sqrt_pos.mpr (by linarith)
    have hS_ge1 : 1 ≤ S := by dsimp [S]; rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith)
    have hS_sq : S ^ 2 = 2 * L_2 := Real.sq_sqrt (by linarith)
    unfold saddleDecoupledBulk
    rw [setIntegral_stdGauss_eq measurableSet_Iic, ← integral_const_mul]
    have hsplit_set : Iic (b * S) = Iic 0 ∪ Ioc 0 (b * S) := by
      ext z; simp only [mem_Iic, mem_union, mem_Ioc]
      constructor
      · intro hz
        by_cases h0 : z ≤ 0
        · exact Or.inl h0
        · exact Or.inr ⟨lt_of_not_ge h0, hz⟩
      · rintro (h0 | ⟨_, hz⟩)
        · exact le_trans h0 (by positivity)
        · exact hz
    have hdisj : Disjoint (Iic (0 : ℝ)) (Ioc 0 (b * S)) := by
      rw [Set.disjoint_iff]; intro z ⟨h1, h2⟩; linarith [h1.out, h2.1]
    have hint_all : IntegrableOn (fun z => Real.exp (-L_2) *
        (stdGaussPDF z * (Real.exp (S * z) * (stdGaussTail z) ^ (-α)))) (Iic (b * S)) volume :=
      (integrableOn_saddle_bulk (b := b) hβ hL2_pos.le).const_mul (Real.exp (-L_2))
    have hint_neg := hint_all.mono_set (Iic_subset_Iic.mpr (mul_nonneg hb0 hS_pos.le))
    have hint_pos := hint_all.mono_set (Ioc_subset_Iic_self (a := (0 : ℝ)))
    rw [hsplit_set, setIntegral_union hdisj measurableSet_Ioc hint_neg hint_pos]
    have h1b_ge_η : η ≤ (1 - b) ^ 2 := by
      dsimp [η]
      have h0 : 0 ≤ 2 * b ^ 2 / β := div_nonneg (by positivity) hβ_pos.le
      linarith
    have hexp_cmp : Real.exp (-(1 - b) ^ 2 * L_2) ≤ Real.exp (-η * L_2) :=
      Real.exp_le_exp.mpr (by nlinarith)
    have hneg_le : ∫ z in Iic (0 : ℝ), Real.exp (-L_2) *
        (stdGaussPDF z * (Real.exp (S * z) * (stdGaussTail z) ^ (-α))) ≤
        (stdGaussTail 1) ^ (-α) * Real.exp (-η * L_2) := by
      have hdom_neg : IntegrableOn (fun z => (stdGaussTail 1) ^ (-α) *
          Real.exp (-L_2) * stdGaussPDF z) (Iic 0) volume :=
        (integrable_stdGaussPDF.const_mul _).integrableOn
      have hmono := setIntegral_mono_on hint_neg hdom_neg measurableSet_Iic fun z hz => by
        have ht : (stdGaussTail z) ^ (-α) ≤ (stdGaussTail 1) ^ (-α) :=
          Real.rpow_le_rpow_of_nonpos (stdGaussTail_pos 1)
            (stdGaussTail_antitone (le_trans hz zero_le_one)) (by linarith)
        have hexp1 : Real.exp (S * z) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [hz.out])
        have hmul1 := mul_le_mul hexp1 ht (Real.rpow_pos_of_pos (stdGaussTail_pos z) _).le zero_le_one
        have hmul2 := mul_le_mul_of_nonneg_left hmul1
          (mul_nonneg (Real.exp_pos (-L_2)).le (stdGaussPDF_nonneg z))
        linarith
      have hsub_int : ∫ z in Iic (0 : ℝ), (stdGaussTail 1) ^ (-α) * Real.exp (-L_2) * stdGaussPDF z ≤
          (stdGaussTail 1) ^ (-α) * Real.exp (-L_2) := by
        rw [integral_const_mul]
        have hle1 : ∫ z in Iic (0 : ℝ), stdGaussPDF z ≤ 1 := by
          rw [← integral_stdGaussPDF]
          exact setIntegral_le_integral integrable_stdGaussPDF (ae_of_all _ stdGaussPDF_nonneg)
        have hnn : 0 ≤ (stdGaussTail 1) ^ (-α) * Real.exp (-L_2) :=
          mul_nonneg (Real.rpow_pos_of_pos (stdGaussTail_pos 1) _).le (Real.exp_pos (-L_2)).le
        nlinarith
      have hexp_b : Real.exp (-L_2) ≤ Real.exp (-η * L_2) := by
        apply Real.exp_le_exp.mpr
        have h1b : (1 - b) ^ 2 ≤ 1 := by nlinarith
        nlinarith
      exact le_trans (le_trans hmono hsub_int)
        (mul_le_mul_of_nonneg_left hexp_b (Real.rpow_pos_of_pos (stdGaussTail_pos 1) _).le)
    have hpos_le : ∫ z in Ioc 0 (b * S), Real.exp (-L_2) *
        (stdGaussPDF z * (Real.exp (S * z) * (stdGaussTail z) ^ (-α))) ≤
        ((stdGaussTail 1) ^ (-α) * S +
          (Real.sqrt (2 * Real.pi))⁻¹ * (2 * Real.sqrt (2 * Real.pi)) ^ α * (1 + S) * S) *
          Real.exp (-η * L_2) := by
      set M : ℝ := ((stdGaussTail 1) ^ (-α) +
        (Real.sqrt (2 * Real.pi))⁻¹ * (2 * Real.sqrt (2 * Real.pi)) ^ α * (1 + S)) *
        Real.exp (-η * L_2)
      have hpt : ∀ z ∈ Ioc 0 (b * S),
          Real.exp (-L_2) * (stdGaussPDF z * (Real.exp (S * z) * (stdGaussTail z) ^ (-α))) ≤ M := by
        intro z hz
        have hz0 : 0 ≤ z := hz.1.le
        have hzb : z ≤ b * S := hz.2
        have hzs : z ≤ S := by
          calc z ≤ b * S := hzb
            _ ≤ 1 * S := mul_le_mul_of_nonneg_right hb1 hS_pos.le
            _ = S := one_mul S
        have hhid : -L_2 + (-z ^ 2 / 2) + S * z = -(S - z) ^ 2 / 2 := by
          have : (S - z) ^ 2 = S ^ 2 - 2 * S * z + z ^ 2 := by ring
          rw [this, hS_sq]; ring
        have hsq_Sz : (1 - b) ^ 2 * (2 * L_2) ≤ (S - z) ^ 2 := by
          have hdiff : (1 - b) * S ≤ S - z := by linarith
          have hnn_1b : 0 ≤ (1 - b) * S := mul_nonneg (by linarith) hS_pos.le
          have h1 : ((1 - b) * S) ^ 2 ≤ (S - z) ^ 2 := by
            simpa [sq] using mul_self_le_mul_self hnn_1b hdiff
          have h2 : ((1 - b) * S) ^ 2 = (1 - b) ^ 2 * (2 * L_2) := by
            calc ((1 - b) * S) ^ 2 = (1 - b) ^ 2 * S ^ 2 := by ring
              _ = (1 - b) ^ 2 * (2 * L_2) := by rw [hS_sq]
          linarith
        have hquad_b : -L_2 + (-z ^ 2 / 2) + S * z ≤ -η * L_2 := by
          rw [hhid]
          have h1 : -(S - z) ^ 2 / 2 ≤ -(1 - b) ^ 2 * L_2 := by linarith
          have h2 : -(1 - b) ^ 2 * L_2 ≤ -η * L_2 :=
            mul_le_mul_of_nonneg_right (by linarith) hL2_pos.le
          exact le_trans h1 h2
        have hquad_η : -L_2 + (-z ^ 2 / 2) + S * z + α * z ^ 2 / 2 ≤ -η * L_2 := by
          rw [hhid]
          have hz2 : z ^ 2 ≤ b ^ 2 * (2 * L_2) := by
            have h1 : z ^ 2 ≤ (b * S) ^ 2 := by simpa [sq] using mul_self_le_mul_self hz0 hzb
            have h2 : (b * S) ^ 2 = b ^ 2 * (2 * L_2) := by
              calc (b * S) ^ 2 = b ^ 2 * S ^ 2 := by ring
                _ = b ^ 2 * (2 * L_2) := by rw [hS_sq]
            linarith
          have hαz : α * z ^ 2 / 2 ≤ (2 * b ^ 2 / β) * L_2 := by
            have h1 := mul_le_mul_of_nonneg_left hz2 hα0.le
            have h2 : α * (b ^ 2 * (2 * L_2)) / 2 = (2 * b ^ 2 / β) * L_2 := by dsimp [α]; ring
            linarith
          have hη_eq : -η * L_2 = -(1 - b) ^ 2 * L_2 + (2 * b ^ 2 / β) * L_2 := by dsimp [η]; ring
          linarith
        have hbase_eq : Real.exp (-L_2) * (stdGaussPDF z * (Real.exp (S * z) * (stdGaussTail z) ^ (-α))) =
            (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-L_2 + (-z ^ 2 / 2) + S * z) *
              (stdGaussTail z) ^ (-α) := by
          rw [stdGaussPDF_eq, Real.exp_add, Real.exp_add]; ring
        rw [hbase_eq]
        have hstep := mul_le_mul_of_nonneg_left (stdGaussTail_neg_rpow_le hα0 z)
          (by positivity : 0 ≤ (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-L_2 + (-z ^ 2 / 2) + S * z))
        rw [mul_add] at hstep
        have hsr_le1 : (Real.sqrt (2 * Real.pi))⁻¹ ≤ 1 := by
          rw [inv_le_one₀ (Real.sqrt_pos.mpr (by positivity)), ← Real.sqrt_one]
          exact Real.sqrt_le_sqrt (by linarith [Real.pi_gt_three])
        have hA : (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-L_2 + (-z ^ 2 / 2) + S * z) *
            (stdGaussTail 1) ^ (-α) ≤ (stdGaussTail 1) ^ (-α) * Real.exp (-η * L_2) := by
          have h1 := Real.exp_le_exp.mpr hquad_b
          have h2 : (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-L_2 + (-z ^ 2 / 2) + S * z) ≤
              Real.exp (-η * L_2) := by
            calc _ ≤ 1 * Real.exp (-η * L_2) := mul_le_mul hsr_le1 h1 (Real.exp_pos _).le zero_le_one
              _ = Real.exp (-η * L_2) := one_mul _
          have h3 := mul_le_mul_of_nonneg_right h2 (Real.rpow_pos_of_pos (stdGaussTail_pos 1) (-α)).le
          linarith
        have hB : (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-L_2 + (-z ^ 2 / 2) + S * z) *
            ((2 * Real.sqrt (2 * Real.pi)) ^ α * (1 + |z|) ^ α * Real.exp (α * z ^ 2 / 2)) ≤
            (Real.sqrt (2 * Real.pi))⁻¹ * (2 * Real.sqrt (2 * Real.pi)) ^ α * (1 + S) *
              Real.exp (-η * L_2) := by
          have h1z : (1 + |z|) ^ α ≤ 1 + S := by
            rw [abs_of_nonneg hz0]
            calc (1 + z) ^ α ≤ (1 + z) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) hα1.le
              _ = 1 + z := Real.rpow_one _
              _ ≤ 1 + S := by linarith
          have he2 : Real.exp (-L_2 + (-z ^ 2 / 2) + S * z) * Real.exp (α * z ^ 2 / 2) ≤
              Real.exp (-η * L_2) := by
            rw [← Real.exp_add]; exact Real.exp_le_exp.mpr hquad_η
          have hprod := mul_le_mul h1z he2 (by positivity) (by linarith)
          have hmul_c := mul_le_mul_of_nonneg_left hprod
            (by positivity : 0 ≤ (Real.sqrt (2 * Real.pi))⁻¹ * (2 * Real.sqrt (2 * Real.pi)) ^ α)
          linarith
        dsimp [M]; linarith
      have hint_M := setIntegral_mono_on hint_pos (integrableOn_const (by simp))
        measurableSet_Ioc hpt
      rw [setIntegral_const, Measure.real_def, Real.volume_Ioc, sub_zero,
        ENNReal.toReal_ofReal (by positivity), smul_eq_mul] at hint_M
      have hM_nn : 0 ≤ M := by
        dsimp [M]
        have hT1 : 0 < (stdGaussTail 1) ^ (-α) := Real.rpow_pos_of_pos (stdGaussTail_pos 1) _
        positivity
      have hle1 : (b * S) * M ≤ S * M := mul_le_mul_of_nonneg_right (by nlinarith) hM_nn
      have hM_eq : S * M = ((stdGaussTail 1) ^ (-α) * S +
          (Real.sqrt (2 * Real.pi))⁻¹ * (2 * Real.sqrt (2 * Real.pi)) ^ α * (1 + S) * S) *
          Real.exp (-η * L_2) := by dsimp [M]; ring
      linarith
    have htot := add_le_add hneg_le hpos_le
    have hle_final : (stdGaussTail 1) ^ (-α) * Real.exp (-η * L_2) +
        ((stdGaussTail 1) ^ (-α) * S +
          (Real.sqrt (2 * Real.pi))⁻¹ * (2 * Real.sqrt (2 * Real.pi)) ^ α * (1 + S) * S) *
          Real.exp (-η * L_2) ≤
        C_sub * ((1 + S) * S * Real.exp (-η * L_2)) := by
      have h1 : (stdGaussTail 1) ^ (-α) * (1 + S) ≤ (stdGaussTail 1) ^ (-α) * ((1 + S) * S) := by
        have hnn : 0 ≤ (stdGaussTail 1) ^ (-α) := (Real.rpow_pos_of_pos (stdGaussTail_pos 1) _).le
        have : 1 + S ≤ (1 + S) * S := by nlinarith
        exact mul_le_mul_of_nonneg_left this hnn
      have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-η * L_2)).le
      dsimp [C_sub]; linarith
    exact le_trans htot hle_final

private lemma saddle_decoupled_supercritical {β b : ℝ} (hβ : 2 < β) (hbgt : bStar β < b)
    (hb1 : b < 1) :
    Tendsto (fun L_2 => saddleDecoupledBulk β b L_2) atTop atTop := by
  have hβ_pos : 0 < β := by linarith
  have hth := saddle_decoupled_b_star_threshold hβ
  set α : ℝ := 2 / β
  have hα0 : 0 < α := div_pos (by norm_num) hβ_pos
  have hα1 : α < 1 := (div_lt_one hβ_pos).mpr hβ
  have hb0 : 0 < b := lt_trans hth.1 hbgt
  set η : ℝ := 2 * b ^ 2 / β - (1 - b) ^ 2
  have hη_pos : 0 < η := by
    have hnot : ¬ (2 * b ^ 2 / β - (1 - b) ^ 2 < 0) := by
      rw [hth.2.2.2 b hb0.le hb1.le]; linarith
    push Not at hnot
    have hne : 2 * b ^ 2 / β - (1 - b) ^ 2 ≠ 0 := by
      intro heq
      have hsq : (Real.sqrt (2 / β)) ^ 2 = 2 / β := Real.sq_sqrt (by positivity)
      have hrew : 2 * b ^ 2 / β = (Real.sqrt (2 / β) * b) ^ 2 := by
        calc 2 * b ^ 2 / β = (2 / β) * b ^ 2 := by ring
          _ = (Real.sqrt (2 / β)) ^ 2 * b ^ 2 := by rw [hsq]
          _ = (Real.sqrt (2 / β) * b) ^ 2 := by ring
      have h1 : (Real.sqrt (2 / β) * b - (1 - b)) * (Real.sqrt (2 / β) * b + (1 - b)) = 0 := by
        linarith [show (Real.sqrt (2 / β) * b) ^ 2 - (1 - b) ^ 2 =
          (Real.sqrt (2 / β) * b - (1 - b)) * (Real.sqrt (2 / β) * b + (1 - b)) by ring]
      have hpos_sum : 0 < Real.sqrt (2 / β) * b + (1 - b) := by
        have : 0 ≤ Real.sqrt (2 / β) * b := by positivity
        linarith
      have hzero : Real.sqrt (2 / β) * b - (1 - b) = 0 :=
        (mul_eq_zero.mp h1).resolve_right hpos_sum.ne'
      have hb_eq : b = bStar β := by
        unfold bStar; rw [eq_div_iff (by positivity : (1 + Real.sqrt (2 / β)) ≠ 0)]; linarith
      linarith
    exact lt_of_le_of_ne hnot hne.symm
  set c_sup : ℝ := (Real.sqrt (2 * Real.pi))⁻¹ * (Real.sqrt (2 * Real.pi)) ^ α
  have hcsup : 0 < c_sup := by positivity
  have hlb_tendsto : Tendsto (fun L_2 : ℝ =>
      c_sup * Real.exp (η * L_2 - 2 * Real.sqrt (2 * L_2) - 1)) atTop atTop := by
    have hexp_arg : Tendsto (fun L_2 : ℝ => η * L_2 - 2 * Real.sqrt (2 * L_2) - 1) atTop atTop := by
      have hlin : Tendsto (fun L_2 : ℝ => (η / 2) * L_2 - 1) atTop atTop :=
        (tendsto_id.const_mul_atTop (by linarith)).atTop_add tendsto_const_nhds
      refine tendsto_atTop_mono' atTop ?_ hlin
      filter_upwards [eventually_ge_atTop (max 1 (32 / η ^ 2))] with L_2 hL2
      have hL2_1 : 1 ≤ L_2 := le_trans (le_max_left _ _) hL2
      have hL2_big : 32 / η ^ 2 ≤ L_2 := le_trans (le_max_right _ _) hL2
      have hsq_le : 2 * Real.sqrt (2 * L_2) ≤ (η / 2) * L_2 := by
        have hsr : (Real.sqrt (2 * L_2)) ^ 2 = 2 * L_2 := Real.sq_sqrt (by linarith)
        have h2 : (2 * Real.sqrt (2 * L_2)) ^ 2 = 8 * L_2 := by
          calc (2 * Real.sqrt (2 * L_2)) ^ 2 = 4 * (Real.sqrt (2 * L_2)) ^ 2 := by ring
            _ = 4 * (2 * L_2) := by rw [hsr]
            _ = 8 * L_2 := by ring
        have h3 : 32 ≤ η ^ 2 * L_2 := by
          have := (div_le_iff₀ (sq_pos_of_pos hη_pos)).mp hL2_big; linarith
        have h1 : (2 * Real.sqrt (2 * L_2)) ^ 2 ≤ ((η / 2) * L_2) ^ 2 := by nlinarith
        have hnn : 0 ≤ (η / 2) * L_2 := by positivity
        nlinarith [Real.sqrt_nonneg (2 * L_2), hnn]
      linarith
    exact (Real.tendsto_exp_atTop.comp hexp_arg).const_mul_atTop hcsup
  refine tendsto_atTop_mono' atTop ?_ hlb_tendsto
  filter_upwards [eventually_ge_atTop (max 1 (2 / b ^ 2))] with L_2 hL2
  have hL2_1 : 1 ≤ L_2 := le_trans (le_max_left _ _) hL2
  have hL2_b : 2 / b ^ 2 ≤ L_2 := le_trans (le_max_right _ _) hL2
  set S : ℝ := Real.sqrt (2 * L_2)
  have hS_pos : 0 < S := Real.sqrt_pos.mpr (by linarith)
  have hS_sq : S ^ 2 = 2 * L_2 := Real.sq_sqrt (by linarith)
  have hbS_ge2 : 2 ≤ b * S := by
    have h2 : (b * S) ^ 2 = 2 * (b ^ 2 * L_2) := by
      calc (b * S) ^ 2 = b ^ 2 * S ^ 2 := by ring
        _ = b ^ 2 * (2 * L_2) := by rw [hS_sq]
        _ = 2 * (b ^ 2 * L_2) := by ring
    have h3 : 2 ≤ b ^ 2 * L_2 := by
      have := (div_le_iff₀ (sq_pos_of_pos hb0)).mp hL2_b; linarith
    have h1 : (2 : ℝ) ^ 2 ≤ (b * S) ^ 2 := by linarith
    nlinarith [mul_nonneg hb0.le hS_pos.le]
  unfold saddleDecoupledBulk
  rw [setIntegral_stdGauss_eq measurableSet_Iic, ← integral_const_mul]
  have hint_all : IntegrableOn (fun z => Real.exp (-L_2) *
      (stdGaussPDF z * (Real.exp (S * z) * (stdGaussTail z) ^ (-α)))) (Iic (b * S)) volume :=
    (integrableOn_saddle_bulk (b := b) hβ (by linarith)).const_mul (Real.exp (-L_2))
  have hsub : Icc (b * S - 1) (b * S) ⊆ Iic (b * S) := fun z hz => hz.2
  have hmono_set : ∫ z in Icc (b * S - 1) (b * S),
      Real.exp (-L_2) * (stdGaussPDF z * (Real.exp (S * z) * (stdGaussTail z) ^ (-α))) ≤
    ∫ z in Iic (b * S),
      Real.exp (-L_2) * (stdGaussPDF z * (Real.exp (S * z) * (stdGaussTail z) ^ (-α))) :=
    setIntegral_mono_set hint_all (ae_of_all _ fun z =>
      mul_nonneg (Real.exp_pos _).le (mul_nonneg (stdGaussPDF_nonneg z)
        (mul_nonneg (Real.exp_pos _).le (Real.rpow_pos_of_pos (stdGaussTail_pos z) _).le)))
      (Eventually.of_forall hsub)
  have hpt : ∀ z ∈ Icc (b * S - 1) (b * S),
      c_sup * Real.exp (η * L_2 - 2 * S - 1) ≤
        Real.exp (-L_2) * (stdGaussPDF z * (Real.exp (S * z) * (stdGaussTail z) ^ (-α))) := by
    intro z hz
    have hz_ge1 : 1 ≤ z := by linarith [hz.1]
    have hz_pos : 0 < z := by linarith
    have hrpow : (stdGaussPDF z / z) ^ (-α) ≤ (stdGaussTail z) ^ (-α) :=
      Real.rpow_le_rpow_of_nonpos (stdGaussTail_pos z) (stdGaussTail_le_mills hz_pos) (by linarith)
    have hz_rpow : 1 ≤ z ^ α := Real.one_le_rpow hz_ge1 hα0.le
    have hrew : Real.exp (-L_2) * (stdGaussPDF z * (Real.exp (S * z) * (stdGaussPDF z / z) ^ (-α))) =
        c_sup * z ^ α * Real.exp (-L_2 + (-z ^ 2 / 2) + S * z + α * z ^ 2 / 2) := by
      rw [stdGaussPDF_eq z]
      have hdiv : ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-z ^ 2 / 2)) / z =
          ((Real.sqrt (2 * Real.pi)) * z)⁻¹ * Real.exp (-z ^ 2 / 2) := by
        rw [mul_inv, div_eq_mul_inv]; ring
      rw [hdiv, Real.mul_rpow (by positivity) (Real.exp_pos _).le,
        Real.inv_rpow (by positivity), Real.rpow_neg (by positivity), inv_inv,
        Real.mul_rpow (by positivity) hz_pos.le, ← Real.exp_mul]
      have he : Real.exp (-L_2) * Real.exp (-z ^ 2 / 2) * Real.exp (S * z) *
          Real.exp (-z ^ 2 / 2 * -α) =
          Real.exp (-L_2 + (-z ^ 2 / 2) + S * z + α * z ^ 2 / 2) := by
        rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
      dsimp [c_sup]
      calc Real.exp (-L_2) *
            ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-z ^ 2 / 2) *
              (Real.exp (S * z) * ((Real.sqrt (2 * Real.pi)) ^ α * z ^ α *
                Real.exp (-z ^ 2 / 2 * -α))))
          = (Real.sqrt (2 * Real.pi))⁻¹ * (Real.sqrt (2 * Real.pi)) ^ α * z ^ α *
            (Real.exp (-L_2) * Real.exp (-z ^ 2 / 2) * Real.exp (S * z) *
              Real.exp (-z ^ 2 / 2 * -α)) := by ring
        _ = _ := by rw [he]
    have hexp_ge : η * L_2 - 2 * S - 1 ≤ -L_2 + (-z ^ 2 / 2) + S * z + α * z ^ 2 / 2 := by
      set t : ℝ := b * S - z
      have ht0 : 0 ≤ t := by dsimp [t]; linarith [hz.2]
      have ht1 : t ≤ 1 := by dsimp [t]; linarith [hz.1]
      have hz_eq : z = b * S - t := by dsimp [t]; ring
      rw [hz_eq]
      have hid : -L_2 + (-(b * S - t) ^ 2 / 2) + S * (b * S - t) + α * (b * S - t) ^ 2 / 2 =
          η * L_2 - ((1 - b) + α * b) * S * t - (1 - α) * t ^ 2 / 2 := by
        have h1 : (b * S - t) ^ 2 = b ^ 2 * S ^ 2 - 2 * b * S * t + t ^ 2 := by ring
        have h2 : S * (b * S - t) = b * (2 * L_2) - S * t := by
          calc S * (b * S - t) = b * S ^ 2 - S * t := by ring
            _ = b * (2 * L_2) - S * t := by rw [hS_sq]
        rw [h1, hS_sq, h2]; dsimp [η, α]; ring
      rw [hid]
      have hc1 : (1 - b) + α * b ≤ 2 := by
        have hαb : α * b ≤ 1 := by
          calc α * b ≤ 1 * 1 := mul_le_mul hα1.le hb1.le hb0.le zero_le_one
            _ = 1 := one_mul 1
        linarith
      have hc2 : ((1 - b) + α * b) * S * t ≤ 2 * S := by
        have h0 : 0 ≤ (1 - b) + α * b := add_nonneg (by linarith) (mul_nonneg hα0.le hb0.le)
        have h1 : ((1 - b) + α * b) * S ≤ 2 * S := mul_le_mul_of_nonneg_right hc1 hS_pos.le
        have h2 := mul_le_mul_of_nonneg_left ht1 (mul_nonneg h0 hS_pos.le)
        linarith
      have hc3 : (1 - α) * t ^ 2 / 2 ≤ 1 := by
        have ht2 : t ^ 2 ≤ 1 := by
          calc t ^ 2 = t * t := sq t
            _ ≤ 1 * 1 := mul_le_mul ht1 ht1 ht0 zero_le_one
            _ = 1 := one_mul 1
        have h1α : 0 ≤ 1 - α := by linarith
        have h1 : (1 - α) * t ^ 2 ≤ 1 * 1 := mul_le_mul (by linarith) ht2 (sq_nonneg t) zero_le_one
        linarith
      linarith
    have hstep1 : c_sup * Real.exp (η * L_2 - 2 * S - 1) ≤
        c_sup * z ^ α * Real.exp (-L_2 + (-z ^ 2 / 2) + S * z + α * z ^ 2 / 2) := by
      have h2 := Real.exp_le_exp.mpr hexp_ge
      have h1 : Real.exp (η * L_2 - 2 * S - 1) ≤
          z ^ α * Real.exp (-L_2 + (-z ^ 2 / 2) + S * z + α * z ^ 2 / 2) := by
        calc Real.exp (η * L_2 - 2 * S - 1)
            = 1 * Real.exp (η * L_2 - 2 * S - 1) := (one_mul _).symm
          _ ≤ z ^ α * Real.exp (-L_2 + (-z ^ 2 / 2) + S * z + α * z ^ 2 / 2) :=
              mul_le_mul hz_rpow h2 (Real.exp_pos _).le (le_trans zero_le_one hz_rpow)
      have h3 := mul_le_mul_of_nonneg_left h1 hcsup.le
      linarith
    have hstep2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hrpow (Real.exp_pos (S * z)).le) (stdGaussPDF_nonneg z))
      (Real.exp_pos (-L_2)).le
    exact le_trans hstep1 (by rw [← hrew]; exact hstep2)
  have hconst_int := setIntegral_mono_on (integrableOn_const (by simp))
    (hint_all.mono_set hsub) measurableSet_Icc hpt
  rw [setIntegral_const, Measure.real_def, Real.volume_Icc,
    ENNReal.toReal_ofReal (by linarith)] at hconst_int
  have hlen1 : b * S - (b * S - 1) = 1 := by ring
  rw [hlen1, one_smul] at hconst_int
  exact le_trans hconst_int hmono_set

/-- **Coupling 4 (Saddle-Decoupled Exact Phase Transition at `b_*(β) = (1 + √(2 / β))⁻¹`):**
For `β > 2`:
1. **Subcritical `0 ≤ b < b_*(β)`:** `I_bulk(β, b, L₂) → 0` as `L₂ → +∞`;
2. **Supercritical `b_*(β) < b < 1`:** `I_bulk(β, b, L₂) → +∞` as `L₂ → +∞`. -/
theorem saddle_decoupled_phase_transition {β : ℝ} (hβ : 2 < β) :
    (∀ b : ℝ, 0 ≤ b → b < bStar β →
      Tendsto (fun L_2 => saddleDecoupledBulk β b L_2) atTop (𝓝 0))
    ∧ (∀ b : ℝ, bStar β < b → b < 1 →
      Tendsto (fun L_2 => saddleDecoupledBulk β b L_2) atTop atTop) :=
  ⟨fun _ hb0 hblt => saddle_decoupled_subcritical hβ hb0 hblt,
   fun _ hbgt hb1 => saddle_decoupled_supercritical hβ hbgt hb1⟩

/-- Concrete non-vacuity witness for `SaddleDecoupledTransition`:
GUE `β = 3` subcritical decay at `b = 2/5 < b_*(3)` and supercritical divergence at `b = 3/4 > b_*(3)`. -/
example :
    Tendsto (fun L_2 => saddleDecoupledBulk 3 (2 / 5) L_2) atTop (𝓝 0)
    ∧ Tendsto (fun L_2 => saddleDecoupledBulk 3 (3 / 4) L_2) atTop atTop := by
  have hpt := saddle_decoupled_phase_transition (β := 3) (by norm_num)
  have hth := saddle_decoupled_b_star_threshold (β := 3) (by norm_num)
  have h25 : (2 / 5 : ℝ) < bStar 3 := by
    rw [← hth.2.2.2 (2 / 5) (by norm_num) (by norm_num)]; norm_num
  have h34 : bStar 3 < (3 / 4 : ℝ) := by
    by_contra hle; push Not at hle
    rcases lt_or_eq_of_le hle with hlt | heq
    · have := (hth.2.2.2 (3 / 4) (by norm_num) (by norm_num)).mpr hlt; norm_num at this
    · have := hth.2.2.1; rw [← heq] at this; norm_num at this
  exact ⟨hpt.1 (2 / 5) (by norm_num) h25, hpt.2 (3 / 4) h34 (by norm_num)⟩

end MultiscaleBulk.Obstructions
