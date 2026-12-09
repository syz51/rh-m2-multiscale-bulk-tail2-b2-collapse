/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import MultiscaleBulk.PaperDefs
import MultiscaleBulk.Obstructions.Main
import Mathlib.Tactic

/-!
# Zero-`sorry` Solution — Shard 4: Substantive Tail-1 Coupling Obstructions (`SolutionObstructions`)

Discharges every Table-A theorem of `StatementObstructions.lean` directly from pure Mathlib with
zero `sorry` and zero custom axioms.
-/

set_option autoImplicit false

open scoped BigOperators Classical Topology
open Real Filter MeasureTheory Set
open MultiscaleBulk.PaperDefs

namespace MultiscaleBulk.Paper

noncomputable section

theorem thm4_gaussian_copula_conditional_shift {β k L_2 ρ : ℝ}
    (hβ2 : 2 < β) (hk : 0 < k) (hβ2k : 2 * k < β) (hL2 : 0 ≤ L_2) (hρ : |ρ| ≤ 1) :
    (∫ p, Real.exp (2 * k * (G_gc L_2 ρ p + E_gc β p)) ∂(stdGauss.prod stdGauss)) /
      (∫ p, Real.exp (2 * k * G_gc L_2 ρ p) ∂(stdGauss.prod stdGauss)) =
      condShiftF k β (ρ * Real.sqrt L_2) ∧
    Tendsto (fun lam => Real.log (condShiftF k β lam) / lam ^ 2)
      atTop (𝓝 (2 * k ^ 3 / (β - 2 * k))) ∧
    (∀ lam : ℕ → ℝ, (∀ n, 0 ≤ lam n) →
      ((∃ M : ℝ, ∀ n, condShiftF k β (lam n) ≤ M) ↔ (∃ C : ℝ, ∀ n, lam n ≤ C))) := by
  have hobs := MultiscaleBulk.Obstructions.flagship_b25_thm4_tail1_obstructions
    hβ2 hk hβ2k hL2 hρ (θ := 0) (by simp)
  have hrc := (MultiscaleBulk.Obstructions.gaussian_copula_rc_zero_and_O_T_iff hk hβ2k).2.2
  exact ⟨hobs.1.1, hobs.1.2, hrc⟩

theorem thm4_saddle_decoupled_transition {β : ℝ} (hβ : 2 < β) :
    (∀ b : ℝ, 0 ≤ b → b < bStar β →
      Tendsto (fun L => saddleDecoupledBulk β b L) atTop (𝓝 0)) ∧
    (∀ b : ℝ, bStar β < b → b < 1 →
      Tendsto (fun L => saddleDecoupledBulk β b L) atTop atTop) :=
  MultiscaleBulk.Obstructions.saddle_decoupled_phase_transition hβ

end

end MultiscaleBulk.Paper
