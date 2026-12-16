/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.JointChebyshev.BandSound
public import PseudoPrime.AnalyticNumberTheory.JointChebyshev.ThetaEntry
public import PseudoPrime.AnalyticNumberTheory.JointChebyshev.SharpBatch2657

/-! # Joint prefix verification from 2657 through 3099 -/

@[expose] public section

namespace PseudoPrime.AnalyticNumberTheory.JointChebyshev

/-- For a positive threshold, weaken both sharp estimates to the original psi
coefficient and any larger theta coefficient. This transfers each lower band. -/
theorem weaken_band {v : ℕ} {x c : ℝ} (h : sharpEstimate v x) (hv : v ≠ 0)
    (hc : (v : ℝ) / 1000 ≤ c) :
    |Chebyshev.psi x - x| ≤ (4 / 5 : ℝ) * Real.sqrt x ∧
      |Chebyshev.theta x - x| ≤ c * Real.sqrt x := by
  exact
    ⟨h.1.trans (mul_le_mul_of_nonneg_right (by norm_num only) (Real.sqrt_nonneg x)),
      (h.2 hv).trans (mul_le_mul_of_nonneg_right hc (Real.sqrt_nonneg x))⟩

/-- The sharp 2657 batch gives the cursor at 3100 and the traditional bounds
on [2657,3100) after increasing both coefficients. -/
theorem prefix3100 :
    Valid ⟨3100, 3097355316838818, 3097393709094831, 68735438166433, 68735438166554⟩ ∧
      ∀ x : ℝ,
        2657 ≤ x →
          x < 3100 →
          |Chebyshev.psi x - x| ≤ (4 / 5 : ℝ) * Real.sqrt x ∧
            |Chebyshev.theta x - x| ≤ (9 / 5 : ℝ) * Real.sqrt x := by
  obtain ⟨ht, h⟩ := sharpBatch2657 theta_entry.1
  exact ⟨ht, fun x hl hr ↦ weaken_band (h x hl hr) (by decide) (by norm_num only)⟩

end PseudoPrime.AnalyticNumberTheory.JointChebyshev
