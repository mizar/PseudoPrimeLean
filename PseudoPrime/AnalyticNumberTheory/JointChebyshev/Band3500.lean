/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.JointChebyshev.BandSound
public import PseudoPrime.AnalyticNumberTheory.JointChebyshev.Band3100
public import PseudoPrime.AnalyticNumberTheory.JointChebyshev.SharpBatch3100
public import PseudoPrime.AnalyticNumberTheory.JointChebyshev.SharpBatch3295

/-! # Joint prefix verification from 3100 through 3499 -/

@[expose] public section

namespace PseudoPrime.AnalyticNumberTheory.JointChebyshev

/-- The two sharp segments meeting at 3295 supply the prefix at 3500.
Weakening their separate theta coefficients gives 19/10 on [3100,3500). -/
theorem prefix3500 :
    Valid ⟨3500, 3483879109733892, 3483920680466223, 74422413522765, 74422413522895⟩ ∧
      ∀ x : ℝ,
        3100 ≤ x →
          x < 3500 →
          |Chebyshev.psi x - x| ≤ (4 / 5 : ℝ) * Real.sqrt x ∧
            |Chebyshev.theta x - x| ≤ (19 / 10 : ℝ) * Real.sqrt x := by
  obtain ⟨hs, h⟩ := sharpBatch3100 prefix3100.1
  obtain ⟨ht, k⟩ := sharpBatch3295 hs
  refine ⟨ht, fun x hl hr ↦ ?_⟩
  rcases lt_or_ge x 3295 with hx | hx
  · exact weaken_band (h x hl hx) (by decide) (by norm_num only)
  · exact weaken_band (k x hx hr) (by decide) (by norm_num only)

end PseudoPrime.AnalyticNumberTheory.JointChebyshev
