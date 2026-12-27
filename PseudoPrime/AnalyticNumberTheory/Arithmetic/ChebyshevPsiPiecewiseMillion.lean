/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import Mathlib.NumberTheory.Chebyshev
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.ChebyshevIntegralMain194
import PseudoPrime.AnalyticNumberTheory.Arithmetic.ChebyshevPsiLeeNosalMillion
import PseudoPrime.AnalyticNumberTheory.JointChebyshev.SharpFinite

/-! # The first two intervals of the normalized ψ envelope -/

public section

namespace PseudoPrime.AnalyticNumberTheory.Arithmetic

/-- Divide the unconditional psi certificate by the positive square root.
The full margin is available throughout the finite branch of the RH estimate. -/
theorem psi_normalized_margin_million {x : ℝ} (ha : 101 ≤ x) (hb : x ≤ 1000000) :
    |Chebyshev.psi x - x| / Real.sqrt x ≤
      RiemannZeta.leeNosalPsiLog (Real.log x) - 299 / 10000 := by
  have hx : 0 < x := lt_of_lt_of_le (by norm_num only) ha
  apply (div_le_iff₀ (Real.sqrt_pos.2 hx)).2
  rw [mul_comm]
  exact psi_margin_million ha hb

end PseudoPrime.AnalyticNumberTheory.Arithmetic
