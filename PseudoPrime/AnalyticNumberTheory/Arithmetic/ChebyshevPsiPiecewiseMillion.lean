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

/-- On `[101, 1423)`, the normalized ψ error is at most the Lee–Nosal
logarithmic envelope. This follows unconditionally from the finite certificate. -/
theorem psi_normalized_101_1423 {x : ℝ} (ha : 101 ≤ x) (hb : x < 1423) :
    |Chebyshev.psi x - x| / Real.sqrt x ≤ RiemannZeta.leeNosalPsiLog (Real.log x) := by
  exact
    (psi_normalized_margin_million ha (by linarith only [hb])).trans
      (sub_le_self _ (by norm_num only))

/-- On `[1423, 1000000]`, the normalized ψ error is at most 4/5. This is the
unconditional finite square-root certificate expressed as a quotient. -/
theorem psi_normalized_1423_million {x : ℝ} (ha : 1423 ≤ x) (hb : x ≤ 1000000) :
    |Chebyshev.psi x - x| / Real.sqrt x ≤ (4 / 5 : ℝ) := by
  have hx : 0 < x := by linarith only [ha]
  apply (div_le_iff₀ (Real.sqrt_pos.2 hx)).2
  exact
    (JointChebyshev.psi_716_million ha hb).trans
      (mul_le_mul_of_nonneg_right (by norm_num only) (Real.sqrt_nonneg x))

/-- The requested piecewise normalized bound holds unconditionally from 101
through one million. The branch point is 1423, and the finite certificates
are used through their table-free theorems. -/
theorem psi_normalized_piecewise_million {x : ℝ} (ha : 101 ≤ x) (hb : x ≤ 1000000) :
    |Chebyshev.psi x - x| / Real.sqrt x ≤
      if x < 1423 then RiemannZeta.leeNosalPsiLog (Real.log x) else 4 / 5 := by
  split_ifs with h
  · exact psi_normalized_101_1423 ha h
  · exact psi_normalized_1423_million (le_of_not_gt h) hb

end PseudoPrime.AnalyticNumberTheory.Arithmetic
