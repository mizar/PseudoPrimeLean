/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.Cert.Chebyshev.Joint.FirstHighPrefix

/-! # Finite Chebyshev bound through the first high batch -/

namespace PseudoPrime.AnalyticNumberTheory.Cert.Chebyshev.Joint

/-- The finite certificates through the first high batch bound the absolute
Chebyshev error by four fifths of the square root on `[1423,6539)`. -/
public theorem psi_80_lt_6539 {x : ℝ} (hl : 1423 ≤ x) (hu : x < 6539) :
    |Chebyshev.psi x - x| ≤ (4 / 5 : ℝ) * Real.sqrt x := by
  rcases lt_or_ge x 2657 with h₁ | h₁
  · exact theta_entry.2 x hl h₁
  rcases lt_or_ge x 3100 with h₂ | h₂
  · exact (prefix3100.2 x h₁ h₂).1
  rcases lt_or_ge x 3500 with h₃ | h₃
  · exact (prefix3500.2 x h₂ h₃).1
  exact (first_high_prefix.2 x h₃ hu).1

/-- The finite certificates through the first high batch bound the error in
`ψ(x)` by `0.81 * √x` for every real `x` in `[17, 6539)`. -/
public theorem psi_81_lt_6539 {x : ℝ} (hl : 17 ≤ x) (hu : x < 6539) :
    |Chebyshev.psi x - x| ≤ (81 / 100 : ℝ) * Real.sqrt x := by
  rcases lt_or_ge x 101 with h | h
  · exact low_prefix.2.2 x hl h
  rcases lt_or_ge x 1423 with h' | h'
  · exact middle_prefix.2 x h h'
  exact
    (psi_80_lt_6539 h' hu).trans
      (mul_le_mul_of_nonneg_right (by norm_num only) (Real.sqrt_nonneg x))

end PseudoPrime.AnalyticNumberTheory.Cert.Chebyshev.Joint
