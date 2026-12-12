/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import Mathlib.NumberTheory.NumberField.DedekindZeta

/-! # Extended Riemann hypothesis for Dedekind zeta functions -/

@[expose] public section

namespace PseudoPrime.AnalyticNumberTheory.NumberField

/-- For every number field, the pole-removed Dedekind zeta function admits an entire continuation
from `1 < s.re`, and all its zeros with positive real part lie on the critical line. This form
uses the Dirichlet-series definition only on its half-plane of convergence. -/
def ExtendedRiemannHypothesis : Prop :=
  ∀ (F : Type) [Field F] [NumberField F],
    ∃ Z : ℂ → ℂ,
      Differentiable ℂ Z ∧
        (∀ s : ℂ, 1 < s.re → Z s = (s - 1) * NumberField.dedekindZeta F s) ∧
        (∀ s : ℂ, 0 < s.re → Z s = 0 → s.re = 1 / 2)

end PseudoPrime.AnalyticNumberTheory.NumberField
