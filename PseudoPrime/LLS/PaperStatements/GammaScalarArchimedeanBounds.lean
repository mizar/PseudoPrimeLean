/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.Gamma.ResolventSeries

/-! # Signed scalar Gamma archimedean series bounds -/

@[expose] public section

namespace PseudoPrime.LLS.PaperStatements

/-- For a positive real base, the real digamma recurrence increments its value
by the reciprocal of the base. Positivity excludes all Gamma poles.
This identity cancels the initial reciprocal against the signed baseline. -/
theorem re_digamma_real_add_one {b : ℝ} (hb : 0 < b) :
    (Complex.digamma ((b + 1 : ℝ) : ℂ)).re = (Complex.digamma (b : ℂ)).re + 1 / b := by
  have h :=
    Complex.digamma_apply_add_one (b : ℂ)
      (AnalyticNumberTheory.Gamma.not_neg_nat_of_re_pos
        (by simpa only [Complex.ofReal_re] using hb))
  have hr := congrArg Complex.re h
  simpa only [Complex.ofReal_add, Complex.ofReal_one, Complex.add_re, ← Complex.ofReal_inv,
    Complex.ofReal_re, one_div] using hr

end PseudoPrime.LLS.PaperStatements
