/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.Gamma.NumericalDigammaBounds

/-! # Finite-prefix lower bounds for the real digamma function

Positive reciprocal differences give explicit rational lower bounds.
These bound real Gamma-factor corrections at individual resolvent nodes.
-/

@[expose] public section

namespace PseudoPrime.AnalyticNumberTheory.Gamma

/-- For 0<a≤r and any natural prefix length m, the sum of the first m reciprocal
 differences is at most Re(digamma(r)-digamma(a)). Use the convergent resolvent series,
 nonnegative real summands and finite-sum comparison with the infinite sum.
 This gives explicit lower bounds without numerical differentiation. -/
theorem real_digamma_difference_ge_prefix {a r : ℝ} (ha : 0 < a) (har : a ≤ r) (m : ℕ) :
    (∑ k ∈ Finset.range m, (1 / (a + k) - 1 / (r + k))) ≤
      (Complex.digamma (r : ℂ)).re - (Complex.digamma (a : ℂ)).re := by
  have hr := ha.trans_le har
  have h := digamma_sub_eq_resolventSeries (s := (r : ℂ)) (t := (a : ℂ)) hr ha
  have hs := summable_resolventDifference (s := (a : ℂ)) (t := (r : ℂ)) ha.le hr.le
  have he (k : ℕ) : (1 / ((a : ℂ) + k) - 1 / ((r : ℂ) + k)).re = 1 / (a + k) - 1 / (r + k) := by
    simp only [← Complex.ofReal_natCast, ← Complex.ofReal_add, ← Complex.ofReal_one,
      ← Complex.ofReal_div, ← Complex.ofReal_sub, Complex.ofReal_re]
  have hn (k : ℕ) : 0 ≤ (1 / ((a : ℂ) + k) - 1 / ((r : ℂ) + k)).re := by
    rw [he]
    exact
      sub_nonneg.mpr
        (one_div_le_one_div_of_le (add_pos_of_pos_of_nonneg ha (Nat.cast_nonneg k))
          (add_le_add_left har k))
  have hsum := Summable.sum_le_tsum (Finset.range m) (fun k _ ↦ hn k) (Complex.reCLM.summable hs)
  have hre := congrArg Complex.re h
  rw [Complex.sub_re, Complex.re_tsum hs] at hre
  calc
    _ = ∑ k ∈ Finset.range m, (1 / ((a : ℂ) + k) - 1 / ((r : ℂ) + k)).re :=
      Finset.sum_congr rfl (fun k _ ↦ (he k).symm)
    _ ≤ ∑' k : ℕ, (1 / ((a : ℂ) + k) - 1 / ((r : ℂ) + k)).re := hsum
    _ = _ := hre.symm

end PseudoPrime.AnalyticNumberTheory.Gamma
