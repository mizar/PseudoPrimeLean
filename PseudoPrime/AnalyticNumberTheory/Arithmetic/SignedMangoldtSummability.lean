/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.Analysis.SignedResolventEulerBounds
public import PseudoPrime.AnalyticNumberTheory.Arithmetic.MangoldtDirichletBounds

/-! # Summability for finite signed combinations of Mangoldt series -/

@[expose] public section

namespace PseudoPrime.AnalyticNumberTheory.Arithmetic

/-- Input: a finite rational list whose scales exceed one half.
Claim: the Mangoldt series weighted by the signed Euler combination is summable.
Proof: each exponent exceeds one, and a finite sum preserves summability.
Role: justify infinite signed prefix comparisons without dropping negative coefficients. -/
theorem summable_gamma_euler_list (l : List (ℚ × ℚ)) (hl : ∀ ab ∈ l, (1 / 2 : ℚ) < ab.1) :
    Summable
      (fun n : ℕ ↦
        ArithmeticFunction.vonMangoldt n *
          (l.map (fun ab ↦ (ab.2 : ℝ) * (n : ℝ) ^ (-(1 / 2 + (ab.1 : ℝ))))).sum) := by
  induction l with
  | nil =>
    simpa only [List.map_nil, List.sum_nil, mul_zero] using
      (summable_zero : Summable (fun _ : ℕ ↦ (0 : ℝ)))
  | cons ab l ih =>
    have ha := hl ab List.mem_cons_self
    have hσ : 1 < (1 / 2 : ℝ) + (ab.1 : ℝ) := by
      have hc : (1 / 2 : ℝ) < (ab.1 : ℝ) := by
        have hcast : ((1 / 2 : ℚ) : ℝ) < (ab.1 : ℝ) := Rat.cast_lt.mpr ha
        norm_num only at hcast
        exact hcast
      linarith only [hc]
    have hs := summable_vonMangoldt_div_rpow hσ
    have ht := ih (fun a h ↦ hl a (List.mem_cons_of_mem ab h))
    have he :
      (fun n : ℕ ↦
          ArithmeticFunction.vonMangoldt n *
            ((ab :: l).map (fun a ↦ (a.2 : ℝ) * (n : ℝ) ^ (-(1 / 2 + (a.1 : ℝ))))).sum) =
        (fun n ↦
          (ab.2 : ℝ) * (ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ (1 / 2 + (ab.1 : ℝ))) +
            ArithmeticFunction.vonMangoldt n *
              (l.map (fun a ↦ (a.2 : ℝ) * (n : ℝ) ^ (-(1 / 2 + (a.1 : ℝ))))).sum) := by
      funext n
      simp only [List.map_cons, List.sum_cons, Real.rpow_neg (Nat.cast_nonneg n), div_eq_mul_inv]
      ring
    rw [he]
    exact (hs.mul_left (ab.2 : ℝ)).add ht

/-- Input: every node exceeds one half. Claim: the common Mangoldt series is summable.
Proof: reuse absolute convergence at each node. Role: justify signed Euler manipulations. -/
theorem summable_finiteSignedMangoldtWeight (l : List (ℚ × ℚ)) (hl : ∀ ab ∈ l, (1 / 2 : ℚ) < ab.1) :
    Summable (Analysis.finiteSignedMangoldtWeight l) := by exact summable_gamma_euler_list l hl

end PseudoPrime.AnalyticNumberTheory.Arithmetic
