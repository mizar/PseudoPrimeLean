/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.CoefficientBoundOn
public import PseudoPrime.PrimeTestBounds.MillerRabin.LocalIndexAnchor

/-! # Combine small and large Fermat index bounds -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- A coefficient bound on a factor class applies to each of its subclasses. -/
public theorem BoundOn.on_subclass {P T : ℕ → Prop} {c l u : ℚ} (h : BoundOn T c l u)
    (hPT : ∀ n, P n → T n) : BoundOn P c l u := fun n hn ho hc hp hg hl hu ↦
  h n hn ho hc (hPT n hp) hg hl hu

/-- Local anchors and a large-index bound for the same closed band give
a coefficient bound for every odd nonuniform composite in that band. -/
public theorem BoundOn.nonukt_of_index {J : ℕ} {c l u : ℚ} {s : ℝ} (hs : s ^ 2 ≤ (c : ℝ))
    (hsmall : IndexAnchorOn J s (l : ℝ) (u : ℝ))
    (hlarge :
      ∀ {n : ℕ} [NeZero n],
        1 < n →
          Odd n →
          J ≤ (PrimeTest.fermatSubgroup n).index →
          AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis →
          Real.log n ∈ Set.Icc (l : ℝ) (u : ℝ) → HasRejectingPrime n ((c : ℝ) * Real.log n ^ 2)) :
    BoundOn (fun n ↦ ¬UniformKorseltTriple n) c l u := by
  intro n hn ho hc hu hg hl hr
  let : NeZero n := ⟨Nat.ne_of_gt (Nat.zero_lt_of_lt hn)⟩
  rcases le_total (PrimeTest.fermatSubgroup n).index J with hi | hi
  · exact
      (show HasRejectingPrime n ((s * Real.log n) ^ 2) from hsmall n hn ho hc hu hg hl hr hi).mono
        (by
          rw [mul_pow]
          exact mul_le_mul_of_nonneg_right hs (sq_nonneg _))
  · exact hlarge hn ho hi hg ⟨hl, hr⟩

end PseudoPrime.PrimeTestBounds.MillerRabin
