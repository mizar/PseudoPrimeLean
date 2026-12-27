/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.Gamma.TrigammaSpecialValues
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import PseudoPrime.AnalyticNumberTheory.Gamma.DigammaPrefixBounds

/-! # First derivative of the refined even Gamma correction -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The real part of digamma restricted to the real line. Its derivative at
positive points enters the first derivative of the even Gamma term. -/
noncomputable def digammaReal (x : ℝ) : ℝ :=
  (Complex.digamma (x : ℂ)).re

/-- Digamma plus the first `m` reciprocal terms. Its increase on the positive
axis records the nonnegative tail of the digamma difference series, providing
lower bounds for the digamma derivative. -/
noncomputable def digammaPrefixRemainder (m : ℕ) (x : ℝ) : ℝ :=
  digammaReal x + ∑ k ∈ Finset.range m, (x + k)⁻¹

/-- Every finite digamma-prefix remainder is monotone on the positive axis.
The positive residual in the convergent reciprocal-difference series proves
monotonicity. This yields a lower bound for the derivative of digamma. -/
theorem digamma_prefix_remainder_mono (m : ℕ) :
    MonotoneOn (digammaPrefixRemainder m) (Set.Ioi 0) := by
  intro x hx y hy hxy
  have h := AnalyticNumberTheory.Gamma.real_digamma_difference_ge_prefix hx hxy m
  unfold digammaPrefixRemainder digammaReal
  simp only [one_div, Finset.sum_sub_distrib] at h
  linarith only [h]

/-- At a positive point where real digamma has derivative `d`, each finite
reciprocal-square prefix is at most `d`. Differentiate the monotone prefix
remainder and use nonnegativity of its derivative. This avoids differentiating
an infinite series to obtain a rigorous one-sided bound. -/
theorem digamma_deriv_ge_prefix {x d : ℝ} (hx : 0 < x) (hd : HasDerivAt digammaReal d x) (m : ℕ) :
    (∑ k ∈ Finset.range m, (x + k)⁻¹ ^ 2) ≤ d := by
  have hsum :
    HasDerivAt (fun t : ℝ ↦ ∑ k ∈ Finset.range m, (t + k)⁻¹)
      (∑ k ∈ Finset.range m, -((x + k)⁻¹ ^ 2)) x := by
    apply HasDerivAt.fun_sum
    intro k hk
    have hkx : x + (k : ℝ) ≠ 0 := (add_pos_of_pos_of_nonneg hx (Nat.cast_nonneg k)).ne'
    have h := ((hasDerivAt_id x).add_const (k : ℝ)).inv hkx
    convert h using 1
    · funext t; rfl
    · simp only [id_eq, inv_pow, one_div, neg_div]
  have htotal := hd.add hsum
  change HasDerivAt (digammaPrefixRemainder m) _ x at htotal
  have hnon := (digamma_prefix_remainder_mono m).derivWithin_nonneg (x := x)
  have hn : Set.Ioi (0 : ℝ) ∈ nhds x := Ioi_mem_nhds hx
  rw [derivWithin_of_mem_nhds hn, htotal.deriv] at hnon
  simp only [Finset.sum_neg_distrib] at hnon
  linarith only [hnon]

end PseudoPrime.PrimeTestBounds.MillerRabin
