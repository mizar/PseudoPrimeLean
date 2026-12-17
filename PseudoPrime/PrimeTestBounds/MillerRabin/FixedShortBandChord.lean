/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortBandInside
import Mathlib.Analysis.Convex.Deriv

/-! # Error of a chord with a bounded second derivative -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

private theorem chord_upper {l r t M : ℝ} {f g h : ℝ → ℝ} (hl : l ≤ r) (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (hm : 0 ≤ M) (hf : ∀ x, HasDerivAt f (g x) x) (hg : ∀ x, HasDerivAt g (h x) x)
    (hh : ∀ x ∈ Set.Icc l r, -M ≤ h x) :
    f ((1 - t) * l + t * r) - ((1 - t) * f l + t * f r) ≤ M * (r - l) ^ 2 / 8 := by
  let F := fun x ↦ f x + M / 2 * x ^ 2
  let G := fun x ↦ g x + M * x
  have hF : ∀ x, HasDerivAt F (G x) x := by
    intro x
    convert! (hf x).add (((hasDerivAt_id' x).pow 2).const_mul (M / 2)) using 1
    dsimp only [G]
    ring
  have hG : ∀ x, HasDerivAt G (h x + M) x := by
    intro x
    simpa only [G, mul_one] using (hg x).fun_add ((hasDerivAt_id' x).const_mul M)
  have hc : ConvexOn ℝ (Set.Icc l r) F :=
    convexOn_of_hasDerivWithinAt2_nonneg (f' := G) (f'' := fun x ↦ h x + M) (convex_Icc l r)
      (fun x _ ↦ (hF x).continuousAt.continuousWithinAt) (fun x _ ↦ (hF x).hasDerivWithinAt)
      (fun x _ ↦ (hG x).hasDerivWithinAt)
      (fun x hx ↦ neg_le_iff_add_nonneg.mp (hh x (interior_subset hx)))
  have he :=
    hc.2 (Set.left_mem_Icc.mpr hl) (Set.right_mem_Icc.mpr hl) (sub_nonneg.mpr ht.2) ht.1
      (sub_add_cancel 1 t)
  simp only [smul_eq_mul, F] at he
  have hp := mul_nonneg (mul_nonneg hm (sq_nonneg (r - l))) (sq_nonneg (2 * t - 1))
  linarith only [he, hp]

/-- With second derivative bounded by M the chord differs from the
function by at most M times the squared cell width divided by eight.
Add a quadratic to each sign and apply convexity on the closed cell. -/
theorem band_chord {l r t M : ℝ} {f g h : ℝ → ℝ} (hl : l ≤ r) (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (hm : 0 ≤ M) (hf : ∀ x, HasDerivAt f (g x) x) (hg : ∀ x, HasDerivAt g (h x) x)
    (hh : ∀ x ∈ Set.Icc l r, |h x| ≤ M) :
    |f ((1 - t) * l + t * r) - ((1 - t) * f l + t * f r)| ≤ M * (r - l) ^ 2 / 8 := by
  refine abs_le.mpr ⟨?_, chord_upper hl ht hm hf hg (fun x hx ↦ (abs_le.mp (hh x hx)).1)⟩
  have hn :=
    chord_upper (f := -f) (g := -g) (h := -h) hl ht hm (fun x ↦ (hf x).neg) (fun x ↦ (hg x).neg)
      (fun x hx ↦ neg_le_neg (abs_le.mp (hh x hx)).2)
  simp only [Pi.neg_apply] at hn
  linarith only [hn]

end PseudoPrime.PrimeTestBounds.MillerRabin
