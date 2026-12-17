/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortChord
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortMidKnot

/-! # Bounding the chord error in the moving integral -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

private theorem arc_main_deriv (m b U t : ℝ) :
    HasDerivAt (fun x ↦ cellMain m x (m * x + b) - U * x ^ 2 / 2)
      (2 * Real.exp (t / 2) * (m * t + b) - U * t) t := by
  have h := hasDerivAt_id' t
  have he := ((h.div_const 2).exp.const_mul 4).mul (((h.const_mul m).add_const b).sub_const (2 * m))
  unfold cellMain
  convert he.sub (((h.pow 2).const_mul U).div_const 2) using 1
  ring

private theorem arc_rate_deriv (m b U t : ℝ) :
    HasDerivAt (fun x ↦ 2 * Real.exp (x / 2) * (m * x + b) - U * x)
      (Real.exp (t / 2) * (m * t + b + 2 * m) - U) t := by
  have h := hasDerivAt_id' t
  have he := ((h.div_const 2).exp.const_mul 2).mul ((h.const_mul m).add_const b)
  convert he.sub (h.const_mul U) using 1
  ring

private theorem arc_concave {a d m b U : ℝ}
    (hc : ∀ t ∈ Set.Icc a d, Real.exp (t / 2) * (m * t + b + 2 * m) ≤ U) :
    ConcaveOn ℝ (Set.Icc a d) (fun x ↦ cellMain m x (m * x + b) - U * x ^ 2 / 2) := by
  have hf := fun x ↦ (arc_main_deriv m b U x).differentiableAt
  have hg := fun x ↦ (arc_rate_deriv m b U x).differentiableAt
  apply
    AntitoneOn.concaveOn_of_deriv (convex_Icc _ _) (Differentiable.continuous hf).continuousOn
      (Differentiable.differentiableOn hf)
  rw [show
      deriv (fun x ↦ cellMain m x (m * x + b) - U * x ^ 2 / 2) =
        (fun x ↦ 2 * Real.exp (x / 2) * (m * x + b) - U * x)
      from funext fun t ↦ (arc_main_deriv m b U t).deriv]
  apply AntitoneOn.mono _ interior_subset
  apply
    antitoneOn_of_deriv_nonpos (convex_Icc _ _) (Differentiable.continuous hg).continuousOn
      (Differentiable.differentiableOn hg)
  intro t ht
  rw [(arc_rate_deriv m b U t).deriv]
  exact sub_nonpos.mpr (hc t (interior_subset ht))

/-- If U bounds the second derivative of the moving main term on a
closed interval, the chord exceeds the main term by at most U times
the squared width divided by eight. This also covers a constant cut. -/
theorem cellMain_chord {a d m b U u v : ℝ} (had : a ≤ d) (hU : 0 ≤ U)
    (hc : ∀ t ∈ Set.Icc a d, Real.exp (t / 2) * (m * t + b + 2 * m) ≤ U) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hs : u + v = 1) :
    u * cellMain m a (m * a + b) + v * cellMain m d (m * d + b) - U * (d - a) ^ 2 / 8 ≤
      cellMain m (u * a + v * d) (m * (u * a + v * d) + b) := by
  have h := (arc_concave hc).2 (Set.left_mem_Icc.mpr had) (Set.right_mem_Icc.mpr had) hu hv hs
  simp only [smul_eq_mul] at h
  have he := mul_nonneg hU (sq_nonneg ((u - v) * (d - a)))
  rw [show v = 1 - u by linarith only [hs]] at h he ⊢
  linarith only [h, he]

end PseudoPrime.PrimeTestBounds.MillerRabin
