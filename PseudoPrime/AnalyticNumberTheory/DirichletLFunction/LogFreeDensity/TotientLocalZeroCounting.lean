/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.DirichletLFunction.LogFreeDensity.LocalZeroCounting
import PseudoPrime.AnalyticNumberTheory.DirichletLFunction.TotientCharacterGrowth

/-! # Jensen zero counts using a totient-sensitive circular majorant -/

public section

namespace PseudoPrime.AnalyticNumberTheory.DirichletLFunction.LogFreeDensity

/-- For a nonprincipal character, use the circular majorant
`φ(q) * (‖c‖ + |R|)` when the outer circle lies in the half-plane
`Re z ≥ 1/2`. Jensen's inequality bounds the inner zero count. -/
theorem local_count_totient {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} (hq : 1 < q)
    (hχ : χ ≠ 1) {c : ℂ} {r R : ℝ} (hr : 0 < |r|) (hrR : |r| < |R|)
    (hc : DirichletCharacter.LFunction χ c ≠ 0)
    (hcircle : ∀ z ∈ Metric.sphere c |R|, 1 / 2 ≤ z.re) :
    (Int.cast
          (∑ᶠ u : ℂ,
            MeromorphicOn.divisor (DirichletCharacter.LFunction χ) (Metric.closedBall c |r|) u) :
        ℝ) ≤
      Real.log
          (max (1 : ℝ) ((Nat.totient q : ℝ) * (‖c‖ + |R|)) / ‖DirichletCharacter.LFunction χ c‖) /
        Real.log (R / r) := by
  let M : ℝ := max 1 ((Nat.totient q : ℝ) * (‖c‖ + |R|))
  have hb (z : ℂ) (hz : z ∈ Metric.sphere c |R|) : ‖DirichletCharacter.LFunction χ z‖ ≤ M := by
    have hd := Metric.mem_sphere.mp hz
    rw [dist_eq_norm] at hd
    have hz' : ‖z‖ ≤ ‖c‖ + |R| := by
      calc
        ‖z‖ = ‖c + (z - c)‖ := congrArg norm (by rw [add_comm, sub_add_cancel])
        _ ≤ ‖c‖ + ‖z - c‖ := norm_add_le _ _
        _ = _ := congrArg (fun x ↦ ‖c‖ + x) hd
    exact
      (norm_lFunction_le_totient hq hχ (hcircle z hz)).trans
        ((mul_le_mul_of_nonneg_left hz' (Nat.cast_nonneg (Nat.totient q))).trans (le_max_right _ _))
  have hf : AnalyticOnNhd ℂ (DirichletCharacter.LFunction χ) (Metric.closedBall c |R|) := fun z _ ↦
    (DirichletCharacter.differentiable_LFunction hχ).analyticAt z
  exact hf.sum_divisor_le hr hrR (M := M) (le_max_left _ _) hc hb

end PseudoPrime.AnalyticNumberTheory.DirichletLFunction.LogFreeDensity
