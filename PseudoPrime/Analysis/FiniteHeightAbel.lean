/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Abel summation at finitely many real heights

Finite real-frequency prefixes with values in a complete real normed space.
The integral representation avoids ordering or separating repeated frequencies.
-/

@[expose] public section

namespace PseudoPrime.Analysis.FiniteHeightAbel

/-- The finite vector prefix up to real height t. Repeated heights retain their multiplicities.
This prefix is a finite sum of measurable step functions, used in the Abel integral. -/
noncomputable def heightPrefix {ι E : Type*} [AddCommMonoid E] (s : Finset ι) (γ : ι → ℝ)
    (u : ι → E) (t : ℝ) : E :=
  ∑ j ∈ s, if γ j ≤ t then u j else 0

/-- For any vector and three real heights, the cutoff is interval integrable.
Identify it with a measurable half-line indicator restricted to a finite interval. -/
theorem intervalIntegrable_cutoff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (u : E)
    (γ U T : ℝ) :
    IntervalIntegrable (fun t : ℝ ↦ if γ ≤ t then u else 0) MeasureTheory.volume U T := by
  apply intervalIntegrable_iff.mpr
  change MeasureTheory.IntegrableOn ((Set.Ici γ).indicator (fun _ : ℝ ↦ u)) (Set.uIoc U T)
  exact
    (MeasureTheory.integrableOn_const (hs :=
            (measure_Ioc_lt_top (μ := MeasureTheory.volume) (a := min U T) (b := max U T)).ne)
            (hC := eNorm_ne_top) :
          MeasureTheory.IntegrableOn (fun _ : ℝ ↦ u) (Set.uIoc U T)).indicator
      measurableSet_Ici

/-- Every finite real-height vector prefix is interval integrable.
Sum the actual integrable cutoff functions; repeated heights cause no difficulty. -/
theorem intervalIntegrable_prefix {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset ι) (γ : ι → ℝ) (u : ι → E) (U T : ℝ) :
    IntervalIntegrable (heightPrefix s γ u) MeasureTheory.volume U T := by
  have h := IntervalIntegrable.sum s (fun j hj ↦ intervalIntegrable_cutoff (u j) (γ j) U T)
  convert h using 1
  funext t
  simp only [heightPrefix, Finset.sum_apply]

end PseudoPrime.Analysis.FiniteHeightAbel
