/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.ZeroHeightCounting
import PseudoPrime.AnalyticNumberTheory.RiemannZeta.LowZero100Spacing
import PseudoPrime.AnalyticNumberTheory.RiemannZeta.LowZero100Signs
import PseudoPrime.AnalyticNumberTheory.RiemannZeta.ZeroCount100RH
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Isolating a low zero after a shift of at most one half -/

@[expose] public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- A simple critical zero at ordinate y in (14.13, 98.85).
The two inequalities place a shifted window below 100. The zero and
its multiplicity identify the residue. Isolation excludes any other
nontrivial zero within vertical distance 1.15, even after translation. -/
structure IsolatedLowZero (y : ℝ) : Prop where
  lower : 1413 / 100 < y
  upper : y < 9885 / 100
  zero : riemannZeta (((1 / 2 : ℝ) : ℂ) + (y : ℂ) * Complex.I) = 0
  simple : riemannZetaZeroMultiplicity (((1 / 2 : ℝ) : ℂ) + (y : ℂ) * Complex.I) = 1
  unique :
    ∀ ρ : ℂ,
      riemannZeta ρ = 0 →
        0 ≤ ρ.re → |ρ.im - y| ≤ 23 / 20 → ρ = ((1 / 2 : ℝ) : ℂ) + (y : ℂ) * Complex.I

/-- The gap of 1.20 between ordered ordinates forces two indices to
coincide whenever their ordinates are at most 1.15 apart. Apply the
gap in each possible strict order to prepare the isolation proof. -/
private theorem eq_index_of_close {g : Fin 29 → ℝ} (hgap : ∀ i j, i < j → g i + 6 / 5 < g j)
    {i j : Fin 29} (hd : |g j - g i| ≤ 23 / 20) : j = i := by
  rcases lt_trichotomy j i with h | h | h
  · linarith only [hgap j i h, (abs_le.mp hd).1]
  · exact h
  · linarith only [hgap i j h, (abs_le.mp hd).2]

/-- Any nontrivial zero within 1.15 of y in (14.13, 98.85) lies in the
positive height-100 set. Expand the absolute value to apply completeness. -/
private theorem near_mem_positive {ρ : ℂ} {y : ℝ} (hy : 1413 / 100 < y ∧ y < 9885 / 100)
    (hz : riemannZeta ρ = 0) (hr : 0 ≤ ρ.re) (hd : |ρ.im - y| ≤ 23 / 20) :
    ρ ∈ (zerosUpTo 100).filter (fun z ↦ 0 < z.im) := by
  have hp : 0 < ρ.im := by linarith only [hy.1, (abs_le.mp hd).1]
  have hu : |ρ.im| ≤ 100 := by
    rw [abs_of_pos hp]
    linarith only [hy.2, (abs_le.mp hd).2]
  exact Finset.mem_filter.mpr ⟨(mem_zerosUpTo (by norm_num only)).mpr ⟨hz, hr, hu⟩, hp⟩

/-- For a complete ordered family with the numerical gaps, a nearby
nontrivial zero coincides with the chosen point. Recover its index
by completeness and use the index comparison on imaginary parts. -/
private theorem near_eq_low {g : Fin 29 → ℝ}
    (hall :
      (zerosUpTo 100).filter (fun ρ ↦ 0 < ρ.im) ⊆
        Finset.univ.image (fun j ↦ ((1 / 2 : ℝ) : ℂ) + (g j : ℂ) * Complex.I))
    (hgap : ∀ i j, i < j → g i + 6 / 5 < g j) (i : Fin 29)
    (hy : 1413 / 100 < g i ∧ g i < 9885 / 100) (ρ : ℂ) (hz : riemannZeta ρ = 0) (hr : 0 ≤ ρ.re)
    (hd : |ρ.im - g i| ≤ 23 / 20) : ρ = ((1 / 2 : ℝ) : ℂ) + (g i : ℂ) * Complex.I := by
  obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp (hall (near_mem_positive hy hz hr hd))
  simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, Complex.I_re,
    Complex.I_im, mul_one, mul_zero, add_zero, zero_add] at hd
  rw [eq_index_of_close hgap hd]

/-- Under RH there exist 29 isolated simple positive zeros with consecutive
and nonconsecutive gaps above 1.20 and reciprocal sum above 0.592.
Use the existing certificates and count on the very same family before
passing the three scalar estimates to the shifted integral argument. -/
theorem exists_isolated_low_zeros (hRH : RiemannHypothesis) :
    ∃ g : Fin 29 → ℝ,
      (∀ i, IsolatedLowZero (g i)) ∧
        (∀ i j, i < j → g i + 6 / 5 < g j) ∧ 74 / 125 < ∑ i, 1 / g i := by
  obtain ⟨g, hm, hp, ht, hz, hl, hu⟩ := low_zero_100_exists
  have hc := critical_zeros_complete_simple hRH (count_100_eq_58_of_RH hRH).le g hm hp ht hz
  have hg : ∀ i j, i < j → g i + 6 / 5 < g j := fun _ _ => lowZero100_gap hm hl hu
  refine ⟨g, fun i => ?_, hg, lowZero100_reciprocal_gt hp hu⟩
  have hy := lowZero100_interior hl hu i
  exact ⟨hy.1, hy.2, hz i, hc.2 i, near_eq_low hc.1 hg i hy⟩

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
