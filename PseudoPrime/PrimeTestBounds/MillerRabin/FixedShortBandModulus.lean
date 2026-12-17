/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortBandDeltaSum
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortBandKnot

/-! # Linear moduli for both signed auxiliary tests -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The linear modulus at zero is preserved by real combinations.
Use the triangle inequality before multiplying by the distance. -/
theorem BandModulus.linear {f g : ℝ → ℝ} (hf : BandModulus f) (hg : BandModulus g) (c d : ℝ) :
    BandModulus (fun x ↦ c * f x + d * g x) := by
  obtain ⟨M, hM, hm⟩ := hf
  obtain ⟨N, hN, hn⟩ := hg
  refine
    ⟨|c| * M + |d| * N, add_nonneg (mul_nonneg (abs_nonneg _) hM) (mul_nonneg (abs_nonneg _) hN),
      ?_⟩
  intro x hx
  rw [show c * f 0 + d * g 0 - (c * f x + d * g x) = c * (f 0 - f x) + d * (g 0 - g x) by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul, abs_mul, add_mul, mul_assoc, mul_assoc |d|]
  exact
    add_le_add (mul_le_mul_of_nonneg_left (hm x hx) (abs_nonneg _))
      (mul_le_mul_of_nonneg_left (hn x hx) (abs_nonneg _))

/-- The terminal slope is continuous with compact support. Its
uniform bound controls increments via the mean value theorem. -/
theorem BandSource.solve_modulus {f : ℝ → ℝ} {R a : ℝ} (h : BandSource f R) (ha : a ≠ 0)
    (hz : bandMoment f Real.cos a R 0 = 0) : BandModulus (bandSolve f a R) := by
  have hu := h.solve ha hz
  have hv : Continuous (bandSlope f a R) :=
    continuous_iff_continuousAt.mpr fun x ↦ (bandSlope_deriv h.2.1 ha R x).continuousAt
  have hk : HasCompactSupport (bandSlope f a R) := by
    rw [show bandSlope f a R = deriv (bandSolve f a R) from
        funext fun x ↦ (bandSolve_deriv h.2.1 ha R x).deriv.symm]
    exact hu.compact.deriv
  obtain ⟨M, hm⟩ := hv.norm.bddAbove_range_of_hasCompactSupport hk.norm
  refine ⟨M, le_trans (norm_nonneg _) (hm (Set.mem_range_self 0)), ?_⟩
  intro x hx
  obtain ⟨y, _, he⟩ :=
    exists_hasDerivAt_eq_slope _ _ hx hu.2.1.continuousOn (fun t _ ↦ bandSolve_deriv h.2.1 ha R t)
  have hb : ‖bandSlope f a R y‖ ≤ M := hm (Set.mem_range_self y)
  rw [he, sub_zero, Real.norm_eq_abs, abs_div, abs_of_pos hx, div_le_iff₀ hx] at hb
  exact (abs_sub_comm _ _).le.trans hb

/-- The first affine cell gives the local slope. Beyond it,
compactness bounds the oscillation by a constant times the distance. -/
theorem ShortRow.Valid.main_modulus {w : ShortRow} (hw : w.Valid) (hl : w.s * w.n = 1600) :
    BandModulus w.mainTest := by
  have h := (hw.band_main hl).1.1
  obtain ⟨M, hm⟩ := h.2.1.norm.bddAbove_range_of_hasCompactSupport h.compact.norm
  have hb (x : ℝ) : |w.mainTest x| ≤ M := by
    rw [← Real.norm_eq_abs]
    exact hm (Set.mem_range_self x)
  refine ⟨max |w.bandSlopeAt 0| (200 * M), (abs_nonneg _).trans (le_max_left _ _), ?_⟩
  intro x hx
  rw [max_mul_of_nonneg _ _ hx.le]
  rcases le_total x (1 / 100) with he | he
  · apply le_max_of_le_left
    have ht :=
      hw.band_line (k := 0)
        (by
          rw [hl]; decide)
    simp only [Nat.cast_zero, zero_div, zero_add] at ht
    rw [abs_sub_comm, ht 0 ⟨le_rfl, by norm_num only⟩, ht x ⟨hx.le, he⟩]
    convert! (abs_mul (w.bandSlopeAt 0) x).le.trans (by rw [abs_of_pos hx]) using 2
    ring
  · apply le_max_of_le_right
    have hn := (abs_nonneg _).trans (hb 0)
    exact (abs_sub _ _).trans (by linarith only [hb 0, hb x, mul_le_mul_of_nonneg_left he hn])

end PseudoPrime.PrimeTestBounds.MillerRabin
