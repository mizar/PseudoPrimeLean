/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortRow
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortAnchor

/-! # Transferring a signed row certificate to the two interval comparisons -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin.ShortRow

/-- The normalized integer knot at fine index k. Only W and the
interpolated signed digits are needed after checking the grid. -/
noncomputable def node (a : ShortRow) (k : ℕ) : ℝ :=
  (a.lag k : ℝ) / a.W

/-- The positive-axis test interpolates successive decoded knots.
Only nonnegative logarithms occur in the prime-power sum. -/
noncomputable def test (a : ShortRow) : ℝ → ℝ :=
  cellSpline (a.s * a.n) (1 / 100) a.node

/-- For bases beyond the cutoff interpolate the smaller of the two
endpoint trace contributions, including a possible sign change. -/
noncomputable def free (a : ShortRow) : ℝ → ℝ :=
  cellSpline (a.s * a.n) (1 / 100) (fun k ↦ min (3 * a.node k) (-a.node k))

variable {a : ShortRow}

/-- Positivity of the checked energy rules out a zero staircase. -/
theorem Valid.mass_pos (ha : a.Valid) : 0 < ∑ i ∈ Finset.range (a.s * a.n), a.fine i ^ 2 := by
  rw [ha.energy]
  exact Nat.cast_pos.mpr ha.positive

/-- On the positive half-line the signed integer interpolation agrees
exactly with the autocorrelation of the fine staircase. -/
theorem Valid.test_eq (ha : a.Valid) {x : ℝ} (hx : 0 ≤ x) :
    a.test x = gridCorrelation (a.s * a.n) (1 / 100) a.fine x := by
  rw [test, ← cellSpline_lags (by norm_num only) hx, funext ha.knot]
  rfl

/-- The checked prefix bound can be evaluated entirely on nonnegative
arguments, including the zero term in the range sum. -/
theorem Valid.prefix (ha : a.Valid) (X : ℝ) (M : ℕ) :
    signedPairMass a.test X M =
      signedPairMass (gridCorrelation (a.s * a.n) (1 / 100) a.fine) X M := by
  unfold signedPairMass
  apply Finset.sum_congr rfl
  intro i _
  rw [ha.test_eq (Real.log_natCast_nonneg i)]

/-- Cancel the energy in the scaled gamma bound to obtain the strict
real comparison used by the signed explicit formula. -/
theorem Valid.margin (ha : a.Valid) {U B : ℝ} (h : 2 * U + 3 * ((a.G : ℝ) / a.W) < B) :
    2 * U + 3 * compactEvenGamma (gridCorrelation (a.s * a.n) (1 / 100) a.fine) < B := by
  have hg :=
    (le_div_iff₀ (Nat.cast_pos.mpr ha.positive : (0 : ℝ) < a.W)).mpr
      (by
        rw [mul_comm]; exact ha.gamma :
        compactEvenGamma (gridCorrelation (a.s * a.n) (1 / 100) a.fine) * a.W ≤ a.G)
  exact lt_of_le_of_lt (add_le_add_right (mul_le_mul_of_nonneg_left hg (by norm_num only)) _) h

private theorem free_eq (ha : a.Valid) :
    cellSpline (a.s * a.n) (1 / 100) (unknownLag (a.s * a.n) a.fine) = a.free := by
  unfold free
  congr 1
  funext k
  rw [unknownLag, ha.knot]
  rfl

/-- For cutoffs beyond the direct prefix, combine the checked gamma
cost with the two affine-cell bounds and the corrected boundary at m.
All remaining numerical hypotheses use the decoded test. -/
theorem Valid.above (ha : a.Valid) {m : ℕ} {z : ℤ} {t X U p q r s L R P : ℝ}
    (hRH : RiemannHypothesis) (hat : 12.1 ≤ t) (htb : t ≤ (a.s * a.n : ℕ) * (1 / 100 : ℝ))
    (hcut : CorrectedBoundary m z) (hm : 0 < m) (hlo : Real.log m ≤ t)
    (hhi : t < Real.log ((m : ℝ) + 1)) (hx : (m : ℝ) ≤ X)
    (hl :
      LogCellLower (cellSpline (a.s * a.n) (1 / 100) (fun k ↦ 3 * a.node k))
        (Real.log (2 * Real.pi)) 12.1 t p q L)
    (hr : LogCellLower a.free (Real.log (2 * Real.pi)) t ((a.s * a.n : ℕ) * (1 / 100 : ℝ)) r s R)
    (hp : P ≤ signedPairMass a.test X 179872)
    (hmargin :
      2 * U + 3 * ((a.G : ℝ) / a.W) <
        P + L + R + min (0.054 * a.test 12.1) (0.0936 * a.test 12.1) +
            2 * (-(z : ℝ) / 1000) * (3 * a.test t - a.free t) -
          0.049 *
            (|2 * p - 3 * a.test 12.1| + |2 * q - 3 * a.test t| + |2 * r - a.free t| + |2 * s|)) :
    SignedMassAbove U X := by
  rw [ha.prefix] at hp
  refine
    fixedShort_grid_above a.fine (by norm_num only) ha.mass_pos hRH hat htb hcut hm hlo hhi hx (L :=
      L) (R := R) (p := p) (q := q) (r := r) (s := s) ?_ ?_ hp ?_
  · rw [funext ha.knot]
    exact hl
  · simp only [free_eq ha]
    exact hr
  · rw [ha.test_eq (by norm_num only : (0 : ℝ) ≤ 12.1),
      ha.test_eq (le_trans (by norm_num only) hat)] at hmargin
    simp only [free_eq ha]
    exact ha.margin hmargin

/-- For cutoffs in the direct prefix, the entire tail uses the lower
trace weight. Transfer the uncorrected single-cell margin to a witness test. -/
theorem Valid.tail (ha : a.Valid) {X U p q L P : ℝ} (hRH : RiemannHypothesis)
    (hb : 12.1 ≤ (a.s * a.n : ℕ) * (1 / 100 : ℝ))
    (hl : LogCellLower a.free 0 12.1 ((a.s * a.n : ℕ) * (1 / 100 : ℝ)) p q L)
    (hp : P ≤ signedPairMass a.test X 179872)
    (hmargin :
      2 * U + 3 * ((a.G : ℝ) / a.W) <
        P + L + min (0.02 * a.free 12.1) (0.04 * a.free 12.1) -
          0.104 * (|2 * p - a.free 12.1| + |2 * q|)) :
    SignedMassAbove U X := by
  rw [ha.prefix] at hp
  refine
    fixedShort_grid_tail a.fine (by norm_num only) ha.mass_pos hRH hb (L := L) (p := p) (q := q) ?_
      hp ?_
  · simp only [free_eq ha]
    exact hl
  · simp only [free_eq ha]
    exact ha.margin hmargin

end PseudoPrime.PrimeTestBounds.MillerRabin.ShortRow
