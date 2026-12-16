/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortTransfer

/-! # Interpolated trace bounds for a signed staircase -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Normalized correlation at lag k. The last lag N has empty numerator
and supplies the zero value at the end of the support. -/
noncomputable def gridLag (N : ℕ) (c : ℕ → ℝ) (k : ℕ) : ℝ :=
  (∑ i ∈ Finset.range (N - k), c i * c (i + k)) / (∑ i ∈ Finset.range N, c i ^ 2)

/-- Interpolate real node values y on the positive grid of step h through
node N. The hat sum makes both sides of each knot use the same value. -/
noncomputable def cellSpline (N : ℕ) (h : ℝ) (y : ℕ → ℝ) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (N + 1), y k * splineGridHat (x / h - k)

/-- The unknown-trace lower weight interpolates the smaller of the two
endpoint contributions separately at each knot. It need not be positive. -/
noncomputable def unknownLag (N : ℕ) (c : ℕ → ℝ) (k : ℕ) : ℝ :=
  min (3 * gridLag N c k) (-gridLag N c k)

/-- The staircase test agrees with the interpolation of the normalized
lags on the nonnegative half line. Move the energy denominator into the sum. -/
theorem cellSpline_lags {h x : ℝ} (hh : 0 < h) (hx : 0 ≤ x) (N : ℕ) (c : ℕ → ℝ) :
    cellSpline N h (gridLag N c) x = gridCorrelation N h c x := by
  rw [grid_correlation_lags hh hx, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  unfold gridLag
  ring

/-- Interpolation of the smaller node values minorizes both possible trace
weights. Nonnegative hats make this comparison independent of the sign of
each lag, including cells containing a zero crossing. -/
theorem cellSpline_unknown_le {h x : ℝ} (hh : 0 < h) (hx : 0 ≤ x) (N : ℕ) (c : ℕ → ℝ) :
    cellSpline N h (unknownLag N c) x ≤
      min (3 * gridCorrelation N h c x) (-gridCorrelation N h c x) := by
  rw [← cellSpline_lags hh hx]
  unfold cellSpline
  rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
  have hp (i : ℕ) : 0 ≤ splineGridHat (x / h - i) := le_max_left _ _
  apply le_min
  · apply Finset.sum_le_sum
    intro i _
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (min_le_left _ _) (hp i)
  apply Finset.sum_le_sum
  intro i _
  rw [← neg_mul]
  exact mul_le_mul_of_nonneg_right (min_le_right _ _) (hp i)

/-- The unknown interpolation vanishes at the final lag. Every earlier
hat vanishes there, and the last coefficient is zero. -/
theorem cellSpline_unknown_end {h : ℝ} (hh : 0 < h) (N : ℕ) (c : ℕ → ℝ) :
    cellSpline N h (unknownLag N c) (N * h) = 0 := by
  unfold cellSpline
  rw [mul_div_cancel_right₀ _ hh.ne']
  apply Finset.sum_eq_zero
  intro i hi
  rcases (Nat.le_of_lt_succ (Finset.mem_range.mp hi)).eq_or_lt with he | ht
  · subst i
    simp only [unknownLag, gridLag, Nat.sub_self, Finset.range_zero, Finset.sum_empty,
      zero_div, mul_zero, neg_zero, min_self, zero_mul]
  have hl : (i : ℝ) + 1 ≤ N := by exact_mod_cast Nat.succ_le_of_lt ht
  have hz : 1 - |(N : ℝ) - i| ≤ 0 := by linarith only [hl, le_abs_self ((N : ℝ) - i)]
  rw [splineGridHat, max_eq_left hz, mul_zero]

/-- The line between consecutive nodes holds on every subinterval of a
grid cell. This includes a last partial cell cut by the prime threshold. -/
theorem cellSpline_line {a b h : ℝ} {k N : ℕ} (hh : 0 < h) (hk : k < N)
    (hl : h * k ≤ a) (hr : b ≤ h * ((k : ℝ) + 1)) (y : ℕ → ℝ) :
    Set.EqOn (cellSpline N h y)
      (fun t ↦ (y (k + 1) - y k) / h * t + (y k - k * (y (k + 1) - y k))) (Set.Icc a b) := by
  intro t ht
  have ha : 0 ≤ t / h - k := sub_nonneg.mpr
    ((le_div_iff₀ hh).mpr ((mul_comm _ _).le.trans (hl.trans ht.1)))
  have hb : t / h - k ≤ 1 := sub_le_iff_le_add.mpr
    ((div_le_iff₀ hh).mpr (by linarith only [ht.2.trans hr]))
  have he := spline_grid_interpolate (Finset.range (N + 1)) y
    (Finset.mem_range.mpr (hk.trans (Nat.lt_succ_self _)))
    (Finset.mem_range.mpr (Nat.succ_lt_succ hk)) ha hb
  rw [add_sub_cancel] at he
  unfold cellSpline
  exact he.trans (by ring)

/-- On the covered part of the support, interpolate three times the
correlation. Every prime power there has a base within the cutoff. -/
theorem cellSpline_passed {h x : ℝ} (hh : 0 < h) (hx : 0 ≤ x) (N : ℕ) (c : ℕ → ℝ) :
    cellSpline N h (fun k ↦ 3 * gridLag N c k) x = 3 * gridCorrelation N h c x := by
  rw [← cellSpline_lags hh hx]
  unfold cellSpline
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_assoc _ _ _

/-- A closed subinterval of a grid cell inherits its affine lower bound.
Only the two neighboring samples are needed for the slope and intercept.
The integrated error hypothesis is used solely on the subinterval. -/
theorem cellSpline_lower {a b h c M : ℝ} {k N : ℕ} (hh : 0 < h) (hk : k < N)
    (hl : h * k ≤ a) (hab : a ≤ b) (hr : b ≤ h * ((k : ℝ) + 1))
    (hM : ∀ u ∈ Set.Icc a b, |integratedPsiError c u| ≤ M) (y : ℕ → ℝ) :
    let m := (y (k + 1) - y k) / h
    let v := cellSpline N h y
    LogCellLower v c a b m m
      (cellMain m b (v b) - cellMain m a (v a) - M * cellRate m (v a) (v b) * (b - a)) := by
  exact logCellLower_affine hab hM _ _ (cellSpline_line hh hk hl hr y)

/-- A lower bound only depends on the test values on the closed cell.
This replaces the covered spline by the actual correlation before applying
the signed explicit formula. -/
theorem LogCellLower.congr {a b c p q L : ℝ} {v w : ℝ → ℝ}
    (hv : LogCellLower v c a b p q L) (hab : a ≤ b) (he : Set.EqOn v w (Set.Icc a b)) :
    LogCellLower w c a b p q L := by
  unfold LogCellLower at hv
  rw [he (Set.left_mem_Icc.mpr hab), he (Set.right_mem_Icc.mpr hab), logCellMass_congr he] at hv
  exact hv

/-- For a fixed boundary above the direct prefix, a staircase with two
certified cell bounds and a strict numerical margin supplies a signed
comparison at height U. The finite boundary removes the cutoff error,
and the last zero lag closes the support. -/
theorem fixedBoundary_grid {N m : ℕ} {z : ℤ} {a t h X U p q r s L R P A : ℝ}
    (c : ℕ → ℝ) (hh : 0 < h) (hc : 0 < ∑ i ∈ Finset.range N, c i ^ 2)
    (hRH : RiemannHypothesis) (ha0 : 12.1 ≤ a) (hat : a ≤ t) (htb : t ≤ N * h)
    (hcut : CorrectedBoundary m z) (hm : 0 < m)
    (hlo : Real.log m ≤ t) (hhi : t < Real.log ((m : ℝ) + 1)) (hx : (m : ℝ) ≤ X)
    (hl : LogCellLower (cellSpline N h (fun k ↦ 3 * gridLag N c k))
      (Real.log (2 * Real.pi)) a t p q L)
    (hr : LogCellLower (cellSpline N h (unknownLag N c)) (Real.log (2 * Real.pi))
      t (N * h) r s R)
    (hp : P ≤ signedPairMass (gridCorrelation N h c) X (⌊Real.exp a⌋₊ + 1))
    (ha : A ≤ -(2 * correctedPsiError a * (3 * gridCorrelation N h c a)))
    (hmargin : let f := gridCorrelation N h c
               let w := cellSpline N h (unknownLag N c)
               2 * U + 3 * compactEvenGamma f <
                 P + L + R + A + 2 * (-(z : ℝ) / 1000) * (3 * f t - w t) -
                   0.049 * (|2 * p - 3 * f a| + |2 * q - 3 * f t| +
                     |2 * r - w t| + |2 * s|)) :
    SignedMassAbove U X := by
  have h0 : 0 ≤ a := by linarith only [ha0]
  have hlog : (N : ℝ) * h ≤ Real.log (⌊Real.exp (N * h)⌋₊ + 1 : ℕ) := by
    apply (Real.le_log_iff_exp_le (Nat.cast_pos.mpr (Nat.succ_pos _))).mpr
    rw [Nat.cast_succ]
    exact (Nat.lt_floor_add_one _).le
  refine signedMassAbove_of_grid hh hc (Nat.succ_pos _) hlog (hmargin.trans_le ?_)
  exact fixedBoundary_mass hRH ha0 hat htb hcut hm hlo hhi hx
    (fun u hu ↦ cellSpline_unknown_le hh ((h0.trans hat).trans hu.1) N c)
    (cellSpline_unknown_end hh N c)
    (hl.congr hat fun u hu ↦ cellSpline_passed hh (h0.trans hu.1) N c) hr hp ha

end PseudoPrime.PrimeTestBounds.MillerRabin
