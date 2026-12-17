/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortAffine
import Mathlib.Algebra.BigOperators.Intervals

/-! # Lower bounds by joining affine logarithmic cells -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- A certified lower contribution L on (a,b] for the test v, retaining
the exact boundary terms with slopes p at the left and q at the right.
The shift c determines which integrated error is used on this interval. -/
def LogCellLower (v : ℝ → ℝ) (c a b p q L : ℝ) : Prop :=
  L + (cellCorrection c q b (v b) - cellCorrection c p a (v a)) ≤ logCellMass v a b

/-- Integral cost per unit height for a cell of slope m and endpoint values
x and y. Bound the affine factor D = 2m-v at the endpoints. -/
noncomputable def cellRate (m x y : ℝ) : ℝ :=
  |m| + max |2 * m - x| |2 * m - y| / 2

/-- Equal functions on the closed log cell give equal prime-power sums.
Translate each floor inequality back to a bound on the logarithm. -/
theorem logCellMass_congr {a b : ℝ} {v w : ℝ → ℝ} (he : Set.EqOn v w (Set.Icc a b)) :
    logCellMass v a b = logCellMass w a b := by
  apply Finset.sum_congr rfl
  intro n hn
  obtain ⟨hl, hu⟩ := Finset.mem_Ioc.mp hn
  have hp : (0 : ℝ) < n := Nat.cast_pos.mpr ((Nat.zero_le _).trans_lt hl)
  have h1 := (Real.lt_log_iff_exp_lt hp).mpr (Nat.lt_of_floor_lt hl)
  have h2 := (Real.log_le_iff_le_exp hp).mpr ((Nat.le_floor_iff (Real.exp_pos b).le).mp hu)
  rw [he (show Real.log n ∈ Set.Icc a b from ⟨h1.le, h2⟩)]

/-- An affine function stays between its endpoint values. Split on the
slope so that the absolute value of D is bounded even across a sign change. -/
private theorem affine_rate {a b t : ℝ} (ht : t ∈ Set.Icc a b) (m d : ℝ) :
    |-m - (2 * m - (m * t + d)) / 2| ≤ cellRate m (m * a + d) (m * b + d) := by
  let M := max |2 * m - (m * a + d)| |2 * m - (m * b + d)|
  have ha := abs_le.mp (show |2 * m - (m * a + d)| ≤ M from le_max_left _ _)
  have hb := abs_le.mp (show |2 * m - (m * b + d)| ≤ M from le_max_right _ _)
  have hm : |2 * m - (m * t + d)| ≤ M := by
    rcases le_total 0 m with h | h
    · exact
        abs_le.mpr
          ⟨by linarith only [hb.1, mul_le_mul_of_nonneg_left ht.2 h], by
            linarith only [ha.2, mul_le_mul_of_nonneg_left ht.1 h]⟩
    exact
      abs_le.mpr
        ⟨by linarith only [ha.1, mul_le_mul_of_nonpos_left ht.1 h], by
          linarith only [hb.2, mul_le_mul_of_nonpos_left ht.2 h]⟩
  apply (abs_sub _ _).trans
  rw [abs_neg, abs_div, abs_of_pos (zero_lt_two : (0 : ℝ) < 2)]
  exact add_le_add le_rfl (div_le_div_of_nonneg_right hm zero_le_two)

/-- On one affine piece, the integrated error costs at most the product
of its bound, the endpoint rate and the interval length. No regularity
outside the cell is required of the actual test function. -/
theorem logCellLower_affine {a b c M : ℝ} (hab : a ≤ b)
    (hM : ∀ t ∈ Set.Icc a b, |integratedPsiError c t| ≤ M) {v : ℝ → ℝ} (m d : ℝ)
    (hv : Set.EqOn v (fun t ↦ m * t + d) (Set.Icc a b)) :
    LogCellLower v c a b m m
      (cellMain m b (v b) - cellMain m a (v a) - M * cellRate m (v a) (v b) * (b - a)) := by
  let w := fun t ↦ m * t + d
  have hw (t : ℝ) : HasDerivAt w m t := by
    simpa only [mul_one] using ((hasDerivAt_id' t).const_mul m).add_const d
  have hm := (abs_nonneg _).trans (hM a ⟨le_rfl, hab⟩)
  have hi :=
    intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := b) (C :=
      M * cellRate m (w a) (w b)) (f := fun t ↦ integratedPsiError c t * (-m - (2 * m - w t) / 2))
      (by
        intro t ht
        rw [Set.uIoc_of_le hab] at ht
        have h : t ∈ Set.Icc a b := ⟨ht.1.le, ht.2⟩
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (hM t h) (affine_rate h m d) (abs_nonneg _) hm)
  rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hab)] at hi
  unfold LogCellLower
  rw [logCellMass_congr hv, hv (Set.left_mem_Icc.mpr hab), hv (Set.right_mem_Icc.mpr hab),
    logCellMass_affine hab c hw]
  dsimp only [w] at hi ⊢
  linarith only [(abs_le.mp hi).1]

/-- The two half-open index sets are consecutive. In particular a prime
power at the shared endpoint is included exactly once. -/
theorem logCellMass_add (v : ℝ → ℝ) {a b d : ℝ} (hab : a ≤ b) (hbd : b ≤ d) :
    logCellMass v a b + logCellMass v b d = logCellMass v a d := by
  exact
    Finset.sum_Ioc_consecutive
      (fun n ↦ 2 * (ArithmeticFunction.vonMangoldt n / Real.sqrt n) * v (Real.log n))
      (Nat.floor_mono (Real.exp_le_exp.mpr hab)) (Nat.floor_mono (Real.exp_le_exp.mpr hbd))

/-- Join two consecutive lower bounds, paying only for the slope jump.
The psi terms at the shared point cancel exactly. The integrated error
at that point is multiplied by twice the difference of the slopes. -/
theorem LogCellLower.join {v : ℝ → ℝ} {a b d c p q r s L R M : ℝ} (hl : LogCellLower v c a b p q L)
    (hr : LogCellLower v c b d r s R) (hab : a ≤ b) (hbd : b ≤ d)
    (hm : |integratedPsiError c b| ≤ M) : LogCellLower v c a d p s (L + R - M * |2 * (r - q)|) := by
  have he : |integratedPsiError c b * (2 * (r - q))| ≤ M * |2 * (r - q)| := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right hm (abs_nonneg _)
  unfold LogCellLower cellCorrection at hl hr ⊢
  rw [← logCellMass_add v hab hbd]
  linarith only [hl, hr, (abs_le.mp he).1]

/-- Remove the two integrated error terms at the outer endpoints.
The psi terms stay signed to allow a sharper certified cutoff comparison. -/
theorem LogCellLower.endpoints {v : ℝ → ℝ} {a b c p q L M : ℝ} (h : LogCellLower v c a b p q L)
    (ha : |integratedPsiError c a| ≤ M) (hb : |integratedPsiError c b| ≤ M) :
    L - M * (|2 * p - v a| + |2 * q - v b|) + 2 * shiftedPsiError c b * v b -
        2 * shiftedPsiError c a * v a ≤
      logCellMass v a b := by
  have bound {t : ℝ} (ht : |integratedPsiError c t| ≤ M) (x : ℝ) :
    |integratedPsiError c t * x| ≤ M * |x| := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right ht (abs_nonneg _)
  unfold LogCellLower cellCorrection at h
  linarith only [h, (abs_le.mp (bound ha (2 * p - v a))).1, (abs_le.mp (bound hb (2 * q - v b))).2]

end PseudoPrime.PrimeTestBounds.MillerRabin
