/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedDualData
public import PseudoPrime.Analysis.RoundedPhasePowers
public import PseudoPrime.Analysis.ComputedPhaseCell
public import PseudoPrime.Analysis.QuarticBernsteinBound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases

/-! # Numerical inputs for the Appendix B Taylor cells -/

public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The cosine contribution to derivative row `r` at frequency index `k`,
before multiplying by the phase. The minus sign places it in the gap. -/
noncomputable def refinedDualRow (r k : ℕ) : ℝ :=
  -refinedDualCosCoeff k * ((k : ℝ) * (3 / 100)) ^ r

/-- The exact cosine contribution to a Taylor derivative of the gap at
center `c`. Multiplication by `I^r` changes the projection according to
the order of differentiation. -/
noncomputable def refinedDualCosDerivative (c : ℝ) (r : ℕ) : ℝ :=
  let z := Complex.exp (((3 / 100 : ℝ) * c : ℝ) * Complex.I)
  ∑ k ∈ Finset.range 241, refinedDualRow r k * (Complex.I ^ r * z ^ k).re

/-- If the fixed-point center and the scaled row weights have their certified
errors, the projected weighted sum approximates the analytic derivative.
The budget uses the number of terms and the sum of absolute rounded weights. -/
theorem refined_dual_row_error {G : ℤ} {c : ℝ} (hG : 0 < G) (hN : 8 * (240 : ℝ) ≤ G) (v : ℤ × ℤ)
    (hV :
      ‖Complex.exp (((3 / 100 : ℝ) * c : ℝ) * Complex.I) - Analysis.integerComplexPoint G v.1 v.2‖ ≤
        2 / (G : ℝ))
    (r : ℕ) (weights : ℕ → ℤ)
    (hW : ∀ k ≤ 240, |refinedDualRow r k - (weights k : ℝ) / G| ≤ 1 / (G : ℝ)) :
    let w := fun k ↦
      Analysis.integerComplexPoint G (Analysis.roundedPhasePowers G v k).1
        (Analysis.roundedPhasePowers G v k).2
    |refinedDualCosDerivative c r -
          ∑ k ∈ Finset.range 241, ((weights k : ℝ) / G) * (Complex.I ^ r * w k).re| ≤
      241 * (1 / (G : ℝ)) + (∑ k ∈ Finset.range 241, |(weights k : ℝ) / G|) * (1920 / (G : ℝ)) := by
  have hI : ‖Complex.I ^ r‖ = 1 := by rw [Complex.norm_pow, Complex.norm_I, one_pow]
  have hb :=
    Analysis.rounded_phase_sum_error hG (Complex.norm_exp_ofReal_mul_I _) hI v hV (N := 240) hN
      (refinedDualRow r) (fun k ↦ (weights k : ℝ) / G) hW
  norm_num only [Nat.cast_ofNat, Nat.reduceAdd] at hb
  simpa only [refinedDualCosDerivative, show (8 : ℝ) * 240 = 1920 by norm_num only] using hb

/-- Project a scaled integer phase onto derivative row zero through four.
Each valid row chooses one coordinate with its appropriate sign. -/
@[expose]
def refinedDualProjection : ℕ → ℤ × ℤ → ℤ
  | 1, v => -v.2
  | 2, v => -v.1
  | 3, v => v.2
  | _, v => v.1

private theorem refined_dual_projection_cast (G : ℤ) (v : ℤ × ℤ) {r : ℕ} (hr : r < 5) :
    (Complex.I ^ r * Analysis.integerComplexPoint G v.1 v.2).re =
      (refinedDualProjection r v : ℝ) / G := by
  have h3 : Complex.I ^ 3 = -Complex.I := by rw [pow_succ, Complex.I_sq, neg_one_mul]
  have h4 : Complex.I ^ 4 = 1 := by rw [pow_succ, h3, neg_mul, ← pow_two, Complex.I_sq, neg_neg]
  interval_cases r <;>
    simp only [pow_zero, pow_one, Complex.I_sq, h3, h4, one_mul, neg_mul, Complex.neg_re,
      Complex.mul_re Complex.I, Complex.I_re, Complex.I_im, zero_mul, zero_sub,
      refinedDualProjection, Analysis.integerComplexPoint, Int.cast_neg, neg_div, neg_neg]

private theorem refined_dual_dot_cast (G : ℤ) (v : ℤ × ℤ) (weights : ℕ → ℤ) {r : ℕ} (hr : r < 5) :
    let w := fun k ↦
      Analysis.integerComplexPoint G (Analysis.roundedPhasePowers G v k).1
        (Analysis.roundedPhasePowers G v k).2
    (∑ k ∈ Finset.range 241, ((weights k : ℝ) / G) * (Complex.I ^ r * w k).re) =
      ((Analysis.roundedPhaseDot G v weights (refinedDualProjection r) 241).2 : ℝ) / (G * G) := by
  simp only [Analysis.rounded_phase_dot_eq, Int.cast_sum, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro k _
  rw [refined_dual_projection_cast G _ hr, div_mul_div_comm, Int.cast_mul]

/-- The integer dot product at scale `G²` approximates the analytic
cosine derivative. This version uses the executable one-pass sum and
the rounded weights from the numerical certificate. -/
theorem refined_dual_int_row_error {G : ℤ} {c : ℝ} (hG : 0 < G) (hN : 8 * (240 : ℝ) ≤ G) (v : ℤ × ℤ)
    (hV :
      ‖Complex.exp (((3 / 100 : ℝ) * c : ℝ) * Complex.I) - Analysis.integerComplexPoint G v.1 v.2‖ ≤
        2 / (G : ℝ))
    {r : ℕ} (hr : r < 5) (weights : ℕ → ℤ)
    (hW : ∀ k ≤ 240, |refinedDualRow r k - (weights k : ℝ) / G| ≤ 1 / (G : ℝ)) :
    |refinedDualCosDerivative c r -
          ((Analysis.roundedPhaseDot G v weights (refinedDualProjection r) 241).2 : ℝ) / (G * G)| ≤
      241 * (1 / (G : ℝ)) + (∑ k ∈ Finset.range 241, |(weights k : ℝ) / G|) * (1920 / (G : ℝ)) := by
  have hb := refined_dual_row_error hG hN v hV r weights hW
  simpa only [refined_dual_dot_cast G v weights hr] using hb

private theorem dual_phase_power (c : ℝ) (k : ℕ) :
    Complex.exp (((3 / 100 : ℝ) * c : ℝ) * Complex.I) ^ k =
      Complex.exp ((((k : ℝ) * (3 / 100) * c : ℝ) : ℂ) * Complex.I) := by
  rw [← Complex.exp_natCast_mul]
  congr 1
  simp only [Complex.ofReal_mul, Complex.ofReal_natCast]
  ring

private theorem dual_cos_derivatives (d f c x : ℝ) (z : ℂ) (hre : z.re = Real.cos (f * c))
    (him : z.im = Real.sin (f * c)) :
    -d * Analysis.cosTaylorFour (f * c) (f * x) =
      -d * (Complex.I ^ 0 * z).re + (-d * f * (Complex.I ^ 1 * z).re) * x +
        (-d * f ^ 2 * (Complex.I ^ 2 * z).re) * (x ^ 2 / 2) +
        (-d * f ^ 3 * (Complex.I ^ 3 * z).re) * (x ^ 3 / 6) +
        (-d * f ^ 4 * (Complex.I ^ 4 * z).re) * (x ^ 4 / 24) := by
  have h3 : Complex.I ^ 3 = -Complex.I := by rw [pow_succ, Complex.I_sq, neg_one_mul]
  have h4 : Complex.I ^ 4 = 1 := by rw [pow_succ, h3, neg_mul, ← pow_two, Complex.I_sq, neg_neg]
  simp only [pow_zero, pow_one, Complex.I_sq, h3, h4, one_mul, neg_mul, Complex.neg_re,
    Complex.mul_re Complex.I, Complex.I_re, Complex.I_im, zero_mul, zero_sub, hre, him,
    Analysis.cosTaylorFour]
  ring

/-- The exact cosine Taylor sum equals the polynomial obtained by combining
the five derivative rows. This identifies the analytic polynomial tested
by the numerical certificate on each leaf. -/
theorem refined_dual_cos_taylor_rows (c x : ℝ) :
    -(∑ k ∈ Finset.range 241,
          refinedDualCosCoeff k *
            Analysis.cosTaylorFour ((k : ℝ) * (3 / 100) * c) ((k : ℝ) * (3 / 100) * x)) =
      refinedDualCosDerivative c 0 + refinedDualCosDerivative c 1 * x +
        refinedDualCosDerivative c 2 * (x ^ 2 / 2) +
        refinedDualCosDerivative c 3 * (x ^ 3 / 6) +
        refinedDualCosDerivative c 4 * (x ^ 4 / 24) := by
  rw [← Finset.sum_neg_distrib]
  simp only [refinedDualCosDerivative, Finset.sum_mul, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  rw [dual_phase_power]
  simpa only [refinedDualRow, pow_zero, pow_one, mul_one, neg_mul] using
    dual_cos_derivatives (refinedDualCosCoeff k) ((k : ℝ) * (3 / 100)) c x _
      (Complex.exp_ofReal_mul_I_re _) (Complex.exp_ofReal_mul_I_im _)

/-- The exact derivative of the quadratic part of the gap at center `c`.
It is zero from order three onward. -/
noncomputable def refinedDualQuadratic (c : ℝ) : ℕ → ℝ
  | 0 => (320717 / 250000 : ℝ) ^ 2 * (1 + c ^ 2)
  | 1 => 2 * (320717 / 250000 : ℝ) ^ 2 * c
  | 2 => 2 * (320717 / 250000 : ℝ) ^ 2
  | _ => 0

private theorem taylor_error_term {a e x r f : ℝ} {k : ℕ} (he : |a| ≤ e) (hr : |x| ≤ r)
    (hf : 0 ≤ f) : -(e * (r ^ k / f)) ≤ a * (x ^ k / f) := by
  have hp : |x ^ k / f| ≤ r ^ k / f := by
    rw [abs_div, abs_pow, abs_of_nonneg hf]
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hr _) hf
  have hm := mul_le_mul he hp (abs_nonneg _) ((abs_nonneg _).trans he)
  rw [← abs_mul] at hm
  exact (neg_le_neg hm).trans (neg_abs_le _)

private noncomputable def dualTaylorPolynomial (d : ℕ → ℝ) (x : ℝ) : ℝ :=
  d 0 + d 1 * (x ^ 1 / 1) + d 2 * (x ^ 2 / 2) + d 3 * (x ^ 3 / 6) + d 4 * (x ^ 4 / 24)

private theorem dual_cell_of_polynomial {δ M : ℝ} {p : ℚ × ℚ}
    (hM : (∑ k ∈ Finset.range 241, |refinedDualCosCoeff k| * |((k : ℝ) * (3 / 100))| ^ 5) ≤ M)
    (hPoly :
      let c := ((p.1 : ℝ) + (p.2 : ℝ)) / 2
      let r := ((p.2 : ℝ) - (p.1 : ℝ)) / 2
      ∀ x : ℝ,
        |x| ≤ r →
          δ + M * (r ^ 5 / 120) ≤
            dualTaylorPolynomial (fun j ↦ refinedDualQuadratic c j + refinedDualCosDerivative c j)
              x) :
    refinedDualTaylorCell δ p := by
  intro y hy
  let c := ((p.1 : ℝ) + (p.2 : ℝ)) / 2
  let r := ((p.2 : ℝ) - (p.1 : ℝ)) / 2
  let x := y - c
  let a := fun j ↦ refinedDualQuadratic c j + refinedDualCosDerivative c j
  change |x| ≤ r at hy
  have hgap :
    (320717 / 250000 : ℝ) ^ 2 * (1 + y ^ 2) -
        (∑ k ∈ Finset.range 241,
          refinedDualCosCoeff k *
            Analysis.cosTaylorFour (((k : ℝ) * (3 / 100)) * c) (((k : ℝ) * (3 / 100)) * x)) =
      dualTaylorPolynomial a x := by
    rw [sub_eq_add_neg, refined_dual_cos_taylor_rows, dualTaylorPolynomial]
    simp only [a, refinedDualQuadratic, pow_one, div_one, zero_add]
    dsimp only [x]
    ring
  have hrem :=
    mul_le_mul_of_nonneg_right hM
      (div_nonneg (pow_nonneg ((abs_nonneg _).trans hy) 5)
        (show (0 : ℝ) ≤ 120 from by norm_num only))
  change
    δ +
        (∑ k ∈ Finset.range 241,
          |refinedDualCosCoeff k| * (|((k : ℝ) * (3 / 100))| ^ 5 * r ^ 5 / 120)) ≤
      _
  simp only [mul_div_assoc, ← mul_assoc, ← Finset.sum_mul]
  rw [hgap]
  exact (add_le_add le_rfl hrem).trans (hPoly x hy)

/-- Subtract the five derivative error allowances and the fifth remainder
from the Bernstein lower bound of the approximate Taylor polynomial. -/
@[expose]
def refinedDualBernsteinLower {R : Type*} [Field R] [LinearOrder R] (d E : ℕ → R) (M r : R) : R :=
  Analysis.quarticBernsteinLower (d 0) (d 1 * r) (d 2 * (r ^ 2 / 2)) (d 3 * (r ^ 3 / 6))
      (d 4 * (r ^ 4 / 24)) -
    (E 0 + E 1 * r + E 2 * (r ^ 2 / 2) + E 3 * (r ^ 3 / 6) + E 4 * (r ^ 4 / 24)) -
    M * (r ^ 5 / 120)

private theorem dual_poly_bernstein (d : ℕ → ℝ) {x r : ℝ} (hr : 0 < r) (hx : |x| ≤ r) :
    Analysis.quarticBernsteinLower (d 0) (d 1 * r) (d 2 * (r ^ 2 / 2)) (d 3 * (r ^ 3 / 6))
        (d 4 * (r ^ 4 / 24)) ≤
      dualTaylorPolynomial d x := by
  have hq : |x / r| ≤ 1 := by
    rw [abs_div, abs_of_pos hr, div_le_iff₀ hr, one_mul]
    exact hx
  refine (Analysis.quartic_bernstein_lower hq _ _ _ _ _).trans_eq ?_
  have he : r * (x / r) = x := by rw [mul_comm, div_mul_cancel₀ _ hr.ne']
  calc
    _ = dualTaylorPolynomial d (r * (x / r)) := by
      rw [dualTaylorPolynomial]; ring
    _ = _ := by rw [he]

private theorem dual_poly_error {a d E : ℕ → ℝ} {x r : ℝ} (hx : |x| ≤ r)
    (hE : ∀ j < 5, |a j - d j| ≤ E j) :
    dualTaylorPolynomial d x -
        (E 0 + E 1 * r + E 2 * (r ^ 2 / 2) + E 3 * (r ^ 3 / 6) + E 4 * (r ^ 4 / 24)) ≤
      dualTaylorPolynomial a x := by
  have lower (k : ℕ) (hk : k < 5) (f : ℝ) (hf : 0 ≤ f) :
    -(E k * (r ^ k / f)) ≤ (a k - d k) * (x ^ k / f) := taylor_error_term (hE k hk) hx hf
  have h0 := (abs_le.mp (hE 0 (by decide))).1
  have h1 := lower 1 (by decide) 1 zero_le_one
  have h2 := lower 2 (by decide) 2 (by norm_num only)
  have h3 := lower 3 (by decide) 6 (by norm_num only)
  have h4 := lower 4 (by decide) 24 (by norm_num only)
  simp only [dualTaylorPolynomial, pow_one, div_one]
  simp only [sub_mul, pow_one, div_one] at h1 h2 h3 h4
  linarith only [h0, h1, h2, h3, h4]

/-- If the rational cell has positive radius, a successful Bernstein
comparison certifies the same Taylor condition as the absolute sum. -/
theorem refined_dual_cell_of_bernstein {δ M : ℝ} {p : ℚ × ℚ} (d E : ℕ → ℝ)
    (hr : (p.1 : ℝ) < (p.2 : ℝ))
    (hM : (∑ k ∈ Finset.range 241, |refinedDualCosCoeff k| * |((k : ℝ) * (3 / 100))| ^ 5) ≤ M)
    (hE :
      ∀ j < 5,
        let c := ((p.1 : ℝ) + (p.2 : ℝ)) / 2
        |refinedDualQuadratic c j + refinedDualCosDerivative c j - d j| ≤ E j)
    (hCheck : δ ≤ refinedDualBernsteinLower d E M (((p.2 : ℝ) - (p.1 : ℝ)) / 2)) :
    refinedDualTaylorCell δ p := by
  apply dual_cell_of_polynomial hM
  dsimp only
  intro x hx
  let r := ((p.2 : ℝ) - (p.1 : ℝ)) / 2
  have hp : 0 < r := div_pos (sub_pos.mpr hr) (by norm_num only)
  change |x| ≤ r at hx
  have hb := dual_poly_bernstein d hp hx
  have he := dual_poly_error hx hE
  change δ ≤ refinedDualBernsteinLower d E M r at hCheck
  rw [refinedDualBernsteinLower] at hCheck
  change δ + M * (r ^ 5 / 120) ≤ _
  linarith only [hb, he, hCheck]

/-- Add the exact quadratic derivative to the scaled integer approximation
of the cosine derivative row. The cell comparison uses these five values. -/
@[expose]
noncomputable def refinedDualComputedRow (G : ℤ) (c : ℝ) (v : ℤ × ℤ) (weights : ℕ → ℕ → ℤ) (j : ℕ) :
    ℝ :=
  refinedDualQuadratic c j +
    ((Analysis.roundedPhaseDot G v (weights j) (refinedDualProjection j) 241).2 : ℝ) / (G * G)

/-- Bound the row error by the sum of coefficient quantization errors
and the propagation error of the scaled integer phase. -/
@[expose]
noncomputable def refinedDualRowBudget (G : ℤ) (weights : ℕ → ℤ) : ℝ :=
  241 * (1 / (G : ℝ)) + (∑ k ∈ Finset.range 241, |(weights k : ℝ) / G|) * (1920 / (G : ℝ))

/-- Compute the exact rational derivative of the quadratic part of the gap
at a rational center. Derivative orders above two return zero. -/
@[expose]
def refinedDualRatQuadratic (c : ℚ) : ℕ → ℚ
  | 0 => (320717 / 250000 : ℚ) ^ 2 * (1 + c ^ 2)
  | 1 => 2 * (320717 / 250000 : ℚ) ^ 2 * c
  | 2 => 2 * (320717 / 250000 : ℚ) ^ 2
  | _ => 0

private theorem refined_dual_quad_cast (c : ℚ) (j : ℕ) :
    ((refinedDualRatQuadratic c j : ℚ) : ℝ) = refinedDualQuadratic c j := by
  match j with
  | 0 | 1 | 2 | j + 3 =>
    simp only [refinedDualRatQuadratic, refinedDualQuadratic, Rat.cast_mul, Rat.cast_div,
      Rat.cast_ofNat, Rat.cast_pow, Rat.cast_add, Rat.cast_one, Rat.cast_zero]

/-- Compute one approximate derivative at a rational center from the
integer dot product and the exact quadratic contribution. -/
@[expose]
def refinedDualRatRow (G : ℤ) (c : ℚ) (v : ℤ × ℤ) (weights : ℕ → ℕ → ℤ) (j : ℕ) : ℚ :=
  refinedDualRatQuadratic c j +
    ((Analysis.roundedPhaseDot G v (weights j) (refinedDualProjection j) 241).2 : ℚ) / (G * G)

private theorem refined_dual_rat_row_cast (G : ℤ) (c : ℚ) (v : ℤ × ℤ) (weights : ℕ → ℕ → ℤ)
    (j : ℕ) :
    ((refinedDualRatRow G c v weights j : ℚ) : ℝ) = refinedDualComputedRow G c v weights j := by
  simp only [refinedDualRatRow, refinedDualComputedRow, Rat.cast_add, Rat.cast_div,
    Rat.cast_intCast, Rat.cast_mul, refined_dual_quad_cast]

/-- Compute the rational row error allowance from a shared absolute
weight total. The two terms cover quantization and phase propagation. -/
@[expose]
def refinedDualBudgetFromTotal (G total : ℤ) : ℚ :=
  241 * (1 / (G : ℚ)) + (total : ℚ) / |(G : ℚ)| * (1920 / (G : ℚ))

/-- Compute the error allowance by summing the absolute weights of a row. -/
@[expose]
def refinedDualRatBudget (G : ℤ) (weights : ℕ → ℤ) : ℚ :=
  refinedDualBudgetFromTotal G (∑ k ∈ Finset.range 241, |weights k|)

private theorem refined_dual_rat_budget_cast (G : ℤ) (weights : ℕ → ℤ) :
    ((refinedDualRatBudget G weights : ℚ) : ℝ) = refinedDualRowBudget G weights := by
  simp only [refinedDualRatBudget, refinedDualBudgetFromTotal, refinedDualRowBudget, Rat.cast_add,
    Rat.cast_mul, Rat.cast_div, Rat.cast_ofNat, Rat.cast_one, Rat.cast_intCast, Rat.cast_abs,
    Rat.cast_sum, Int.cast_sum, Int.cast_abs, abs_div]
  rw [Finset.sum_div]

private theorem refined_dual_bernstein_cast (d E : ℕ → ℚ) (M r : ℚ) :
    ((refinedDualBernsteinLower d E M r : ℚ) : ℝ) =
      refinedDualBernsteinLower (fun j ↦ (d j : ℝ)) (fun j ↦ (E j : ℝ)) M r := by
  simp only [refinedDualBernsteinLower, Analysis.quartic_bernstein_lower_cast, Rat.cast_add,
    Rat.cast_sub, Rat.cast_mul, Rat.cast_div, Rat.cast_pow, Rat.cast_ofNat]

/-- Check the rational Bernstein lower bound using the rounded phase,
integer coefficients and their shared row totals. -/
@[expose]
def refinedDualCellCheckWithTotals (G : ℤ) (v : ℤ × ℤ) (weights : ℕ → ℕ → ℤ) (totals : ℕ → ℤ)
    (M δ : ℚ) (p : ℚ × ℚ) : Bool :=
  let c := (p.1 + p.2) / 2
  let r := (p.2 - p.1) / 2
  decide
    (p.1 < p.2 ∧
      δ ≤
        refinedDualBernsteinLower (refinedDualRatRow G c v weights)
          (fun j ↦ refinedDualBudgetFromTotal G (totals j)) M r)

/-- Check the rational Bernstein lower bound using rounded phase and
integer coefficient rows. The row totals are computed from the weights. -/
@[expose]
def refinedDualCellCheck (G : ℤ) (v : ℤ × ℤ) (weights : ℕ → ℕ → ℤ) (M δ : ℚ) (p : ℚ × ℚ) : Bool :=
  refinedDualCellCheckWithTotals G v weights (fun j ↦ ∑ k ∈ Finset.range 241, |weights j k|) M δ p

/-- The cached check agrees with the original check once the five row
totals have been verified. -/
theorem refined_dual_cell_check_with_totals_eq (G : ℤ) (v : ℤ × ℤ) (weights : ℕ → ℕ → ℤ)
    (totals : ℕ → ℤ) (M δ : ℚ) (p : ℚ × ℚ)
    (ht : ∀ j < 5, (∑ k ∈ Finset.range 241, |weights j k|) = totals j) :
    refinedDualCellCheckWithTotals G v weights totals M δ p =
      refinedDualCellCheck G v weights M δ p := by
  apply Bool.eq_iff_iff.mpr
  simp only [refinedDualCellCheck, refinedDualCellCheckWithTotals, decide_eq_true_iff,
    refinedDualBernsteinLower, ht 0 (by decide), ht 1 (by decide), ht 2 (by decide),
    ht 3 (by decide), ht 4 (by decide)]
  exact decide_eq_true_iff

/-- A successful rational check proves the analytic Taylor cell once the
starting phase, coefficient quantization, and fifth moment are enclosed. -/
theorem refined_dual_cell_check_sound {δ M : ℚ} {p : ℚ × ℚ} {G : ℤ} (hG : 0 < G)
    (hN : 8 * (240 : ℝ) ≤ G) (v : ℤ × ℤ) (weights : ℕ → ℕ → ℤ)
    (hV :
      let c := ((p.1 : ℝ) + (p.2 : ℝ)) / 2
      ‖Complex.exp (((3 / 100 : ℝ) * c : ℝ) * Complex.I) - Analysis.integerComplexPoint G v.1 v.2‖ ≤
        2 / (G : ℝ))
    (hW : ∀ j < 5, ∀ k ≤ 240, |refinedDualRow j k - (weights j k : ℝ) / G| ≤ 1 / (G : ℝ))
    (hM : (∑ k ∈ Finset.range 241, |refinedDualCosCoeff k| * |((k : ℝ) * (3 / 100))| ^ 5) ≤ (M : ℝ))
    (hCheck : refinedDualCellCheck G v weights M δ p = true) : refinedDualTaylorCell δ p := by
  let d := refinedDualRatRow G ((p.1 + p.2) / 2) v weights
  let E := fun j ↦ refinedDualRatBudget G (weights j)
  let r := (p.2 - p.1) / 2
  have hrat : p.1 < p.2 ∧ δ ≤ refinedDualBernsteinLower d E M r := of_decide_eq_true hCheck
  obtain ⟨hr, hb⟩ := hrat
  let dReal := refinedDualComputedRow G (((p.1 : ℝ) + (p.2 : ℝ)) / 2) v weights
  let EReal := fun j ↦ refinedDualRowBudget G (weights j)
  apply refined_dual_cell_of_bernstein dReal EReal ((Rat.cast_lt (K := ℝ)).mpr hr) hM
  · intro j hj
    simpa only [dReal, EReal, refinedDualComputedRow, refinedDualRowBudget,
      add_sub_add_left_eq_sub] using refined_dual_int_row_error hG hN v hV hj (weights j) (hW j hj)
  · simpa only [d, E, r, dReal, EReal, refined_dual_bernstein_cast, refined_dual_rat_row_cast,
      refined_dual_rat_budget_cast, Rat.cast_add, Rat.cast_sub, Rat.cast_div, Rat.cast_ofNat] using
      (Rat.cast_le (K := ℝ)).mpr hb

/-- The scale used for interval arithmetic on the starting phase. It gives
the small-angle Taylor error an allowance of one integer tick. -/
@[expose]
def refinedDualPhasePrecision : ℤ :=
  2 ^ 120

/-- Compute a rectangle around the phase at a rational angle. Four
successive doublings lift the Taylor enclosure from one sixteenth of it. -/
@[expose]
def refinedDualPhaseInterval (q : ℚ) : Analysis.IntegerInterval × Analysis.IntegerInterval :=
  Analysis.computedPhaseDouble refinedDualPhasePrecision (q / 16) 4

private theorem refined_dual_phase_interval_contains {q : ℚ} (hq : |q| ≤ 4) :
    Analysis.complexIntervalContains (refinedDualPhaseInterval q).1 (refinedDualPhaseInterval q).2
      refinedDualPhasePrecision (Complex.exp (((q : ℝ) : ℂ) * Complex.I)) := by
  have hq' : |(q : ℝ)| ≤ 4 := by exact_mod_cast hq
  have hd : |((q / 16 : ℚ) : ℝ)| ≤ 1 / 4 := by
    rw [Rat.cast_div, Rat.cast_ofNat, abs_div, abs_of_nonneg (by norm_num only : (0 : ℝ) ≤ 16)]
    exact (div_le_iff₀ (by norm_num only : (0 : ℝ) < 16)).mpr (hq'.trans (by norm_num only))
  have h :=
    Analysis.computed_phase_double_contains (G := refinedDualPhasePrecision) (by decide) hd
      (by norm_num only [refinedDualPhasePrecision, Int.cast_pow, Int.cast_ofNat]) 4
  have he : (2 : ℝ) ^ 4 * ((q / 16 : ℚ) : ℝ) = (q : ℝ) := by
    simp only [Rat.cast_div, Rat.cast_ofNat]
    ring
  simpa only [refinedDualPhaseInterval, he] using h

/-- The final scale used for the manuscript's integer phase and row data. -/
@[expose]
def refinedDualWorkingScale : ℤ :=
  2 ^ 80

/-- Round the midpoint of each component enclosure onto the working
grid. The resulting pair is a candidate for the phase check. -/
@[expose]
def refinedDualPhaseCandidate (p : ℚ × ℚ) : ℤ × ℤ :=
  let Z := refinedDualPhaseInterval ((3 / 100) * ((p.1 + p.2) / 2))
  let ratio : ℤ := 2 ^ 40
  let nearest := fun (I : Analysis.IntegerInterval) ↦ (I.lower + I.upper + ratio) / (2 * ratio)
  (nearest Z.1, nearest Z.2)

/-- Verify a proposed rounded phase at the cell midpoint. The bounds
allow one unit in each component at the manuscript's working scale. -/
@[expose]
def refinedDualPhaseCheck (p : ℚ × ℚ) (v : ℤ × ℤ) : Bool :=
  let q := (3 / 100) * ((p.1 + p.2) / 2)
  let Z := refinedDualPhaseInterval q
  let ratio : ℤ := 2 ^ 40
  decide
    (|q| ≤ 4 ∧
      (v.1 - 1) * ratio ≤ Z.1.lower ∧
      Z.1.upper ≤ (v.1 + 1) * ratio ∧ (v.2 - 1) * ratio ≤ Z.2.lower ∧ Z.2.upper ≤ (v.2 + 1) * ratio)

/-- A successful phase check gives the norm enclosure required by the
integer cell checker. The two one-unit component errors are added. -/
theorem refined_dual_phase_check_sound {p : ℚ × ℚ} {v : ℤ × ℤ}
    (hv : refinedDualPhaseCheck p v = true) :
    let c := ((p.1 : ℝ) + (p.2 : ℝ)) / 2
    ‖Complex.exp (((3 / 100 : ℝ) * c : ℝ) * Complex.I) -
          Analysis.integerComplexPoint refinedDualWorkingScale v.1 v.2‖ ≤
      2 / (refinedDualWorkingScale : ℝ) := by
  let q : ℚ := (3 / 100) * ((p.1 + p.2) / 2)
  let Z := refinedDualPhaseInterval q
  let D : ℤ := 2 ^ 40
  have hc :
    |q| ≤ 4 ∧
      (v.1 - 1) * D ≤ Z.1.lower ∧
      Z.1.upper ≤ (v.1 + 1) * D ∧ (v.2 - 1) * D ≤ Z.2.lower ∧ Z.2.upper ≤ (v.2 + 1) * D :=
    of_decide_eq_true hv
  obtain ⟨hq, hl, hu, hl', hu'⟩ := hc
  have h :=
    Analysis.complex_interval_error_to_point (G := refinedDualPhasePrecision) (a := v.1 * D) (b :=
      v.2 * D) (r := D) (s := D) (by decide) (refined_dual_phase_interval_contains hq)
      ⟨by simpa only [sub_mul, one_mul] using hl, by simpa only [add_mul, one_mul] using hu⟩
      ⟨by simpa only [sub_mul, one_mul] using hl', by simpa only [add_mul, one_mul] using hu'⟩
  have hP : refinedDualPhasePrecision = refinedDualWorkingScale * D := by decide
  have hD : (D : ℝ) ≠ 0 := by
    norm_num only [D, Int.cast_pow, Int.cast_ofNat, ne_eq, pow_eq_zero_iff]
  rw [hP] at h
  simpa only [q, Rat.cast_mul, Rat.cast_div, Rat.cast_add, Rat.cast_ofNat, Int.cast_mul,
    Int.cast_add, Analysis.integerComplexPoint, ← two_mul (D : ℝ), mul_div_mul_right _ _ hD] using h

end PseudoPrime.PrimeTestBounds.MillerRabin
