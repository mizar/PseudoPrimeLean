/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSieveFourier

/-! # Successive primitives of a sieve frequency -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- The k-th primitive of the character divided by q. The variable
y is the common height of the block, before division by the modulus. -/
@[expose]
noncomputable def modePrimitive (k q : ℕ) (n : ℤ) (y : ℝ) : ℂ :=
  ((q : ℂ) / (2 * Real.pi * Complex.I * n)) ^ k / q * sievePhase n (y / q)

/-- For a nonzero frequency and positive modulus, differentiating
with respect to height removes one factor q/(2πin). -/
theorem mode_primitive_deriv (k : ℕ) {q : ℕ} (hq : 0 < q) {n : ℤ} (hn : n ≠ 0) (y : ℝ) :
    HasDerivAt (modePrimitive (k + 1) q n) (modePrimitive k q n y) y := by
  let c := 2 * (Real.pi : ℂ) * Complex.I * n
  have hc : c ≠ 0 :=
    mul_ne_zero
      (mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'))
        Complex.I_ne_zero)
      (Int.cast_ne_zero.mpr hn)
  have hp : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  have ht := (((hasDerivAt_id' y).div_const (q : ℝ)).ofReal_comp.const_mul c).cexp
  have he := ht.const_mul (((q : ℂ) / c) ^ (k + 1) / q)
  rw [Complex.ofReal_div 1, Complex.ofReal_one, Complex.ofReal_natCast, mul_one_div, pow_succ,
    mul_div_right_comm, mul_comm (Complex.exp _), ← mul_assoc, mul_assoc _ (_ / c),
    div_mul_div_cancel₀ hc, div_self hp, mul_one] at he
  rw [← mul_div_right_comm, ← pow_succ] at he
  exact he

/-- The original cubic term at one endpoint is the negative third
primitive divided by the square of the smoothing width. -/
private theorem cubic_primitive {q : ℕ} (hq : 0 < q) (n : ℤ) (y B : ℝ) :
    cubicMode (y / q) n / (↑(B / q : ℝ) : ℂ) ^ 2 = -modePrimitive 3 q n y / (B : ℂ) ^ 2 := by
  have hp : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  rw [cubicMode, modePrimitive, Complex.ofReal_div B, Complex.ofReal_natCast, div_pow,
    div_div_eq_mul_div, div_pow, pow_succ (q : ℂ) 2, div_right_comm (_ * (q : ℂ)),
    mul_div_cancel_right₀ _ hp]
  simp only [div_eq_mul_inv, inv_neg]
  ring

/-- The unscaled second forward difference with step B, used for
the two independent shifts at both endpoints. -/
@[expose]
noncomputable def modeDifference (B : ℝ) (f : ℝ → ℂ) (y : ℝ) : ℂ :=
  f (y + 2 * B) - 2 * f (y + B) + f y

/-- A smoothed endpoint is the negative second difference of the
third primitive scaled by the inverse square of the width. -/
theorem shift_mode_primitive {q : ℕ} (hq : 0 < q) (n : ℤ) (y B : ℝ) :
    shiftMode (y / q) (B / q) n = -modeDifference B (modePrimitive 3 q n) y / (B : ℂ) ^ 2 := by
  rw [shiftMode, ← mul_div_assoc, ← add_div, ← add_div, add_div (_ - _), sub_div, mul_div_assoc,
    cubic_primitive hq, cubic_primitive hq, cubic_primitive hq, modeDifference]
  ring

/-- The two endpoints of a single nonconstant mode use the same
third primitive, with the upper endpoint taken first. -/
theorem remainder_mode_primitive {q : ℕ} (hq : 0 < q) (n : ℤ) (a b B : ℝ) :
    remainderMode a b B q n =
      (modeDifference B (modePrimitive 3 q n) b -
          modeDifference B (modePrimitive 3 q n) (a - 2 * B)) /
        (B : ℂ) ^ 2 := by
  rw [remainderMode, shift_mode_primitive hq, shift_mode_primitive hq, ← sub_div, neg_sub_neg]

/-- Finite linear combinations of the primitives have the same
derivative relation. The weights may carry both Selberg factors. -/
theorem mode_sum_deriv {ι : Type*} {s : Finset ι} (w : ι → ℂ) (q : ι → ℕ) (n : ι → ℤ)
    (hq : ∀ i ∈ s, 0 < q i) (hn : ∀ i ∈ s, n i ≠ 0) (k : ℕ) (y : ℝ) :
    HasDerivAt (fun t ↦ ∑ i ∈ s, w i * modePrimitive (k + 1) (q i) (n i) t)
      (∑ i ∈ s, w i * modePrimitive k (q i) (n i) y) y := by
  exact HasDerivAt.fun_sum fun i hi ↦ (mode_primitive_deriv k (hq i hi) (hn i hi) y).const_mul (w i)

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
