/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.Analysis.IntegerIntervalComputed
public import PseudoPrime.PrimeTestBounds.MillerRabin.GaussianDirectMiddleResidual
import PseudoPrime.Analysis.BernsteinIntegral
import Mathlib.Data.List.Forall2
public import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Ring

/-! # Shared rational coefficients for the Gaussian curvature checks -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Compute each translated coefficient from a finite rational source row.
Powers of the common origin are shared by all output coefficients. -/
@[expose]
public def gaussianShiftRatRow (N : ℕ) (o : ℚ) (q : ℕ → ℚ) : Array ℚ :=
  let powers := Array.ofFn (fun j : Fin (N + 1) ↦ o ^ j.val)
  Array.ofFn
    (fun i : Fin (N + 1) ↦
      ∑ j ∈ Finset.range (N + 1), q j * ((Nat.fast_choose j i.val : ℚ) * powers[j - i.val]?.getD 0))

/-- Each entry of the translated rational row agrees with affine composition. -/
public theorem gaussian_shift_rat_coeff (Q : Polynomial ℚ) (N : ℕ) (o : ℚ) (q : ℕ → ℚ)
    (hQ : Q.natDegree ≤ N) (hq : ∀ j ≤ N, q j = Q.coeff j) {i : ℕ} (hi : i ≤ N) :
    (gaussianShiftRatRow N o q)[i]?.getD 0 = (Q.comp (Polynomial.X + Polynomial.C o)).coeff i := by
  have hi' := Nat.lt_succ_of_le hi
  have h := Analysis.rational_affine_coeff Q N hQ o 1 i
  simp only [Polynomial.C_1, one_mul, one_pow] at h
  rw [h]
  simp only [gaussianShiftRatRow, Array.getElem?_ofFn, dite_eq_left hi', Option.getD_some]
  apply Finset.sum_congr rfl
  intro j hj
  have hj' := Finset.mem_range.mp hj
  have hji := (Nat.sub_le j i).trans_lt hj'
  simp only [dite_eq_left hji, Option.getD_some, hq j (Nat.le_of_lt_succ hj')]

/-- Build the integer coefficients of substitution by `a + w * X`.
The powers of both coordinates are computed once for the entire row. -/
@[expose]
public def gaussianAffineIntRow (N : ℕ) (a w : ℤ) (q : ℕ → ℤ) : Array ℤ :=
  let ap := Array.ofFn (fun j : Fin (N + 1) ↦ a ^ j.val)
  let wp := Array.ofFn (fun j : Fin (N + 1) ↦ w ^ j.val)
  Array.ofFn
    (fun i : Fin (N + 1) ↦
      (wp[i.val]?.getD 0) *
        ∑ j ∈ Finset.range (N + 1), q j * ((Nat.fast_choose j i.val : ℤ) * ap[j - i.val]?.getD 0))

/-- Each entry of an integer affine row equals the corresponding rational
coefficient multiplied by the common denominator of the source row. -/
public theorem gaussian_affine_int_coeff (P : Polynomial ℚ) (N : ℕ) (a w H : ℤ) (q : ℕ → ℤ)
    (hP : P.natDegree ≤ N) (hq : ∀ j ≤ N, (q j : ℚ) = (H : ℚ) * P.coeff j) {i : ℕ} (hi : i ≤ N) :
    ((gaussianAffineIntRow N a w q)[i]?.getD 0 : ℚ) =
      (H : ℚ) * (P.comp (Polynomial.C (w : ℚ) * Polynomial.X + Polynomial.C (a : ℚ))).coeff i := by
  have hi' := Nat.lt_succ_of_le hi
  rw [Analysis.rational_affine_coeff P N hP (a : ℚ) (w : ℚ) i]
  simp only [gaussianAffineIntRow, Array.getElem?_ofFn, dite_eq_left hi', Option.getD_some,
    Int.cast_mul, Int.cast_sum, Int.cast_pow, Finset.mul_sum, Int.cast_natCast]
  apply Finset.sum_congr rfl
  intro j hj
  have hj' := Finset.mem_range.mp hj
  have hji := (Nat.sub_le j i).trans_lt hj'
  simp only [dite_eq_left hji, Option.getD_some, Int.cast_pow, hq j (Nat.le_of_lt_succ hj')]
  ring

/-- Clear the common coordinate denominator before integer affine substitution.
The returned numerators have the additional common factor `d^N`. -/
@[expose]
public def gaussianAffineRatioRow (N : ℕ) (a w d : ℤ) (q : ℕ → ℤ) : Array ℤ :=
  let dp := Array.ofFn (fun j : Fin (N + 1) ↦ d ^ j.val)
  let cleared := Array.ofFn (fun j : Fin (N + 1) ↦ q j.val * dp[N - j.val]?.getD 0)
  gaussianAffineIntRow N a w (fun j ↦ cleared[j]?.getD 0)

/-- Combine the denominator powers of the two local coordinates. -/
private theorem gaussian_affine_ratio_term (a w d : ℚ) (hd : d ≠ 0) {i j N : ℕ} (hij : i ≤ j)
    (hj : j ≤ N) :
    d ^ N * ((w / d) ^ i * (a / d) ^ (j - i)) = d ^ (N - j) * (w ^ i * a ^ (j - i)) := by
  rw [div_pow, div_pow, div_mul_div_comm, ← pow_add, Nat.add_sub_cancel' hij, ← mul_div_assoc,
    show d ^ N = d ^ (N - j) * d ^ j by rw [← pow_add, Nat.sub_add_cancel hj]]
  rw [show
      d ^ (N - j) * d ^ j * (w ^ i * a ^ (j - i)) = (d ^ (N - j) * (w ^ i * a ^ (j - i))) * d ^ j by
      ring]
  exact mul_div_cancel_right₀ _ (pow_ne_zero _ hd)

/-- Row coefficients for a rational affine coordinate agree after multiplying
by the source denominator and the degree power of the coordinate denominator. -/
public theorem gaussian_affine_ratio_coeff (P : Polynomial ℚ) (N : ℕ) (a w d H : ℤ) (q : ℕ → ℤ)
    (hd : d ≠ 0) (hP : P.natDegree ≤ N) (hq : ∀ j ≤ N, (q j : ℚ) = (H : ℚ) * P.coeff j) {i : ℕ}
    (hi : i ≤ N) :
    ((gaussianAffineRatioRow N a w d q)[i]?.getD 0 : ℚ) =
      ((H : ℚ) * (d : ℚ) ^ N) *
        (P.comp (Polynomial.C ((w : ℚ) / d) * Polynomial.X + Polynomial.C ((a : ℚ) / d))).coeff
          i := by
  have hi' := Nat.lt_succ_of_le hi
  rw [Analysis.rational_affine_coeff P N hP ((a : ℚ) / d) ((w : ℚ) / d) i]
  simp only [gaussianAffineRatioRow, gaussianAffineIntRow, Array.getElem?_ofFn, dite_eq_left hi',
    Option.getD_some, Int.cast_mul, Int.cast_sum, Int.cast_pow, Finset.mul_sum, Int.cast_natCast]
  apply Finset.sum_congr rfl
  intro j hj
  have hj' := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  have hji := (Nat.sub_le j i).trans_lt (Nat.lt_succ_of_le hj')
  have hdj := (Nat.sub_le N j).trans_lt (Nat.lt_succ_self N)
  simp only [dite_eq_left (Nat.lt_succ_of_le hj'), dite_eq_left hji, dite_eq_left hdj,
    Option.getD_some, Int.cast_mul, Int.cast_pow, hq j hj']
  by_cases hij : i ≤ j
  · have h := gaussian_affine_ratio_term (a : ℚ) w d (Int.cast_ne_zero.mpr hd) hij hj'
    calc
      _ =
          (↑H * P.coeff j * (Nat.fast_choose j i : ℚ)) *
            ((d : ℚ) ^ (N - j) * ((w : ℚ) ^ i * (a : ℚ) ^ (j - i))) :=
        by ring
      _ = _ := by
        rw [← h]; ring
  · rw [← Nat.choose_eq_fast_choose, Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hij)]
    simp only [Nat.cast_zero, zero_mul, mul_zero]

/-- Compute an upper enclosure for a nonnegative Horner majorant.
Only the upward rounded endpoint is needed for the curvature penalty. -/
@[expose]
public def gaussianAbsHorner (p d : ℤ) (row : List ℤ) : ℤ :=
  row.foldr (fun c acc ↦ c + (Analysis.roundInterval d (acc * p) (acc * p)).upper) 0

/-- Absolute bounds on the coefficients and a nonnegative exact argument
bound the absolute value of the signed Horner evaluation. -/
public theorem gaussian_abs_horner_le {G p d : ℤ} {row : List ℤ} {coeff : List ℝ} {t : ℝ}
    (hG : 0 < G) (hp : 0 ≤ p) (hd : 0 < d) (ht₀ : 0 ≤ t) (ht₁ : t ≤ (p : ℝ) / d)
    (h : List.Forall₂ (fun (c : ℤ) (x : ℝ) ↦ |x| ≤ (c : ℝ) / G) row coeff) :
    |coeff.foldr (fun c acc ↦ c + t * acc) 0| ≤ (gaussianAbsHorner p d row : ℝ) / G := by
  induction h with
  | nil => simp only [List.foldr_nil, gaussianAbsHorner, abs_zero, Int.cast_zero, zero_div, le_refl]
  | @cons c x cs xs hc _ ih =>
    let m := gaussianAbsHorner p d cs
    have hm : (Analysis.IntegerInterval.mk m m).Contains G ((m : ℝ) / G) := ⟨le_rfl, le_rfl⟩
    have hh := (Analysis.IntegerInterval.scaleRatio_contains (p := p) hG hd hm).2
    have hdr : (0 : ℝ) < d := Int.cast_pos.mpr hd
    have hpr : (0 : ℝ) ≤ p := Int.cast_nonneg_iff.mpr hp
    have ht := mul_le_mul ht₁ ih (abs_nonneg _) (div_nonneg hpr hdr.le)
    have hz :
      |t * xs.foldr (fun c acc ↦ c + t * acc) 0| ≤
        (((Analysis.IntegerInterval.mk m m).scaleRatio p d).upper : ℝ) / G := by
      rw [abs_mul, abs_of_nonneg ht₀]
      rw [div_mul_eq_mul_div] at ht
      exact ht.trans hh
    rw [List.foldr_cons]
    refine ((abs_add_le _ _).trans (add_le_add hc hz)).trans ?_
    simp only [gaussianAbsHorner, List.foldr_cons, Int.cast_add, add_div, m,
      Analysis.IntegerInterval.scaleRatio, Analysis.IntegerInterval.scale, ite_eq_left hp,
      mul_comm (p : ℤ), le_refl]

/-- Reconstruct original-coordinate curvature from a polynomial in the
local coordinate. The factors of `w⁻¹` implement the chain rule. -/
@[expose]
public noncomputable def gaussianLocalCurv (Q : Polynomial ℝ) (r w : ℝ) : Polynomial ℝ :=
  Polynomial.C (r ^ 2) * Q - Polynomial.C (2 * r / w) * Q.derivative +
    Polynomial.C (1 / w ^ 2) * Q.derivative.derivative

/-- The coefficient is the sum of the three adjacent contributions used
in the fixed-point curvature row. -/
public theorem gaussian_local_curv_coeff (Q : Polynomial ℝ) (r w : ℝ) (i : ℕ) :
    (gaussianLocalCurv Q r w).coeff i =
      r ^ 2 * Q.coeff i - (2 * r / w) * ((i + 1 : ℕ) : ℝ) * Q.coeff (i + 1) +
        (1 / w ^ 2) * ((i + 1 : ℕ) : ℝ) * ((i + 2 : ℕ) : ℝ) * Q.coeff (i + 2) := by
  simp only [gaussianLocalCurv, Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
    Polynomial.coeff_derivative, Nat.cast_add, Nat.cast_one]
  ring

/-- The derivative of the affine argument is the constant width. -/
private theorem gaussian_affine_deriv (o w : ℝ) :
    (Polynomial.X * Polynomial.C w + Polynomial.C o).derivative = Polynomial.C w := by
  simp only [Polynomial.derivative_add, Polynomial.derivative_mul, Polynomial.derivative_X,
    Polynomial.derivative_C, mul_zero, one_mul, add_zero]

/-- Local curvature after an affine substitution evaluates to the original
decay curvature. The width must be nonzero to undo the chain-rule factors. -/
public theorem gaussian_local_curv_eval (P : Polynomial ℝ) (r o w t : ℝ) (hw : w ≠ 0) :
    (gaussianLocalCurv (P.comp (Polynomial.X * Polynomial.C w + Polynomial.C o)) r w).eval t =
      (gaussianDecayDeriv r (gaussianDecayDeriv r P)).eval (t * w + o) := by
  simp only [gaussianLocalCurv, gaussian_decay_deriv_twice, Polynomial.derivative_comp,
    gaussian_affine_deriv, Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul, zero_add,
    Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X, Polynomial.eval_comp]
  have hc := div_mul_cancel₀ (2 * r) hw
  have hh := div_mul_cancel₀ (1 : ℝ) (pow_ne_zero 2 hw)
  calc
    _ =
        r ^ 2 * P.eval (t * w + o) - ((2 * r / w) * w) * P.derivative.eval (t * w + o) +
          ((1 / w ^ 2) * w ^ 2) * P.derivative.derivative.eval (t * w + o) :=
      by ring
    _ = _ := by
      rw [hc, hh]; ring

/-- Bound the absolute coefficient using the two endpoints of its interval. -/
@[expose]
public def gaussianAbsTick (I : Analysis.IntegerInterval) : ℤ :=
  max (I.lower.natAbs : ℤ) (I.upper.natAbs : ℤ)

/-- An enclosed real value has absolute value bounded by the absolute tick. -/
public theorem gaussian_abs_tick_le {G : ℤ} {I : Analysis.IntegerInterval} {x : ℝ} (hG : 0 < G)
    (hx : I.Contains G x) : |x| ≤ (gaussianAbsTick I : ℝ) / G := by
  have g : (0 : ℝ) < G := Int.cast_pos.mpr hG
  have hl₀ : -I.lower ≤ (I.lower.natAbs : ℤ) := by
    simpa only [Int.natCast_natAbs] using neg_le_abs I.lower
  have hl : -I.lower ≤ gaussianAbsTick I :=
    hl₀.trans (le_max_left (I.lower.natAbs : ℤ) (I.upper.natAbs : ℤ))
  have hu₀ : I.upper ≤ (I.upper.natAbs : ℤ) := by
    simpa only [Int.natCast_natAbs] using le_abs_self I.upper
  have hu : I.upper ≤ gaussianAbsTick I :=
    hu₀.trans (le_max_right (I.lower.natAbs : ℤ) (I.upper.natAbs : ℤ))
  have hcl := (Int.cast_le (R := ℝ)).mpr hl
  rw [Int.cast_neg] at hcl
  exact
    abs_le.mpr
      ⟨(neg_le.mpr
              (by
                rw [← neg_div]
                exact div_le_div_of_nonneg_right hcl g.le)).trans
          hx.1,
        hx.2.trans (div_le_div_of_nonneg_right ((Int.cast_le (R := ℝ)).mpr hu) g.le)⟩

/-- Compute the absolute tick for a curvature coefficient from three
enclosed source coefficients and their exact signed multiplier ratios. -/
@[expose]
public def gaussianCurvAbsTick (a b c d e f : ℤ) (I J K : Analysis.IntegerInterval) : ℤ :=
  gaussianAbsTick ((I.scaleRatio a b).add ((J.scaleRatio c d).add (K.scaleRatio e f)))

/-- The computed tick majorizes the weighted coefficient sum in absolute value.
The three denominators and the common fixed-point scale must be positive. -/
public theorem gaussian_curv_abs_tick_le {G a b c d e f : ℤ} {I J K : Analysis.IntegerInterval}
    {x y z : ℝ} (hG : 0 < G) (hb : 0 < b) (hd : 0 < d) (hf : 0 < f) (hx : I.Contains G x)
    (hy : J.Contains G y) (hz : K.Contains G z) :
    |(a : ℝ) * x / b + ((c : ℝ) * y / d + (e : ℝ) * z / f)| ≤
      (gaussianCurvAbsTick a b c d e f I J K : ℝ) / G := by
  exact
    gaussian_abs_tick_le hG
      (Analysis.IntegerInterval.add_contains (Analysis.IntegerInterval.scaleRatio_contains hG hb hx)
        (Analysis.IntegerInterval.add_contains
          (Analysis.IntegerInterval.scaleRatio_contains hG hd hy)
          (Analysis.IntegerInterval.scaleRatio_contains hG hf hz)))

/-- Horner evaluation of an indexed coefficient row equals its power sum. -/
private theorem gaussian_horner_ofFn (t : ℝ) (n : ℕ) (q : ℕ → ℝ) :
    (List.ofFn (fun i : Fin n ↦ q i.val)).foldr (fun c acc ↦ c + t * acc) 0 =
      ∑ j ∈ Finset.range n, q j * t ^ j := by
  induction n generalizing q with
  | zero => simp only [List.ofFn_zero, List.foldr_nil, Finset.sum_range_zero]
  | succ n ih =>
    rw [List.ofFn_succ, List.foldr_cons, Finset.sum_range_succ']
    simp only [Fin.val_zero, Fin.val_succ, pow_zero, mul_one]
    rw [ih (fun j ↦ q (j + 1)), Finset.mul_sum,
      add_comm (∑ j ∈ Finset.range n, q (j + 1) * t ^ (j + 1)) (q 0)]
    apply congrArg (q 0 + ·)
    exact
      Finset.sum_congr rfl
        (fun j _ ↦ by
          rw [pow_succ]; ring)

/-- Absolute ticks for all coefficients up to a degree bound give a
fixed-point upper bound for the absolute value of the polynomial. -/
public theorem gaussian_abs_horner_poly {G p d : ℤ} {N : ℕ} {t : ℝ} (hG : 0 < G) (hp : 0 ≤ p)
    (hd : 0 < d) (ht₀ : 0 ≤ t) (ht₁ : t ≤ (p : ℝ) / d) (Q : Polynomial ℝ) (hQ : Q.natDegree < N)
    (u : Fin N → ℤ) (h : ∀ i, |Q.coeff i.val| ≤ (u i : ℝ) / G) :
    |Q.eval t| ≤ (gaussianAbsHorner p d (List.ofFn u) : ℝ) / G := by
  have hh :
    List.Forall₂ (fun (c : ℤ) (x : ℝ) ↦ |x| ≤ (c : ℝ) / G) (List.ofFn u)
      (List.ofFn (fun i : Fin N ↦ Q.coeff i.val)) := by
    apply List.forall₂_iff_get.mpr
    simp only [List.length_ofFn, List.get_ofFn, true_and]
    exact fun i hi _ ↦ h ⟨i, by simpa only [List.length_ofFn] using hi⟩
  have hbound := gaussian_abs_horner_le hG hp hd ht₀ ht₁ hh
  rw [gaussian_horner_ofFn, ← Polynomial.eval_eq_sum_range' hQ] at hbound
  exact hbound

/-- Compute one absolute curvature tick directly from the integer rate and
width ratios, without reducing a rational number for each coefficient. -/
@[expose]
public def gaussianCurvRowTick (rn rd wn wd : ℤ) (row : Array Analysis.IntegerInterval) (j : ℕ) :
    ℤ :=
  let i := (j : ℤ) + 1
  gaussianCurvAbsTick (rn ^ 2) (rd ^ 2) (-2 * rn * i * wd) (rd * wn) (i * (i + 1) * wd ^ 2) (wn ^ 2)
    (row[j]?.getD ⟨0, 0⟩) (row[j + 1]?.getD ⟨0, 0⟩) (row[j + 2]?.getD ⟨0, 0⟩)

/-- The three raw integer ratios give the corresponding local curvature
coefficient. Source coefficient bounds may include zero padding. -/
public theorem gaussian_curv_row_tick_le {G rn rd wn wd : ℤ} (hG : 0 < G) (hrd : 0 < rd)
    (hwn : 0 < wn) (hwd : 0 < wd) (row : Array Analysis.IntegerInterval) (Q : Polynomial ℝ) (j : ℕ)
    (h : ∀ i : ℕ, Analysis.IntegerInterval.Contains (row[i]?.getD ⟨0, 0⟩) G (Q.coeff i)) :
    |(gaussianLocalCurv Q ((rn : ℝ) / rd) ((wn : ℝ) / wd)).coeff j| ≤
      (gaussianCurvRowTick rn rd wn wd row j : ℝ) / G := by
  have ht :=
    gaussian_curv_abs_tick_le (a := rn ^ 2) (c := -2 * rn * ((j : ℤ) + 1) * wd) (e :=
      ((j : ℤ) + 1) * ((j : ℤ) + 1 + 1) * wd ^ 2) hG (pow_pos hrd 2) (mul_pos hrd hwn)
      (pow_pos hwn 2) (h j) (h (j + 1)) (h (j + 2))
  rw [gaussian_local_curv_coeff]
  convert ht using 2
  · simp only [Int.cast_mul, Int.cast_pow, Int.cast_add, Int.cast_natCast, Int.cast_neg,
      Int.cast_ofNat, Int.cast_one, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
    apply mul_right_cancel₀ (Int.cast_ne_zero.mpr hwd.ne' : (wd : ℝ) ≠ 0)
    simp only [div_eq_mul_inv, mul_inv_rev, inv_inv, ← inv_pow]
    ring
  · rfl

/-- Evaluate the absolute curvature enclosure of a shared source row on
all local coordinates up to the certified right endpoint. -/
public theorem gaussian_curv_row_eval_le {G rn rd wn wd p d : ℤ} {N : ℕ} {t : ℝ} (hG : 0 < G)
    (hrd : 0 < rd) (hwn : 0 < wn) (hwd : 0 < wd) (hp : 0 ≤ p) (hd : 0 < d) (ht₀ : 0 ≤ t)
    (ht₁ : t ≤ (p : ℝ) / d) (row : Array Analysis.IntegerInterval) (Q : Polynomial ℝ)
    (hN : (gaussianLocalCurv Q ((rn : ℝ) / rd) ((wn : ℝ) / wd)).natDegree < N)
    (h : ∀ i : ℕ, Analysis.IntegerInterval.Contains (row[i]?.getD ⟨0, 0⟩) G (Q.coeff i)) :
    |(gaussianLocalCurv Q ((rn : ℝ) / rd) ((wn : ℝ) / wd)).eval t| ≤
      (gaussianAbsHorner p d (List.ofFn fun i : Fin N ↦ gaussianCurvRowTick rn rd wn wd row i.val) :
          ℝ) /
        G := by
  exact
    gaussian_abs_horner_poly hG hp hd ht₀ ht₁ _ hN _
      (fun i ↦ gaussian_curv_row_tick_le hG hrd hwn hwd row Q i.val h)

/-- Taking local curvature preserves the degree bound of its source polynomial. -/
public theorem gaussian_local_curv_degree (Q : Polynomial ℝ) (r w : ℝ) :
    (gaussianLocalCurv Q r w).natDegree ≤ Q.natDegree := by
  have hd := (Polynomial.natDegree_derivative_le Q).trans (Nat.sub_le _ _)
  have hdd := ((Polynomial.natDegree_derivative_le Q.derivative).trans (Nat.sub_le _ _)).trans hd
  have hC := (Polynomial.natDegree_C_mul_le (r ^ 2) Q)
  have hD := (Polynomial.natDegree_C_mul_le (2 * r / w) Q.derivative).trans hd
  have hDD := (Polynomial.natDegree_C_mul_le (1 / w ^ 2) Q.derivative.derivative).trans hdd
  exact
    Polynomial.natDegree_add_le_of_degree_le
      ((Polynomial.natDegree_sub_le_of_le hC hD).trans (max_le le_rfl le_rfl)) hDD

/-- Evaluate a shared array at one rational local coordinate. This is the
endpoint computation paired with the absolute curvature scan. -/
@[expose]
public def gaussianRowHorner (N : ℕ) (p d : ℤ) (row : Array Analysis.IntegerInterval) :
    Analysis.IntegerInterval :=
  Analysis.intervalRatioHorner p d (List.ofFn fun i : Fin N ↦ row[i.val]?.getD ⟨0, 0⟩)

/-- The indexed source enclosures give an enclosure for the polynomial at
the exact rational coordinate, using the same row as the curvature scan. -/
public theorem gaussian_row_horner_contains {G p d : ℤ} {N : ℕ} (hG : 0 < G) (hd : 0 < d)
    (row : Array Analysis.IntegerInterval) (Q : Polynomial ℝ) (hQ : Q.natDegree < N)
    (h : ∀ i : ℕ, Analysis.IntegerInterval.Contains (row[i]?.getD ⟨0, 0⟩) G (Q.coeff i)) :
    (gaussianRowHorner N p d row).Contains G (Q.eval ((p : ℝ) / d)) := by
  have hh :
    List.Forall₂ (fun I x ↦ Analysis.IntegerInterval.Contains I G x)
      (List.ofFn fun i : Fin N ↦ row[i.val]?.getD ⟨0, 0⟩)
      (List.ofFn fun i : Fin N ↦ Q.coeff i.val) := by
    apply List.forall₂_iff_get.mpr
    simp only [List.length_ofFn, List.get_ofFn, true_and]
    exact fun i _ _ ↦ h i
  have he := Analysis.interval_ratio_horner_contains (p := p) hG hd hh
  have heq :
    (fun c acc : ℝ ↦ c + (p : ℝ) * acc / d) = (fun c acc : ℝ ↦ c + ((p : ℝ) / d) * acc) := by
    funext c acc
    rw [div_mul_eq_mul_div]
  rw [heq, gaussian_horner_ofFn, ← Polynomial.eval_eq_sum_range' hQ] at he
  exact he

/-- Form a rational profile from its integer numerators and common denominator. -/
@[expose]
public noncomputable def gaussianIntProfile (N : ℕ) (H : ℤ) (q : ℕ → ℤ) : Polynomial ℚ :=
  ∑ i ∈ Finset.range (N + 1), Polynomial.monomial i ((q i : ℚ) / H)

/-- The common-denominator coefficient identity holds without reducing the
source integer array or evaluating the polynomial. -/
public theorem gaussian_int_profile_coeff (N : ℕ) (H : ℤ) (q : ℕ → ℤ) (hH : H ≠ 0) {i : ℕ}
    (hi : i ≤ N) : (q i : ℚ) = (H : ℚ) * (gaussianIntProfile N H q).coeff i := by
  rw [gaussianIntProfile, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_monomial_apply]
  rw [Finset.sum_eq_single i]
  · rw [ite_eq_left rfl, ← mul_div_assoc, mul_comm (H : ℚ),
      mul_div_cancel_right₀ _ (Int.cast_ne_zero.mpr hH)]
  · intro b _ hb
    rw [ite_eq_right (Ne.symm hb)]
  · exact fun hn ↦ False.elim (hn (Finset.mem_range.mpr (Nat.lt_succ_of_le hi)))

end PseudoPrime.PrimeTestBounds.MillerRabin
