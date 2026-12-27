/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.NumberTheory.Real.Irrational
import Mathlib.NumberTheory.Transcendental.Lindemann.AnalyticalPart
import Mathlib.Topology.Algebra.Order.Floor
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Tactic.Ring

/-! # Irrationality of the square of the logarithm of a natural number

A rational value would give a nonzero number `z = b * log n` with integral square,
where `b` is the positive denominator. Approximate the exponential simultaneously at
`z` and `-z` using the analytic part of Lindemann–Weierstrass. In the sum the odd
powers cancel, so the auxiliary polynomial contributes an integer. The identity
`exp z = n ^ b` makes the exponential contribution rational with a known numerator.
A sufficiently large prime cannot divide that numerator.
-/

namespace PseudoPrime.NumberTheory.Lindemann

/-- If the square of `z` is integral, the sum of an integer polynomial at `z` and `-z`
is an integer. The odd powers cancel, and the even powers are powers of the square. -/
private theorem eval_pair_int {z : ℂ} {d : ℤ} (hz : z ^ 2 = d) (g : Polynomial ℤ) :
    ∃ w : ℤ, Polynomial.aeval z g + Polynomial.aeval (-z) g = w := by
  induction g using Polynomial.induction_on' with
  | add f g hf hg =>
    obtain ⟨a, ha⟩ := hf
    obtain ⟨b, hb⟩ := hg
    refine ⟨a + b, ?_⟩
    rw [map_add, map_add, add_add_add_comm, ha, hb, Int.cast_add]
  | monomial n a =>
    rw [Polynomial.aeval_monomial, Polynomial.aeval_monomial, ← mul_add]
    rcases Nat.even_or_odd n with he | ho
    · obtain ⟨i, hi⟩ := he
      refine ⟨a * (d ^ i + d ^ i), ?_⟩
      rw [hi, ← two_mul, pow_mul, pow_mul, neg_sq, hz, Int.cast_mul, Int.cast_add, Int.cast_pow]
      rfl
    · exact ⟨0, by rw [ho.neg_pow, add_neg_cancel, mul_zero, Int.cast_zero]⟩

/-- An integer square gives a quadratic polynomial with both signed roots.
A nonzero constant term is the premise of the exponential approximation theorem. -/
private theorem signed_roots {z : ℂ} {d : ℤ} (hd : d ≠ 0) (hz : z ^ 2 = d) :
    ∃ f : Polynomial ℤ, f.eval 0 ≠ 0 ∧ z ∈ f.aroots ℂ ∧ -z ∈ f.aroots ℂ := by
  let f : Polynomial ℤ := Polynomial.X ^ 2 - Polynomial.C d
  have h0 : f.eval 0 ≠ 0 := by
    unfold f
    rw [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C,
      zero_pow (by decide : 2 ≠ 0), zero_sub]
    exact neg_ne_zero.mpr hd
  have hne : f ≠ 0 := by
    intro he
    exact h0 (by rw [he, Polynomial.eval_zero])
  have hr (x : ℂ) (hx : x ^ 2 = d) : x ∈ f.aroots ℂ := by
    refine Polynomial.mem_aroots.mpr ⟨hne, ?_⟩
    change Polynomial.aeval x (Polynomial.X ^ 2 - Polynomial.C d : Polynomial ℤ) = 0
    rw [map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, hx]
    exact sub_self _
  exact ⟨f, h0, hr z hz, hr (-z) ((neg_sq z).trans hz)⟩

/-- For any real constants, a prime beyond a prescribed bound makes the scaled
factorial remainder less than one. This is where we choose the approximation index. -/
private theorem small_error_prime (L c : ℝ) (N : ℕ) :
    ∃ q : ℕ, N < q ∧ q.Prime ∧ L * c ^ q / (q - 1).factorial < 1 := by
  have ht := FloorSemiring.tendsto_mul_pow_div_factorial_sub_atTop L c 1
  have he := ht.eventually_lt_const zero_lt_one
  have hp : Filter.Frequently Nat.Prime Filter.atTop :=
    Filter.frequently_atTop.mpr Nat.exists_infinite_primes
  exact (hp.and_eventually he).forall_exists_of_atTop (N + 1)

/-- When the exponential is the positive integer `m`, the signed pair of exponentials
has denominator dividing `m` and numerator `m² + 1`. -/
private theorem exp_pair {z : ℂ} {m : ℕ} (hm : m ≠ 0) (hz : Complex.exp z = m) :
    (m : ℂ) * (Complex.exp z + Complex.exp (-z)) = ((m ^ 2 + 1 : ℕ) : ℂ) := by
  rw [Complex.exp_neg, hz, mul_add, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hm), Nat.cast_add,
    Nat.cast_one, Nat.cast_pow, sq]

/-- The two approximation errors at opposite roots combine to an integer after
multiplication by `m`. This identity keeps the term divisible by the prime separate. -/
private theorem error_identity {z : ℂ} {m : ℕ} (hm : m ≠ 0) (hz : Complex.exp z = m) (n : ℤ) (q : ℕ)
    (g : Polynomial ℤ) {w : ℤ} (hw : Polynomial.aeval z g + Polynomial.aeval (-z) g = w) :
    ((n * ↑(m ^ 2 + 1 : ℕ) - q * (m * w) : ℤ) : ℂ) =
      m *
        ((n • Complex.exp z - q • Polynomial.aeval z g) +
          (n • Complex.exp (-z) - q • Polynomial.aeval (-z) g)) := by
  simp only [Int.cast_sub, Int.cast_mul, Int.cast_natCast, zsmul_eq_mul, nsmul_eq_mul]
  rw [← exp_pair hm hz, ← hw]
  ring

/-- The norm of the combined error is bounded by twice the individual bound times
the common denominator. As soon as it is below one, the integer must vanish. -/
private theorem zero_of_error_bound {u v : ℂ} {m : ℕ} {D : ℤ} (he : (D : ℂ) = m * (u + v)) {r : ℝ}
    (hu : ‖u‖ ≤ r) (hv : ‖v‖ ≤ r) (hr : (2 * m : ℝ) * r < 1) : D = 0 := by
  have h : ‖(D : ℂ)‖ < 1 := by
    rw [he, norm_mul, Complex.norm_natCast]
    refine
      lt_of_le_of_lt
        (mul_le_mul_of_nonneg_left ((norm_add_le u v).trans (add_le_add hu hv)) (Nat.cast_nonneg m))
        ?_
    rw [← two_mul, ← mul_assoc, mul_comm (m : ℝ) 2]
    exact hr
  rwa [Complex.norm_intCast, ← Int.cast_abs, ← Int.cast_one, Int.cast_lt, Int.abs_lt_one_iff] at h

/-- A prime larger than `m² + 1` cannot divide the numerator unless it divides `n`.
This contradicts the coprimality built into the exponential approximation. -/
private theorem numerator_ne_zero {q m : ℕ} (hp : q.Prime) (hlt : m ^ 2 + 1 < q) {n : ℤ}
    (hn : ¬(q : ℤ) ∣ n) (v : ℤ) : n * ↑(m ^ 2 + 1 : ℕ) - q * v ≠ 0 := by
  intro he
  have hd : (q : ℤ) ∣ n * ↑(m ^ 2 + 1 : ℕ) := ⟨v, sub_eq_zero.mp he⟩
  rw [Int.ofNat_dvd_left, Int.natAbs_mul, Int.natAbs_natCast, hp.dvd_mul] at hd
  rcases hd with h | h
  · exact hn (Int.ofNat_dvd_left.mpr h)
  · exact (Nat.not_le_of_lt hlt) (Nat.le_of_dvd (Nat.succ_pos _) h)

/-- A nonzero complex number with integral square cannot have a positive integer
exponential. Approximate both roots, then compare the error with a nonzero integer. -/
private theorem exp_ne_nat_of_sq_int {z : ℂ} {d : ℤ} (hd : d ≠ 0) (hz : z ^ 2 = d) {m : ℕ}
    (hm : m ≠ 0) : Complex.exp z ≠ m := by
  intro hexp
  obtain ⟨f, h0, hz₁, hz₂⟩ := signed_roots hd hz
  obtain ⟨c, hc⟩ := LindemannWeierstrass.exp_polynomial_approx f h0
  obtain ⟨q, hq, hp, hsmall⟩ := small_error_prime (2 * m) c (max (f.eval 0).natAbs (m ^ 2 + 1))
  obtain ⟨n, hn, g, _, hg⟩ := hc q ((le_max_left _ _).trans_lt hq) hp
  obtain ⟨w, hw⟩ := eval_pair_int hz g
  apply numerator_ne_zero hp ((le_max_right _ _).trans_lt hq) hn (m * w)
  rw [mul_div_assoc] at hsmall
  exact zero_of_error_bound (error_identity hm hexp n q g hw) (hg hz₁) (hg hz₂) hsmall

/-- A rational square becomes an integer square after multiplying the argument
by the denominator. This step lets the signed-root argument use a monic polynomial. -/
private theorem clear_sq_den {x : ℝ} {r : ℚ} (hr : x ^ 2 = r) :
    ((r.den : ℝ) * x) ^ 2 = ((r.num * r.den : ℤ) : ℝ) := by
  have hd : (r.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr r.den_ne_zero
  rw [mul_pow, hr, Rat.cast_def, sq, mul_assoc, mul_div_cancel₀ _ hd, Int.cast_mul,
    Int.cast_natCast, mul_comm]

/-- For `n ≥ 2`, the square of the natural logarithm of `n` is irrational.
A rational square would make a positive multiple of the logarithm have integral
square and positive integer exponential. This excludes equality in the witness bound. -/
public theorem irrational_log_sq_nat {n : ℕ} (hn : 2 ≤ n) : Irrational (Real.log n ^ 2) := by
  rintro ⟨r, hr⟩
  have h1 : 1 < (n : ℝ) := Nat.one_lt_cast.mpr (Nat.lt_of_succ_le hn)
  have hpos := Real.log_pos h1
  have hx := clear_sq_den hr.symm
  have hd : r.num * (r.den : ℤ) ≠ 0 := by
    have h : 0 < (r.den : ℝ) * Real.log n := mul_pos (Nat.cast_pos.mpr r.den_pos) hpos
    exact Int.cast_ne_zero.mp (hx ▸ (sq_pos_of_pos h).ne' : ((r.num * r.den : ℤ) : ℝ) ≠ 0)
  have hs := congrArg Complex.ofReal hx
  rw [Complex.ofReal_pow, Complex.ofReal_intCast] at hs
  have hne : n ≠ 0 := (Nat.zero_lt_of_lt (Nat.lt_of_succ_le hn)).ne'
  apply exp_ne_nat_of_sq_int hd hs (pow_ne_zero r.den hne)
  rw [← Complex.ofReal_exp, Real.exp_nat_mul, Real.exp_log (zero_lt_one.trans h1),
    Complex.ofReal_pow, Complex.ofReal_natCast, Nat.cast_pow]

end PseudoPrime.NumberTheory.Lindemann
