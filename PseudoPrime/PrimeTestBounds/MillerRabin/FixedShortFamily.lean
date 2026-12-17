/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortTrace

/-! # The scaled comparison for a family at one prime level -/

public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

private theorem scaled_bounds {r C t : ℝ} (hr : 0 < r)
    (hC : r ≤ C) (ht : -1 ≤ t ∧ t ≤ C) :
    -1 ≤ r / C * t ∧ r / C * t ≤ r := by
  have hp : 0 < C := hr.trans_le hC
  rw [div_mul_eq_mul_div, le_div_iff₀ hp, div_le_iff₀ hp]
  constructor
  · linarith only [hC, mul_le_mul_of_nonneg_left ht.1 hr.le]
  · exact mul_le_mul_of_nonneg_left ht.2 hr.le

private theorem trace_upper {q : ℕ} [NeZero q] {ι : Type*}
    (s : Finset ι) (χ : ι → DirichletCharacter ℂ q) (m : ℕ) :
    ∑ i ∈ s, (χ i m).re ≤ (s.card : ℝ) := by
  have h (i : ι) (_ : i ∈ s) : (χ i m).re ≤ 1 :=
    (le_abs_self _).trans ((Complex.abs_re_le_norm _).trans ((χ i).norm_le_one m))
  simpa only [Finset.sum_const, nsmul_eq_mul, mul_one] using Finset.sum_le_sum h

private theorem trace_covered {q : ℕ} {ι : Type*}
    {s : Finset ι} (χ : ι → DirichletCharacter ℂ q) {X : ℝ}
    (ht : ∀ i ∈ s, ∀ p : ℕ, p.Prime → (p : ℝ) ≤ X → χ i p = 1)
    {m : ℕ} (hm : IsPrimePow m) (hx : (m.minFac : ℝ) ≤ X) :
    ∑ i ∈ s, (χ i m).re = (s.card : ℝ) := by
  have h (i : ι) (hi : i ∈ s) : (χ i m).re = 1 := by
    have he := ht i hi m.minFac (Nat.minFac_prime hm.ne_one) hx
    conv_lhs => rw [← hm.minFac_pow_factorization_eq]
    rw [Nat.cast_pow, map_pow, he, one_pow, Complex.one_re]
  rw [Finset.sum_congr rfl h, Finset.sum_const, nsmul_eq_mul, mul_one]

private theorem exchange_traces {q N : ℕ} {ι : Type*}
    (s : Finset ι) (χ : ι → DirichletCharacter ℂ q) (f : ℝ → ℝ) (c : ℝ) :
    ∑ m ∈ Finset.range N, traceWeight f m * (c * ∑ i ∈ s, (χ i m).re) =
      c * ∑ i ∈ s, ∑ m ∈ Finset.range N, traceWeight f m * (χ i m).re := by
  rw [Finset.sum_comm (s := s), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m _
  rw [mul_left_comm, Finset.mul_sum (s := s) (a := traceWeight f m)]

/-- At least r primitive even nonprincipal characters of one level
with real trace sum at least minus one give the scaled bound.
Normalize the sum by the family size and average the explicit formulas. -/
theorem ShortTest.family_le {f : ℝ → ℝ} {N q : ℕ} [NeZero q] (hf : ShortTest f N)
    (hg : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis)
    (hq : 2 ≤ q) {ι : Type*} {s : Finset ι} {r : ℕ} (hr : 0 < r)
    (hs : r ≤ s.card)
    (χ : ι → DirichletCharacter ℂ q)
    (hc : ∀ i ∈ s, (χ i).IsPrimitive ∧ χ i ≠ 1 ∧ (χ i).Even)
    (hb : ∀ m : ℕ, -1 ≤ ∑ i ∈ s, (χ i m).re) {X : ℝ}
    (ht : ∀ i ∈ s, ∀ p : ℕ, p.Prime → (p : ℝ) ≤ X → χ i p = 1) :
    traceMass r X f N ≤ (r : ℝ) * (Real.log q + compactEvenGamma f) := by
  have hrp : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  have hrs : (r : ℝ) ≤ s.card := Nat.cast_le.mpr hs
  have hp : (0 : ℝ) < s.card := hrp.trans_le hrs
  have he : (r : ℝ) / s.card * s.card = r := div_mul_cancel₀ _ hp.ne'
  have hu := trace_mass_le (r := r) (X := X) f N
    (fun m ↦ (r : ℝ) / s.card * ∑ i ∈ s, (χ i m).re)
    (fun m ↦ scaled_bounds hrp hrs ⟨hb m, trace_upper s χ m⟩)
    (fun _ hm hx ↦ by rw [trace_covered χ ht hm hx, he])
  rw [exchange_traces] at hu
  refine hu.trans ?_
  have ha := Finset.sum_le_sum fun i hi ↦
    hf.arith_le hg hq (hc i hi).1 (hc i hi).2.1 (hc i hi).2.2
  refine (mul_le_mul_of_nonneg_left ha (div_nonneg hrp.le hp.le)).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, he]

end PseudoPrime.PrimeTestBounds.MillerRabin
