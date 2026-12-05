/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
public import PseudoPrime.PrimeTestBounds.MillerRabin.GaussianPairCharacterData
import PseudoPrime.PrimeTestBounds.MillerRabin.QuadraticTripleCharacters
import PseudoPrime.PrimeTestBounds.MillerRabin.QuarterTriangleZeroMass
import Mathlib.Tactic.Linarith

/-! # Lower interpolation envelope for a signed spline prime sum -/

public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- A trace in the interval `[-1/3, 1]` times a real spline value is bounded
below by the worst of its endpoint multiples. -/
theorem spline_knot_envelope_le {T F : ℝ} (hlo : -1 / 3 ≤ T) (hhi : T ≤ 1) :
    min F (-F / 3) ≤ T * F := by
  rcases le_total 0 F with hF | hF
  · exact
      (min_le_right _ _).trans
        (by
          have h := mul_le_mul_of_nonneg_right hlo hF
          linarith only [h])
  · exact (min_le_left _ _).trans (by simpa only [one_mul] using mul_le_mul_of_nonpos_right hhi hF)

/-- Interpolating the worst endpoint multiples gives a lower bound on the
trace times the interpolated spline value throughout a grid cell. This is
the signed envelope needed for arguments below the cutoff. -/
theorem spline_cell_envelope_le {T A B t : ℝ} (hlo : -1 / 3 ≤ T) (hhi : T ≤ 1) (ht₀ : 0 ≤ t)
    (ht₁ : t ≤ 1) : (1 - t) * min A (-A / 3) + t * min B (-B / 3) ≤ T * ((1 - t) * A + t * B) := by
  calc
    _ ≤ (1 - t) * (T * A) + t * (T * B) :=
      add_le_add (mul_le_mul_of_nonneg_left (spline_knot_envelope_le hlo hhi) (sub_nonneg.mpr ht₁))
        (mul_le_mul_of_nonneg_left (spline_knot_envelope_le hlo hhi) ht₀)
    _ = _ := by rw [mul_add, mul_left_comm T (1 - t), mul_left_comm T t]

/-- In a finite prime-power sum, points at or below the cutoff keep their
original spline values. Above the cutoff, the signed cell envelope gives a
lower bound after multiplication by any nonnegative prime-power weight. -/
theorem spline_prime_sum_lower (M : Finset ℕ) (X : ℝ) (F H : ℝ → ℝ) (T W : ℕ → ℝ)
    (hW : ∀ m ∈ M, 0 ≤ W m) (hT : ∀ m ∈ M, -1 / 3 ≤ T m ∧ T m ≤ 1)
    (hpass :
      ∀ m ∈ M, (m : ℝ) ≤ X → T m = 1 ∧ H (Real.log X - Real.log m) = F (Real.log X - Real.log m))
    (hcell :
      ∀ m ∈ M,
        X < (m : ℝ) →
          ∃ A B t : ℝ,
            0 ≤ t ∧
              t ≤ 1 ∧
              F (Real.log X - Real.log m) = (1 - t) * A + t * B ∧
              H (Real.log X - Real.log m) ≤ (1 - t) * min A (-A / 3) + t * min B (-B / 3)) :
    (∑ m ∈ M, W m * H (Real.log X - Real.log m)) ≤
      ∑ m ∈ M, W m * (T m * F (Real.log X - Real.log m)) := by
  apply Finset.sum_le_sum
  intro m hm
  apply mul_le_mul_of_nonneg_left _ (hW m hm)
  rcases le_or_gt (m : ℝ) X with hle | hgt
  · obtain ⟨ht, hF⟩ := hpass m hm hle
    rw [ht, one_mul, hF]
  · obtain ⟨A, B, t, ht₀, ht₁, hF, hH⟩ := hcell m hm hgt
    rw [hF]
    exact hH.trans (spline_cell_envelope_le (hT m hm).1 (hT m hm).2 ht₀ ht₁)

/-- The mean of the three pair characters at their original levels. This
trace retains the character values at nonunits of the full triple modulus. -/
noncomputable def splinePairTrace {p q r : ℕ} (hp : Odd p) (hq : Odd q) (hr : Odd r) (m : ℕ) : ℝ :=
  ((NumberTheory.complexJacobiNumeratorCharacter (p * q) (hp.mul hq) m).re +
      (NumberTheory.complexJacobiNumeratorCharacter (p * r) (hp.mul hr) m).re +
      (NumberTheory.complexJacobiNumeratorCharacter (q * r) (hq.mul hr) m).re) /
    3

/-- Every integer has pair trace in `[-1/3, 1]`, by the simultaneous lower
bound and the individual character norm bounds. -/
theorem spline_pair_trace_bounds {p q r : ℕ} [NeZero p] [NeZero q] [NeZero r] (hp : Odd p)
    (hq : Odd q) (hr : Odd r) (m : ℕ) :
    -1 / 3 ≤ splinePairTrace hp hq hr m ∧ splinePairTrace hp hq hr m ≤ 1 := by
  let a := NumberTheory.complexJacobiNumeratorCharacter (p * q) (hp.mul hq)
  let b := NumberTheory.complexJacobiNumeratorCharacter (p * r) (hp.mul hr)
  let c := NumberTheory.complexJacobiNumeratorCharacter (q * r) (hq.mul hr)
  have ha := (Complex.re_le_norm (a m)).trans (a.norm_le_one _)
  have hb := (Complex.re_le_norm (b m)).trans (b.norm_le_one _)
  have hc := (Complex.re_le_norm (c m)).trans (c.norm_le_one _)
  have h := pair_character_sum_ge_neg_one (m : ℤ) p q r (hp.mul hq) (hp.mul hr) (hq.mul hr)
  simp only [Int.cast_natCast] at h
  change -1 / 3 ≤ ((a m).re + (b m).re + (c m).re) / 3 ∧ ((a m).re + (b m).re + (c m).re) / 3 ≤ 1
  exact ⟨by linarith only [h], by linarith only [ha, hb, hc]⟩

/-- If every tested prime passes, each pair character equals one on every
positive integer through the cutoff, so the mean of the three also equals one. -/
theorem spline_pair_trace_one {n p q r : ℕ} [NeZero p] [NeZero q] [NeZero r] [NeZero n]
    [Fact p.Prime] [Fact q.Prime] [Fact r.Prime] [Fact (2 < p)] [Fact (2 < q)] [Fact (2 < r)]
    (hn : 1 < n) (ho : Odd n) (hu : UniformKorseltTriple n) (hprod : n = p * q * r) (hp : Odd p)
    (hq : Odd q) (hr : Odd r) {X : ℝ}
    (hpass : ∀ l : ℕ, l.Prime → (l : ℝ) ≤ X → PrimeTest.StrongMillerRabinPass n (l : ZMod n))
    {m : ℕ} (hm : 0 < m) (hmX : (m : ℝ) ≤ X) : splinePairTrace hp hq hr m = 1 := by
  have hX : 0 ≤ X := (Nat.cast_nonneg m).trans hmX
  have hB := (Nat.le_floor_iff hX).mpr hmX
  have h := (pair_data_of_uniform_pass hn ho hu hprod hp hq hr X hpass).2.2.2.2.2.2
  have hnat (l : ℕ) (hle : l ≤ ⌊X⌋₊) : (l : ℝ) ≤ X := (Nat.le_floor_iff hX).mp hle
  have ha := character_one_on_initial_interval (fun l hl hle ↦ (h l hl (hnat l hle)).1) m hm hB
  have hb := character_one_on_initial_interval (fun l hl hle ↦ (h l hl (hnat l hle)).2.1) m hm hB
  have hc := character_one_on_initial_interval (fun l hl hle ↦ (h l hl (hnat l hle)).2.2) m hm hB
  rw [splinePairTrace, ha, hb, hc, Complex.one_re]
  norm_num only

/-- The prime-power sum for a passing uniform triple dominates the unsigned
envelope sum. The von Mangoldt weight divided by the square root is
nonnegative, and the three pair characters supply the required trace bounds. -/
theorem spline_ukt_prime_sum_lower {n p q r : ℕ} [NeZero p] [NeZero q] [NeZero r] [NeZero n]
    [Fact p.Prime] [Fact q.Prime] [Fact r.Prime] [Fact (2 < p)] [Fact (2 < q)] [Fact (2 < r)]
    (hn : 1 < n) (ho : Odd n) (hu : UniformKorseltTriple n) (hprod : n = p * q * r) (hp : Odd p)
    (hq : Odd q) (hr : Odd r) (X : ℝ) (M : Finset ℕ) (F H : ℝ → ℝ)
    (hpass : ∀ l : ℕ, l.Prime → (l : ℝ) ≤ X → PrimeTest.StrongMillerRabinPass n (l : ZMod n))
    (hM : ∀ m ∈ M, 0 < m) (heq : ∀ u : ℝ, 0 ≤ u → H u = F u) (hX : 0 < X)
    (hcell :
      ∀ u : ℝ,
        u < 0 →
          ∃ A B t : ℝ,
            0 ≤ t ∧
              t ≤ 1 ∧
              F u = (1 - t) * A + t * B ∧ H u ≤ (1 - t) * min A (-A / 3) + t * min B (-B / 3)) :
    (∑ m ∈ M, (ArithmeticFunction.vonMangoldt m / Real.sqrt m) * H (Real.log X - Real.log m)) ≤
      ∑ m ∈ M,
        (ArithmeticFunction.vonMangoldt m / Real.sqrt m) *
          (splinePairTrace hp hq hr m * F (Real.log X - Real.log m)) := by
  apply spline_prime_sum_lower M X F H (splinePairTrace hp hq hr)
  · exact fun m _ ↦ div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.sqrt_nonneg m)
  · exact fun m _ ↦ spline_pair_trace_bounds hp hq hr m
  · exact fun m hm hle ↦
      ⟨spline_pair_trace_one hn ho hu hprod hp hq hr hpass (hM m hm) hle,
        heq _ (sub_nonneg.mpr (Real.log_le_log (Nat.cast_pos.mpr (hM m hm)) hle))⟩
  · exact fun m _ hlt ↦ hcell _ (sub_neg.mpr (Real.log_lt_log hX hlt))

end PseudoPrime.PrimeTestBounds.MillerRabin
