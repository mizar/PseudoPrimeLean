/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.CompactPairBound
import PseudoPrime.PrimeTestBounds.MillerRabin.QuarterCriterionTo663
import PseudoPrime.PrimeTestBounds.MillerRabin.RejectingPrimeStrict
import Mathlib.Data.Nat.Find

/-! # Extending the quarter bound by prime-base prefix comparisons -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

private theorem sum_prefix_eq {M : Finset ℕ} {W : ℕ → ℝ} {P Q : ℕ → Prop}
    [DecidablePred P] [DecidablePred Q] (h : ∀ m ∈ M, W m ≠ 0 → (P m ↔ Q m)) :
    (∑ m ∈ M.filter P, W m) = ∑ m ∈ M.filter Q, W m := by
  rw [Finset.sum_filter, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro m hm
  by_cases hz : W m = 0
  · simp only [hz, ite_self]
  · have he := h m hm hz
    by_cases hp : P m
    · rw [ite_eq_left hp, ite_eq_left (he.mp hp)]
    · rw [ite_eq_right hp, ite_eq_right (fun hq ↦ hp (he.mpr hq))]

private theorem prefix_before_next_prime {M : Finset ℕ} {W : ℕ → ℝ} {r : ℝ} {p : ℕ}
    (hprime : ∀ m ∈ M, W m ≠ 0 → m.minFac.Prime) (hp : r ^ 2 < (p : ℝ))
    (hnext : ∀ q : ℕ, q.Prime → r ^ 2 < (q : ℝ) → p ≤ q) :
    (∑ m ∈ M with (m.minFac : ℝ) ≤ r ^ 2, W m) = ∑ m ∈ M with m.minFac < p, W m := by
  apply sum_prefix_eq
  intro m hm hW
  refine ⟨fun h ↦ Nat.cast_lt.mp (h.trans_lt hp), fun h ↦ le_of_not_gt fun hx ↦ ?_⟩
  exact (not_le_of_gt h) (hnext _ (hprime m hm hW) hx)

/-- To certify a weighted prime-base prefix against a linear bound on a
nonnegative radius interval, check the prefix immediately before each
prime crossing and check the closed prefix at the final radius. Nonzero
weights are indexed by integers with prime minimum factor. -/
public theorem prime_prefix_margin {M : Finset ℕ} {W : ℕ → ℝ} {a b r E : ℝ}
    (ha : 0 ≤ a) (hr : r ∈ Set.Icc a b)
    (hprime : ∀ m ∈ M, W m ≠ 0 → m.minFac.Prime)
    (hcross : ∀ p : ℕ, p.Prime → a ^ 2 < (p : ℝ) → (p : ℝ) ≤ b ^ 2 →
      4 * Real.sqrt p + E < 4 * (∑ m ∈ M with m.minFac < p, W m))
    (hend : 4 * b + E < 4 * (∑ m ∈ M with (m.minFac : ℝ) ≤ b ^ 2, W m)) :
    4 * r + E < 4 * (∑ m ∈ M with (m.minFac : ℝ) ≤ r ^ 2, W m) := by
  classical
  have hb : r ^ 2 ≤ b ^ 2 := pow_le_pow_left₀ (ha.trans hr.1) hr.2 2
  by_cases hn : ∃ p : ℕ, p.Prime ∧ r ^ 2 < (p : ℝ) ∧ (p : ℝ) ≤ b ^ 2
  · let p := Nat.find hn
    obtain ⟨hp, hpr, hpb⟩ := Nat.find_spec hn
    rw [prefix_before_next_prime hprime hpr
      (fun q hq hqr ↦ le_of_not_gt fun hqp ↦
        (Nat.find_min' hn ⟨hq, hqr, (Nat.cast_lt.mpr hqp).le.trans hpb⟩).not_gt hqp)]
    have hle : r ≤ Real.sqrt p := Real.le_sqrt_of_sq_le hpr.le
    exact (add_le_add
      (mul_le_mul_of_nonneg_left hle (by norm_num only : (0 : ℝ) ≤ 4)) (le_refl E)).trans_lt
      (hcross p hp ((pow_le_pow_left₀ ha hr.1 2).trans_lt hpr) hpb)
  have he := sum_prefix_eq (W := W) (M := M)
    (P := fun m ↦ (m.minFac : ℝ) ≤ r ^ 2) (Q := fun m ↦ (m.minFac : ℝ) ≤ b ^ 2)
    (fun m hm hW ↦ ⟨fun h ↦ h.trans hb,
      fun h ↦ le_of_not_gt fun hx ↦ hn ⟨m.minFac, hprime m hm hW, hx, h⟩⟩)
  rw [he]
  exact (add_le_add
    (mul_le_mul_of_nonneg_left hr.2 (by norm_num only : (0 : ℝ) ≤ 4)) (le_refl E)).trans_lt hend

/-- A checked compact test on the radius interval from `663 / 2` to `b`
extends the all-type quarter-square witness bound through logarithm `2*b`.
The original quarter theorem covers the smaller logs and all nonuniform
inputs. Only the prime crossings and final prefix of the new test enter
the extension. -/
public theorem quarter_witness_of_compact_prefix {n N : ℕ}
    (hn : 1 < n) (ho : Odd n) (hnp : ¬ n.Prime)
    (hGRH : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis)
    {f : ℝ → ℝ} (he : Function.Even f) (hc : Continuous f) (hs : HasCompactSupport f)
    (h0 : f 0 = 1) (hnn : ∀ x, 0 ≤ f x) {R K b : ℝ}
    (hR : ∀ x, R < |x| → f x = 0) (htail : ∀ m : ℕ, N ≤ m → f (Real.log m) = 0)
    (hK : 0 ≤ K) (hF : ∀ t, ‖splineAngularFourier f t‖ ≤ K / (1 / 4 + t ^ 2))
    (hpos : ∀ t, 0 ≤ (splineAngularFourier f t).re)
    (h8 : 8 ≤ Real.log n) (hL : Real.log n ≤ 2 * b) :
    let W (m : ℕ) := 2 * (ArithmeticFunction.vonMangoldt m / Real.sqrt m) * f (Real.log m)
    let E := 3 * compactEvenGamma f + ∑ m ∈ Finset.range N, W m
    (∀ p : ℕ, p.Prime → (663 / 2 : ℝ) ^ 2 < (p : ℝ) → (p : ℝ) ≤ b ^ 2 →
      4 * Real.sqrt p + E < 4 * (∑ m ∈ Finset.range N with m.minFac < p, W m)) →
    (4 * b + E < 4 * (∑ m ∈ Finset.range N with (m.minFac : ℝ) ≤ b ^ 2, W m)) →
    ∃ p : ℕ, p.Prime ∧ (p : ℝ) < (1 / 4 : ℝ) * Real.log n ^ 2 ∧
      ¬PrimeTest.StrongMillerRabinPass n (p : ZMod n) := by
  intro W E hcross hend
  have heq : (((1 / 4 : ℚ) : ℝ)) = 1 / 4 := by norm_num only
  rw [← heq]
  refine HasRejectingPrime.exists_strict_rat hn (by norm_num only) ?_
  rw [heq]
  by_cases hknown : Real.log n ≤ 663 ∨ ¬ UniformKorseltTriple n
  · have hcut : (2 : ℝ) ≤ (1 / 4 : ℝ) * Real.log n ^ 2 := by
      have hsq := pow_le_pow_left₀ (by norm_num only : (0 : ℝ) ≤ 8) h8 2
      linarith only [hsq]
    simpa only [max_eq_right hcut] using quarter_witness_to663 hn ho hnp hGRH hknown
  have hu : UniformKorseltTriple n := not_not.mp fun h ↦ hknown (Or.inr h)
  have hr : Real.log n / 2 ∈ Set.Icc (663 / 2 : ℝ) b :=
    ⟨by linarith only [le_of_not_ge (fun h ↦ hknown (Or.inl h))], by linarith only [hL]⟩
  have hprime (m : ℕ) (_ : m ∈ Finset.range N) (hW : W m ≠ 0) : m.minFac.Prime := by
    have hM : ArithmeticFunction.vonMangoldt m ≠ 0 := fun hz ↦
      hW (by simp only [W, hz, zero_div, mul_zero, zero_mul])
    exact Nat.minFac_prime (ArithmeticFunction.vonMangoldt_ne_zero_iff.mp hM).ne_one
  have hm := prime_prefix_margin (by norm_num only) hr hprime hcross hend
  have hw := uniform_witness_of_compact_mass hn ho hu hGRH he hc hs h0 hnn hR htail hK hF hpos
    (X := (Real.log n / 2) ^ 2) (by
      dsimp only [E] at hm
      linarith only [hm])
  rw [show (Real.log n / 2) ^ 2 = (1 / 4 : ℝ) * Real.log n ^ 2 by ring] at hw
  exact hw

end PseudoPrime.PrimeTestBounds.MillerRabin
