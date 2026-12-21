/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.TriangleData
public import PseudoPrime.Analysis.IntegerPhase
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.TriangleData
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.TriangleCenters

/-! # Integer evaluation of the Euler–Maclaurin endpoint tests -/

@[expose] public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- For a height in billionths, multiply the shared real amplitude by the
integer phase. Each component of the result has denominator 10^42. -/
def endpointTerm (m n : ℕ) : ℤ × ℤ :=
  let a := triangleData n
  let p := Analysis.phaseGrid (m * a.1)
  (a.2 * p.1, a.2 * p.2)

/-- Each term at a valid base equals the certified rational power after
scaling. The real and imaginary coordinates share the same denominator. -/
theorem endpoint_term_eq (m : ℕ) {n : ℕ} (hn : 1 ≤ n) (hu : n ≤ 1024) :
    Analysis.gridPair (10 ^ 42) (endpointTerm m n) =
      trianglePower (m / (10 ^ 9 : ℚ)) (triangleLog n) := by
  obtain ⟨hl, ha⟩ := triangle_data_correct hn hu
  have he : -(m / (10 ^ 9 : ℚ)) * triangleLog n = -((↑(m * (triangleData n).1)) : ℚ) / 10 ^ 24 := by
    rw [hl, Nat.cast_mul]
    ring
  rw [trianglePower, ha, he, ← Analysis.phase_grid_eq]
  apply Prod.ext <;>
    simp only [endpointTerm, Analysis.rationalComplexMul, Analysis.gridPair, Int.cast_mul,
      Int.cast_natCast, Nat.cast_pow, Nat.cast_ofNat, zero_mul, sub_zero, add_zero] <;>
    ring

/-- Sum the first n integer terms without rounding intermediate sums. -/
def endpointSum (m : ℕ) : ℕ → ℤ × ℤ
  | 0 => (0, 0)
  | n + 1 => endpointSum m n + endpointTerm m (n + 1)

/-- With a common denominator, conversion to rational pairs commutes
with addition. This lets us convert just once at the end of the sum. -/
private theorem pair_add (a b : ℤ × ℤ) :
    Analysis.gridPair (10 ^ 42) (a + b) =
      Analysis.gridPair (10 ^ 42) a + Analysis.gridPair (10 ^ 42) b := by
  simp only [Analysis.gridPair, Prod.fst_add, Prod.snd_add, Int.cast_add, add_div, Prod.mk_add_mk]

/-- Induction on the upper index identifies the integer prefix with the
rational finite sum throughout the range of the shared table. -/
theorem endpoint_sum_eq (m : ℕ) {n : ℕ} (hu : n ≤ 1024) :
    Analysis.gridPair (10 ^ 42) (endpointSum m n) =
      ∑ k ∈ Finset.Icc 1 n, trianglePower (m / (10 ^ 9 : ℚ)) (triangleLog k) := by
  induction n with
  | zero =>
    rw [Finset.Icc_eq_empty_of_lt (by decide : 0 < (1 : ℕ)), Finset.sum_empty]
    simp only [Analysis.gridPair, endpointSum, Int.cast_zero, zero_div]
    rfl
  | succ n ih =>
    have h := Nat.succ_pos n
    rw [endpointSum, pair_add, ih ((Nat.le_succ n).trans hu), endpoint_term_eq m h hu,
      Finset.sum_Icc_succ_top h]

/-- Restore the last power separately to apply its Euler–Maclaurin
coefficient, leaving the main sum on the integer grid until conversion. -/
def endpointValue (m : ℕ) : ℚ × ℚ :=
  Analysis.rationalComplexAdd (Analysis.gridPair (10 ^ 42) (endpointSum m 1023))
    (Analysis.rationalComplexMul (triangleCoefficient (m / (10 ^ 9 : ℚ)))
      (Analysis.gridPair (10 ^ 42) (endpointTerm m 1024)))

/-- The integer sum and the final correction give exactly the original
rational expression at the height m/10^9. -/
theorem endpoint_value_eq (m : ℕ) : endpointValue m = triangleValue (m / (10 ^ 9 : ℚ)) := by
  rw [endpointValue, endpoint_sum_eq m (by decide : 1023 ≤ 1024),
    endpoint_term_eq m (by decide : 1 ≤ 1024) le_rfl]
  rfl

/-- Convert a rational endpoint to its proposed numerator in billionths.
The endpoint grid is verified separately for all 300 centers. -/
def endpointHeight (t : ℚ) : ℕ :=
  ⌊t * 10 ^ 9⌋.toNat

/-- Both endpoints of each box lie on the billionth grid, as checked
directly from the proposed rational centers. -/
private theorem endpoint_heights :
    ∀ i : Fin 300,
      let r := triangleCenter i
      (endpointHeight (r - 1 / 1000000) / (10 ^ 9 : ℚ) = r - 1 / 1000000) ∧
        (endpointHeight (r + 1 / 1000000) / (10 ^ 9 : ℚ) = r + 1 / 1000000) := by
  decide +kernel

/-- Test the two approximations at a given center, retaining the
original error margin in the rational dot product. -/
def endpointCheck (i : Fin 300) : Bool :=
  let r := triangleCenter i
  let p := endpointValue (endpointHeight (r - 1 / 1000000))
  let q := endpointValue (endpointHeight (r + 1 / 1000000))
  let e : ℚ := 1 / 20000000
  decide (p.1 * q.1 + p.2 * q.2 + e * (|p.1| + |q.1| + |p.2| + |q.2| + 2 * e) < 0)

/-- For every box the integer and rational tests agree by the two grid
identities. Hence a computation suffices for the final sign hypothesis. -/
theorem endpoint_check_eq (i : Fin 300) : endpointCheck i = triangleCheck (triangleCenter i) := by
  obtain ⟨ha, hb⟩ := endpoint_heights i
  unfold endpointCheck
  dsimp only
  rw [endpoint_value_eq, endpoint_value_eq, ha, hb]
  rfl

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
