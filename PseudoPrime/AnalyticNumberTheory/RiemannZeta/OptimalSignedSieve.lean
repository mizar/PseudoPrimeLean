/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalHighInterval
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalIntervalSieve

/-! # Signed Selberg remainder on shifted intervals -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- Count integers in the half-open interval (a,b] that survive all
prime exclusions through z. The sum is real for comparison with
weighted interval bounds. -/
@[expose]
noncomputable def survivorCount (z : ℕ) (a b : ℝ) : ℝ :=
  ∑ n ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊, if (windowPrimorial z).Coprime n then (1 : ℝ) else 0

/-- Enlarging a real interval preserves every survivor. The two
floor maps are monotone and each summand is nonnegative. -/
theorem survivors_mono (z : ℕ) {a b c d : ℝ} (ha : c ≤ a) (hb : b ≤ d) :
    survivorCount z a b ≤ survivorCount z c d := by
  exact
    Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.Ioc_subset_Ioc (Nat.floor_mono ha) (Nat.floor_mono hb))
      (fun _ _ _ ↦ ite_nonneg zero_le_one le_rfl)

/-- The signed remainder for modulus q is the difference of the
two endpoint fractional parts. This form is periodic and retains
the low-frequency cancellation between the endpoints. -/
@[expose]
noncomputable def intervalRemainder (a b : ℝ) (q : ℕ) : ℝ :=
  Int.fract (a / q) - Int.fract (b / q)

/-- On nonnegative ordered endpoints the multiple count is the
length divided by q plus its signed periodic remainder. -/
theorem multiple_remainder {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) {q : ℕ} (hq : 0 < q) :
    (∑ n ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊, if q ∣ n then (1 : ℝ) else 0) =
      (b - a) * (1 / q) + intervalRemainder a b q := by
  have hp : 0 ≤ (q : ℝ) := Nat.cast_nonneg q
  rw [window_multiple_count ha hab hq, intervalRemainder, Int.fract, Int.fract, ←
    Int.natCast_floor_eq_floor (div_nonneg ha hp), ←
    Int.natCast_floor_eq_floor (div_nonneg (ha.trans hab) hp), Int.cast_natCast, Int.cast_natCast,
    mul_one_div, sub_div]
  ring

/-- The weighted sum of signed remainders is kept intact until
after averaging. It is the finite input to the frequency analysis. -/
@[expose]
noncomputable def sieveRemainder (z : ℕ) (a b : ℝ) : ℝ :=
  ∑ q ∈ (windowPrimorial z).divisors,
    BoundingSieve.lambdaSquared (windowWeight z) q * intervalRemainder a b q

/-- The exact diagonal evaluation of the progression main term also
evaluates the reciprocal-modulus sum for arbitrary real endpoints. -/
theorem window_weight_main {z : ℕ} (hz : 1 ≤ z) :
    (∑ q ∈ (windowPrimorial z).divisors,
        BoundingSieve.lambdaSquared (windowWeight z) q * (1 / (q : ℝ))) =
      1 / windowSelberg z := by
  have hp := window_primorial_squarefree z
  have hm :=
    AGP.sieve_truncatedOptimal_mainSum_eq (Y := 0) (Q := 1) (a := 0) hp hz (windowSelberg z) rfl
  apply Eq.trans _ hm
  refine Finset.sum_congr rfl fun q hq ↦ ?_
  have hd := Nat.pos_of_mem_divisors hq
  rw [← AGP.progressionBoundingSieve_nu_eq_inv (Y := 0) (Q := 1) (a := 0) hp hd]
  rfl

/-- Separating the signed remainder from the exact main term yields
an upper bound suitable for smoothing before taking absolute values. -/
theorem signed_sieve_bound {z : ℕ} (hz : 1 ≤ z) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    survivorCount z a b ≤ (b - a) / windowSelberg z + sieveRemainder z a b := by
  have hw : windowWeight z 1 = 1 :=
    AGP.selbergDiagonal_inverseWeight_normalized (window_primorial_squarefree z) hz _ rfl
  have h :=
    BoundingSieve.siftedSum_le_sum_of_upperMoebius (s := intervalSieve a b z) _
      (BoundingSieve.upperMoebius_lambdaSquared _ hw)
  apply h.trans
  rw [← mul_one_div (b - a), ← window_weight_main hz, Finset.mul_sum, sieveRemainder, ←
    Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun q hq ↦ ?_
  change
    BoundingSieve.lambdaSquared (windowWeight z) q *
        (∑ n ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊, if q ∣ n then (1 : ℝ) else 0) ≤
      _
  rw [multiple_remainder ha hab (Nat.pos_of_mem_divisors hq), mul_add, mul_left_comm]

/-- Shift the expanded interval by the sum of two unit coordinates.
For 0 ≤ t ≤ 2 the original interval remains covered, and the
length is constant. Only the signed remainder depends on t. -/
theorem shifted_sieve_bound {z : ℕ} (hz : 1 ≤ z) {a b B t : ℝ} (hab : a ≤ b) (hb : 0 ≤ B)
    (ha : 2 * B ≤ a) (ht : t ∈ Set.Icc (0 : ℝ) 2) :
    survivorCount z a b ≤
      (b - a + 2 * B) / windowSelberg z + sieveRemainder z (a - 2 * B + B * t) (b + B * t) := by
  have hp := mul_nonneg hb ht.1
  have hc : a - 2 * B + B * t ≤ a := by linarith only [mul_le_mul_of_nonneg_left ht.2 hb]
  have hd := le_add_of_nonneg_right hp (a := b)
  apply (survivors_mono z hc hd).trans
  have h := signed_sieve_bound hz (add_nonneg (sub_nonneg.mpr ha) hp) (hc.trans (hab.trans hd))
  rwa [show b + B * t - (a - 2 * B + B * t) = b - a + 2 * B by ring] at h

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
