/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.QuarterScaleOneAbel

/-! # The low interval in the interior Abel bound -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The weighted contribution of Chebyshev's psi on the interval from 1 to 17.
It supplements the lower bound obtained by integrating the certified psi envelope above 17. -/
noncomputable def interiorLowIntegral (a r : ℝ) : ℝ :=
  ∫ t in (1 : ℝ)..17,
    (t ^ (-3 / 2 : ℝ) * (3 * a + 1 - Real.log r - Real.log t / 2)) * Chebyshev.psi t

/-- The finite Mangoldt sum with logarithmic moment k on indices from 2 to 17.
The term at 17 cancels against the upper boundary in the Abel identity. -/
noncomputable def interiorLowMoment (k : ℕ) : ℝ :=
  ∑ n ∈ Finset.Ioc (1 : ℕ) 17,
    (n : ℝ) ^ (-1 / 2 : ℝ) * ArithmeticFunction.vonMangoldt n * Real.log n ^ k

/-- For any width and radius, the low interval contributes a linear function of
the shifted width. Abel summation supplies the two moments and the boundary at 17. -/
theorem interior_low_integral_eq (a r : ℝ) :
    interiorLowIntegral a r =
      (interiorLowMoment 0 - (17 : ℝ) ^ (-1 / 2 : ℝ) * Chebyshev.psi 17) *
            (6 * a - 2 * Real.log r) -
          interiorLowMoment 1 +
        (17 : ℝ) ^ (-1 / 2 : ℝ) * Chebyshev.psi 17 * Real.log 17 := by
  have h17 : (1 : ℝ) ≤ 17 := by norm_num only
  have h :=
    quarter_scale_one_mangoldt_abel (a := 3 * a - Real.log r) (u := 1) (v := 17) (by norm_num only)
      h17
  have hfloor : ⌊(17 : ℝ)⌋₊ = 17 := by norm_num only [Nat.floor_ofNat]
  simp only [Nat.floor_one, hfloor, Chebyshev.psi_one, mul_zero, sub_zero] at h
  have hneg :
    (fun t : ℝ ↦
        (t ^ (-3 / 2 : ℝ) * (Real.log t / 2 - (3 * a - Real.log r) - 1)) * Chebyshev.psi t) =
      fun t ↦
      -((t ^ (-3 / 2 : ℝ) * (3 * a + 1 - Real.log r - Real.log t / 2)) * Chebyshev.psi t) := by
    funext t
    ring
  rw [hneg, MeasureTheory.integral_neg, sub_neg_eq_add, ← intervalIntegral.integral_of_le h17, ←
    interiorLowIntegral] at h
  have hsum :
    (∑ n ∈ Finset.Ioc (1 : ℕ) 17,
        ((2 * (3 * a - Real.log r) - Real.log n) * (n : ℝ) ^ (-1 / 2 : ℝ)) *
          ArithmeticFunction.vonMangoldt n) =
      (6 * a - 2 * Real.log r) * interiorLowMoment 0 - interiorLowMoment 1 := by
    simp only [interiorLowMoment, pow_zero, pow_one, mul_one, Finset.mul_sum,
      ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro n _
    ring
  rw [hsum] at h
  calc
    interiorLowIntegral a r =
        (6 * a - 2 * Real.log r) * interiorLowMoment 0 - interiorLowMoment 1 -
          ((2 * (3 * a - Real.log r) - Real.log 17) * (17 : ℝ) ^ (-1 / 2 : ℝ)) * Chebyshev.psi 17 :=
      by linarith only [h]
    _ = _ := by ring

end PseudoPrime.PrimeTestBounds.MillerRabin
