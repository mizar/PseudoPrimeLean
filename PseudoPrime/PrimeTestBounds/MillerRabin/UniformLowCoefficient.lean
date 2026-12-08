/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.CoefficientFactorDispatch
import PseudoPrime.PrimeTestBounds.MillerRabin.KorseltClassification
import PseudoPrime.PrimeTest.MillerRabin.Computation.RejectCertificate
import Mathlib.Analysis.Complex.ExponentialBounds

/-! # The six finite uniform Korselt inputs through logarithm 15.24 -/

public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The logarithmic cutoff 15.24 is below the existing classification limit. -/
private theorem le_pow22_of_log_low {n : ℕ} (hn : 1 < n) (hL : Real.log n ≤ 381 / 25) :
    n ≤ 2 ^ 22 := by
  have ht : (381 / 25 : ℝ) ≤ Real.log ((2 ^ 22 : ℕ) : ℝ) := by
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
    norm_num only [Nat.cast_ofNat]
    linarith only [Real.log_two_gt_d9]
  exact
    Nat.cast_le.mp
      ((Real.log_le_log_iff (Nat.cast_pos.mpr (Nat.zero_lt_of_lt hn))
            (Nat.cast_pos.mpr (pow_pos (by decide) 22))).mp
        (hL.trans ht))

/-- A successful rejection certificate at a prime through three gives a fixed witness bound. -/
private theorem reject_cert_le_three {n a s d : ℕ} (hn : 1 < n) (ha : a.Prime) (h3 : a ≤ 3)
    (hc : PrimeTest.mrCertificateRejectData n a s d = true) : HasRejectingPrime n 3 := by
  exact ⟨a, ha, Nat.cast_le.mpr h3, PrimeTest.mrCertificateRejectData_sound hn hc⟩

/-- Reuse the existing six-input classification through `2^22` and check
prime bases two and three using their explicit bounded-decomposition certificates. -/
theorem uniform_witness_three_1524 {n : ℕ} (hn : 1 < n) (hu : UniformKorseltTriple n)
    (hL : Real.log n ≤ 381 / 25) : HasRejectingPrime n 3 := by
  have hcases := uniformKorselt_le_pow22_cases hu (le_pow22_of_log_low hn hL)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hcases
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl
  · exact
      reject_cert_le_three (a := 2) (s := 1) (d := 4455) hn (by decide) (by decide)
        (by decide +kernel)
  · exact
      reject_cert_le_three (a := 3) (s := 2) (d := 78705) hn (by decide) (by decide)
        (by decide +kernel)
  · exact
      reject_cert_le_three (a := 3) (s := 2) (d := 7335) hn (by decide) (by decide)
        (by decide +kernel)
  · exact
      reject_cert_le_three (a := 2) (s := 1) (d := 512325) hn (by decide) (by decide)
        (by decide +kernel)
  · exact
      reject_cert_le_three (a := 2) (s := 3) (d := 51255) hn (by decide) (by decide)
        (by decide +kernel)
  · exact
      reject_cert_le_three (a := 2) (s := 1) (d := 576135) hn (by decide) (by decide)
        (by decide +kernel)

/-- Uniform Korselt triples satisfy coefficient four twenty-fifths from logarithm
eight through 15.24, where the six-input classification applies. -/
theorem uniform_bound_8_to_1524 : BoundOn UniformKorseltTriple (4 / 25) 8 (381 / 25) := by
  apply
    BoundOn.of_fixed (B := 3) (by norm_num only) (by norm_num only)
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat])
  intro n hn _ _ hu _ hL
  exact uniform_witness_three_1524 hn hu (by simpa only [Rat.cast_div, Rat.cast_ofNat] using hL)

end PseudoPrime.PrimeTestBounds.MillerRabin
