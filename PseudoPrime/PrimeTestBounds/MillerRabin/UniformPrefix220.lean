/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.UniformPrefix120
import PseudoPrime.PrimeTestBounds.MillerRabin.UniformAnalyticRadius
import PseudoPrime.PrimeTestBounds.MillerRabin.UniformAnalyticWitness
import PseudoPrime.PrimeTestBounds.MillerRabin.UniformGap230First
import PseudoPrime.PrimeTestBounds.MillerRabin.UniformGap230Rest
import PseudoPrime.AnalyticNumberTheory.Cert.Chebyshev.Joint.Psi81FirstHigh
import PseudoPrime.AnalyticNumberTheory.Cert.Chebyshev.Joint.HighBatch6539

/-! # Uniform Korselt coverage through logarithm 220 -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The first two high batches and the low prefix supply the four-fifths
Chebyshev bound needed up to the square of radius 106. -/
private theorem psi80_lt_11539 {x : ℝ} (hl : 1423 ≤ x) (hu : x < 11539) :
    |Chebyshev.psi x - x| ≤ (4 / 5 : ℝ) * Real.sqrt x := by
  rcases lt_or_ge x 6539 with h | h
  · exact AnalyticNumberTheory.Cert.Chebyshev.Joint.psi_80_lt_6539 hl h
  have hh :=
    AnalyticNumberTheory.Cert.Chebyshev.Joint.batch6539
      AnalyticNumberTheory.Cert.Chebyshev.Joint.first_high_prefix.1
  exact
    (hh.2 x (by simpa only [Nat.cast_ofNat] using h) (by simpa only [Nat.cast_ofNat] using hu)).1

/-- Under GRH the positive central gap supplies the stronger coefficient
0.23 for uniform Korselt triples with logarithm between 120 and 220. -/
public theorem uniform_bound_120_to_220 : BoundOn UniformKorseltTriple (23 / 100) 120 220 := by
  intro n hn ho _ hu hg ha hb
  have hL : Real.log n ∈ Set.Icc (120 : ℝ) 220 :=
    ⟨by simpa only [Rat.cast_ofNat] using ha, by simpa only [Rat.cast_ofNat] using hb⟩
  let r := Real.sqrt (23 / 100) * Real.log n
  have hr : r ∈ Set.Icc (57 : ℝ) 106 :=
    radius_mem_Icc (by norm_num only) (by norm_num only) (by norm_num only) (by norm_num only) hL
      (by norm_num only) (by norm_num only)
  have hτ : Real.log n ≤ 2.08514414057075 * r :=
    log_le_mul_radius (by norm_num only) (by norm_num only)
      ((by norm_num only : (0 : ℝ) ≤ 120).trans hL.1) (by norm_num only)
  have hr0 : 0 ≤ r := (by norm_num only : (0 : ℝ) ≤ 57).trans hr.1
  have hr1 : 1 ≤ r := (by norm_num only : (1 : ℝ) ≤ 57).trans hr.1
  have hlo := pow_le_pow_left₀ (by norm_num only : (0 : ℝ) ≤ 57) hr.1 2
  have hhi := pow_le_pow_left₀ hr0 hr.2 2
  have hpsi := psi80_lt_11539 (hlo.trans' (by norm_num only)) (hhi.trans_lt (by norm_num only))
  have h625 : (625 : ℝ) ≤ r ^ 2 := (by norm_num only : (625 : ℝ) ≤ 57 ^ 2).trans hlo
  rw [Real.sqrt_sq hr0] at hpsi
  have getWitness {η : ℝ} (hη : 0 ≤ η) (hψ : -(η * r) ≤ Chebyshev.psi (r ^ 2) - r ^ 2)
    (hgap : 0 < uniformAnalyticGap η 2.08514414057075 r) : HasRejectingPrime n (r ^ 2) :=
    uniform_witness_of_gap hn ho hu hg hη (by norm_num only) hr1 h625 hτ hψ hgap
  have hw : HasRejectingPrime n (r ^ 2) := by
    rcases le_total r (69.77934866420007 : ℝ) with h | h
    · apply getWitness (η := 0.81) (by norm_num only)
      · have hh := mul_le_mul_of_nonneg_right (by norm_num only : (4 / 5 : ℝ) ≤ 0.81) hr0
        exact (neg_le_neg hh).trans (abs_le.mp hpsi).1
      · exact
          (by norm_num only : (0 : ℝ) < 1.59309).trans
            (uniform_gap_230_first
              ⟨(by norm_num only : (25.41790707355741 : ℝ) ≤ 57).trans hr.1, h⟩)
    · exact
        getWitness (η := 4 / 5) (by norm_num only) (abs_le.mp hpsi).1
          ((by norm_num only : (0 : ℝ) < 0.13).trans (uniform_gap_230_to_106 ⟨h, hr.2⟩))
  have he : r ^ 2 = (23 / 100 : ℝ) * Real.log n ^ 2 := by
    dsimp only [r]
    rw [mul_pow, Real.sq_sqrt (by norm_num only)]
  rw [he] at hw
  simpa only [Rat.cast_div, Rat.cast_ofNat] using hw

/-- Widen the uniform coefficient 0.23 bound to the common coefficient 0.235
through the logarithmic endpoint 220. -/
public theorem uniform_bound_eight_to_220 : BoundOn UniformKorseltTriple (47 / 200) 8 220 := by
  exact (uniform_bound_eight_to_120.join uniform_bound_120_to_220 le_rfl).weaken (by norm_num only)

end PseudoPrime.PrimeTestBounds.MillerRabin
