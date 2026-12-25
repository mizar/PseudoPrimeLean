/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.PsiSincOptimal
import PseudoPrime.AnalyticNumberTheory.Arithmetic.ChebyshevLcmBounds
import PseudoPrime.AnalyticNumberTheory.Arithmetic.ChebyshevSqrt81Million
import PseudoPrime.Analysis.LogTwoPrecise
import PseudoPrime.Analysis.PreciseLogBounds
import Mathlib.Analysis.Real.Pi.Bounds

/-! # Optimal sinc bound on the finite range through one million -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- At an integer endpoint, compare the fourth power of the lcm with
adjacent powers of two. This avoids a separate logarithm series at each node. -/
private theorem node (n k : ℕ)
    (h : 2 ^ k ≤ (Nat.lcmUpto n) ^ 4 ∧ (Nat.lcmUpto n) ^ 4 ≤ 2 ^ (k + 1)) :
    (k : ℝ) * 0.693147 ≤ 4 * Chebyshev.psi n ∧ 4 * Chebyshev.psi n ≤ ((k : ℝ) + 1) * 0.693148 := by
  have he := Arithmetic.psi_bounds_of_lcm_pow_two_scaled h.1 h.2
  norm_num only [Nat.cast_add, Nat.cast_one, Nat.cast_ofNat] at he
  exact
    ⟨(mul_le_mul_of_nonneg_left (by linarith only [Analysis.log_two_precise.1])
            (Nat.cast_nonneg k)).trans
        he.1,
      he.2.trans
        (mul_le_mul_of_nonneg_left (by linarith only [Analysis.log_two_precise.2])
          (add_nonneg (Nat.cast_nonneg k) zero_le_one))⟩

/-- Cross the two endpoints using monotonicity to bound the absolute
error by 11.34 throughout a closed real cell. -/
private theorem cell {a b k j x : ℝ} (hl : k * 0.693147 ≤ 4 * Chebyshev.psi a)
    (hu : 4 * Chebyshev.psi b ≤ (j + 1) * 0.693148) (h₁ : 4 * (b - 11.34) ≤ k * 0.693147)
    (h₂ : (j + 1) * 0.693148 ≤ 4 * (a + 11.34)) (ha : a ≤ x) (hb : x ≤ b) :
    |Chebyshev.psi x - x| ≤ 11.34 := by
  rw [abs_le]
  constructor
  · linarith only [hl, h₁, Chebyshev.psi_mono ha, hb]
  · linarith only [hu, h₂, Chebyshev.psi_mono hb, ha]

/-- Eleven endpoints give ten closed cells covering the interval from
223 to 300. The lcm tests are reduced by the kernel. -/
private theorem abs_to300 {x : ℝ} (hx : 223 ≤ x) (hu : x ≤ 300) :
    |Chebyshev.psi x - x| ≤ 11.34 := by
  have h223 := node 223 1251 (by decide +kernel)
  have h228 := node 228 1283 (by decide +kernel)
  have h233 := node 233 1345 (by decide +kernel)
  have h242 := node 242 1409 (by decide +kernel)
  have h255 := node 255 1447 (by decide +kernel)
  have h262 := node 262 1483 (by decide +kernel)
  have h268 := node 268 1515 (by decide +kernel)
  have h273 := node 273 1580 (by decide +kernel)
  have h280 := node 280 1612 (by decide +kernel)
  have h288 := node 288 1677 (by decide +kernel)
  have h300 := node 300 1726 (by decide +kernel)
  simp only [Nat.cast_ofNat] at h223 h228 h233 h242 h255 h262 h268 h273 h280 h288 h300
  rcases le_total x 228 with h | hx
  · exact cell h223.1 h228.2 (by norm_num only) (by norm_num only) hx h
  rcases le_total x 233 with h | hx
  · exact cell h228.1 h233.2 (by norm_num only) (by norm_num only) hx h
  rcases le_total x 242 with h | hx
  · exact cell h233.1 h242.2 (by norm_num only) (by norm_num only) hx h
  rcases le_total x 255 with h | hx
  · exact cell h242.1 h255.2 (by norm_num only) (by norm_num only) hx h
  rcases le_total x 262 with h | hx
  · exact cell h255.1 h262.2 (by norm_num only) (by norm_num only) hx h
  rcases le_total x 268 with h | hx
  · exact cell h262.1 h268.2 (by norm_num only) (by norm_num only) hx h
  rcases le_total x 273 with h | hx
  · exact cell h268.1 h273.2 (by norm_num only) (by norm_num only) hx h
  rcases le_total x 280 with h | hx
  · exact cell h273.1 h280.2 (by norm_num only) (by norm_num only) hx h
  rcases le_total x 288 with h | hx
  · exact cell h280.1 h288.2 (by norm_num only) (by norm_num only) hx h
  exact cell h288.1 h300.2 (by norm_num only) (by norm_num only) hx hu

/-- A tangent to log at a ≥ 4 gives a lower bound for the second factor
of the sinc polynomial at every larger logarithmic height. -/
private theorem factor_lower {a L : ℝ} (ha : 4 ≤ a) (h : a ≤ L) :
    a - 4 * Real.log a ≤ L - 4 * Real.log L := by
  have hp : 0 < a := by linarith only [ha]
  have hl := hp.trans_le h
  have ht := Real.log_le_sub_one_of_pos (div_pos hl hp)
  rw [Real.log_div hl.ne' hp.ne', le_sub_iff_add_le, le_div_iff₀ hp] at ht
  have hd := mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr (Real.log_le_log hp h))
  linarith only [ht, hd]

/-- A lower bound on log height and an upper bound on its iterated log
give a constant lower bound for the optimal sinc term above that height. -/
private theorem sinc_lower {a z r L : ℝ} (ha : 4 ≤ a) (hl : a ≤ L) (hz : Real.log a ≤ z)
    (hr : 0 ≤ r) (hc : 0 ≤ a - 4 * z + 4.9238)
    (ht : r * (8 * 3.141593) ≤ a * (a - 4 * z + 4.9238)) : r ≤ sincLogBound psiSincOptimal L := by
  apply (le_div_iff₀ (mul_pos (by norm_num only : (0 : ℝ) < 8) Real.pi_pos)).mpr
  have hp := mul_le_mul_of_nonneg_left Real.pi_lt_d6.le hr
  apply le_trans (show r * (8 * Real.pi) ≤ a * (a - 4 * z + 4.9238) by linarith only [hp, ht])
  exact
    mul_le_mul hl (by linarith only [factor_lower ha hl, hz, psiSincOptimal_bounds.1]) hc
      (by linarith only [ha, hl])

/-- On the first interval after the jump the optimal sinc term exceeds
0.76, as follows from log 223 ≥ 5.4 and log 5.4 ≤ 1.69. -/
private theorem lower_from223 {x : ℝ} (hx : 223 ≤ x) :
    0.76 ≤ sincLogBound psiSincOptimal (Real.log x) := by
  have h :=
    Analysis.rational_precise_log_check_sound (N := 223) (j := 8) (n := 8) (lo := 54 / 10) (hi := 6)
      (by decide +kernel)
  have hz :=
    Analysis.rational_precise_log_check_sound (N := 54 / 10) (j := 3) (n := 12) (lo := 1) (hi :=
      169 / 100) (by decide +kernel)
  norm_num only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_one] at h hz
  exact
    sinc_lower (by norm_num only) (h.1.trans (Real.log_le_log (by norm_num only) hx)) hz.2
      (by norm_num only) (by norm_num only) (by norm_num only)

/-- From 300 onward log 300 ≥ 5.7 and log 5.7 ≤ 1.75 let the existing
0.81 estimate imply the optimal sinc inequality through one million. -/
private theorem lower_from300 {x : ℝ} (hx : 300 ≤ x) :
    81 / 100 ≤ sincLogBound psiSincOptimal (Real.log x) := by
  have h :=
    Analysis.rational_precise_log_check_sound (N := 300) (j := 8) (n := 10) (lo := 57 / 10) (hi :=
      6) (by decide +kernel)
  have hz :=
    Analysis.rational_precise_log_check_sound (N := 57 / 10) (j := 3) (n := 12) (lo := 1) (hi :=
      175 / 100) (by decide +kernel)
  norm_num only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_one] at h hz
  exact
    sinc_lower (by norm_num only) (h.1.trans (Real.log_le_log (by norm_num only) hx)) hz.2
      (by norm_num only) (by norm_num only) (by norm_num only)

/-- Without RH, the optimal sinc inequality holds from 101 to one million.
Use the left-limit comparison, the ten cells, then the uniform 0.81 estimate. -/
theorem psi_sinc_optimal_million {x : ℝ} (hx : 101 ≤ x) (hu : x ≤ 1000000) :
    |Chebyshev.psi x - x| / Real.sqrt x ≤ sincLogBound psiSincOptimal (Real.log x) := by
  rcases le_total x 223 with h | h
  · exact psi_sinc_optimal_to223 hx h
  rcases le_total x 300 with hl | hl
  · apply le_trans _ (lower_from223 h)
    apply (div_le_iff₀ (Real.sqrt_pos.mpr (by linarith only [hx]))).mpr
    have hs : 14.93 ≤ Real.sqrt x := Real.le_sqrt_of_sq_le (by linarith only [h])
    linarith only [hs, abs_to300 h hl]
  exact (Arithmetic.psi81_million (by linarith only [hx]) hu).trans (lower_from300 hl)

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
