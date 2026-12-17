/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.QuarterCriterion
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import PseudoPrime.Analysis.LogTaylorBounds

/-! # A logarithmically corrected prime witness cutoff -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- At natural log height L the correction subtracts 2.888 log(1 + L/5.569)/L
from 0.2713. This coefficient is used above the constant floor of 0.16. -/
noncomputable def fixedShortCoeff (L : ℝ) : ℝ :=
  0.2713 - 2.888 / L * Real.log (1 + L / 5.569)

/-- The search bound at log height L includes base two and uses the larger
of 0.16 and the corrected coefficient multiplying the square of L. -/
noncomputable def fixedShortCutoff (L : ℝ) : ℝ :=
  max 2 (L ^ 2 * max 0.16 (fixedShortCoeff L))

/-- The corrected coefficient increases on the positive half-line.
Apply concavity of log to the chord starting at one, then divide by height. -/
theorem fixedShortCoeff_mono : MonotoneOn fixedShortCoeff (Set.Ioi 0) := by
  intro x hx y hy hxy
  change 0 < x at hx
  change 0 < y at hy
  have ha := div_nonneg hx.le hy.le
  have hb := sub_nonneg.mpr ((div_le_one hy).mpr hxy)
  have hp : 0 < 1 + y / 5.569 := add_pos one_pos (div_pos hy (by norm_num only))
  have h :=
    strictConcaveOn_log_Ioi.concaveOn.2 (Set.mem_Ioi.mpr hp) (Set.mem_Ioi.mpr one_pos) ha hb
      (by ring)
  simp only [smul_eq_mul, Real.log_one, mul_zero, add_zero, mul_one] at h
  rw [show x / y * (1 + y / 5.569) + (1 - x / y) = 1 + x / 5.569
      by
      rw [mul_add, mul_one, ← mul_div_assoc, div_mul_cancel₀ _ hy.ne']
      ring] at h
  have ht : Real.log (1 + y / 5.569) / y ≤ Real.log (1 + x / 5.569) / x := by
    apply (le_div_iff₀ hx).mpr
    rw [div_mul_eq_mul_div] at h
    rw [div_mul_eq_mul_div, mul_comm]
    exact h
  unfold fixedShortCoeff
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, mul_div_assoc, mul_div_assoc]
  exact sub_le_sub_left (mul_le_mul_of_nonneg_left ht (by norm_num only)) _

/-- A witness at a smaller coefficient suffices for the corrected cutoff.
This transfers each of the closed prefix estimates to the common target. -/
theorem HasRejectingPrime.fixedShort {n : ℕ} {c : ℝ}
    (hw : HasRejectingPrime n (max 2 (c * Real.log n ^ 2)))
    (hc : c ≤ max 0.16 (fixedShortCoeff (Real.log n))) :
    HasRejectingPrime n (fixedShortCutoff (Real.log n)) := by
  apply hw.mono
  unfold fixedShortCutoff
  rw [mul_comm c]
  exact max_le_max le_rfl (mul_le_mul_of_nonneg_left hc (sq_nonneg _))

/-- For positive log height the cutoff stays within the log-square
prime-pass bound since the logarithmic correction is nonnegative. -/
theorem fixedShortCutoff_le {L : ℝ} (hl : 0 < L) : fixedShortCutoff L ≤ max 2 (L ^ 2) := by
  have hn :=
    Real.log_nonneg
      (le_add_of_nonneg_right (div_nonneg hl.le (by norm_num only : (0 : ℝ) ≤ 5.569)) :
        1 ≤ 1 + L / 5.569)
  have hc : fixedShortCoeff L ≤ 1 :=
    (sub_le_self _ (mul_nonneg (div_nonneg (by norm_num only) hl.le) hn)).trans (by norm_num only)
  exact max_le_max le_rfl (mul_le_of_le_one_right (sq_nonneg _) (max_le (by norm_num only) hc))

/-- For odd n greater than one a composite witness at the corrected cutoff
gives the primality criterion. The reverse implication uses the log-square bound. -/
theorem fixedShort_criterion_of_witness {n : ℕ} (hn : 1 < n) (ho : Odd n)
    (hw : ¬n.Prime → HasRejectingPrime n (fixedShortCutoff (Real.log n))) :
    (∀ p : ℕ,
        p.Prime →
          (p : ℝ) ≤ fixedShortCutoff (Real.log n) →
          PrimeTest.StrongMillerRabinPass n (p : ZMod n)) ↔
      n.Prime := by
  refine ⟨fun h ↦ Classical.byContradiction fun hc ↦ ?_, fun hp p hprime hb ↦ ?_⟩
  · obtain ⟨p, hp, hb, hf⟩ := hw hc
    exact hf (h p hp hb)
  exact
    prime_pass_of_log_sq ho hp hprime
      (hb.trans (fixedShortCutoff_le (Real.log_pos (by exact_mod_cast hn))))

/-- A rational upper bound for the logarithm certifies a lower coefficient
at height a. Monotonicity extends the comparison to all higher inputs. -/
theorem fixedShortCoeff_from {a c : ℚ} {L : ℝ} (ha : 0 < a) (hL : (a : ℝ) ≤ L) (j : ℕ)
    (h :
      Analysis.rationalLogIntervalCheck (1 + a / (5569 / 1000)) j 16 0
          ((2713 / 10000 - c) * a / (361 / 125)) =
        true) :
    (c : ℝ) ≤ fixedShortCoeff L := by
  have hp : 0 < (a : ℝ) := Rat.cast_pos.mpr ha
  refine le_trans ?_ (fixedShortCoeff_mono hp (hp.trans_le hL) hL)
  have hb := (Analysis.rationalLogIntervalCheck_sound h).2
  simp only [Rat.cast_add, Rat.cast_one, Rat.cast_div, Rat.cast_ofNat, Rat.cast_mul,
    Rat.cast_sub] at hb
  unfold fixedShortCoeff
  rw [show (5.569 : ℝ) = 5569 / 1000 by norm_num only, le_sub_comm, div_mul_eq_mul_div,
    div_le_iff₀ hp]
  linarith only [hb]

end PseudoPrime.PrimeTestBounds.MillerRabin
