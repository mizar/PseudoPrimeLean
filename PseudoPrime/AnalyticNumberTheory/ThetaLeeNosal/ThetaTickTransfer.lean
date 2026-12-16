/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal.ThetaTickBand
import PseudoPrime.AnalyticNumberTheory.JointChebyshev.SharpTheta
import Mathlib.Tactic.Linarith

/-! # Transfer from integer theta ticks to the improved logarithmic envelope -/

public section

namespace PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal

/-- The normalized lower theta bound with margin 35/1000 at a real point.
This is the common conclusion of the sieve bands and the analytic estimate. -/
@[expose]
def thetaLowerMargin (x : ℝ) : Prop :=
  (x - Chebyshev.theta x) / Real.sqrt x ≤
    Real.log x * (Real.log x - Real.log (Real.log x)) / (8 * Real.pi) - 35 / 1000

/-- Discard the positive margin to recover the classical coefficient. -/
theorem thetaLowerMargin.weaken {x : ℝ} (h : thetaLowerMargin x) :
    (x - Chebyshev.theta x) / Real.sqrt x ≤
      Real.log x * (Real.log x - Real.log (Real.log x)) / (8 * Real.pi) := by
  unfold thetaLowerMargin at h
  exact h.trans (sub_le_self _ (by norm_num only))

/-- On the closed interval from 2657 to one million, take the lower side of
the absolute error estimate supplied by the sharp joint certificate. -/
theorem lower_margin_million {x : ℝ} (hl : 2657 ≤ x) (hr : x ≤ 1000000) : thetaLowerMargin x := by
  have h := neg_le_abs (Chebyshev.theta x - x)
  rw [neg_sub] at h
  exact
    (div_le_div_of_nonneg_right h (Real.sqrt_nonneg x)).trans
      (JointChebyshev.theta_margin_million hl hr)

/-- Scale the joint terminal tick to the entrance format of the packed sieve. -/
theorem million_tick_le :
    ((998484095778466271 : ℕ) : ℝ) ≤ JointChebyshev.scale * Chebyshev.theta (1000000 : ℕ) := by
  have hs : (0 : ℝ) < JointChebyshev.scale := by
    norm_num only [JointChebyshev.scale, Nat.cast_pow, Nat.cast_ofNat]
  rw [Nat.cast_ofNat, Nat.cast_ofNat, mul_comm]
  exact (div_le_iff₀ hs).mp JointChebyshev.theta_million_tick

/-- Given a band estimate with coefficient c, compare c plus the margin at a
single logarithm tick. The comparison holds at every real point to its right. -/
theorem margin_of_tick {n m c : ℕ} {x : ℝ} (hn : 0 < n) (hx : (n : ℝ) ≤ x)
    (hp : x - Chebyshev.theta x ≤ c * Real.sqrt x)
    (ht :
      JointChebyshev.scale * m ≤
        1000 *
          (JointChebyshev.primeTicks JointChebyshev.gridTicks (JointChebyshev.gridTicks 32) n).1)
    (hm : (2 : ℝ) ≤ m / 1000)
    (hnum :
      8 * (22 / 7) * ((c : ℝ) + 35 / 1000) ≤ (m / 1000 : ℝ) * (7 / 8 * (m / 1000 : ℝ) - 27 / 25)) :
    thetaLowerMargin x := by
  have hc : (0 : ℝ) ≤ c + 35 / 1000 := by linarith only [Nat.cast_nonneg (α := ℝ) c]
  have he := JointChebyshev.coefficient_from_ticks hn hx ht hm hc hnum
  have hs := Real.sqrt_pos.mpr ((Nat.cast_pos.mpr hn).trans_le hx)
  exact ((div_le_iff₀ hs).2 hp).trans (le_sub_iff_add_le.mpr he)

/-- The first coefficient 6 is sufficient from one million. Apply the
entrance logarithm check once, independently of the number of packed tiles. -/
theorem margin_of_six {x : ℝ} (hx : 1000000 ≤ x)
    (hp : x - Chebyshev.theta x ≤ ((6 : ℕ) : ℝ) * Real.sqrt x) : thetaLowerMargin x := by
  exact
    margin_of_tick (n := 1000000) (m := 13815) (by decide) hx hp (by decide +kernel)
      (by norm_num only) (by norm_num only)

end PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal
