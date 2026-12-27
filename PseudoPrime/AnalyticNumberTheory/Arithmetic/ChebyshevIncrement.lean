/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.Arithmetic.ChebyshevIntervalPrefix
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Chebyshev increments on arbitrary real intervals -/

@[expose] public section

namespace PseudoPrime.AnalyticNumberTheory.Arithmetic

/-- A real interval (x,y] with 1 ≤ x ≤ y contains at most
y-x+1 integers, each with von Mangoldt weight at most log y.
Use the existing prefix identity and both floor inequalities so
that prime-power endpoints are counted on the correct side. -/
theorem psi_increment_le {x y : ℝ} (hx : 1 ≤ x) (hy : x ≤ y) :
    Chebyshev.psi y - Chebyshev.psi x ≤ (y - x + 1) * Real.log y := by
  have hn := Nat.floor_mono hy
  have hz := zero_le_one.trans (hx.trans hy)
  have ht (i : ℕ) (hi : i ∈ Finset.Ioc ⌊x⌋₊ ⌊y⌋₊) :
    ArithmeticFunction.vonMangoldt i ≤ Real.log y := by
    obtain ⟨hl, hr⟩ := Finset.mem_Ioc.mp hi
    exact
      (ArithmeticFunction.vonMangoldt_le_log (n := i)).trans
        (Real.log_le_log (Nat.cast_pos.mpr ((Nat.zero_le _).trans_lt hl))
          ((Nat.cast_le.mpr hr).trans (Nat.floor_le hz)))
  rw [Chebyshev.psi_eq_psi_coe_floor y, Chebyshev.psi_eq_psi_coe_floor x, ←
    psi_prefix_add_interval hn, add_sub_cancel_left]
  refine (Finset.sum_le_card_nsmul _ _ _ ht).trans ?_
  rw [nsmul_eq_mul, Nat.card_Ioc, Nat.cast_sub hn]
  exact
    mul_le_mul_of_nonneg_right (by linarith only [Nat.lt_floor_add_one x, Nat.floor_le hz])
      (Real.log_nonneg (hx.trans hy))

/-- For 1 ≤ x ≤ y, any D bounding y-x and any B ≥ 1 above log y
bound the change in psi(t)-t by (D+1)B. The lower direction uses
monotonicity of psi, while the upper direction counts increments. -/
theorem psi_error_increment {x y D B : ℝ} (hx : 1 ≤ x) (hy : x ≤ y) (hd : y - x ≤ D) (hb : 1 ≤ B)
    (hl : Real.log y ≤ B) : |Chebyshev.psi y - y - (Chebyshev.psi x - x)| ≤ (D + 1) * B := by
  have hp := sub_nonneg.mpr hy
  have he :=
    (psi_increment_le hx hy).trans
      (mul_le_mul_of_nonneg (add_le_add_left hd 1) hl (add_nonneg hp zero_le_one)
        (zero_le_one.trans hb))
  have ht := le_mul_of_one_le_right (add_nonneg (hp.trans hd) zero_le_one) hb
  exact abs_le.mpr ⟨by linarith only [ht, hd, Chebyshev.psi_mono hy], by linarith only [he, hp]⟩

end PseudoPrime.AnalyticNumberTheory.Arithmetic
