/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedSplineSamples
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedSplineSamples
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs

/-! # Block certificates for the refined spline's decay energy -/

public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Starting at grid index `i` and height `a`, evaluate `n` consecutive
energy terms and return the following height. The decay recurrence is
used after the bridge, with the declared zero at the final endpoint. -/
def refinedDecayEnergyBlock (i : ℕ) (a : ℤ) (n : ℕ) : ℤ × ℤ :=
  refinedEnergyBlock i a n

/-- The declared bridge height supplies the starting value of the
decay energy certificate. -/
theorem refined_decay_energy_start : refinedSplineSample 66561 = 304696347018533 :=
  refined_spline_bridge

/-- Two checked energy blocks concatenate when the terminal height of
the first is the starting height of the second. -/
theorem refined_decay_energy_join {i m n : ℕ} {a b c x y : ℤ}
    (hl : refinedDecayEnergyBlock i a m = (x, b))
    (hr : refinedDecayEnergyBlock (i + m) b n = (y, c)) :
    refinedDecayEnergyBlock i a (m + n) = (x + y, c) := by
  unfold refinedDecayEnergyBlock at hl hr ⊢
  rw [refined_energy_block_append, hl]
  dsimp only
  rw [hr]

/-- A checked block started at the declared grid height evaluates the
actual signed adjacent products and twice the squared heights. -/
theorem refined_decay_energy_eq (i n : ℕ) :
    (refinedDecayEnergyBlock i (refinedSplineSample i) n).1 =
      ∑ j ∈ Finset.range n,
        (2 * refinedSplineSample (i + j) ^ 2 +
          refinedSplineSample (i + j) * refinedSplineSample (i + j + 1)) :=
  congrArg Prod.fst (refined_energy_block_eq i n)

end PseudoPrime.PrimeTestBounds.MillerRabin
