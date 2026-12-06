/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedDecayTerminal

import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedDecayTerminal

/-! # Verify the terminal sample of the decay interval at 66560 -/

public section
namespace PseudoPrime.PrimeTestBounds.MillerRabin.DecayCert


-- The check traverses up to 1024 rounded updates without packing the digits.
set_option maxRecDepth 8192 in
set_option cbv.maxSteps 1000000 in
/-- Check the terminal value of this segment of the rounded recurrence. -/
private theorem step66560 : refinedDecayTerminal 1024 304696347018533 = 289836130819021 := by
  decide_cbv


-- The check traverses up to 1024 rounded updates without packing the digits.
set_option maxRecDepth 8192 in
set_option cbv.maxSteps 1000000 in
/-- Check the terminal value of this segment of the rounded recurrence. -/
private theorem step67584 : refinedDecayTerminal 1024 289836130819021 = 275700655915759 := by
  decide_cbv


-- The check traverses up to 1024 rounded updates without packing the digits.
set_option maxRecDepth 8192 in
set_option cbv.maxSteps 1000000 in
/-- Check the terminal value of this segment of the rounded recurrence. -/
private theorem step68608 : refinedDecayTerminal 1024 275700655915759 = 262254576258611 := by
  decide_cbv


-- The check traverses up to 1024 rounded updates without packing the digits.
set_option maxRecDepth 8192 in
set_option cbv.maxSteps 1000000 in
/-- Check the terminal value of this segment of the rounded recurrence. -/
private theorem step69632 : refinedDecayTerminal 1024 262254576258611 = 249464269644671 := by
  decide_cbv


/-- Compose the two verified terminal values. -/
private theorem join66560_2048 :
    refinedDecayTerminal 2048 304696347018533 = 275700655915759 := by
  rw [show (2048 : ℕ) = 1024 + 1024 by decide,
    refined_decay_terminal_append, step66560, step67584]


/-- Compose the two verified terminal values. -/
private theorem join68608_2048 :
    refinedDecayTerminal 2048 275700655915759 = 249464269644671 := by
  rw [show (2048 : ℕ) = 1024 + 1024 by decide,
    refined_decay_terminal_append, step68608, step69632]


/-- Compose the two verified terminal values. -/
private theorem join66560_4096 :
    refinedDecayTerminal 4096 304696347018533 = 249464269644671 := by
  rw [show (4096 : ℕ) = 2048 + 2048 by decide,
    refined_decay_terminal_append, join66560_2048, join68608_2048]


/-- The terminal value supplies the starting sample of the next interval. -/
theorem terminal66560 : refinedDecayTerminal 4096 304696347018533 = 249464269644671 :=
  join66560_4096


/-- The first decay interval starts at the verified spline bridge sample. -/
theorem first_interval :
    (refinedPackInterval 66560 4096, refinedSplineSample 70657) =
      ((refinedPackDecay 4096 304696347018533).1, 249464269644671) :=
  refined_decay_interval_of_terminal (by decide) (by decide) refined_spline_bridge terminal66560

end PseudoPrime.PrimeTestBounds.MillerRabin.DecayCert
