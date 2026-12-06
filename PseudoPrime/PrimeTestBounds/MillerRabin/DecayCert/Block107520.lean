/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedDecayTerminal

import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedDecayTerminal

/-! # Verify the terminal sample of the decay interval at 107520 -/

public section
namespace PseudoPrime.PrimeTestBounds.MillerRabin.DecayCert


-- The check traverses up to 1024 rounded updates without packing the digits.
set_option maxRecDepth 8192 in
set_option cbv.maxSteps 1000000 in
/-- Check the terminal value of this segment of the rounded recurrence. -/
private theorem step107520 : refinedDecayTerminal 1024 41236166408522 = 39225054840998 := by
  decide_cbv


-- The check traverses up to 1024 rounded updates without packing the digits.
set_option maxRecDepth 8192 in
set_option cbv.maxSteps 1000000 in
/-- Check the terminal value of this segment of the rounded recurrence. -/
private theorem step108544 : refinedDecayTerminal 1024 39225054840998 = 37312026342031 := by
  decide_cbv


-- The check traverses up to 1024 rounded updates without packing the digits.
set_option maxRecDepth 8192 in
set_option cbv.maxSteps 1000000 in
/-- Check the terminal value of this segment of the rounded recurrence. -/
private theorem step109568 : refinedDecayTerminal 1024 37312026342031 = 35492297343934 := by
  decide_cbv


-- The check traverses up to 1024 rounded updates without packing the digits.
set_option maxRecDepth 8192 in
set_option cbv.maxSteps 1000000 in
/-- Check the terminal value of this segment of the rounded recurrence. -/
private theorem step110592 : refinedDecayTerminal 1024 35492297343934 = 33761317576336 := by
  decide_cbv


/-- Compose the two verified terminal values. -/
private theorem join107520_2048 :
    refinedDecayTerminal 2048 41236166408522 = 37312026342031 := by
  rw [show (2048 : ℕ) = 1024 + 1024 by decide,
    refined_decay_terminal_append, step107520, step108544]


/-- Compose the two verified terminal values. -/
private theorem join109568_2048 :
    refinedDecayTerminal 2048 37312026342031 = 33761317576336 := by
  rw [show (2048 : ℕ) = 1024 + 1024 by decide,
    refined_decay_terminal_append, step109568, step110592]


/-- Compose the two verified terminal values. -/
private theorem join107520_4096 :
    refinedDecayTerminal 4096 41236166408522 = 33761317576336 := by
  rw [show (4096 : ℕ) = 2048 + 2048 by decide,
    refined_decay_terminal_append, join107520_2048, join109568_2048]


/-- The terminal value supplies the starting sample of the next interval. -/
theorem terminal107520 : refinedDecayTerminal 4096 41236166408522 = 33761317576336 :=
  join107520_4096

end PseudoPrime.PrimeTestBounds.MillerRabin.DecayCert
