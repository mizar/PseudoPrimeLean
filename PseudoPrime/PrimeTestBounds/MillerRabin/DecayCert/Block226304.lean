/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedDecayTerminal

import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedDecayTerminal

/-! # Verify the terminal sample of the decay interval at 226304 -/

public section
namespace PseudoPrime.PrimeTestBounds.MillerRabin.DecayCert


-- The check traverses up to 1024 rounded updates without packing the digits.
set_option maxRecDepth 8192 in
set_option cbv.maxSteps 1000000 in
/-- Check the terminal value of this segment of the rounded recurrence. -/
private theorem step226304 : refinedDecayTerminal 1024 124844751122 = 118756000766 := by
  decide_cbv


-- The check traverses up to 1024 rounded updates without packing the digits.
set_option maxRecDepth 8192 in
set_option cbv.maxSteps 1000000 in
/-- Check the terminal value of this segment of the rounded recurrence. -/
private theorem step227328 : refinedDecayTerminal 1024 118756000766 = 112964202258 := by
  decide_cbv


-- The check traverses up to 1024 rounded updates without packing the digits.
set_option maxRecDepth 8192 in
set_option cbv.maxSteps 1000000 in
/-- Check the terminal value of this segment of the rounded recurrence. -/
private theorem step228352 : refinedDecayTerminal 1024 112964202258 = 107454873105 := by
  decide_cbv


-- The check traverses up to 1024 rounded updates without packing the digits.
set_option maxRecDepth 8192 in
set_option cbv.maxSteps 1000000 in
/-- Check the terminal value of this segment of the rounded recurrence. -/
private theorem step229376 : refinedDecayTerminal 1024 107454873105 = 102214237088 := by
  decide_cbv


/-- Compose the two verified terminal values. -/
private theorem join226304_2048 :
    refinedDecayTerminal 2048 124844751122 = 112964202258 := by
  rw [show (2048 : ℕ) = 1024 + 1024 by decide,
    refined_decay_terminal_append, step226304, step227328]


/-- Compose the two verified terminal values. -/
private theorem join228352_2048 :
    refinedDecayTerminal 2048 112964202258 = 102214237088 := by
  rw [show (2048 : ℕ) = 1024 + 1024 by decide,
    refined_decay_terminal_append, step228352, step229376]


/-- Compose the two verified terminal values. -/
private theorem join226304_4096 :
    refinedDecayTerminal 4096 124844751122 = 102214237088 := by
  rw [show (4096 : ℕ) = 2048 + 2048 by decide,
    refined_decay_terminal_append, join226304_2048, join228352_2048]


/-- The terminal value supplies the starting sample of the next interval. -/
theorem terminal226304 : refinedDecayTerminal 4096 124844751122 = 102214237088 :=
  join226304_4096

end PseudoPrime.PrimeTestBounds.MillerRabin.DecayCert
