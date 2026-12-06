/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedDecayTerminal

import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedDecayTerminal

/-! # Verify the terminal sample of the decay interval at 259072 -/

public section
namespace PseudoPrime.PrimeTestBounds.MillerRabin.DecayCert


-- The check traverses up to 1024 rounded updates without packing the digits.
set_option maxRecDepth 8192 in
set_option cbv.maxSteps 1000000 in
/-- Check the terminal value of this segment of the rounded recurrence. -/
private theorem step259072 : refinedDecayTerminal 1024 25205720539 = 23976423042 := by
  decide_cbv


-- The check traverses up to 1024 rounded updates without packing the digits.
set_option maxRecDepth 8192 in
set_option cbv.maxSteps 1000000 in
/-- Check the terminal value of this segment of the rounded recurrence. -/
private theorem step260096 : refinedDecayTerminal 1024 23976423042 = 22807079098 := by
  decide_cbv


-- The check traverses up to 1024 rounded updates without packing the digits.
set_option maxRecDepth 8192 in
set_option cbv.maxSteps 1000000 in
/-- Check the terminal value of this segment of the rounded recurrence. -/
private theorem step261120 : refinedDecayTerminal 1024 22807079098 = 21694764728 := by
  decide_cbv


-- The check traverses up to 1024 rounded updates without packing the digits.
set_option maxRecDepth 8192 in
set_option cbv.maxSteps 1000000 in
/-- Check the terminal value of this segment of the rounded recurrence. -/
private theorem step262144 : refinedDecayTerminal 1024 21694764728 = 20636698568 := by
  decide_cbv


/-- Compose the two verified terminal values. -/
private theorem join259072_2048 :
    refinedDecayTerminal 2048 25205720539 = 22807079098 := by
  rw [show (2048 : ℕ) = 1024 + 1024 by decide,
    refined_decay_terminal_append, step259072, step260096]


/-- Compose the two verified terminal values. -/
private theorem join261120_2048 :
    refinedDecayTerminal 2048 22807079098 = 20636698568 := by
  rw [show (2048 : ℕ) = 1024 + 1024 by decide,
    refined_decay_terminal_append, step261120, step262144]


/-- Compose the two verified terminal values. -/
private theorem join259072_4096 :
    refinedDecayTerminal 4096 25205720539 = 20636698568 := by
  rw [show (4096 : ℕ) = 2048 + 2048 by decide,
    refined_decay_terminal_append, join259072_2048, join261120_2048]


/-- The terminal value supplies the starting sample of the next interval. -/
theorem terminal259072 : refinedDecayTerminal 4096 25205720539 = 20636698568 :=
  join259072_4096

end PseudoPrime.PrimeTestBounds.MillerRabin.DecayCert
