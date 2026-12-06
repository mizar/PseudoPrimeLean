/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedDecayTerminal

import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedDecayTerminal

/-! # Verify the terminal sample of the decay interval at 74752 -/

public section
namespace PseudoPrime.PrimeTestBounds.MillerRabin.DecayCert


-- The check traverses up to 1024 rounded updates without packing the digits.
set_option maxRecDepth 8192 in
set_option cbv.maxSteps 1000000 in
/-- Check the terminal value of this segment of the rounded recurrence. -/
private theorem step74752 : refinedDecayTerminal 1024 204244069344093 = 194282968537940 := by
  decide_cbv


-- The check traverses up to 1024 rounded updates without packing the digits.
set_option maxRecDepth 8192 in
set_option cbv.maxSteps 1000000 in
/-- Check the terminal value of this segment of the rounded recurrence. -/
private theorem step75776 : refinedDecayTerminal 1024 194282968537940 = 184807676350798 := by
  decide_cbv


-- The check traverses up to 1024 rounded updates without packing the digits.
set_option maxRecDepth 8192 in
set_option cbv.maxSteps 1000000 in
/-- Check the terminal value of this segment of the rounded recurrence. -/
private theorem step76800 : refinedDecayTerminal 1024 184807676350798 = 175794499616743 := by
  decide_cbv


-- The check traverses up to 1024 rounded updates without packing the digits.
set_option maxRecDepth 8192 in
set_option cbv.maxSteps 1000000 in
/-- Check the terminal value of this segment of the rounded recurrence. -/
private theorem step77824 : refinedDecayTerminal 1024 175794499616743 = 167220900699152 := by
  decide_cbv


/-- Compose the two verified terminal values. -/
private theorem join74752_2048 :
    refinedDecayTerminal 2048 204244069344093 = 184807676350798 := by
  rw [show (2048 : ℕ) = 1024 + 1024 by decide,
    refined_decay_terminal_append, step74752, step75776]


/-- Compose the two verified terminal values. -/
private theorem join76800_2048 :
    refinedDecayTerminal 2048 184807676350798 = 167220900699152 := by
  rw [show (2048 : ℕ) = 1024 + 1024 by decide,
    refined_decay_terminal_append, step76800, step77824]


/-- Compose the two verified terminal values. -/
private theorem join74752_4096 :
    refinedDecayTerminal 4096 204244069344093 = 167220900699152 := by
  rw [show (4096 : ℕ) = 2048 + 2048 by decide,
    refined_decay_terminal_append, join74752_2048, join76800_2048]


/-- The terminal value supplies the starting sample of the next interval. -/
theorem terminal74752 : refinedDecayTerminal 4096 204244069344093 = 167220900699152 :=
  join74752_4096

end PseudoPrime.PrimeTestBounds.MillerRabin.DecayCert
