/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedDecayTerminal

import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedDecayTerminal

/-! # Verify the terminal sample of the decay interval at 87040 -/

public section
namespace PseudoPrime.PrimeTestBounds.MillerRabin.DecayCert


-- The check traverses up to 1024 rounded updates without packing the digits.
set_option maxRecDepth 8192 in
set_option cbv.maxSteps 1000000 in
/-- Check the terminal value of this segment of the rounded recurrence. -/
private theorem step87040 : refinedDecayTerminal 1024 112091521845897 = 106624753815826 := by
  decide_cbv


-- The check traverses up to 1024 rounded updates without packing the digits.
set_option maxRecDepth 8192 in
set_option cbv.maxSteps 1000000 in
/-- Check the terminal value of this segment of the rounded recurrence. -/
private theorem step88064 : refinedDecayTerminal 1024 106624753815826 = 101424603208757 := by
  decide_cbv


-- The check traverses up to 1024 rounded updates without packing the digits.
set_option maxRecDepth 8192 in
set_option cbv.maxSteps 1000000 in
/-- Check the terminal value of this segment of the rounded recurrence. -/
private theorem step89088 : refinedDecayTerminal 1024 101424603208757 = 96478066939506 := by
  decide_cbv


-- The check traverses up to 1024 rounded updates without packing the digits.
set_option maxRecDepth 8192 in
set_option cbv.maxSteps 1000000 in
/-- Check the terminal value of this segment of the rounded recurrence. -/
private theorem step90112 : refinedDecayTerminal 1024 96478066939506 = 91772776090873 := by
  decide_cbv


/-- Compose the two verified terminal values. -/
private theorem join87040_2048 :
    refinedDecayTerminal 2048 112091521845897 = 101424603208757 := by
  rw [show (2048 : ℕ) = 1024 + 1024 by decide,
    refined_decay_terminal_append, step87040, step88064]


/-- Compose the two verified terminal values. -/
private theorem join89088_2048 :
    refinedDecayTerminal 2048 101424603208757 = 91772776090873 := by
  rw [show (2048 : ℕ) = 1024 + 1024 by decide,
    refined_decay_terminal_append, step89088, step90112]


/-- Compose the two verified terminal values. -/
private theorem join87040_4096 :
    refinedDecayTerminal 4096 112091521845897 = 91772776090873 := by
  rw [show (4096 : ℕ) = 2048 + 2048 by decide,
    refined_decay_terminal_append, join87040_2048, join89088_2048]


/-- The terminal value supplies the starting sample of the next interval. -/
theorem terminal87040 : refinedDecayTerminal 4096 112091521845897 = 91772776090873 :=
  join87040_4096

end PseudoPrime.PrimeTestBounds.MillerRabin.DecayCert
