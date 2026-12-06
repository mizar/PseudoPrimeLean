/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedDecayTerminal

import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedDecayTerminal

/-! # Verify the terminal sample of the decay interval at 95232 -/

public section
namespace PseudoPrime.PrimeTestBounds.MillerRabin.DecayCert


-- The check traverses up to 1024 rounded updates without packing the digits.
set_option maxRecDepth 8192 in
set_option cbv.maxSteps 1000000 in
/-- Check the terminal value of this segment of the rounded recurrence. -/
private theorem step95232 : refinedDecayTerminal 1024 75137194077927 = 71472709880622 := by
  decide_cbv


-- The check traverses up to 1024 rounded updates without packing the digits.
set_option maxRecDepth 8192 in
set_option cbv.maxSteps 1000000 in
/-- Check the terminal value of this segment of the rounded recurrence. -/
private theorem step96256 : refinedDecayTerminal 1024 71472709880622 = 67986944686566 := by
  decide_cbv


-- The check traverses up to 1024 rounded updates without packing the digits.
set_option maxRecDepth 8192 in
set_option cbv.maxSteps 1000000 in
/-- Check the terminal value of this segment of the rounded recurrence. -/
private theorem step97280 : refinedDecayTerminal 1024 67986944686566 = 64671182267121 := by
  decide_cbv


-- The check traverses up to 1024 rounded updates without packing the digits.
set_option maxRecDepth 8192 in
set_option cbv.maxSteps 1000000 in
/-- Check the terminal value of this segment of the rounded recurrence. -/
private theorem step98304 : refinedDecayTerminal 1024 64671182267121 = 61517131489120 := by
  decide_cbv


/-- Compose the two verified terminal values. -/
private theorem join95232_2048 :
    refinedDecayTerminal 2048 75137194077927 = 67986944686566 := by
  rw [show (2048 : ℕ) = 1024 + 1024 by decide,
    refined_decay_terminal_append, step95232, step96256]


/-- Compose the two verified terminal values. -/
private theorem join97280_2048 :
    refinedDecayTerminal 2048 67986944686566 = 61517131489120 := by
  rw [show (2048 : ℕ) = 1024 + 1024 by decide,
    refined_decay_terminal_append, step97280, step98304]


/-- Compose the two verified terminal values. -/
private theorem join95232_4096 :
    refinedDecayTerminal 4096 75137194077927 = 61517131489120 := by
  rw [show (4096 : ℕ) = 2048 + 2048 by decide,
    refined_decay_terminal_append, join95232_2048, join97280_2048]


/-- The terminal value supplies the starting sample of the next interval. -/
theorem terminal95232 : refinedDecayTerminal 4096 75137194077927 = 61517131489120 :=
  join95232_4096

end PseudoPrime.PrimeTestBounds.MillerRabin.DecayCert
