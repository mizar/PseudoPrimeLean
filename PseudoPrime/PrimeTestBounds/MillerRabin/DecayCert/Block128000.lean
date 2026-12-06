/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedDecayTerminal

import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedDecayTerminal

/-! # Verify the terminal sample of the decay interval at 128000 -/

public section
namespace PseudoPrime.PrimeTestBounds.MillerRabin.DecayCert


-- The check traverses up to 1024 rounded updates without packing the digits.
set_option maxRecDepth 8192 in
set_option cbv.maxSteps 1000000 in
/-- Check the terminal value of this segment of the rounded recurrence. -/
private theorem step128000 : refinedDecayTerminal 1024 15169937851378 = 14430091251941 := by
  decide_cbv


-- The check traverses up to 1024 rounded updates without packing the digits.
set_option maxRecDepth 8192 in
set_option cbv.maxSteps 1000000 in
/-- Check the terminal value of this segment of the rounded recurrence. -/
private theorem step129024 : refinedDecayTerminal 1024 14430091251941 = 13726327396938 := by
  decide_cbv


-- The check traverses up to 1024 rounded updates without packing the digits.
set_option maxRecDepth 8192 in
set_option cbv.maxSteps 1000000 in
/-- Check the terminal value of this segment of the rounded recurrence. -/
private theorem step130048 : refinedDecayTerminal 1024 13726327396938 = 13056886510173 := by
  decide_cbv


-- The check traverses up to 1024 rounded updates without packing the digits.
set_option maxRecDepth 8192 in
set_option cbv.maxSteps 1000000 in
/-- Check the terminal value of this segment of the rounded recurrence. -/
private theorem step131072 : refinedDecayTerminal 1024 13056886510173 = 12420094640711 := by
  decide_cbv


/-- Compose the two verified terminal values. -/
private theorem join128000_2048 :
    refinedDecayTerminal 2048 15169937851378 = 13726327396938 := by
  rw [show (2048 : ℕ) = 1024 + 1024 by decide,
    refined_decay_terminal_append, step128000, step129024]


/-- Compose the two verified terminal values. -/
private theorem join130048_2048 :
    refinedDecayTerminal 2048 13726327396938 = 12420094640711 := by
  rw [show (2048 : ℕ) = 1024 + 1024 by decide,
    refined_decay_terminal_append, step130048, step131072]


/-- Compose the two verified terminal values. -/
private theorem join128000_4096 :
    refinedDecayTerminal 4096 15169937851378 = 12420094640711 := by
  rw [show (4096 : ℕ) = 2048 + 2048 by decide,
    refined_decay_terminal_append, join128000_2048, join130048_2048]


/-- The terminal value supplies the starting sample of the next interval. -/
theorem terminal128000 : refinedDecayTerminal 4096 15169937851378 = 12420094640711 :=
  join128000_4096

end PseudoPrime.PrimeTestBounds.MillerRabin.DecayCert
