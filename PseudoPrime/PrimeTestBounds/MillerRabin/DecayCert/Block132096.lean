/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedDecayTerminal

import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedDecayTerminal

/-! # Verify the terminal sample of the decay interval at 132096 -/

public section
namespace PseudoPrime.PrimeTestBounds.MillerRabin.DecayCert


-- The check traverses up to 1024 rounded updates without packing the digits.
set_option maxRecDepth 8192 in
set_option cbv.maxSteps 1000000 in
/-- Check the terminal value of this segment of the rounded recurrence. -/
private theorem step132096 : refinedDecayTerminal 1024 12420094640711 = 11814359477217 := by
  decide_cbv


-- The check traverses up to 1024 rounded updates without packing the digits.
set_option maxRecDepth 8192 in
set_option cbv.maxSteps 1000000 in
/-- Check the terminal value of this segment of the rounded recurrence. -/
private theorem step133120 : refinedDecayTerminal 1024 11814359477217 = 11238166366241 := by
  decide_cbv


-- The check traverses up to 1024 rounded updates without packing the digits.
set_option maxRecDepth 8192 in
set_option cbv.maxSteps 1000000 in
/-- Check the terminal value of this segment of the rounded recurrence. -/
private theorem step134144 : refinedDecayTerminal 1024 11238166366241 = 10690074524907 := by
  decide_cbv


-- The check traverses up to 1024 rounded updates without packing the digits.
set_option maxRecDepth 8192 in
set_option cbv.maxSteps 1000000 in
/-- Check the terminal value of this segment of the rounded recurrence. -/
private theorem step135168 : refinedDecayTerminal 1024 10690074524907 = 10168713438092 := by
  decide_cbv


/-- Compose the two verified terminal values. -/
private theorem join132096_2048 :
    refinedDecayTerminal 2048 12420094640711 = 11238166366241 := by
  rw [show (2048 : ℕ) = 1024 + 1024 by decide,
    refined_decay_terminal_append, step132096, step133120]


/-- Compose the two verified terminal values. -/
private theorem join134144_2048 :
    refinedDecayTerminal 2048 11238166366241 = 10168713438092 := by
  rw [show (2048 : ℕ) = 1024 + 1024 by decide,
    refined_decay_terminal_append, step134144, step135168]


/-- Compose the two verified terminal values. -/
private theorem join132096_4096 :
    refinedDecayTerminal 4096 12420094640711 = 10168713438092 := by
  rw [show (4096 : ℕ) = 2048 + 2048 by decide,
    refined_decay_terminal_append, join132096_2048, join134144_2048]


/-- The terminal value supplies the starting sample of the next interval. -/
theorem terminal132096 : refinedDecayTerminal 4096 12420094640711 = 10168713438092 :=
  join132096_4096

end PseudoPrime.PrimeTestBounds.MillerRabin.DecayCert
