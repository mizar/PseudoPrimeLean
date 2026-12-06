/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedDecayTerminal

import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedDecayTerminal

/-! # Verify the terminal sample of the decay interval at 78848 -/

public section
namespace PseudoPrime.PrimeTestBounds.MillerRabin.DecayCert


-- The check traverses up to 1024 rounded updates without packing the digits.
set_option maxRecDepth 8192 in
set_option cbv.maxSteps 1000000 in
/-- Check the terminal value of this segment of the rounded recurrence. -/
private theorem step78848 : refinedDecayTerminal 1024 167220900699152 = 159065441134955 := by
  decide_cbv


-- The check traverses up to 1024 rounded updates without packing the digits.
set_option maxRecDepth 8192 in
set_option cbv.maxSteps 1000000 in
/-- Check the terminal value of this segment of the rounded recurrence. -/
private theorem step79872 : refinedDecayTerminal 1024 159065441134955 = 151307728027243 := by
  decide_cbv


-- The check traverses up to 1024 rounded updates without packing the digits.
set_option maxRecDepth 8192 in
set_option cbv.maxSteps 1000000 in
/-- Check the terminal value of this segment of the rounded recurrence. -/
private theorem step80896 : refinedDecayTerminal 1024 151307728027243 = 143928363052436 := by
  decide_cbv


-- The check traverses up to 1024 rounded updates without packing the digits.
set_option maxRecDepth 8192 in
set_option cbv.maxSteps 1000000 in
/-- Check the terminal value of this segment of the rounded recurrence. -/
private theorem step81920 : refinedDecayTerminal 1024 143928363052436 = 136908893954344 := by
  decide_cbv


/-- Compose the two verified terminal values. -/
private theorem join78848_2048 :
    refinedDecayTerminal 2048 167220900699152 = 151307728027243 := by
  rw [show (2048 : ℕ) = 1024 + 1024 by decide,
    refined_decay_terminal_append, step78848, step79872]


/-- Compose the two verified terminal values. -/
private theorem join80896_2048 :
    refinedDecayTerminal 2048 151307728027243 = 136908893954344 := by
  rw [show (2048 : ℕ) = 1024 + 1024 by decide,
    refined_decay_terminal_append, step80896, step81920]


/-- Compose the two verified terminal values. -/
private theorem join78848_4096 :
    refinedDecayTerminal 4096 167220900699152 = 136908893954344 := by
  rw [show (4096 : ℕ) = 2048 + 2048 by decide,
    refined_decay_terminal_append, join78848_2048, join80896_2048]


/-- The terminal value supplies the starting sample of the next interval. -/
theorem terminal78848 : refinedDecayTerminal 4096 167220900699152 = 136908893954344 :=
  join78848_4096

end PseudoPrime.PrimeTestBounds.MillerRabin.DecayCert
