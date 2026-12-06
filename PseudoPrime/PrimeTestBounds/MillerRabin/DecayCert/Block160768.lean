/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedDecayTerminal

import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedDecayTerminal

/-! # Verify the terminal sample of the decay interval at 160768 -/

public section
namespace PseudoPrime.PrimeTestBounds.MillerRabin.DecayCert


-- The check traverses up to 1024 rounded updates without packing the digits.
set_option maxRecDepth 8192 in
set_option cbv.maxSteps 1000000 in
/-- Check the terminal value of this segment of the rounded recurrence. -/
private theorem step160768 : refinedDecayTerminal 1024 3062757629383 = 2913385177163 := by
  decide_cbv


-- The check traverses up to 1024 rounded updates without packing the digits.
set_option maxRecDepth 8192 in
set_option cbv.maxSteps 1000000 in
/-- Check the terminal value of this segment of the rounded recurrence. -/
private theorem step161792 : refinedDecayTerminal 1024 2913385177163 = 2771297705389 := by
  decide_cbv


-- The check traverses up to 1024 rounded updates without packing the digits.
set_option maxRecDepth 8192 in
set_option cbv.maxSteps 1000000 in
/-- Check the terminal value of this segment of the rounded recurrence. -/
private theorem step162816 : refinedDecayTerminal 1024 2771297705389 = 2636139921398 := by
  decide_cbv


-- The check traverses up to 1024 rounded updates without packing the digits.
set_option maxRecDepth 8192 in
set_option cbv.maxSteps 1000000 in
/-- Check the terminal value of this segment of the rounded recurrence. -/
private theorem step163840 : refinedDecayTerminal 1024 2636139921398 = 2507573860310 := by
  decide_cbv


/-- Compose the two verified terminal values. -/
private theorem join160768_2048 :
    refinedDecayTerminal 2048 3062757629383 = 2771297705389 := by
  rw [show (2048 : ℕ) = 1024 + 1024 by decide,
    refined_decay_terminal_append, step160768, step161792]


/-- Compose the two verified terminal values. -/
private theorem join162816_2048 :
    refinedDecayTerminal 2048 2771297705389 = 2507573860310 := by
  rw [show (2048 : ℕ) = 1024 + 1024 by decide,
    refined_decay_terminal_append, step162816, step163840]


/-- Compose the two verified terminal values. -/
private theorem join160768_4096 :
    refinedDecayTerminal 4096 3062757629383 = 2507573860310 := by
  rw [show (4096 : ℕ) = 2048 + 2048 by decide,
    refined_decay_terminal_append, join160768_2048, join162816_2048]


/-- The terminal value supplies the starting sample of the next interval. -/
theorem terminal160768 : refinedDecayTerminal 4096 3062757629383 = 2507573860310 :=
  join160768_4096

end PseudoPrime.PrimeTestBounds.MillerRabin.DecayCert
