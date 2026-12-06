/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedDecayTerminal

import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedDecayTerminal

/-! # Verify the terminal sample of the decay interval at 283648 -/

public section
namespace PseudoPrime.PrimeTestBounds.MillerRabin.DecayCert


-- The check traverses up to 1024 rounded updates without packing the digits.
set_option maxRecDepth 8192 in
set_option cbv.maxSteps 1000000 in
/-- Check the terminal value of this segment of the rounded recurrence. -/
private theorem step283648 : refinedDecayTerminal 1024 7591817158 = 7221559864 := by
  decide_cbv


-- The check traverses up to 1024 rounded updates without packing the digits.
set_option maxRecDepth 8192 in
set_option cbv.maxSteps 1000000 in
/-- Check the terminal value of this segment of the rounded recurrence. -/
private theorem step284672 : refinedDecayTerminal 1024 7221559864 = 6869360238 := by
  decide_cbv


-- The check traverses up to 1024 rounded updates without packing the digits.
set_option maxRecDepth 8192 in
set_option cbv.maxSteps 1000000 in
/-- Check the terminal value of this segment of the rounded recurrence. -/
private theorem step285696 : refinedDecayTerminal 1024 6869360238 = 6534337592 := by
  decide_cbv


-- The check traverses up to 1024 rounded updates without packing the digits.
set_option maxRecDepth 8192 in
set_option cbv.maxSteps 1000000 in
/-- Check the terminal value of this segment of the rounded recurrence. -/
private theorem step286720 : refinedDecayTerminal 1024 6534337592 = 6215654177 := by
  decide_cbv


/-- Compose the two verified terminal values. -/
private theorem join283648_2048 :
    refinedDecayTerminal 2048 7591817158 = 6869360238 := by
  rw [show (2048 : ℕ) = 1024 + 1024 by decide,
    refined_decay_terminal_append, step283648, step284672]


/-- Compose the two verified terminal values. -/
private theorem join285696_2048 :
    refinedDecayTerminal 2048 6869360238 = 6215654177 := by
  rw [show (2048 : ℕ) = 1024 + 1024 by decide,
    refined_decay_terminal_append, step285696, step286720]


/-- Compose the two verified terminal values. -/
private theorem join283648_4096 :
    refinedDecayTerminal 4096 7591817158 = 6215654177 := by
  rw [show (4096 : ℕ) = 2048 + 2048 by decide,
    refined_decay_terminal_append, join283648_2048, join285696_2048]


/-- The terminal value supplies the starting sample of the next interval. -/
theorem terminal283648 : refinedDecayTerminal 4096 7591817158 = 6215654177 :=
  join283648_4096

end PseudoPrime.PrimeTestBounds.MillerRabin.DecayCert
