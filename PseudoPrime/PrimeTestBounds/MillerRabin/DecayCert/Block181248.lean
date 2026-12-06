/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedDecayTerminal

import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedDecayTerminal

/-! # Verify the terminal sample of the decay interval at 181248 -/

public section
namespace PseudoPrime.PrimeTestBounds.MillerRabin.DecayCert


-- The check traverses up to 1024 rounded updates without packing the digits.
set_option maxRecDepth 8192 in
set_option cbv.maxSteps 1000000 in
/-- Check the terminal value of this segment of the rounded recurrence. -/
private theorem step181248 : refinedDecayTerminal 1024 1126725564904 = 1071774510652 := by
  decide_cbv


-- The check traverses up to 1024 rounded updates without packing the digits.
set_option maxRecDepth 8192 in
set_option cbv.maxSteps 1000000 in
/-- Check the terminal value of this segment of the rounded recurrence. -/
private theorem step182272 : refinedDecayTerminal 1024 1071774510652 = 1019503450958 := by
  decide_cbv


-- The check traverses up to 1024 rounded updates without packing the digits.
set_option maxRecDepth 8192 in
set_option cbv.maxSteps 1000000 in
/-- Check the terminal value of this segment of the rounded recurrence. -/
private theorem step183296 : refinedDecayTerminal 1024 1019503450958 = 969781680924 := by
  decide_cbv


-- The check traverses up to 1024 rounded updates without packing the digits.
set_option maxRecDepth 8192 in
set_option cbv.maxSteps 1000000 in
/-- Check the terminal value of this segment of the rounded recurrence. -/
private theorem step184320 : refinedDecayTerminal 1024 969781680924 = 922484870228 := by
  decide_cbv


/-- Compose the two verified terminal values. -/
private theorem join181248_2048 :
    refinedDecayTerminal 2048 1126725564904 = 1019503450958 := by
  rw [show (2048 : ℕ) = 1024 + 1024 by decide,
    refined_decay_terminal_append, step181248, step182272]


/-- Compose the two verified terminal values. -/
private theorem join183296_2048 :
    refinedDecayTerminal 2048 1019503450958 = 922484870228 := by
  rw [show (2048 : ℕ) = 1024 + 1024 by decide,
    refined_decay_terminal_append, step183296, step184320]


/-- Compose the two verified terminal values. -/
private theorem join181248_4096 :
    refinedDecayTerminal 4096 1126725564904 = 922484870228 := by
  rw [show (4096 : ℕ) = 2048 + 2048 by decide,
    refined_decay_terminal_append, join181248_2048, join183296_2048]


/-- The terminal value supplies the starting sample of the next interval. -/
theorem terminal181248 : refinedDecayTerminal 4096 1126725564904 = 922484870228 :=
  join181248_4096

end PseudoPrime.PrimeTestBounds.MillerRabin.DecayCert
