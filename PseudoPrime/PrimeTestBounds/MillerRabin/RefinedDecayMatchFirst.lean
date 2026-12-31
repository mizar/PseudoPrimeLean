/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

import all PseudoPrime.PrimeTestBounds.MillerRabin.DecayWindowCheck
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedComputedInput
import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedInputMatch
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedPackedDecay
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedConvolutionWindow

/-! # First half of the checked refined decay windows -/

-- Only the input certificate should expose conclusions based on this candidate word.
set_option linter.privateModule false

namespace PseudoPrime.PrimeTestBounds.MillerRabin

section

-- Each check passes the seed through at most 4096 recurrence steps in groups of 256.
set_option maxRecDepth 16384

/-- Check the packed decay window starting at digit 66560 and its following seed. -/
private theorem checked66560 :
    refinedPackDecay 4096 304696347018533 =
      (refinedDigitWindow computedSampleWord 66560 4096, 249464269644671) := by
  exact decay_window_checked computed_window_eq 16 (by decide +kernel)

/-- Check the packed decay window starting at digit 70656 and its following seed. -/
private theorem checked70656 :
    refinedPackDecay 4096 249464269644671 =
      (refinedDigitWindow computedSampleWord 70656 4096, 204244069344093) := by
  exact decay_window_checked computed_window_eq 16 (by decide +kernel)

/-- Check the packed decay window starting at digit 74752 and its following seed. -/
private theorem checked74752 :
    refinedPackDecay 4096 204244069344093 =
      (refinedDigitWindow computedSampleWord 74752 4096, 167220900699152) := by
  exact decay_window_checked computed_window_eq 16 (by decide +kernel)

/-- Check the packed decay window starting at digit 78848 and its following seed. -/
private theorem checked78848 :
    refinedPackDecay 4096 167220900699152 =
      (refinedDigitWindow computedSampleWord 78848 4096, 136908893954344) := by
  exact decay_window_checked computed_window_eq 16 (by decide +kernel)

/-- Check the packed decay window starting at digit 82944 and its following seed. -/
private theorem checked82944 :
    refinedPackDecay 4096 136908893954344 =
      (refinedDigitWindow computedSampleWord 82944 4096, 112091521845897) := by
  exact decay_window_checked computed_window_eq 16 (by decide +kernel)

/-- Check the packed decay window starting at digit 87040 and its following seed. -/
private theorem checked87040 :
    refinedPackDecay 4096 112091521845897 =
      (refinedDigitWindow computedSampleWord 87040 4096, 91772776090873) := by
  exact decay_window_checked computed_window_eq 16 (by decide +kernel)

/-- Check the packed decay window starting at digit 91136 and its following seed. -/
private theorem checked91136 :
    refinedPackDecay 4096 91772776090873 =
      (refinedDigitWindow computedSampleWord 91136 4096, 75137194077927) := by
  exact decay_window_checked computed_window_eq 16 (by decide +kernel)

/-- Check the packed decay window starting at digit 95232 and its following seed. -/
private theorem checked95232 :
    refinedPackDecay 4096 75137194077927 =
      (refinedDigitWindow computedSampleWord 95232 4096, 61517131489120) := by
  exact decay_window_checked computed_window_eq 16 (by decide +kernel)

/-- Check the packed decay window starting at digit 99328 and its following seed. -/
private theorem checked99328 :
    refinedPackDecay 4096 61517131489120 =
      (refinedDigitWindow computedSampleWord 99328 4096, 50365967389286) := by
  exact decay_window_checked computed_window_eq 16 (by decide +kernel)

/-- Check the packed decay window starting at digit 103424 and its following seed. -/
private theorem checked103424 :
    refinedPackDecay 4096 50365967389286 =
      (refinedDigitWindow computedSampleWord 103424 4096, 41236166408522) := by
  exact decay_window_checked computed_window_eq 16 (by decide +kernel)

/-- Check the packed decay window starting at digit 107520 and its following seed. -/
private theorem checked107520 :
    refinedPackDecay 4096 41236166408522 =
      (refinedDigitWindow computedSampleWord 107520 4096, 33761317576336) := by
  exact decay_window_checked computed_window_eq 16 (by decide +kernel)

/-- Check the packed decay window starting at digit 111616 and its following seed. -/
private theorem checked111616 :
    refinedPackDecay 4096 33761317576336 =
      (refinedDigitWindow computedSampleWord 111616 4096, 27641428963045) := by
  exact decay_window_checked computed_window_eq 16 (by decide +kernel)

/-- Check the packed decay window starting at digit 115712 and its following seed. -/
private theorem checked115712 :
    refinedPackDecay 4096 27641428963045 =
      (refinedDigitWindow computedSampleWord 115712 4096, 22630887950154) := by
  exact decay_window_checked computed_window_eq 16 (by decide +kernel)

/-- Check the packed decay window starting at digit 119808 and its following seed. -/
private theorem checked119808 :
    refinedPackDecay 4096 22630887950154 =
      (refinedDigitWindow computedSampleWord 119808 4096, 18528603933517) := by
  exact decay_window_checked computed_window_eq 16 (by decide +kernel)

/-- Check the packed decay window starting at digit 123904 and its following seed. -/
private theorem checked123904 :
    refinedPackDecay 4096 18528603933517 =
      (refinedDigitWindow computedSampleWord 123904 4096, 15169937851378) := by
  exact decay_window_checked computed_window_eq 16 (by decide +kernel)

/-- Check the packed decay window starting at digit 128000 and its following seed. -/
private theorem checked128000 :
    refinedPackDecay 4096 15169937851378 =
      (refinedDigitWindow computedSampleWord 128000 4096, 12420094640711) := by
  exact decay_window_checked computed_window_eq 16 (by decide +kernel)

/-- Check the packed decay window starting at digit 132096 and its following seed. -/
private theorem checked132096 :
    refinedPackDecay 4096 12420094640711 =
      (refinedDigitWindow computedSampleWord 132096 4096, 10168713438092) := by
  exact decay_window_checked computed_window_eq 16 (by decide +kernel)

/-- Check the packed decay window starting at digit 136192 and its following seed. -/
private theorem checked136192 :
    refinedPackDecay 4096 10168713438092 =
      (refinedDigitWindow computedSampleWord 136192 4096, 8325438410677) := by
  exact decay_window_checked computed_window_eq 16 (by decide +kernel)

/-- Check the packed decay window starting at digit 140288 and its following seed. -/
private theorem checked140288 :
    refinedPackDecay 4096 8325438410677 =
      (refinedDigitWindow computedSampleWord 140288 4096, 6816292459387) := by
  exact decay_window_checked computed_window_eq 16 (by decide +kernel)

/-- Check the packed decay window starting at digit 144384 and its following seed. -/
private theorem checked144384 :
    refinedPackDecay 4096 6816292459387 =
      (refinedDigitWindow computedSampleWord 144384 4096, 5580708258247) := by
  exact decay_window_checked computed_window_eq 16 (by decide +kernel)

/-- Check the packed decay window starting at digit 148480 and its following seed. -/
private theorem checked148480 :
    refinedPackDecay 4096 5580708258247 =
      (refinedDigitWindow computedSampleWord 148480 4096, 4569097474785) := by
  exact decay_window_checked computed_window_eq 16 (by decide +kernel)

/-- Check the packed decay window starting at digit 152576 and its following seed. -/
private theorem checked152576 :
    refinedPackDecay 4096 4569097474785 =
      (refinedDigitWindow computedSampleWord 152576 4096, 3740860616275) := by
  exact decay_window_checked computed_window_eq 16 (by decide +kernel)

/-- Check the packed decay window starting at digit 156672 and its following seed. -/
private theorem checked156672 :
    refinedPackDecay 4096 3740860616275 =
      (refinedDigitWindow computedSampleWord 156672 4096, 3062757629383) := by
  exact decay_window_checked computed_window_eq 16 (by decide +kernel)

/-- Check the packed decay window starting at digit 160768 and its following seed. -/
private theorem checked160768 :
    refinedPackDecay 4096 3062757629383 =
      (refinedDigitWindow computedSampleWord 160768 4096, 2507573860310) := by
  exact decay_window_checked computed_window_eq 16 (by decide +kernel)

/-- Check the packed decay window starting at digit 164864 and its following seed. -/
private theorem checked164864 :
    refinedPackDecay 4096 2507573860310 =
      (refinedDigitWindow computedSampleWord 164864 4096, 2053027834976) := by
  exact decay_window_checked computed_window_eq 16 (by decide +kernel)

/-- Check the packed decay window starting at digit 168960 and its following seed. -/
private theorem checked168960 :
    refinedPackDecay 4096 2053027834976 =
      (refinedDigitWindow computedSampleWord 168960 4096, 1680877025348) := by
  exact decay_window_checked computed_window_eq 16 (by decide +kernel)

/-- Check the packed decay window starting at digit 173056 and its following seed. -/
private theorem checked173056 :
    refinedPackDecay 4096 1680877025348 =
      (refinedDigitWindow computedSampleWord 173056 4096, 1376185712735) := by
  exact decay_window_checked computed_window_eq 16 (by decide +kernel)

end

/-- Join the checked windows between digits 66560 and 87040. -/
private theorem match66560 (h : WordHead computedSampleWord 66560 304696347018533) :
    WordHead computedSampleWord 87040 112091521845897 := by
  have h70656 := h.advance (stop := 70656) (by decide) (by decide) (by decide) checked66560
  have h74752 := h70656.advance (stop := 74752) (by decide) (by decide) (by decide) checked70656
  have h78848 := h74752.advance (stop := 78848) (by decide) (by decide) (by decide) checked74752
  have h82944 := h78848.advance (stop := 82944) (by decide) (by decide) (by decide) checked78848
  exact h82944.advance (stop := 87040) (by decide) (by decide) (by decide) checked82944

/-- Join the checked windows between digits 87040 and 107520. -/
private theorem match87040 (h : WordHead computedSampleWord 87040 112091521845897) :
    WordHead computedSampleWord 107520 41236166408522 := by
  have h91136 := h.advance (stop := 91136) (by decide) (by decide) (by decide) checked87040
  have h95232 := h91136.advance (stop := 95232) (by decide) (by decide) (by decide) checked91136
  have h99328 := h95232.advance (stop := 99328) (by decide) (by decide) (by decide) checked95232
  have h103424 := h99328.advance (stop := 103424) (by decide) (by decide) (by decide) checked99328
  exact h103424.advance (stop := 107520) (by decide) (by decide) (by decide) checked103424

/-- Join the checked windows between digits 107520 and 128000. -/
private theorem match107520 (h : WordHead computedSampleWord 107520 41236166408522) :
    WordHead computedSampleWord 128000 15169937851378 := by
  have h111616 := h.advance (stop := 111616) (by decide) (by decide) (by decide) checked107520
  have h115712 := h111616.advance (stop := 115712) (by decide) (by decide) (by decide) checked111616
  have h119808 := h115712.advance (stop := 119808) (by decide) (by decide) (by decide) checked115712
  have h123904 := h119808.advance (stop := 123904) (by decide) (by decide) (by decide) checked119808
  exact h123904.advance (stop := 128000) (by decide) (by decide) (by decide) checked123904

/-- Join the checked windows between digits 128000 and 148480. -/
private theorem match128000 (h : WordHead computedSampleWord 128000 15169937851378) :
    WordHead computedSampleWord 148480 5580708258247 := by
  have h132096 := h.advance (stop := 132096) (by decide) (by decide) (by decide) checked128000
  have h136192 := h132096.advance (stop := 136192) (by decide) (by decide) (by decide) checked132096
  have h140288 := h136192.advance (stop := 140288) (by decide) (by decide) (by decide) checked136192
  have h144384 := h140288.advance (stop := 144384) (by decide) (by decide) (by decide) checked140288
  exact h144384.advance (stop := 148480) (by decide) (by decide) (by decide) checked144384

/-- Join the checked windows between digits 148480 and 168960. -/
private theorem match148480 (h : WordHead computedSampleWord 148480 5580708258247) :
    WordHead computedSampleWord 168960 2053027834976 := by
  have h152576 := h.advance (stop := 152576) (by decide) (by decide) (by decide) checked148480
  have h156672 := h152576.advance (stop := 156672) (by decide) (by decide) (by decide) checked152576
  have h160768 := h156672.advance (stop := 160768) (by decide) (by decide) (by decide) checked156672
  have h164864 := h160768.advance (stop := 164864) (by decide) (by decide) (by decide) checked160768
  exact h164864.advance (stop := 168960) (by decide) (by decide) (by decide) checked164864

/-- Join the checked windows between digits 168960 and 177152. -/
private theorem match168960 (h : WordHead computedSampleWord 168960 2053027834976) :
    WordHead computedSampleWord 177152 1376185712735 := by
  have h173056 := h.advance (stop := 173056) (by decide) (by decide) (by decide) checked168960
  exact h173056.advance (stop := 177152) (by decide) (by decide) (by decide) checked173056

/-- Extend the matching prefix through every decay window in the first half. -/
theorem refined_decay_match_first (h : WordHead computedSampleWord 66560 304696347018533) :
    WordHead computedSampleWord 177152 1376185712735 := by
  have h87040 := match66560 h
  have h107520 := match87040 h87040
  have h128000 := match107520 h107520
  have h148480 := match128000 h128000
  have h168960 := match148480 h148480
  exact match168960 h168960

end PseudoPrime.PrimeTestBounds.MillerRabin
