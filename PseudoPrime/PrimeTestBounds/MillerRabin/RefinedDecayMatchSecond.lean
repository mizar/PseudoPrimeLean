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

/-! # Second half of the checked refined decay windows -/

-- Only the input certificate should expose conclusions based on this candidate word.
set_option linter.privateModule false

namespace PseudoPrime.PrimeTestBounds.MillerRabin

section

-- Each check passes the seed through at most 4096 recurrence steps in groups of 256.
set_option maxRecDepth 16384

/-- Check the packed decay window starting at digit 177152 and its following seed. -/
private theorem checked177152 :
    refinedPackDecay 4096 1376185712735 =
      (refinedDigitWindow computedSampleWord 177152 4096, 1126725564904) := by
  exact decay_window_checked computed_window_eq 16 (by decide +kernel)

/-- Check the packed decay window starting at digit 181248 and its following seed. -/
private theorem checked181248 :
    refinedPackDecay 4096 1126725564904 =
      (refinedDigitWindow computedSampleWord 181248 4096, 922484870228) := by
  exact decay_window_checked computed_window_eq 16 (by decide +kernel)

/-- Check the packed decay window starting at digit 185344 and its following seed. -/
private theorem checked185344 :
    refinedPackDecay 4096 922484870228 =
      (refinedDigitWindow computedSampleWord 185344 4096, 755266732449) := by
  exact decay_window_checked computed_window_eq 16 (by decide +kernel)

/-- Check the packed decay window starting at digit 189440 and its following seed. -/
private theorem checked189440 :
    refinedPackDecay 4096 755266732449 =
      (refinedDigitWindow computedSampleWord 189440 4096, 618360100619) := by
  exact decay_window_checked computed_window_eq 16 (by decide +kernel)

/-- Check the packed decay window starting at digit 193536 and its following seed. -/
private theorem checked193536 :
    refinedPackDecay 4096 618360100619 =
      (refinedDigitWindow computedSampleWord 193536 4096, 506270430830) := by
  exact decay_window_checked computed_window_eq 16 (by decide +kernel)

/-- Check the packed decay window starting at digit 197632 and its following seed. -/
private theorem checked197632 :
    refinedPackDecay 4096 506270430830 =
      (refinedDigitWindow computedSampleWord 197632 4096, 414499171077) := by
  exact decay_window_checked computed_window_eq 16 (by decide +kernel)

/-- Check the packed decay window starting at digit 201728 and its following seed. -/
private theorem checked201728 :
    refinedPackDecay 4096 414499171077 =
      (refinedDigitWindow computedSampleWord 201728 4096, 339363218489) := by
  exact decay_window_checked computed_window_eq 16 (by decide +kernel)

/-- Check the packed decay window starting at digit 205824 and its following seed. -/
private theorem checked205824 :
    refinedPackDecay 4096 339363218489 =
      (refinedDigitWindow computedSampleWord 205824 4096, 277847103404) := by
  exact decay_window_checked computed_window_eq 16 (by decide +kernel)

/-- Check the packed decay window starting at digit 209920 and its following seed. -/
private theorem checked209920 :
    refinedPackDecay 4096 277847103404 =
      (refinedDigitWindow computedSampleWord 209920 4096, 227481968218) := by
  exact decay_window_checked computed_window_eq 16 (by decide +kernel)

/-- Check the packed decay window starting at digit 214016 and its following seed. -/
private theorem checked214016 :
    refinedPackDecay 4096 227481968218 =
      (refinedDigitWindow computedSampleWord 214016 4096, 186246483132) := by
  exact decay_window_checked computed_window_eq 16 (by decide +kernel)

/-- Check the packed decay window starting at digit 218112 and its following seed. -/
private theorem checked218112 :
    refinedPackDecay 4096 186246483132 =
      (refinedDigitWindow computedSampleWord 218112 4096, 152485723357) := by
  exact decay_window_checked computed_window_eq 16 (by decide +kernel)

/-- Check the packed decay window starting at digit 222208 and its following seed. -/
private theorem checked222208 :
    refinedPackDecay 4096 152485723357 =
      (refinedDigitWindow computedSampleWord 222208 4096, 124844751122) := by
  exact decay_window_checked computed_window_eq 16 (by decide +kernel)

/-- Check the packed decay window starting at digit 226304 and its following seed. -/
private theorem checked226304 :
    refinedPackDecay 4096 124844751122 =
      (refinedDigitWindow computedSampleWord 226304 4096, 102214237088) := by
  exact decay_window_checked computed_window_eq 16 (by decide +kernel)

/-- Check the packed decay window starting at digit 230400 and its following seed. -/
private theorem checked230400 :
    refinedPackDecay 4096 102214237088 =
      (refinedDigitWindow computedSampleWord 230400 4096, 83685939297) := by
  exact decay_window_checked computed_window_eq 16 (by decide +kernel)

/-- Check the packed decay window starting at digit 234496 and its following seed. -/
private theorem checked234496 :
    refinedPackDecay 4096 83685939297 =
      (refinedDigitWindow computedSampleWord 234496 4096, 68516252112) := by
  exact decay_window_checked computed_window_eq 16 (by decide +kernel)

/-- Check the packed decay window starting at digit 238592 and its following seed. -/
private theorem checked238592 :
    refinedPackDecay 4096 68516252112 =
      (refinedDigitWindow computedSampleWord 238592 4096, 56096362690) := by
  exact decay_window_checked computed_window_eq 16 (by decide +kernel)

/-- Check the packed decay window starting at digit 242688 and its following seed. -/
private theorem checked242688 :
    refinedPackDecay 4096 56096362690 =
      (refinedDigitWindow computedSampleWord 242688 4096, 45927817277) := by
  exact decay_window_checked computed_window_eq 16 (by decide +kernel)

/-- Check the packed decay window starting at digit 246784 and its following seed. -/
private theorem checked246784 :
    refinedPackDecay 4096 45927817277 =
      (refinedDigitWindow computedSampleWord 246784 4096, 37602516389) := by
  exact decay_window_checked computed_window_eq 16 (by decide +kernel)

/-- Check the packed decay window starting at digit 250880 and its following seed. -/
private theorem checked250880 :
    refinedPackDecay 4096 37602516389 =
      (refinedDigitWindow computedSampleWord 250880 4096, 30786336582) := by
  exact decay_window_checked computed_window_eq 16 (by decide +kernel)

/-- Check the packed decay window starting at digit 254976 and its following seed. -/
private theorem checked254976 :
    refinedPackDecay 4096 30786336582 =
      (refinedDigitWindow computedSampleWord 254976 4096, 25205720539) := by
  exact decay_window_checked computed_window_eq 16 (by decide +kernel)

/-- Check the packed decay window starting at digit 259072 and its following seed. -/
private theorem checked259072 :
    refinedPackDecay 4096 25205720539 =
      (refinedDigitWindow computedSampleWord 259072 4096, 20636698568) := by
  exact decay_window_checked computed_window_eq 16 (by decide +kernel)

/-- Check the packed decay window starting at digit 263168 and its following seed. -/
private theorem checked263168 :
    refinedPackDecay 4096 20636698568 =
      (refinedDigitWindow computedSampleWord 263168 4096, 16895899776) := by
  exact decay_window_checked computed_window_eq 16 (by decide +kernel)

/-- Check the packed decay window starting at digit 267264 and its following seed. -/
private theorem checked267264 :
    refinedPackDecay 4096 16895899776 =
      (refinedDigitWindow computedSampleWord 267264 4096, 13833192732) := by
  exact decay_window_checked computed_window_eq 16 (by decide +kernel)

/-- Check the packed decay window starting at digit 271360 and its following seed. -/
private theorem checked271360 :
    refinedPackDecay 4096 13833192732 =
      (refinedDigitWindow computedSampleWord 271360 4096, 11325660344) := by
  exact decay_window_checked computed_window_eq 16 (by decide +kernel)

/-- Check the packed decay window starting at digit 275456 and its following seed. -/
private theorem checked275456 :
    refinedPackDecay 4096 11325660344 =
      (refinedDigitWindow computedSampleWord 275456 4096, 9272666408) := by
  exact decay_window_checked computed_window_eq 16 (by decide +kernel)

/-- Check the packed decay window starting at digit 279552 and its following seed. -/
private theorem checked279552 :
    refinedPackDecay 4096 9272666408 =
      (refinedDigitWindow computedSampleWord 279552 4096, 7591817158) := by
  exact decay_window_checked computed_window_eq 16 (by decide +kernel)

/-- Check the packed decay window starting at digit 283648 and its following seed. -/
private theorem checked283648 :
    refinedPackDecay 4096 7591817158 =
      (refinedDigitWindow computedSampleWord 283648 4096, 6215654177) := by
  exact decay_window_checked computed_window_eq 16 (by decide +kernel)

/-- Check the packed decay window starting at digit 287744 and its following seed. -/
private theorem checked287744 :
    refinedPackDecay 1534 6215654177 =
      (refinedDigitWindow computedSampleWord 287744 1534, 5767095838) := by
  exact decay_window_checked computed_window_eq 6 (by decide +kernel)

end

/-- Join the checked windows between digits 177152 and 197632. -/
private theorem match177152 (h : WordHead computedSampleWord 177152 1376185712735) :
    WordHead computedSampleWord 197632 506270430830 := by
  have h181248 := h.advance (stop := 181248) (by decide) (by decide) (by decide) checked177152
  have h185344 := h181248.advance (stop := 185344) (by decide) (by decide) (by decide) checked181248
  have h189440 := h185344.advance (stop := 189440) (by decide) (by decide) (by decide) checked185344
  have h193536 := h189440.advance (stop := 193536) (by decide) (by decide) (by decide) checked189440
  exact h193536.advance (stop := 197632) (by decide) (by decide) (by decide) checked193536

/-- Join the checked windows between digits 197632 and 218112. -/
private theorem match197632 (h : WordHead computedSampleWord 197632 506270430830) :
    WordHead computedSampleWord 218112 186246483132 := by
  have h201728 := h.advance (stop := 201728) (by decide) (by decide) (by decide) checked197632
  have h205824 := h201728.advance (stop := 205824) (by decide) (by decide) (by decide) checked201728
  have h209920 := h205824.advance (stop := 209920) (by decide) (by decide) (by decide) checked205824
  have h214016 := h209920.advance (stop := 214016) (by decide) (by decide) (by decide) checked209920
  exact h214016.advance (stop := 218112) (by decide) (by decide) (by decide) checked214016

/-- Join the checked windows between digits 218112 and 238592. -/
private theorem match218112 (h : WordHead computedSampleWord 218112 186246483132) :
    WordHead computedSampleWord 238592 68516252112 := by
  have h222208 := h.advance (stop := 222208) (by decide) (by decide) (by decide) checked218112
  have h226304 := h222208.advance (stop := 226304) (by decide) (by decide) (by decide) checked222208
  have h230400 := h226304.advance (stop := 230400) (by decide) (by decide) (by decide) checked226304
  have h234496 := h230400.advance (stop := 234496) (by decide) (by decide) (by decide) checked230400
  exact h234496.advance (stop := 238592) (by decide) (by decide) (by decide) checked234496

/-- Join the checked windows between digits 238592 and 259072. -/
private theorem match238592 (h : WordHead computedSampleWord 238592 68516252112) :
    WordHead computedSampleWord 259072 25205720539 := by
  have h242688 := h.advance (stop := 242688) (by decide) (by decide) (by decide) checked238592
  have h246784 := h242688.advance (stop := 246784) (by decide) (by decide) (by decide) checked242688
  have h250880 := h246784.advance (stop := 250880) (by decide) (by decide) (by decide) checked246784
  have h254976 := h250880.advance (stop := 254976) (by decide) (by decide) (by decide) checked250880
  exact h254976.advance (stop := 259072) (by decide) (by decide) (by decide) checked254976

/-- Join the checked windows between digits 259072 and 279552. -/
private theorem match259072 (h : WordHead computedSampleWord 259072 25205720539) :
    WordHead computedSampleWord 279552 9272666408 := by
  have h263168 := h.advance (stop := 263168) (by decide) (by decide) (by decide) checked259072
  have h267264 := h263168.advance (stop := 267264) (by decide) (by decide) (by decide) checked263168
  have h271360 := h267264.advance (stop := 271360) (by decide) (by decide) (by decide) checked267264
  have h275456 := h271360.advance (stop := 275456) (by decide) (by decide) (by decide) checked271360
  exact h275456.advance (stop := 279552) (by decide) (by decide) (by decide) checked275456

/-- Join the checked windows between digits 279552 and 289278. -/
private theorem match279552 (h : WordHead computedSampleWord 279552 9272666408) :
    WordHead computedSampleWord 289278 5767095838 := by
  have h283648 := h.advance (stop := 283648) (by decide) (by decide) (by decide) checked279552
  have h287744 := h283648.advance (stop := 287744) (by decide) (by decide) (by decide) checked283648
  exact h287744.advance (stop := 289278) (by decide) (by decide) (by decide) checked287744

/-- Extend the matching prefix through every decay window in the second half. -/
theorem refined_decay_match_second (h : WordHead computedSampleWord 177152 1376185712735) :
    WordHead computedSampleWord 289278 5767095838 := by
  have h197632 := match177152 h
  have h218112 := match197632 h197632
  have h238592 := match218112 h218112
  have h259072 := match238592 h238592
  have h279552 := match259072 h259072
  exact match279552 h279552

end PseudoPrime.PrimeTestBounds.MillerRabin
