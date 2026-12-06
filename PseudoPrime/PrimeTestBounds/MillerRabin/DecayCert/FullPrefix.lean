/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedDecayTerminal
import PseudoPrime.PrimeTestBounds.MillerRabin.DecayCert.Block66560
import PseudoPrime.PrimeTestBounds.MillerRabin.DecayCert.Block70656
import PseudoPrime.PrimeTestBounds.MillerRabin.DecayCert.Block74752
import PseudoPrime.PrimeTestBounds.MillerRabin.DecayCert.Block78848
import PseudoPrime.PrimeTestBounds.MillerRabin.DecayCert.Block82944
import PseudoPrime.PrimeTestBounds.MillerRabin.DecayCert.Block87040
import PseudoPrime.PrimeTestBounds.MillerRabin.DecayCert.Block91136
import PseudoPrime.PrimeTestBounds.MillerRabin.DecayCert.Block95232
import PseudoPrime.PrimeTestBounds.MillerRabin.DecayCert.Block99328
import PseudoPrime.PrimeTestBounds.MillerRabin.DecayCert.Block103424
import PseudoPrime.PrimeTestBounds.MillerRabin.DecayCert.Block107520
import PseudoPrime.PrimeTestBounds.MillerRabin.DecayCert.Block111616
import PseudoPrime.PrimeTestBounds.MillerRabin.DecayCert.Block115712
import PseudoPrime.PrimeTestBounds.MillerRabin.DecayCert.Block119808
import PseudoPrime.PrimeTestBounds.MillerRabin.DecayCert.Block123904
import PseudoPrime.PrimeTestBounds.MillerRabin.DecayCert.Block128000
import PseudoPrime.PrimeTestBounds.MillerRabin.DecayCert.Block132096
import PseudoPrime.PrimeTestBounds.MillerRabin.DecayCert.Block136192
import PseudoPrime.PrimeTestBounds.MillerRabin.DecayCert.Block140288
import PseudoPrime.PrimeTestBounds.MillerRabin.DecayCert.Block144384
import PseudoPrime.PrimeTestBounds.MillerRabin.DecayCert.Block148480
import PseudoPrime.PrimeTestBounds.MillerRabin.DecayCert.Block152576
import PseudoPrime.PrimeTestBounds.MillerRabin.DecayCert.Block156672
import PseudoPrime.PrimeTestBounds.MillerRabin.DecayCert.Block160768
import PseudoPrime.PrimeTestBounds.MillerRabin.DecayCert.Block164864
import PseudoPrime.PrimeTestBounds.MillerRabin.DecayCert.Block168960
import PseudoPrime.PrimeTestBounds.MillerRabin.DecayCert.Block173056
import PseudoPrime.PrimeTestBounds.MillerRabin.DecayCert.Block177152
import PseudoPrime.PrimeTestBounds.MillerRabin.DecayCert.Block181248
import PseudoPrime.PrimeTestBounds.MillerRabin.DecayCert.Block185344
import PseudoPrime.PrimeTestBounds.MillerRabin.DecayCert.Block189440
import PseudoPrime.PrimeTestBounds.MillerRabin.DecayCert.Block193536
import PseudoPrime.PrimeTestBounds.MillerRabin.DecayCert.Block197632
import PseudoPrime.PrimeTestBounds.MillerRabin.DecayCert.Block201728
import PseudoPrime.PrimeTestBounds.MillerRabin.DecayCert.Block205824
import PseudoPrime.PrimeTestBounds.MillerRabin.DecayCert.Block209920
import PseudoPrime.PrimeTestBounds.MillerRabin.DecayCert.Block214016
import PseudoPrime.PrimeTestBounds.MillerRabin.DecayCert.Block218112
import PseudoPrime.PrimeTestBounds.MillerRabin.DecayCert.Block222208
import PseudoPrime.PrimeTestBounds.MillerRabin.DecayCert.Block226304
import PseudoPrime.PrimeTestBounds.MillerRabin.DecayCert.Block230400
import PseudoPrime.PrimeTestBounds.MillerRabin.DecayCert.Block234496
import PseudoPrime.PrimeTestBounds.MillerRabin.DecayCert.Block238592
import PseudoPrime.PrimeTestBounds.MillerRabin.DecayCert.Block242688
import PseudoPrime.PrimeTestBounds.MillerRabin.DecayCert.Block246784
import PseudoPrime.PrimeTestBounds.MillerRabin.DecayCert.Block250880
import PseudoPrime.PrimeTestBounds.MillerRabin.DecayCert.Block254976
import PseudoPrime.PrimeTestBounds.MillerRabin.DecayCert.Block259072
import PseudoPrime.PrimeTestBounds.MillerRabin.DecayCert.Block263168
import PseudoPrime.PrimeTestBounds.MillerRabin.DecayCert.Block267264
import PseudoPrime.PrimeTestBounds.MillerRabin.DecayCert.Block271360
import PseudoPrime.PrimeTestBounds.MillerRabin.DecayCert.Block275456
import PseudoPrime.PrimeTestBounds.MillerRabin.DecayCert.Block279552
import PseudoPrime.PrimeTestBounds.MillerRabin.DecayCert.Block283648
import PseudoPrime.PrimeTestBounds.MillerRabin.DecayCert.Block287744

/-! # Assemble the terminal certificates without expanding packed digits -/

public section
namespace PseudoPrime.PrimeTestBounds.MillerRabin.DecayCert


/-- Compose the two verified terminal values. -/
private theorem join70656_8192 :
    refinedDecayTerminal 8192 249464269644671 = 167220900699152 := by
  rw [show (8192 : ℕ) = 4096 + 4096 by decide,
    refined_decay_terminal_append, terminal70656, terminal74752]


/-- Compose the two verified terminal values. -/
private theorem join66560_12288 :
    refinedDecayTerminal 12288 304696347018533 = 167220900699152 := by
  rw [show (12288 : ℕ) = 4096 + 8192 by decide,
    refined_decay_terminal_append, terminal66560, join70656_8192]


/-- Compose the two verified terminal values. -/
private theorem join82944_8192 :
    refinedDecayTerminal 8192 136908893954344 = 91772776090873 := by
  rw [show (8192 : ℕ) = 4096 + 4096 by decide,
    refined_decay_terminal_append, terminal82944, terminal87040]


/-- Compose the two verified terminal values. -/
private theorem join78848_12288 :
    refinedDecayTerminal 12288 167220900699152 = 91772776090873 := by
  rw [show (12288 : ℕ) = 4096 + 8192 by decide,
    refined_decay_terminal_append, terminal78848, join82944_8192]


/-- Compose the two verified terminal values. -/
private theorem join66560_24576 :
    refinedDecayTerminal 24576 304696347018533 = 91772776090873 := by
  rw [show (24576 : ℕ) = 12288 + 12288 by decide,
    refined_decay_terminal_append, join66560_12288, join78848_12288]


/-- Compose the two verified terminal values. -/
private theorem join95232_8192 :
    refinedDecayTerminal 8192 75137194077927 = 50365967389286 := by
  rw [show (8192 : ℕ) = 4096 + 4096 by decide,
    refined_decay_terminal_append, terminal95232, terminal99328]


/-- Compose the two verified terminal values. -/
private theorem join91136_12288 :
    refinedDecayTerminal 12288 91772776090873 = 50365967389286 := by
  rw [show (12288 : ℕ) = 4096 + 8192 by decide,
    refined_decay_terminal_append, terminal91136, join95232_8192]


/-- Compose the two verified terminal values. -/
private theorem join103424_8192 :
    refinedDecayTerminal 8192 50365967389286 = 33761317576336 := by
  rw [show (8192 : ℕ) = 4096 + 4096 by decide,
    refined_decay_terminal_append, terminal103424, terminal107520]


/-- Compose the two verified terminal values. -/
private theorem join111616_8192 :
    refinedDecayTerminal 8192 33761317576336 = 22630887950154 := by
  rw [show (8192 : ℕ) = 4096 + 4096 by decide,
    refined_decay_terminal_append, terminal111616, terminal115712]


/-- Compose the two verified terminal values. -/
private theorem join103424_16384 :
    refinedDecayTerminal 16384 50365967389286 = 22630887950154 := by
  rw [show (16384 : ℕ) = 8192 + 8192 by decide,
    refined_decay_terminal_append, join103424_8192, join111616_8192]


/-- Compose the two verified terminal values. -/
private theorem join91136_28672 :
    refinedDecayTerminal 28672 91772776090873 = 22630887950154 := by
  rw [show (28672 : ℕ) = 12288 + 16384 by decide,
    refined_decay_terminal_append, join91136_12288, join103424_16384]


/-- Compose the two verified terminal values. -/
private theorem join66560_53248 :
    refinedDecayTerminal 53248 304696347018533 = 22630887950154 := by
  rw [show (53248 : ℕ) = 24576 + 28672 by decide,
    refined_decay_terminal_append, join66560_24576, join91136_28672]


/-- Compose the two verified terminal values. -/
private theorem join123904_8192 :
    refinedDecayTerminal 8192 18528603933517 = 12420094640711 := by
  rw [show (8192 : ℕ) = 4096 + 4096 by decide,
    refined_decay_terminal_append, terminal123904, terminal128000]


/-- Compose the two verified terminal values. -/
private theorem join119808_12288 :
    refinedDecayTerminal 12288 22630887950154 = 12420094640711 := by
  rw [show (12288 : ℕ) = 4096 + 8192 by decide,
    refined_decay_terminal_append, terminal119808, join123904_8192]


/-- Compose the two verified terminal values. -/
private theorem join132096_8192 :
    refinedDecayTerminal 8192 12420094640711 = 8325438410677 := by
  rw [show (8192 : ℕ) = 4096 + 4096 by decide,
    refined_decay_terminal_append, terminal132096, terminal136192]


/-- Compose the two verified terminal values. -/
private theorem join140288_8192 :
    refinedDecayTerminal 8192 8325438410677 = 5580708258247 := by
  rw [show (8192 : ℕ) = 4096 + 4096 by decide,
    refined_decay_terminal_append, terminal140288, terminal144384]


/-- Compose the two verified terminal values. -/
private theorem join132096_16384 :
    refinedDecayTerminal 16384 12420094640711 = 5580708258247 := by
  rw [show (16384 : ℕ) = 8192 + 8192 by decide,
    refined_decay_terminal_append, join132096_8192, join140288_8192]


/-- Compose the two verified terminal values. -/
private theorem join119808_28672 :
    refinedDecayTerminal 28672 22630887950154 = 5580708258247 := by
  rw [show (28672 : ℕ) = 12288 + 16384 by decide,
    refined_decay_terminal_append, join119808_12288, join132096_16384]


/-- Compose the two verified terminal values. -/
private theorem join152576_8192 :
    refinedDecayTerminal 8192 4569097474785 = 3062757629383 := by
  rw [show (8192 : ℕ) = 4096 + 4096 by decide,
    refined_decay_terminal_append, terminal152576, terminal156672]


/-- Compose the two verified terminal values. -/
private theorem join148480_12288 :
    refinedDecayTerminal 12288 5580708258247 = 3062757629383 := by
  rw [show (12288 : ℕ) = 4096 + 8192 by decide,
    refined_decay_terminal_append, terminal148480, join152576_8192]


/-- Compose the two verified terminal values. -/
private theorem join160768_8192 :
    refinedDecayTerminal 8192 3062757629383 = 2053027834976 := by
  rw [show (8192 : ℕ) = 4096 + 4096 by decide,
    refined_decay_terminal_append, terminal160768, terminal164864]


/-- Compose the two verified terminal values. -/
private theorem join168960_8192 :
    refinedDecayTerminal 8192 2053027834976 = 1376185712735 := by
  rw [show (8192 : ℕ) = 4096 + 4096 by decide,
    refined_decay_terminal_append, terminal168960, terminal173056]


/-- Compose the two verified terminal values. -/
private theorem join160768_16384 :
    refinedDecayTerminal 16384 3062757629383 = 1376185712735 := by
  rw [show (16384 : ℕ) = 8192 + 8192 by decide,
    refined_decay_terminal_append, join160768_8192, join168960_8192]


/-- Compose the two verified terminal values. -/
private theorem join148480_28672 :
    refinedDecayTerminal 28672 5580708258247 = 1376185712735 := by
  rw [show (28672 : ℕ) = 12288 + 16384 by decide,
    refined_decay_terminal_append, join148480_12288, join160768_16384]


/-- Compose the two verified terminal values. -/
private theorem join119808_57344 :
    refinedDecayTerminal 57344 22630887950154 = 1376185712735 := by
  rw [show (57344 : ℕ) = 28672 + 28672 by decide,
    refined_decay_terminal_append, join119808_28672, join148480_28672]


/-- Compose the two verified terminal values. -/
private theorem join66560_110592 :
    refinedDecayTerminal 110592 304696347018533 = 1376185712735 := by
  rw [show (110592 : ℕ) = 53248 + 57344 by decide,
    refined_decay_terminal_append, join66560_53248, join119808_57344]


/-- Compose the two verified terminal values. -/
private theorem join181248_8192 :
    refinedDecayTerminal 8192 1126725564904 = 755266732449 := by
  rw [show (8192 : ℕ) = 4096 + 4096 by decide,
    refined_decay_terminal_append, terminal181248, terminal185344]


/-- Compose the two verified terminal values. -/
private theorem join177152_12288 :
    refinedDecayTerminal 12288 1376185712735 = 755266732449 := by
  rw [show (12288 : ℕ) = 4096 + 8192 by decide,
    refined_decay_terminal_append, terminal177152, join181248_8192]


/-- Compose the two verified terminal values. -/
private theorem join189440_8192 :
    refinedDecayTerminal 8192 755266732449 = 506270430830 := by
  rw [show (8192 : ℕ) = 4096 + 4096 by decide,
    refined_decay_terminal_append, terminal189440, terminal193536]


/-- Compose the two verified terminal values. -/
private theorem join197632_8192 :
    refinedDecayTerminal 8192 506270430830 = 339363218489 := by
  rw [show (8192 : ℕ) = 4096 + 4096 by decide,
    refined_decay_terminal_append, terminal197632, terminal201728]


/-- Compose the two verified terminal values. -/
private theorem join189440_16384 :
    refinedDecayTerminal 16384 755266732449 = 339363218489 := by
  rw [show (16384 : ℕ) = 8192 + 8192 by decide,
    refined_decay_terminal_append, join189440_8192, join197632_8192]


/-- Compose the two verified terminal values. -/
private theorem join177152_28672 :
    refinedDecayTerminal 28672 1376185712735 = 339363218489 := by
  rw [show (28672 : ℕ) = 12288 + 16384 by decide,
    refined_decay_terminal_append, join177152_12288, join189440_16384]


/-- Compose the two verified terminal values. -/
private theorem join209920_8192 :
    refinedDecayTerminal 8192 277847103404 = 186246483132 := by
  rw [show (8192 : ℕ) = 4096 + 4096 by decide,
    refined_decay_terminal_append, terminal209920, terminal214016]


/-- Compose the two verified terminal values. -/
private theorem join205824_12288 :
    refinedDecayTerminal 12288 339363218489 = 186246483132 := by
  rw [show (12288 : ℕ) = 4096 + 8192 by decide,
    refined_decay_terminal_append, terminal205824, join209920_8192]


/-- Compose the two verified terminal values. -/
private theorem join218112_8192 :
    refinedDecayTerminal 8192 186246483132 = 124844751122 := by
  rw [show (8192 : ℕ) = 4096 + 4096 by decide,
    refined_decay_terminal_append, terminal218112, terminal222208]


/-- Compose the two verified terminal values. -/
private theorem join226304_8192 :
    refinedDecayTerminal 8192 124844751122 = 83685939297 := by
  rw [show (8192 : ℕ) = 4096 + 4096 by decide,
    refined_decay_terminal_append, terminal226304, terminal230400]


/-- Compose the two verified terminal values. -/
private theorem join218112_16384 :
    refinedDecayTerminal 16384 186246483132 = 83685939297 := by
  rw [show (16384 : ℕ) = 8192 + 8192 by decide,
    refined_decay_terminal_append, join218112_8192, join226304_8192]


/-- Compose the two verified terminal values. -/
private theorem join205824_28672 :
    refinedDecayTerminal 28672 339363218489 = 83685939297 := by
  rw [show (28672 : ℕ) = 12288 + 16384 by decide,
    refined_decay_terminal_append, join205824_12288, join218112_16384]


/-- Compose the two verified terminal values. -/
private theorem join177152_57344 :
    refinedDecayTerminal 57344 1376185712735 = 83685939297 := by
  rw [show (57344 : ℕ) = 28672 + 28672 by decide,
    refined_decay_terminal_append, join177152_28672, join205824_28672]


/-- Compose the two verified terminal values. -/
private theorem join238592_8192 :
    refinedDecayTerminal 8192 68516252112 = 45927817277 := by
  rw [show (8192 : ℕ) = 4096 + 4096 by decide,
    refined_decay_terminal_append, terminal238592, terminal242688]


/-- Compose the two verified terminal values. -/
private theorem join234496_12288 :
    refinedDecayTerminal 12288 83685939297 = 45927817277 := by
  rw [show (12288 : ℕ) = 4096 + 8192 by decide,
    refined_decay_terminal_append, terminal234496, join238592_8192]


/-- Compose the two verified terminal values. -/
private theorem join246784_8192 :
    refinedDecayTerminal 8192 45927817277 = 30786336582 := by
  rw [show (8192 : ℕ) = 4096 + 4096 by decide,
    refined_decay_terminal_append, terminal246784, terminal250880]


/-- Compose the two verified terminal values. -/
private theorem join254976_8192 :
    refinedDecayTerminal 8192 30786336582 = 20636698568 := by
  rw [show (8192 : ℕ) = 4096 + 4096 by decide,
    refined_decay_terminal_append, terminal254976, terminal259072]


/-- Compose the two verified terminal values. -/
private theorem join246784_16384 :
    refinedDecayTerminal 16384 45927817277 = 20636698568 := by
  rw [show (16384 : ℕ) = 8192 + 8192 by decide,
    refined_decay_terminal_append, join246784_8192, join254976_8192]


/-- Compose the two verified terminal values. -/
private theorem join234496_28672 :
    refinedDecayTerminal 28672 83685939297 = 20636698568 := by
  rw [show (28672 : ℕ) = 12288 + 16384 by decide,
    refined_decay_terminal_append, join234496_12288, join246784_16384]


/-- Compose the two verified terminal values. -/
private theorem join267264_8192 :
    refinedDecayTerminal 8192 16895899776 = 11325660344 := by
  rw [show (8192 : ℕ) = 4096 + 4096 by decide,
    refined_decay_terminal_append, terminal267264, terminal271360]


/-- Compose the two verified terminal values. -/
private theorem join263168_12288 :
    refinedDecayTerminal 12288 20636698568 = 11325660344 := by
  rw [show (12288 : ℕ) = 4096 + 8192 by decide,
    refined_decay_terminal_append, terminal263168, join267264_8192]


/-- Compose the two verified terminal values. -/
private theorem join275456_8192 :
    refinedDecayTerminal 8192 11325660344 = 7591817158 := by
  rw [show (8192 : ℕ) = 4096 + 4096 by decide,
    refined_decay_terminal_append, terminal275456, terminal279552]


/-- Compose the two verified terminal values. -/
private theorem join283648_5630 :
    refinedDecayTerminal 5630 7591817158 = 5767095838 := by
  rw [show (5630 : ℕ) = 4096 + 1534 by decide,
    refined_decay_terminal_append, terminal283648, terminal287744]


/-- Compose the two verified terminal values. -/
private theorem join275456_13822 :
    refinedDecayTerminal 13822 11325660344 = 5767095838 := by
  rw [show (13822 : ℕ) = 8192 + 5630 by decide,
    refined_decay_terminal_append, join275456_8192, join283648_5630]


/-- Compose the two verified terminal values. -/
private theorem join263168_26110 :
    refinedDecayTerminal 26110 20636698568 = 5767095838 := by
  rw [show (26110 : ℕ) = 12288 + 13822 by decide,
    refined_decay_terminal_append, join263168_12288, join275456_13822]


/-- Compose the two verified terminal values. -/
private theorem join234496_54782 :
    refinedDecayTerminal 54782 83685939297 = 5767095838 := by
  rw [show (54782 : ℕ) = 28672 + 26110 by decide,
    refined_decay_terminal_append, join234496_28672, join263168_26110]


/-- Compose the two verified terminal values. -/
private theorem join177152_112126 :
    refinedDecayTerminal 112126 1376185712735 = 5767095838 := by
  rw [show (112126 : ℕ) = 57344 + 54782 by decide,
    refined_decay_terminal_append, join177152_57344, join234496_54782]


/-- Compose the two verified terminal values. -/
private theorem join66560_222718 :
    refinedDecayTerminal 222718 304696347018533 = 5767095838 := by
  rw [show (222718 : ℕ) = 110592 + 112126 by decide,
    refined_decay_terminal_append, join66560_110592, join177152_112126]


/-- All decay steps before the final digit and the terminal sample agree
with the spline definition. -/
theorem full_decay_prefix :
    (refinedPackInterval 66560 222718, refinedSplineSample 289279) =
      ((refinedPackDecay 222718 304696347018533).1, 5767095838) :=
  refined_decay_interval_of_terminal (by decide) (by decide) refined_spline_bridge join66560_222718

/-- Append the verified terminal sample to the packed decay prefix. -/
theorem full_decay_interval :
    refinedPackInterval 66560 222719 =
      (refinedPackDecay 222718 304696347018533).1 +
        (2 ^ 128) ^ 222718 * 2000005767095838 := by
  have hp : refinedPackInterval 66560 222718 = (refinedPackDecay 222718 304696347018533).1 :=
    congrArg Prod.fst full_decay_prefix
  have hs : refinedSplineSample 289279 = 5767095838 := congrArg Prod.snd full_decay_prefix
  have hd : refinedPackInterval 289278 1 = 2000005767095838 := by
    rw [refined_pack_interval_singleton, show (289278 : ℕ) + 1 = 289279 from rfl, hs]
    decide +kernel
  exact (refined_pack_interval_add 66560 222718 1).trans
    (congrArg₂ (fun x y : ℕ ↦ x + (2 ^ 128) ^ 222718 * y) hp hd)

end PseudoPrime.PrimeTestBounds.MillerRabin.DecayCert
