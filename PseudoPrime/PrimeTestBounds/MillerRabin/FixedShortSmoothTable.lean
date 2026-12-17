/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortSmoothWindow
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortMask
import all PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal.JointPackedMask
import all PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal.ThetaPackedBasis4096

/-! # Smooth product certificates for all low heights -/

public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

private theorem window_13 : SmoothWindow 13 19 := by
  exact smooth_window 16 16 0 12 (by decide +kernel)

private theorem window_19 : SmoothWindow 19 26 := by
  exact smooth_window 7 16 1 11 (by decide +kernel)

private theorem window_26 : SmoothWindow 26 33 := by
  exact smooth_window 7 16 1 18 (by decide +kernel)

private theorem window_33 : SmoothWindow 33 39 := by
  exact smooth_window 7 16 2 18 (by decide +kernel)

private theorem window_39 : SmoothWindow 39 46 := by
  exact smooth_window 7 22 3 17 (by decide +kernel)

private theorem window_46 : SmoothWindow 46 51 := by
  exact smooth_window 8 29 4 13 (by decide +kernel)

private theorem window_51 : SmoothWindow 51 57 := by
  exact smooth_window 8 37 4 18 (by decide +kernel)

private theorem window_57 : SmoothWindow 57 65 := by
  exact smooth_window 8 45 5 16 (by decide +kernel)

private theorem window_65 : SmoothWindow 65 71 := by
  exact smooth_window 9 58 5 19 (by decide +kernel)

private theorem window_71 : SmoothWindow 71 78 := by
  exact smooth_window 9 68 6 16 (by decide +kernel)

private theorem window_78 : SmoothWindow 78 86 := by
  exact smooth_window 9 82 7 14 (by decide +kernel)

private theorem window_86 : SmoothWindow 86 94 := by
  exact smooth_window 9 89 8 13 (by decide +kernel)

private theorem window_94 : SmoothWindow 94 101 := by
  exact smooth_window 9 89 8 21 (by decide +kernel)

private theorem window_101 : SmoothWindow 101 108 := by
  exact smooth_window 10 129 8 20 (by decide +kernel)

private theorem window_108 : SmoothWindow 108 117 := by
  exact smooth_window 10 146 9 17 (by decide +kernel)

private theorem window_117 : SmoothWindow 117 127 := by
  exact smooth_window 10 164 10 16 (by decide +kernel)

private theorem window_127 : SmoothWindow 127 135 := by
  exact smooth_window 10 164 11 16 (by decide +kernel)

private theorem window_135 : SmoothWindow 135 141 := by
  exact smooth_window 11 213 11 13 (by decide +kernel)

private theorem window_141 : SmoothWindow 141 148 := by
  exact smooth_window 11 232 11 19 (by decide +kernel)

private theorem window_148 : SmoothWindow 148 157 := by
  exact smooth_window 11 254 12 15 (by decide +kernel)

private theorem window_157 : SmoothWindow 157 167 := by
  exact smooth_window 11 280 13 13 (by decide +kernel)

private theorem window_167 : SmoothWindow 167 178 := by
  exact smooth_window 11 301 14 12 (by decide +kernel)

private theorem window_178 : SmoothWindow 178 187 := by
  exact smooth_window 11 301 15 12 (by decide +kernel)

private theorem window_187 : SmoothWindow 187 194 := by
  exact smooth_window 11 301 15 21 (by decide +kernel)

private theorem window_194 : SmoothWindow 194 201 := by
  exact smooth_window 12 408 15 13 (by decide +kernel)

private theorem window_201 : SmoothWindow 201 209 := by
  exact smooth_window 12 431 15 20 (by decide +kernel)

private theorem window_209 : SmoothWindow 209 218 := by
  exact smooth_window 12 460 16 16 (by decide +kernel)

private theorem window_218 : SmoothWindow 218 229 := by
  exact smooth_window 12 498 17 13 (by decide +kernel)

private theorem window_229 : SmoothWindow 229 242 := by
  exact smooth_window 12 542 18 12 (by decide +kernel)

private theorem window_242 : SmoothWindow 242 254 := by
  exact smooth_window 12 556 19 13 (by decide +kernel)

private theorem window_254 : SmoothWindow 254 264 := by
  exact smooth_window 12 556 20 13 (by decide +kernel)

private theorem window_264 : SmoothWindow 264 272 := by
  exact smooth_window 12 556 20 23 (by decide +kernel)

private theorem window_272 : SmoothWindow 272 278 := by
  exact smooth_window 12 556 21 19 (by decide +kernel)

private theorem window_278 : SmoothWindow 278 286 := by
  exact smooth_window 13 767 20 17 (by decide +kernel)

private theorem window_286 : SmoothWindow 286 294 := by
  exact smooth_window 13 803 21 12 (by decide +kernel)

private theorem window_294 : SmoothWindow 294 304 := by
  exact smooth_window 13 844 21 20 (by decide +kernel)

private theorem window_304 : SmoothWindow 304 316 := by
  exact smooth_window 13 897 22 17 (by decide +kernel)

private theorem window_316 : SmoothWindow 316 330 := by
  exact smooth_window 13 958 23 16 (by decide +kernel)

private theorem window_330 : SmoothWindow 330 346 := by
  exact smooth_window 13 1020 24 17 (by decide +kernel)

private theorem window_346 : SmoothWindow 346 359 := by
  exact smooth_window 13 1020 25 20 (by decide +kernel)

private theorem window_359 : SmoothWindow 359 370 := by
  exact smooth_window 13 1020 26 20 (by decide +kernel)

private theorem window_370 : SmoothWindow 370 379 := by
  exact smooth_window 13 1020 27 18 (by decide +kernel)

private theorem window_379 : SmoothWindow 379 386 := by
  exact smooth_window 13 1020 28 14 (by decide +kernel)

private theorem window_386 : SmoothWindow 386 392 := by
  exact smooth_window 14 1362 26 21 (by decide +kernel)

private theorem window_392 : SmoothWindow 392 399 := by
  exact smooth_window 14 1397 27 13 (by decide +kernel)

private theorem window_399 : SmoothWindow 399 407 := by
  exact smooth_window 14 1444 27 20 (by decide +kernel)

private theorem window_407 : SmoothWindow 407 417 := by
  exact smooth_window 14 1499 28 14 (by decide +kernel)

private theorem window_417 : SmoothWindow 417 428 := by
  exact smooth_window 14 1566 29 10 (by decide +kernel)

private theorem window_428 : SmoothWindow 428 441 := by
  exact smooth_window 14 1640 29 21 (by decide +kernel)

private theorem window_441 : SmoothWindow 441 457 := by
  exact smooth_window 14 1727 30 20 (by decide +kernel)

private theorem window_457 : SmoothWindow 457 476 := by
  exact smooth_window 14 1846 31 22 (by decide +kernel)

private theorem window_476 : SmoothWindow 476 494 := by
  exact smooth_window 14 1892 33 13 (by decide +kernel)

private theorem window_494 : SmoothWindow 494 509 := by
  exact smooth_window 14 1892 34 17 (by decide +kernel)

private theorem window_509 : SmoothWindow 509 522 := by
  exact smooth_window 14 1892 35 18 (by decide +kernel)

private theorem window_522 : SmoothWindow 522 532 := by
  exact smooth_window 14 1892 36 17 (by decide +kernel)

private theorem window_532 : SmoothWindow 532 540 := by
  exact smooth_window 14 1892 37 13 (by decide +kernel)

private theorem window_540 : SmoothWindow 540 547 := by
  exact smooth_window 14 1892 37 21 (by decide +kernel)

private theorem window_547 : SmoothWindow 547 553 := by
  exact smooth_window 15 2539 35 21 (by decide +kernel)

private theorem window_553 : SmoothWindow 553 560 := by
  exact smooth_window 15 2589 36 12 (by decide +kernel)

private theorem window_560 : SmoothWindow 560 569 := by
  exact smooth_window 15 2649 36 19 (by decide +kernel)

private theorem window_569 : SmoothWindow 569 579 := by
  exact smooth_window 15 2722 37 13 (by decide +kernel)

private theorem window_579 : SmoothWindow 579 590 := by
  exact smooth_window 15 2804 37 23 (by decide +kernel)

private theorem window_590 : SmoothWindow 590 603 := by
  exact smooth_window 15 2904 38 19 (by decide +kernel)

private theorem window_603 : SmoothWindow 603 618 := by
  exact smooth_window 15 3013 39 17 (by decide +kernel)

private theorem window_618 : SmoothWindow 618 636 := by
  exact smooth_window 15 3154 40 17 (by decide +kernel)

private theorem window_636 : SmoothWindow 636 657 := by
  exact smooth_window 15 3313 41 20 (by decide +kernel)

private theorem window_657 : SmoothWindow 657 681 := by
  exact smooth_window 15 3504 43 11 (by decide +kernel)

private theorem window_681 : SmoothWindow 681 701 := by
  exact smooth_window 15 3504 44 20 (by decide +kernel)

private theorem window_701 : SmoothWindow 701 718 := by
  exact smooth_window 15 3504 46 10 (by decide +kernel)

private theorem window_718 : SmoothWindow 718 732 := by
  exact smooth_window 15 3504 47 12 (by decide +kernel)

private theorem window_732 : SmoothWindow 732 744 := by
  exact smooth_window 15 3504 48 11 (by decide +kernel)

private theorem window_744 : SmoothWindow 744 753 := by
  exact smooth_window 15 3504 49 8 (by decide +kernel)

private theorem window_753 : SmoothWindow 753 762 := by
  exact smooth_window 15 3504 49 17 (by decide +kernel)

private theorem window_762 : SmoothWindow 762 768 := by
  exact smooth_window 15 3504 50 11 (by decide +kernel)

private theorem window_768 : SmoothWindow 768 774 := by
  exact smooth_window 16 4660 47 15 (by decide +kernel)

private theorem window_774 : SmoothWindow 774 780 := by
  exact smooth_window 16 4721 47 21 (by decide +kernel)

private theorem window_780 : SmoothWindow 780 787 := by
  exact smooth_window 16 4784 48 11 (by decide +kernel)

private theorem window_787 : SmoothWindow 787 795 := by
  exact smooth_window 16 4859 48 18 (by decide +kernel)

private theorem window_795 : SmoothWindow 795 804 := by
  exact smooth_window 16 4949 49 10 (by decide +kernel)

private theorem window_804 : SmoothWindow 804 815 := by
  exact smooth_window 16 5053 49 19 (by decide +kernel)

private theorem window_815 : SmoothWindow 815 827 := by
  exact smooth_window 16 5182 50 14 (by decide +kernel)

private theorem window_827 : SmoothWindow 827 841 := by
  exact smooth_window 16 5319 51 10 (by decide +kernel)

private theorem window_841 : SmoothWindow 841 856 := by
  exact smooth_window 16 5479 52 8 (by decide +kernel)

private theorem window_856 : SmoothWindow 856 874 := by
  exact smooth_window 16 5655 52 23 (by decide +kernel)

private theorem window_874 : SmoothWindow 874 895 := by
  exact smooth_window 16 5884 54 9 (by decide +kernel)

private theorem window_895 : SmoothWindow 895 920 := by
  exact smooth_window 16 6139 55 14 (by decide +kernel)

private theorem window_920 : SmoothWindow 920 949 := by
  exact smooth_window 16 6442 56 23 (by decide +kernel)

private theorem cover_13_26 : SmoothWindow 13 26 := by
  exact window_13.join window_19

private theorem cover_26_39 : SmoothWindow 26 39 := by
  exact window_26.join window_33

private theorem cover_39_51 : SmoothWindow 39 51 := by
  exact window_39.join window_46

private theorem cover_51_65 : SmoothWindow 51 65 := by
  exact window_51.join window_57

private theorem cover_65_78 : SmoothWindow 65 78 := by
  exact window_65.join window_71

private theorem cover_78_94 : SmoothWindow 78 94 := by
  exact window_78.join window_86

private theorem cover_94_108 : SmoothWindow 94 108 := by
  exact window_94.join window_101

private theorem cover_108_127 : SmoothWindow 108 127 := by
  exact window_108.join window_117

private theorem cover_127_141 : SmoothWindow 127 141 := by
  exact window_127.join window_135

private theorem cover_141_157 : SmoothWindow 141 157 := by
  exact window_141.join window_148

private theorem cover_157_178 : SmoothWindow 157 178 := by
  exact window_157.join window_167

private theorem cover_178_194 : SmoothWindow 178 194 := by
  exact window_178.join window_187

private theorem cover_194_209 : SmoothWindow 194 209 := by
  exact window_194.join window_201

private theorem cover_209_229 : SmoothWindow 209 229 := by
  exact window_209.join window_218

private theorem cover_229_254 : SmoothWindow 229 254 := by
  exact window_229.join window_242

private theorem cover_254_272 : SmoothWindow 254 272 := by
  exact window_254.join window_264

private theorem cover_272_286 : SmoothWindow 272 286 := by
  exact window_272.join window_278

private theorem cover_286_304 : SmoothWindow 286 304 := by
  exact window_286.join window_294

private theorem cover_304_330 : SmoothWindow 304 330 := by
  exact window_304.join window_316

private theorem cover_330_359 : SmoothWindow 330 359 := by
  exact window_330.join window_346

private theorem cover_359_379 : SmoothWindow 359 379 := by
  exact window_359.join window_370

private theorem cover_379_392 : SmoothWindow 379 392 := by
  exact window_379.join window_386

private theorem cover_392_407 : SmoothWindow 392 407 := by
  exact window_392.join window_399

private theorem cover_407_428 : SmoothWindow 407 428 := by
  exact window_407.join window_417

private theorem cover_428_457 : SmoothWindow 428 457 := by
  exact window_428.join window_441

private theorem cover_457_494 : SmoothWindow 457 494 := by
  exact window_457.join window_476

private theorem cover_494_522 : SmoothWindow 494 522 := by
  exact window_494.join window_509

private theorem cover_522_540 : SmoothWindow 522 540 := by
  exact window_522.join window_532

private theorem cover_540_553 : SmoothWindow 540 553 := by
  exact window_540.join window_547

private theorem cover_553_569 : SmoothWindow 553 569 := by
  exact window_553.join window_560

private theorem cover_569_590 : SmoothWindow 569 590 := by
  exact window_569.join window_579

private theorem cover_590_618 : SmoothWindow 590 618 := by
  exact window_590.join window_603

private theorem cover_618_657 : SmoothWindow 618 657 := by
  exact window_618.join window_636

private theorem cover_657_701 : SmoothWindow 657 701 := by
  exact window_657.join window_681

private theorem cover_701_732 : SmoothWindow 701 732 := by
  exact window_701.join window_718

private theorem cover_732_753 : SmoothWindow 732 753 := by
  exact window_732.join window_744

private theorem cover_753_768 : SmoothWindow 753 768 := by
  exact window_753.join window_762

private theorem cover_768_780 : SmoothWindow 768 780 := by
  exact window_768.join window_774

private theorem cover_780_795 : SmoothWindow 780 795 := by
  exact window_780.join window_787

private theorem cover_795_815 : SmoothWindow 795 815 := by
  exact window_795.join window_804

private theorem cover_815_841 : SmoothWindow 815 841 := by
  exact window_815.join window_827

private theorem cover_841_874 : SmoothWindow 841 874 := by
  exact window_841.join window_856

private theorem cover_874_920 : SmoothWindow 874 920 := by
  exact window_874.join window_895

private theorem cover_13_39 : SmoothWindow 13 39 := by
  exact cover_13_26.join cover_26_39

private theorem cover_39_65 : SmoothWindow 39 65 := by
  exact cover_39_51.join cover_51_65

private theorem cover_65_94 : SmoothWindow 65 94 := by
  exact cover_65_78.join cover_78_94

private theorem cover_94_127 : SmoothWindow 94 127 := by
  exact cover_94_108.join cover_108_127

private theorem cover_127_157 : SmoothWindow 127 157 := by
  exact cover_127_141.join cover_141_157

private theorem cover_157_194 : SmoothWindow 157 194 := by
  exact cover_157_178.join cover_178_194

private theorem cover_194_229 : SmoothWindow 194 229 := by
  exact cover_194_209.join cover_209_229

private theorem cover_229_272 : SmoothWindow 229 272 := by
  exact cover_229_254.join cover_254_272

private theorem cover_272_304 : SmoothWindow 272 304 := by
  exact cover_272_286.join cover_286_304

private theorem cover_304_359 : SmoothWindow 304 359 := by
  exact cover_304_330.join cover_330_359

private theorem cover_359_392 : SmoothWindow 359 392 := by
  exact cover_359_379.join cover_379_392

private theorem cover_392_428 : SmoothWindow 392 428 := by
  exact cover_392_407.join cover_407_428

private theorem cover_428_494 : SmoothWindow 428 494 := by
  exact cover_428_457.join cover_457_494

private theorem cover_494_540 : SmoothWindow 494 540 := by
  exact cover_494_522.join cover_522_540

private theorem cover_540_569 : SmoothWindow 540 569 := by
  exact cover_540_553.join cover_553_569

private theorem cover_569_618 : SmoothWindow 569 618 := by
  exact cover_569_590.join cover_590_618

private theorem cover_618_701 : SmoothWindow 618 701 := by
  exact cover_618_657.join cover_657_701

private theorem cover_701_753 : SmoothWindow 701 753 := by
  exact cover_701_732.join cover_732_753

private theorem cover_753_780 : SmoothWindow 753 780 := by
  exact cover_753_768.join cover_768_780

private theorem cover_780_815 : SmoothWindow 780 815 := by
  exact cover_780_795.join cover_795_815

private theorem cover_815_874 : SmoothWindow 815 874 := by
  exact cover_815_841.join cover_841_874

private theorem cover_874_949 : SmoothWindow 874 949 := by
  exact cover_874_920.join window_920

private theorem cover_13_65 : SmoothWindow 13 65 := by
  exact cover_13_39.join cover_39_65

private theorem cover_65_127 : SmoothWindow 65 127 := by
  exact cover_65_94.join cover_94_127

private theorem cover_127_194 : SmoothWindow 127 194 := by
  exact cover_127_157.join cover_157_194

private theorem cover_194_272 : SmoothWindow 194 272 := by
  exact cover_194_229.join cover_229_272

private theorem cover_272_359 : SmoothWindow 272 359 := by
  exact cover_272_304.join cover_304_359

private theorem cover_359_428 : SmoothWindow 359 428 := by
  exact cover_359_392.join cover_392_428

private theorem cover_428_540 : SmoothWindow 428 540 := by
  exact cover_428_494.join cover_494_540

private theorem cover_540_618 : SmoothWindow 540 618 := by
  exact cover_540_569.join cover_569_618

private theorem cover_618_753 : SmoothWindow 618 753 := by
  exact cover_618_701.join cover_701_753

private theorem cover_753_815 : SmoothWindow 753 815 := by
  exact cover_753_780.join cover_780_815

private theorem cover_815_949 : SmoothWindow 815 949 := by
  exact cover_815_874.join cover_874_949

private theorem cover_13_127 : SmoothWindow 13 127 := by
  exact cover_13_65.join cover_65_127

private theorem cover_127_272 : SmoothWindow 127 272 := by
  exact cover_127_194.join cover_194_272

private theorem cover_272_428 : SmoothWindow 272 428 := by
  exact cover_272_359.join cover_359_428

private theorem cover_428_618 : SmoothWindow 428 618 := by
  exact cover_428_540.join cover_540_618

private theorem cover_618_815 : SmoothWindow 618 815 := by
  exact cover_618_753.join cover_753_815

private theorem cover_13_272 : SmoothWindow 13 272 := by
  exact cover_13_127.join cover_127_272

private theorem cover_272_618 : SmoothWindow 272 618 := by
  exact cover_272_428.join cover_428_618

private theorem cover_618_949 : SmoothWindow 618 949 := by
  exact cover_618_815.join cover_815_949

private theorem cover_13_618 : SmoothWindow 13 618 := by
  exact cover_13_272.join cover_272_618

private theorem cover_13_949 : SmoothWindow 13 949 := by
  exact cover_13_618.join cover_618_949

/-- The 87 consecutive windows cover all required moduli from 8192 to n
when the log height is between 24.5 and 645.606. Each lower count is
checked with the prime sieve and the binary cost recurrence. -/
theorem fixedShort_smooth {n : ℕ} (hl : 24.5 ≤ Real.log n) (hh : Real.log n ≤ 645.606) :
    SmoothSupply n (fixedShortCutoff (Real.log n)) := by
  exact cover_13_949.supply (by decide) hl hh

end PseudoPrime.PrimeTestBounds.MillerRabin
