/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal.ThetaTickBand
import all PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal.ThetaPackedBasis4096

/-! # Packed theta tiles from 3269184 to 3531328 -/

namespace PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal

/-- The packed sieve counts 547 primes in (3269184, 3277376].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell3269184 :
    ThetaTickBand 7 3269184 3277376 3267877915500665943 3276082942325904228 := by
  exact
    tick_tile 547 1808 (by decide)
      (packed_gain_4096 3269184 3277376 10 547 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 539 primes in (3277376, 3285568].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell3277376 :
    ThetaTickBand 7 3277376 3285568 3276082942325904228 3284169318748734241 := by
  exact
    tick_tile 539 1810 (by decide)
      (packed_gain_4096 3277376 3285568 10 539 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 548 primes in (3285568, 3293760].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell3285568 :
    ThetaTickBand 7 3285568 3293760 3284169318748734241 3292392086201185513 := by
  exact
    tick_tile 548 1812 (by decide)
      (packed_gain_4096 3285568 3293760 10 548 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 524 primes in (3293760, 3301952].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell3293760 :
    ThetaTickBand 7 3293760 3301952 3292392086201185513 3300256037308566277 := by
  exact
    tick_tile 524 1814 (by decide)
      (packed_gain_4096 3293760 3301952 10 524 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 560 primes in (3301952, 3310144].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell3301952 :
    ThetaTickBand 7 3301952 3310144 3300256037308566277 3308661650869978757 := by
  exact
    tick_tile 560 1817 (by decide)
      (packed_gain_4096 3301952 3310144 10 560 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 547 primes in (3310144, 3318336].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell3310144 :
    ThetaTickBand 7 3310144 3318336 3308661650869978757 3316873489410566395 := by
  exact
    tick_tile 547 1819 (by decide)
      (packed_gain_4096 3310144 3318336 10 547 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 546 primes in (3318336, 3326528].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell3318336 :
    ThetaTickBand 7 3318336 3326528 3316873489410566395 3325071664853060341 := by
  exact
    tick_tile 546 1821 (by decide)
      (packed_gain_4096 3318336 3326528 10 546 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 528 primes in (3326528, 3334720].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell3326528 :
    ThetaTickBand 7 3326528 3334720 3325071664853060341 3333000872393440885 := by
  exact
    tick_tile 528 1823 (by decide)
      (packed_gain_4096 3326528 3334720 10 528 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 565 primes in (3334720, 3342912].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell3334720 :
    ThetaTickBand 7 3334720 3342912 3333000872393440885 3341487114457773060 := by
  exact
    tick_tile 565 1826 (by decide)
      (packed_gain_4096 3334720 3342912 10 565 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 536 primes in (3342912, 3351104].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell3342912 :
    ThetaTickBand 7 3342912 3351104 3341487114457773060 3349539095580748452 := by
  exact
    tick_tile 536 1828 (by decide)
      (packed_gain_4096 3342912 3351104 10 536 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 504 primes in (3351104, 3359296].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell3351104 :
    ThetaTickBand 7 3351104 3359296 3349539095580748452 3357111594980192844 := by
  exact
    tick_tile 504 1830 (by decide)
      (packed_gain_4096 3351104 3359296 10 504 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 558 primes in (3359296, 3367488].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell3359296 :
    ThetaTickBand 7 3359296 3367488 3357111594980192844 3365496795984257946 := by
  exact
    tick_tile 558 1832 (by decide)
      (packed_gain_4096 3359296 3367488 10 558 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 547 primes in (3367488, 3375680].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell3367488 :
    ThetaTickBand 7 3367488 3375680 3365496795984257946 3373718029567190916 := by
  exact
    tick_tile 547 1835 (by decide)
      (packed_gain_4096 3367488 3375680 10 547 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 547 primes in (3375680, 3383872].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell3375680 :
    ThetaTickBand 7 3375680 3383872 3373718029567190916 3381940592104366925 := by
  exact
    tick_tile 547 1837 (by decide)
      (packed_gain_4096 3375680 3383872 10 547 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 557 primes in (3383872, 3392064].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell3383872 :
    ThetaTickBand 7 3383872 3392064 3381940592104366925 3390314825615190371 := by
  exact
    tick_tile 557 1839 (by decide)
      (packed_gain_4096 3383872 3392064 10 557 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 541 primes in (3392064, 3400256].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell3392064 :
    ThetaTickBand 7 3392064 3400256 3390314825615190371 3398449814514516976 := by
  exact
    tick_tile 541 1841 (by decide)
      (packed_gain_4096 3392064 3400256 10 541 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 549 primes in (3400256, 3408448].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell3400256 :
    ThetaTickBand 7 3400256 3408448 3398449814514516976 3406706422917583399 := by
  exact
    tick_tile 549 1843 (by decide)
      (packed_gain_4096 3400256 3408448 10 549 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 556 primes in (3408448, 3416640].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell3408448 :
    ThetaTickBand 7 3408448 3416640 3406706422917583399 3415069645710782807 := by
  exact
    tick_tile 556 1846 (by decide)
      (packed_gain_4096 3408448 3416640 10 556 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 547 primes in (3416640, 3424832].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell3416640 :
    ThetaTickBand 7 3416640 3424832 3415069645710782807 3423298805696646702 := by
  exact
    tick_tile 547 1848 (by decide)
      (packed_gain_4096 3416640 3424832 10 547 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 544 primes in (3424832, 3433024].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell3424832 :
    ThetaTickBand 7 3424832 3433024 3423298805696646702 3431484135934061902 := by
  exact
    tick_tile 544 1850 (by decide)
      (packed_gain_4096 3424832 3433024 10 544 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 566 primes in (3433024, 3441216].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell3433024 :
    ThetaTickBand 7 3433024 3441216 3431484135934061902 3440001842726492276 := by
  exact
    tick_tile 566 1852 (by decide)
      (packed_gain_4096 3433024 3441216 10 566 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 541 primes in (3441216, 3449408].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell3441216 :
    ThetaTickBand 7 3441216 3449408 3440001842726492276 3448144615040087133 := by
  exact
    tick_tile 541 1855 (by decide)
      (packed_gain_4096 3441216 3449408 10 541 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 546 primes in (3449408, 3457600].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell3449408 :
    ThetaTickBand 7 3449408 3457600 3448144615040087133 3456363942109852581 := by
  exact
    tick_tile 546 1857 (by decide)
      (packed_gain_4096 3449408 3457600 10 546 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 514 primes in (3457600, 3465792].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell3457600 :
    ThetaTickBand 7 3457600 3465792 3456363942109852581 3464102769409327203 := by
  exact
    tick_tile 514 1859 (by decide)
      (packed_gain_4096 3457600 3465792 10 514 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 548 primes in (3465792, 3473984].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell3465792 :
    ThetaTickBand 7 3465792 3473984 3464102769409327203 3472354800075076791 := by
  exact
    tick_tile 548 1861 (by decide)
      (packed_gain_4096 3465792 3473984 10 548 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 518 primes in (3473984, 3482176].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell3473984 :
    ThetaTickBand 7 3473984 3482176 3472354800075076791 3480156301012292735 := by
  exact
    tick_tile 518 1863 (by decide)
      (packed_gain_4096 3473984 3482176 10 518 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 516 primes in (3482176, 3490368].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell3482176 :
    ThetaTickBand 7 3482176 3490368 3480156301012292735 3487928895668467919 := by
  exact
    tick_tile 516 1866 (by decide)
      (packed_gain_4096 3482176 3490368 10 516 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 543 primes in (3490368, 3498560].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell3490368 :
    ThetaTickBand 7 3490368 3498560 3487928895668467919 3496109471776343585 := by
  exact
    tick_tile 543 1868 (by decide)
      (packed_gain_4096 3490368 3498560 10 543 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 543 primes in (3498560, 3506752].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell3498560 :
    ThetaTickBand 7 3498560 3506752 3496109471776343585 3504291320781158888 := by
  exact
    tick_tile 543 1870 (by decide)
      (packed_gain_4096 3498560 3506752 10 543 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 550 primes in (3506752, 3514944].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell3506752 :
    ThetaTickBand 7 3506752 3514944 3504291320781158888 3512579931066116088 := by
  exact
    tick_tile 550 1872 (by decide)
      (packed_gain_4096 3506752 3514944 10 550 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 524 primes in (3514944, 3523136].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell3514944 :
    ThetaTickBand 7 3514944 3523136 3512579931066116088 3520477938665393880 := by
  exact
    tick_tile 524 1874 (by decide)
      (packed_gain_4096 3514944 3523136 10 524 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 525 primes in (3523136, 3531328].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell3523136 :
    ThetaTickBand 7 3523136 3531328 3520477938665393880 3528392240738817255 := by
  exact
    tick_tile 525 1877 (by decide)
      (packed_gain_4096 3523136 3531328 10 525 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- Join the certified tiles on [3269184, 3531328] at matching entrance ticks.
Each half gives the same coefficient on its closed interval. -/
public theorem window3269184 :
    ThetaTickBand 7 3269184 3531328 3267877915500665943 3528392240738817255 := by
  have hllll := tick_join cell3269184 cell3277376
  have hlllr := tick_join cell3285568 cell3293760
  have hlll := tick_join hllll hlllr
  have hllrl := tick_join cell3301952 cell3310144
  have hllrr := tick_join cell3318336 cell3326528
  have hllr := tick_join hllrl hllrr
  have hll := tick_join hlll hllr
  have hlrll := tick_join cell3334720 cell3342912
  have hlrlr := tick_join cell3351104 cell3359296
  have hlrl := tick_join hlrll hlrlr
  have hlrrl := tick_join cell3367488 cell3375680
  have hlrrr := tick_join cell3383872 cell3392064
  have hlrr := tick_join hlrrl hlrrr
  have hlr := tick_join hlrl hlrr
  have hl := tick_join hll hlr
  have hrlll := tick_join cell3400256 cell3408448
  have hrllr := tick_join cell3416640 cell3424832
  have hrll := tick_join hrlll hrllr
  have hrlrl := tick_join cell3433024 cell3441216
  have hrlrr := tick_join cell3449408 cell3457600
  have hrlr := tick_join hrlrl hrlrr
  have hrl := tick_join hrll hrlr
  have hrrll := tick_join cell3465792 cell3473984
  have hrrlr := tick_join cell3482176 cell3490368
  have hrrl := tick_join hrrll hrrlr
  have hrrrl := tick_join cell3498560 cell3506752
  have hrrrr := tick_join cell3514944 cell3523136
  have hrrr := tick_join hrrrl hrrrr
  have hrr := tick_join hrrl hrrr
  have hr := tick_join hrl hrr
  have h := tick_join hl hr
  exact h

end PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal
