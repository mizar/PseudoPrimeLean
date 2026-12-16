/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal.ThetaTickBand
import all PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal.ThetaPackedBasis8192

/-! # Packed theta tiles from 20005440 to 21054016 -/

namespace PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal

/-- The packed sieve counts 1968 primes in (20005440, 20038208].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell20005440 :
    ThetaTickBand 9 20005440 20038208 20000391637181309823 20033476698250474479 := by
  exact
    tick_tile 1968 4472 (by decide)
      (packed_gain_8192 20005440 20038208 12 1968 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1948 primes in (20038208, 20070976].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell20038208 :
    ThetaTickBand 9 20038208 20070976 20033476698250474479 20066228717070006571 := by
  exact
    tick_tile 1948 4476 (by decide)
      (packed_gain_8192 20038208 20070976 12 1948 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1958 primes in (20070976, 20103744].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell20070976 :
    ThetaTickBand 9 20070976 20103744 20066228717070006571 20099152066517810485 := by
  exact
    tick_tile 1958 4480 (by decide)
      (packed_gain_8192 20070976 20103744 12 1958 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1931 primes in (20103744, 20136512].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell20103744 :
    ThetaTickBand 9 20103744 20136512 20099152066517810485 20131624566541559972 := by
  exact
    tick_tile 1931 4483 (by decide)
      (packed_gain_8192 20103744 20136512 12 1931 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1944 primes in (20136512, 20169280].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell20136512 :
    ThetaTickBand 9 20136512 20169280 20131624566541559972 20164318845701212100 := by
  exact
    tick_tile 1944 4487 (by decide)
      (packed_gain_8192 20136512 20169280 12 1944 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1965 primes in (20169280, 20202048].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell20169280 :
    ThetaTickBand 9 20169280 20202048 20164318845701212100 20197369498407392555 := by
  exact
    tick_tile 1965 4491 (by decide)
      (packed_gain_8192 20169280 20202048 12 1965 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1900 primes in (20202048, 20234816].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell20202048 :
    ThetaTickBand 9 20202048 20234816 20197369498407392555 20229329956316558255 := by
  exact
    tick_tile 1900 4494 (by decide)
      (packed_gain_8192 20202048 20234816 12 1900 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1957 primes in (20234816, 20267584].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell20234816 :
    ThetaTickBand 9 20234816 20267584 20229329956316558255 20262252398973970075 := by
  exact
    tick_tile 1957 4498 (by decide)
      (packed_gain_8192 20234816 20267584 12 1957 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1932 primes in (20267584, 20300352].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell20267584 :
    ThetaTickBand 9 20267584 20300352 20262252398973970075 20294757394057932931 := by
  exact
    tick_tile 1932 4501 (by decide)
      (packed_gain_8192 20267584 20300352 12 1932 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1944 primes in (20300352, 20333120].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell20300352 :
    ThetaTickBand 9 20300352 20333120 20294757394057932931 20327467422950153155 := by
  exact
    tick_tile 1944 4505 (by decide)
      (packed_gain_8192 20300352 20333120 12 1944 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1961 primes in (20333120, 20365888].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell20333120 :
    ThetaTickBand 9 20333120 20365888 20327467422950153155 20360466657911606991 := by
  exact
    tick_tile 1961 4509 (by decide)
      (packed_gain_8192 20333120 20365888 12 1961 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1942 primes in (20365888, 20398656].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell20365888 :
    ThetaTickBand 9 20365888 20398656 20360466657911606991 20393149291148449481 := by
  exact
    tick_tile 1942 4512 (by decide)
      (packed_gain_8192 20365888 20398656 12 1942 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1923 primes in (20398656, 20431424].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell20398656 :
    ThetaTickBand 9 20398656 20431424 20393149291148449481 20425515256296817469 := by
  exact
    tick_tile 1923 4516 (by decide)
      (packed_gain_8192 20398656 20431424 12 1923 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1912 primes in (20431424, 20464192].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell20431424 :
    ThetaTickBand 9 20431424 20464192 20425515256296817469 20457699147780862453 := by
  exact
    tick_tile 1912 4520 (by decide)
      (packed_gain_8192 20431424 20464192 12 1912 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1953 primes in (20464192, 20496960].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell20464192 :
    ThetaTickBand 9 20464192 20496960 20457699147780862453 20490576315352917469 := by
  exact
    tick_tile 1953 4523 (by decide)
      (packed_gain_8192 20464192 20496960 12 1953 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1965 primes in (20496960, 20529728].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell20496960 :
    ThetaTickBand 9 20496960 20529728 20490576315352917469 20523658637074408804 := by
  exact
    tick_tile 1965 4527 (by decide)
      (packed_gain_8192 20496960 20529728 12 1965 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1927 primes in (20529728, 20562496].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell20529728 :
    ThetaTickBand 9 20529728 20562496 20523658637074408804 20556104277040891562 := by
  exact
    tick_tile 1927 4530 (by decide)
      (packed_gain_8192 20529728 20562496 12 1927 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1979 primes in (20562496, 20595264].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell20562496 :
    ThetaTickBand 9 20562496 20595264 20556104277040891562 20589428617139863545 := by
  exact
    tick_tile 1979 4534 (by decide)
      (packed_gain_8192 20562496 20595264 12 1979 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1940 primes in (20595264, 20628032].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell20595264 :
    ThetaTickBand 9 20595264 20628032 20589428617139863545 20622099326002324265 := by
  exact
    tick_tile 1940 4538 (by decide)
      (packed_gain_8192 20595264 20628032 12 1940 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1929 primes in (20628032, 20660800].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell20628032 :
    ThetaTickBand 9 20628032 20660800 20622099326002324265 20654587855066089617 := by
  exact
    tick_tile 1929 4541 (by decide)
      (packed_gain_8192 20628032 20660800 12 1929 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1982 primes in (20660800, 20693568].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell20660800 :
    ThetaTickBand 9 20660800 20693568 20654587855066089617 20687972164327850449 := by
  exact
    tick_tile 1982 4545 (by decide)
      (packed_gain_8192 20660800 20693568 12 1982 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1973 primes in (20693568, 20726336].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell20693568 :
    ThetaTickBand 9 20693568 20726336 20687972164327850449 20721208006154647845 := by
  exact
    tick_tile 1973 4549 (by decide)
      (packed_gain_8192 20693568 20726336 12 1973 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1937 primes in (20726336, 20759104].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell20726336 :
    ThetaTickBand 9 20726336 20759104 20721208006154647845 20753840480278984074 := by
  exact
    tick_tile 1937 4552 (by decide)
      (packed_gain_8192 20726336 20759104 12 1937 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1943 primes in (20759104, 20791872].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell20759104 :
    ThetaTickBand 9 20759104 20791872 20753840480278984074 20786577104676623784 := by
  exact
    tick_tile 1943 4556 (by decide)
      (packed_gain_8192 20759104 20791872 12 1943 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1906 primes in (20791872, 20824640].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell20791872 :
    ThetaTickBand 9 20791872 20824640 20786577104676623784 20818693340236701550 := by
  exact
    tick_tile 1906 4559 (by decide)
      (packed_gain_8192 20791872 20824640 12 1906 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1940 primes in (20824640, 20857408].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell20824640 :
    ThetaTickBand 9 20824640 20857408 20818693340236701550 20851385532296095150 := by
  exact
    tick_tile 1940 4563 (by decide)
      (packed_gain_8192 20824640 20857408 12 1940 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1973 primes in (20857408, 20890176].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell20857408 :
    ThetaTickBand 9 20857408 20890176 20851385532296095150 20884636929618330984 := by
  exact
    tick_tile 1973 4566 (by decide)
      (packed_gain_8192 20857408 20890176 12 1973 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1930 primes in (20890176, 20922944].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell20890176 :
    ThetaTickBand 9 20890176 20922944 20884636929618330984 20917166667030774504 := by
  exact
    tick_tile 1930 4570 (by decide)
      (packed_gain_8192 20890176 20922944 12 1930 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1925 primes in (20922944, 20955712].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell20922944 :
    ThetaTickBand 9 20922944 20955712 20917166667030774504 20949615146147788079 := by
  exact
    tick_tile 1925 4574 (by decide)
      (packed_gain_8192 20922944 20955712 12 1925 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1951 primes in (20955712, 20988480].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell20955712 :
    ThetaTickBand 9 20955712 20988480 20949615146147788079 20982504941793061870 := by
  exact
    tick_tile 1951 4577 (by decide)
      (packed_gain_8192 20955712 20988480 12 1951 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1975 primes in (20988480, 21021248].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell20988480 :
    ThetaTickBand 9 20988480 21021248 20982504941793061870 21015802423233301395 := by
  exact
    tick_tile 1975 4581 (by decide)
      (packed_gain_8192 20988480 21021248 12 1975 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1939 primes in (21021248, 21054016].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell21021248 :
    ThetaTickBand 9 21021248 21054016 21015802423233301395 21048495988110095097 := by
  exact
    tick_tile 1939 4584 (by decide)
      (packed_gain_8192 21021248 21054016 12 1939 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- Join the certified tiles on [20005440, 21054016] at matching entrance ticks.
Each half gives the same coefficient on its closed interval. -/
public theorem window20005440 :
    ThetaTickBand 9 20005440 21054016 20000391637181309823 21048495988110095097 := by
  have hllll := tick_join cell20005440 cell20038208
  have hlllr := tick_join cell20070976 cell20103744
  have hlll := tick_join hllll hlllr
  have hllrl := tick_join cell20136512 cell20169280
  have hllrr := tick_join cell20202048 cell20234816
  have hllr := tick_join hllrl hllrr
  have hll := tick_join hlll hllr
  have hlrll := tick_join cell20267584 cell20300352
  have hlrlr := tick_join cell20333120 cell20365888
  have hlrl := tick_join hlrll hlrlr
  have hlrrl := tick_join cell20398656 cell20431424
  have hlrrr := tick_join cell20464192 cell20496960
  have hlrr := tick_join hlrrl hlrrr
  have hlr := tick_join hlrl hlrr
  have hl := tick_join hll hlr
  have hrlll := tick_join cell20529728 cell20562496
  have hrllr := tick_join cell20595264 cell20628032
  have hrll := tick_join hrlll hrllr
  have hrlrl := tick_join cell20660800 cell20693568
  have hrlrr := tick_join cell20726336 cell20759104
  have hrlr := tick_join hrlrl hrlrr
  have hrl := tick_join hrll hrlr
  have hrrll := tick_join cell20791872 cell20824640
  have hrrlr := tick_join cell20857408 cell20890176
  have hrrl := tick_join hrrll hrrlr
  have hrrrl := tick_join cell20922944 cell20955712
  have hrrrr := tick_join cell20988480 cell21021248
  have hrrr := tick_join hrrrl hrrrr
  have hrr := tick_join hrrl hrrr
  have hr := tick_join hrl hrr
  have h := tick_join hl hr
  exact h

end PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal
