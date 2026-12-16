/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal.ThetaTickBand
import all PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal.ThetaPackedBasis8192

/-! # Packed theta tiles from 24199744 to 25248320 -/

namespace PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal

/-- The packed sieve counts 1949 primes in (24199744, 24232512].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell24199744 :
    ThetaTickBand 9 24199744 24232512 24192942122569246093 24226078733285141465 := by
  exact
    tick_tile 1949 4919 (by decide)
      (packed_gain_8192 24199744 24232512 12 1949 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1920 primes in (24232512, 24265280].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell24232512 :
    ThetaTickBand 9 24232512 24265280 24226078733285141465 24258724888275736025 := by
  exact
    tick_tile 1920 4922 (by decide)
      (packed_gain_8192 24232512 24265280 12 1920 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1957 primes in (24265280, 24298048].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell24265280 :
    ThetaTickBand 9 24265280 24298048 24258724888275736025 24292002806331106060 := by
  exact
    tick_tile 1957 4925 (by decide)
      (packed_gain_8192 24265280 24298048 12 1957 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1942 primes in (24298048, 24330816].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell24298048 :
    ThetaTickBand 9 24298048 24330816 24292002806331106060 24325028276630181214 := by
  exact
    tick_tile 1942 4929 (by decide)
      (packed_gain_8192 24298048 24330816 12 1942 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1926 primes in (24330816, 24363584].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell24330816 :
    ThetaTickBand 9 24330816 24363584 24325028276630181214 24357784247878606330 := by
  exact
    tick_tile 1926 4932 (by decide)
      (packed_gain_8192 24330816 24363584 12 1926 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1939 primes in (24363584, 24396352].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell24363584 :
    ThetaTickBand 9 24363584 24396352 24357784247878606330 24390763922820790979 := by
  exact
    tick_tile 1939 4935 (by decide)
      (packed_gain_8192 24363584 24396352 12 1939 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1927 primes in (24396352, 24429120].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell24396352 :
    ThetaTickBand 9 24396352 24429120 24390763922820790979 24423542084251032653 := by
  exact
    tick_tile 1927 4939 (by decide)
      (packed_gain_8192 24396352 24429120 12 1927 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1874 primes in (24429120, 24461888].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell24429120 :
    ThetaTickBand 9 24429120 24461888 24423542084251032653 24455421233666660899 := by
  exact
    tick_tile 1874 4942 (by decide)
      (packed_gain_8192 24429120 24461888 12 1874 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1943 primes in (24461888, 24494656].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell24461888 :
    ThetaTickBand 9 24461888 24494656 24455421233666660899 24488476765809874448 := by
  exact
    tick_tile 1943 4945 (by decide)
      (packed_gain_8192 24461888 24494656 12 1943 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1937 primes in (24494656, 24527424].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell24494656 :
    ThetaTickBand 9 24494656 24527424 24488476765809874448 24521432814594379372 := by
  exact
    tick_tile 1937 4949 (by decide)
      (packed_gain_8192 24494656 24527424 12 1937 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1927 primes in (24527424, 24560192].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell24527424 :
    ThetaTickBand 9 24527424 24560192 24521432814594379372 24554221299192057261 := by
  exact
    tick_tile 1927 4952 (by decide)
      (packed_gain_8192 24527424 24560192 12 1927 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1925 primes in (24560192, 24592960].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell24560192 :
    ThetaTickBand 9 24560192 24592960 24554221299192057261 24586978322417347086 := by
  exact
    tick_tile 1925 4955 (by decide)
      (packed_gain_8192 24560192 24592960 12 1925 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1912 primes in (24592960, 24625728].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell24592960 :
    ThetaTickBand 9 24592960 24625728 24586978322417347086 24619516677730767270 := by
  exact
    tick_tile 1912 4959 (by decide)
      (packed_gain_8192 24592960 24625728 12 1912 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1917 primes in (24625728, 24658496].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell24625728 :
    ThetaTickBand 9 24625728 24658496 24619516677730767270 24652142674359567537 := by
  exact
    tick_tile 1917 4962 (by decide)
      (packed_gain_8192 24625728 24658496 12 1917 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1980 primes in (24658496, 24691264].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell24658496 :
    ThetaTickBand 9 24658496 24691264 24652142674359567537 24685843525846786497 := by
  exact
    tick_tile 1980 4965 (by decide)
      (packed_gain_8192 24658496 24691264 12 1980 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1951 primes in (24691264, 24724032].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell24691264 :
    ThetaTickBand 9 24691264 24724032 24685843525846786497 24719053369908371165 := by
  exact
    tick_tile 1951 4969 (by decide)
      (packed_gain_8192 24691264 24724032 12 1951 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1904 primes in (24724032, 24756800].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell24724032 :
    ThetaTickBand 9 24724032 24756800 24719053369908371165 24751465706969402365 := by
  exact
    tick_tile 1904 4972 (by decide)
      (packed_gain_8192 24724032 24756800 12 1904 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1931 primes in (24756800, 24789568].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell24756800 :
    ThetaTickBand 9 24756800 24789568 24751465706969402365 24784340230274930272 := by
  exact
    tick_tile 1931 4975 (by decide)
      (packed_gain_8192 24756800 24789568 12 1931 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1903 primes in (24789568, 24822336].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell24789568 :
    ThetaTickBand 9 24789568 24822336 24784340230274930272 24816740581545617705 := by
  exact
    tick_tile 1903 4978 (by decide)
      (packed_gain_8192 24789568 24822336 12 1903 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1891 primes in (24822336, 24855104].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell24822336 :
    ThetaTickBand 9 24822336 24855104 24816740581545617705 24848939119464720686 := by
  exact
    tick_tile 1891 4982 (by decide)
      (packed_gain_8192 24822336 24855104 12 1891 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1944 primes in (24855104, 24887872].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell24855104 :
    ThetaTickBand 9 24855104 24887872 24848939119464720686 24882042666282889070 := by
  exact
    tick_tile 1944 4985 (by decide)
      (packed_gain_8192 24855104 24887872 12 1944 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1888 primes in (24887872, 24920640].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell24887872 :
    ThetaTickBand 9 24887872 24920640 24882042666282889070 24914195100196262894 := by
  exact
    tick_tile 1888 4988 (by decide)
      (packed_gain_8192 24887872 24920640 12 1888 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1915 primes in (24920640, 24953408].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell24920640 :
    ThetaTickBand 9 24920640 24953408 24914195100196262894 24946809860554571769 := by
  exact
    tick_tile 1915 4992 (by decide)
      (packed_gain_8192 24920640 24953408 12 1915 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1959 primes in (24953408, 24986176].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell24953408 :
    ThetaTickBand 9 24953408 24986176 24946809860554571769 24980176567811630481 := by
  exact
    tick_tile 1959 4995 (by decide)
      (packed_gain_8192 24953408 24986176 12 1959 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1932 primes in (24986176, 25018944].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell24986176 :
    ThetaTickBand 9 24986176 25018944 24980176567811630481 25013085931945402845 := by
  exact
    tick_tile 1932 4998 (by decide)
      (packed_gain_8192 24986176 25018944 12 1932 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1871 primes in (25018944, 25051712].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell25018944 :
    ThetaTickBand 9 25018944 25051712 25013085931945402845 25044958683884437937 := by
  exact
    tick_tile 1871 5001 (by decide)
      (packed_gain_8192 25018944 25051712 12 1871 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1968 primes in (25051712, 25084480].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell25051712 :
    ThetaTickBand 9 25051712 25084480 25044958683884437937 25078486419861768161 := by
  exact
    tick_tile 1968 5005 (by decide)
      (packed_gain_8192 25051712 25084480 12 1968 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1954 primes in (25084480, 25117248].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell25084480 :
    ThetaTickBand 9 25084480 25117248 25078486419861768161 25111778198946481361 := by
  exact
    tick_tile 1954 5008 (by decide)
      (packed_gain_8192 25084480 25117248 12 1954 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1885 primes in (25117248, 25150016].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell25117248 :
    ThetaTickBand 9 25117248 25150016 25111778198946481361 25143896832654870966 := by
  exact
    tick_tile 1885 5011 (by decide)
      (packed_gain_8192 25117248 25150016 12 1885 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1887 primes in (25150016, 25182784].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell25150016 :
    ThetaTickBand 9 25150016 25182784 25143896832654870966 25176052003686370410 := by
  exact
    tick_tile 1887 5014 (by decide)
      (packed_gain_8192 25150016 25182784 12 1887 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1905 primes in (25182784, 25215552].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell25182784 :
    ThetaTickBand 9 25182784 25215552 25176052003686370410 25208516387216229525 := by
  exact
    tick_tile 1905 5018 (by decide)
      (packed_gain_8192 25182784 25215552 12 1905 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1865 primes in (25215552, 25248320].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell25215552 :
    ThetaTickBand 9 25215552 25248320 25208516387216229525 25240301529068192470 := by
  exact
    tick_tile 1865 5021 (by decide)
      (packed_gain_8192 25215552 25248320 12 1865 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- Join the certified tiles on [24199744, 25248320] at matching entrance ticks.
Each half gives the same coefficient on its closed interval. -/
public theorem window24199744 :
    ThetaTickBand 9 24199744 25248320 24192942122569246093 25240301529068192470 := by
  have hllll := tick_join cell24199744 cell24232512
  have hlllr := tick_join cell24265280 cell24298048
  have hlll := tick_join hllll hlllr
  have hllrl := tick_join cell24330816 cell24363584
  have hllrr := tick_join cell24396352 cell24429120
  have hllr := tick_join hllrl hllrr
  have hll := tick_join hlll hllr
  have hlrll := tick_join cell24461888 cell24494656
  have hlrlr := tick_join cell24527424 cell24560192
  have hlrl := tick_join hlrll hlrlr
  have hlrrl := tick_join cell24592960 cell24625728
  have hlrrr := tick_join cell24658496 cell24691264
  have hlrr := tick_join hlrrl hlrrr
  have hlr := tick_join hlrl hlrr
  have hl := tick_join hll hlr
  have hrlll := tick_join cell24724032 cell24756800
  have hrllr := tick_join cell24789568 cell24822336
  have hrll := tick_join hrlll hrllr
  have hrlrl := tick_join cell24855104 cell24887872
  have hrlrr := tick_join cell24920640 cell24953408
  have hrlr := tick_join hrlrl hrlrr
  have hrl := tick_join hrll hrlr
  have hrrll := tick_join cell24986176 cell25018944
  have hrrlr := tick_join cell25051712 cell25084480
  have hrrl := tick_join hrrll hrrlr
  have hrrrl := tick_join cell25117248 cell25150016
  have hrrrr := tick_join cell25182784 cell25215552
  have hrrr := tick_join hrrrl hrrrr
  have hrr := tick_join hrrl hrrr
  have hr := tick_join hrl hrr
  have h := tick_join hl hr
  exact h

end PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal
