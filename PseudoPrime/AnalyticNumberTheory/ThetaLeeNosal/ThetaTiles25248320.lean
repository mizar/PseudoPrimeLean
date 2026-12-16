/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal.ThetaTickBand
import all PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal.ThetaPackedBasis8192

/-! # Packed theta tiles from 25248320 to 26296896 -/

namespace PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal

/-- The packed sieve counts 1946 primes in (25248320, 25281088].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell25248320 :
    ThetaTickBand 9 25248320 25281088 25240301529068192470 25273469678809442042 := by
  exact
    tick_tile 1946 5024 (by decide)
      (packed_gain_8192 25248320 25281088 12 1946 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1909 primes in (25281088, 25313856].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell25281088 :
    ThetaTickBand 9 25281088 25313856 25273469678809442042 25306009666465098192 := by
  exact
    tick_tile 1909 5028 (by decide)
      (packed_gain_8192 25281088 25313856 12 1909 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1933 primes in (25313856, 25346624].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell25313856 :
    ThetaTickBand 9 25313856 25346624 25306009666465098192 25338961251492410993 := by
  exact
    tick_tile 1933 5031 (by decide)
      (packed_gain_8192 25313856 25346624 12 1933 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1891 primes in (25346624, 25379392].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell25346624 :
    ThetaTickBand 9 25346624 25379392 25338961251492410993 25371199314451769086 := by
  exact
    tick_tile 1891 5034 (by decide)
      (packed_gain_8192 25346624 25379392 12 1891 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1925 primes in (25379392, 25412160].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell25379392 :
    ThetaTickBand 9 25379392 25412160 25371199314451769086 25404019501585402986 := by
  exact
    tick_tile 1925 5037 (by decide)
      (packed_gain_8192 25379392 25412160 12 1925 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1903 primes in (25412160, 25444928].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell25412160 :
    ThetaTickBand 9 25412160 25444928 25404019501585402986 25436467056089247422 := by
  exact
    tick_tile 1903 5041 (by decide)
      (packed_gain_8192 25412160 25444928 12 1903 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1969 primes in (25444928, 25477696].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell25444928 :
    ThetaTickBand 9 25444928 25477696 25436467056089247422 25470042496341338797 := by
  exact
    tick_tile 1969 5044 (by decide)
      (packed_gain_8192 25444928 25477696 12 1969 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1884 primes in (25477696, 25510464].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell25477696 :
    ThetaTickBand 9 25477696 25510464 25470042496341338797 25502170938659047225 := by
  exact
    tick_tile 1884 5047 (by decide)
      (packed_gain_8192 25477696 25510464 12 1884 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1947 primes in (25510464, 25543232].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell25510464 :
    ThetaTickBand 9 25510464 25543232 25502170938659047225 25535376241805057011 := by
  exact
    tick_tile 1947 5050 (by decide)
      (packed_gain_8192 25510464 25543232 12 1947 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1921 primes in (25543232, 25576000].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell25543232 :
    ThetaTickBand 9 25543232 25576000 25535376241805057011 25568140590810741309 := by
  exact
    tick_tile 1921 5054 (by decide)
      (packed_gain_8192 25543232 25576000 12 1921 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1917 primes in (25576000, 25608768].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell25576000 :
    ThetaTickBand 9 25576000 25608768 25568140590810741309 25600839173324238498 := by
  exact
    tick_tile 1917 5057 (by decide)
      (packed_gain_8192 25576000 25608768 12 1917 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1931 primes in (25608768, 25641536].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell25608768 :
    ThetaTickBand 9 25608768 25641536 25600839173324238498 25633779027832564123 := by
  exact
    tick_tile 1931 5060 (by decide)
      (packed_gain_8192 25608768 25641536 12 1931 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1865 primes in (25641536, 25674304].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell25641536 :
    ThetaTickBand 9 25641536 25674304 25633779027832564123 25665595409128527138 := by
  exact
    tick_tile 1865 5063 (by decide)
      (packed_gain_8192 25641536 25674304 12 1865 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1949 primes in (25674304, 25707072].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell25674304 :
    ThetaTickBand 9 25674304 25707072 25665595409128527138 25698847295198648061 := by
  exact
    tick_tile 1949 5066 (by decide)
      (packed_gain_8192 25674304 25707072 12 1949 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1933 primes in (25707072, 25739840].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell25707072 :
    ThetaTickBand 9 25707072 25739840 25698847295198648061 25731828676034597798 := by
  exact
    tick_tile 1933 5070 (by decide)
      (packed_gain_8192 25707072 25739840 12 1933 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1939 primes in (25739840, 25772608].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell25739840 :
    ThetaTickBand 9 25739840 25772608 25731828676034597798 25764914900534893989 := by
  exact
    tick_tile 1939 5073 (by decide)
      (packed_gain_8192 25739840 25772608 12 1939 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1925 primes in (25772608, 25805376].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell25772608 :
    ThetaTickBand 9 25772608 25805376 25764914900534893989 25797764684366031339 := by
  exact
    tick_tile 1925 5076 (by decide)
      (packed_gain_8192 25772608 25805376 12 1925 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1935 primes in (25805376, 25838144].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell25805376 :
    ThetaTickBand 9 25805376 25838144 25797764684366031339 25830787575037463154 := by
  exact
    tick_tile 1935 5079 (by decide)
      (packed_gain_8192 25805376 25838144 12 1935 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1931 primes in (25838144, 25870912].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell25838144 :
    ThetaTickBand 9 25838144 25870912 25830787575037463154 25863744651724014873 := by
  exact
    tick_tile 1931 5083 (by decide)
      (packed_gain_8192 25838144 25870912 12 1931 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1905 primes in (25870912, 25903680].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell25870912 :
    ThetaTickBand 9 25870912 25903680 25863744651724014873 25896260391285606093 := by
  exact
    tick_tile 1905 5086 (by decide)
      (packed_gain_8192 25870912 25903680 12 1905 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1953 primes in (25903680, 25936448].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell25903680 :
    ThetaTickBand 9 25903680 25936448 25896260391285606093 25929597897023625009 := by
  exact
    tick_tile 1953 5089 (by decide)
      (packed_gain_8192 25903680 25936448 12 1953 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1875 primes in (25936448, 25969216].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell25936448 :
    ThetaTickBand 9 25936448 25969216 25929597897023625009 25961606321094176259 := by
  exact
    tick_tile 1875 5092 (by decide)
      (packed_gain_8192 25936448 25969216 12 1875 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1955 primes in (25969216, 26001984].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell25969216 :
    ThetaTickBand 9 25969216 26001984 25961606321094176259 25994982906046482254 := by
  exact
    tick_tile 1955 5096 (by decide)
      (packed_gain_8192 25969216 26001984 12 1955 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1896 primes in (26001984, 26034752].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell26001984 :
    ThetaTickBand 9 26001984 26034752 25994982906046482254 26027354608653783422 := by
  exact
    tick_tile 1896 5099 (by decide)
      (packed_gain_8192 26001984 26034752 12 1896 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1938 primes in (26034752, 26067520].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell26034752 :
    ThetaTickBand 9 26034752 26067520 26027354608653783422 26060445846292615160 := by
  exact
    tick_tile 1938 5102 (by decide)
      (packed_gain_8192 26034752 26067520 12 1938 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1915 primes in (26067520, 26100288].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell26067520 :
    ThetaTickBand 9 26067520 26100288 26060445846292615160 26093146768541012130 := by
  exact
    tick_tile 1915 5105 (by decide)
      (packed_gain_8192 26067520 26100288 12 1915 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1924 primes in (26100288, 26133056].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell26100288 :
    ThetaTickBand 9 26100288 26133056 26093146768541012130 26126003793050011522 := by
  exact
    tick_tile 1924 5108 (by decide)
      (packed_gain_8192 26100288 26133056 12 1924 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1917 primes in (26133056, 26165824].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell26133056 :
    ThetaTickBand 9 26133056 26165824 26126003793050011522 26158743679923657046 := by
  exact
    tick_tile 1917 5112 (by decide)
      (packed_gain_8192 26133056 26165824 12 1917 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1873 primes in (26165824, 26198592].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell26165824 :
    ThetaTickBand 9 26165824 26198592 26158743679923657046 26190734449877596376 := by
  exact
    tick_tile 1873 5115 (by decide)
      (packed_gain_8192 26165824 26198592 12 1873 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1940 primes in (26198592, 26231360].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell26198592 :
    ThetaTickBand 9 26198592 26231360 26190734449877596376 26223872004416645056 := by
  exact
    tick_tile 1940 5118 (by decide)
      (packed_gain_8192 26198592 26231360 12 1940 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1863 primes in (26231360, 26264128].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell26231360 :
    ThetaTickBand 9 26231360 26264128 26223872004416645056 26255696638946151475 := by
  exact
    tick_tile 1863 5121 (by decide)
      (packed_gain_8192 26231360 26264128 12 1863 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1939 primes in (26264128, 26296896].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell26264128 :
    ThetaTickBand 9 26264128 26296896 26255696638946151475 26288821961573869208 := by
  exact
    tick_tile 1939 5124 (by decide)
      (packed_gain_8192 26264128 26296896 12 1939 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- Join the certified tiles on [25248320, 26296896] at matching entrance ticks.
Each half gives the same coefficient on its closed interval. -/
public theorem window25248320 :
    ThetaTickBand 9 25248320 26296896 25240301529068192470 26288821961573869208 := by
  have hllll := tick_join cell25248320 cell25281088
  have hlllr := tick_join cell25313856 cell25346624
  have hlll := tick_join hllll hlllr
  have hllrl := tick_join cell25379392 cell25412160
  have hllrr := tick_join cell25444928 cell25477696
  have hllr := tick_join hllrl hllrr
  have hll := tick_join hlll hllr
  have hlrll := tick_join cell25510464 cell25543232
  have hlrlr := tick_join cell25576000 cell25608768
  have hlrl := tick_join hlrll hlrlr
  have hlrrl := tick_join cell25641536 cell25674304
  have hlrrr := tick_join cell25707072 cell25739840
  have hlrr := tick_join hlrrl hlrrr
  have hlr := tick_join hlrl hlrr
  have hl := tick_join hll hlr
  have hrlll := tick_join cell25772608 cell25805376
  have hrllr := tick_join cell25838144 cell25870912
  have hrll := tick_join hrlll hrllr
  have hrlrl := tick_join cell25903680 cell25936448
  have hrlrr := tick_join cell25969216 cell26001984
  have hrlr := tick_join hrlrl hrlrr
  have hrl := tick_join hrll hrlr
  have hrrll := tick_join cell26034752 cell26067520
  have hrrlr := tick_join cell26100288 cell26133056
  have hrrl := tick_join hrrll hrrlr
  have hrrrl := tick_join cell26165824 cell26198592
  have hrrrr := tick_join cell26231360 cell26264128
  have hrrr := tick_join hrrrl hrrrr
  have hrr := tick_join hrrl hrrr
  have hr := tick_join hrl hrr
  have h := tick_join hl hr
  exact h

end PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal
