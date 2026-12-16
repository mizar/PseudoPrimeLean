/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal.ThetaTickBand
import all PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal.ThetaPackedBasis8192

/-! # Packed theta tiles from 27345472 to 28394048 -/

namespace PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal

/-- The packed sieve counts 1894 primes in (27345472, 27378240].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell27345472 :
    ThetaTickBand 9 27345472 27378240 27338151820194272382 27370584792687206476 := by
  exact
    tick_tile 1894 5229 (by decide)
      (packed_gain_8192 27345472 27378240 12 1894 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1924 primes in (27378240, 27411008].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell27378240 :
    ThetaTickBand 9 27378240 27411008 27370584792687206476 27403533791138130824 := by
  exact
    tick_tile 1924 5232 (by decide)
      (packed_gain_8192 27378240 27411008 12 1924 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1959 primes in (27411008, 27443776].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell27411008 :
    ThetaTickBand 9 27411008 27443776 27403533791138130824 27437084516854036130 := by
  exact
    tick_tile 1959 5235 (by decide)
      (packed_gain_8192 27411008 27443776 12 1959 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1896 primes in (27443776, 27476544].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell27443776 :
    ThetaTickBand 9 27443776 27476544 27437084516854036130 27469558540996032242 := by
  exact
    tick_tile 1896 5238 (by decide)
      (packed_gain_8192 27443776 27476544 12 1896 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1890 primes in (27476544, 27509312].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell27476544 :
    ThetaTickBand 9 27476544 27509312 27469558540996032242 27501932054443484342 := by
  exact
    tick_tile 1890 5241 (by decide)
      (packed_gain_8192 27476544 27509312 12 1890 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1916 primes in (27509312, 27542080].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell27509312 :
    ThetaTickBand 9 27509312 27542080 27501932054443484342 27534753201272108182 := by
  exact
    tick_tile 1916 5244 (by decide)
      (packed_gain_8192 27509312 27542080 12 1916 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1927 primes in (27542080, 27574848].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell27542080 :
    ThetaTickBand 9 27542080 27574848 27534753201272108182 27567765072270990372 := by
  exact
    tick_tile 1927 5248 (by decide)
      (packed_gain_8192 27542080 27574848 12 1927 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1984 primes in (27574848, 27607616].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell27574848 :
    ThetaTickBand 9 27574848 27607616 27567765072270990372 27601755781877297060 := by
  exact
    tick_tile 1984 5251 (by decide)
      (packed_gain_8192 27574848 27607616 12 1984 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1884 primes in (27607616, 27640384].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell27607616 :
    ThetaTickBand 9 27607616 27640384 27601755781877297060 27634035487230606476 := by
  exact
    tick_tile 1884 5254 (by decide)
      (packed_gain_8192 27607616 27640384 12 1884 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1884 primes in (27640384, 27673152].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell27640384 :
    ThetaTickBand 9 27640384 27673152 27634035487230606476 27666317427020866508 := by
  exact
    tick_tile 1884 5257 (by decide)
      (packed_gain_8192 27640384 27673152 12 1884 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1908 primes in (27673152, 27705920].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell27673152 :
    ThetaTickBand 9 27673152 27705920 27666317427020866508 27699012861857693924 := by
  exact
    tick_tile 1908 5260 (by decide)
      (packed_gain_8192 27673152 27705920 12 1908 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1966 primes in (27705920, 27738688].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell27705920 :
    ThetaTickBand 9 27705920 27738688 27699012861857693924 27732704509087720466 := by
  exact
    tick_tile 1966 5263 (by decide)
      (packed_gain_8192 27705920 27738688 12 1966 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1892 primes in (27738688, 27771456].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell27738688 :
    ThetaTickBand 9 27738688 27771456 27732704509087720466 27765130242554272342 := by
  exact
    tick_tile 1892 5266 (by decide)
      (packed_gain_8192 27738688 27771456 12 1892 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1884 primes in (27771456, 27804224].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell27771456 :
    ThetaTickBand 9 27771456 27804224 27765130242554272342 27797421092875705342 := by
  exact
    tick_tile 1884 5269 (by decide)
      (packed_gain_8192 27771456 27804224 12 1884 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1898 primes in (27804224, 27836992].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell27804224 :
    ThetaTickBand 9 27804224 27836992 27797421092875705342 27829954138646669912 := by
  exact
    tick_tile 1898 5272 (by decide)
      (packed_gain_8192 27804224 27836992 12 1898 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1884 primes in (27836992, 27869760].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell27836992 :
    ThetaTickBand 9 27836992 27869760 27829954138646669912 27862249433670636452 := by
  exact
    tick_tile 1884 5276 (by decide)
      (packed_gain_8192 27836992 27869760 12 1884 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1938 primes in (27869760, 27902528].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell27869760 :
    ThetaTickBand 9 27869760 27902528 27862249433670636452 27895472669956888844 := by
  exact
    tick_tile 1938 5279 (by decide)
      (packed_gain_8192 27869760 27902528 12 1938 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1944 primes in (27902528, 27935296].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell27902528 :
    ThetaTickBand 9 27902528 27935296 27895472669956888844 27928801048855034060 := by
  exact
    tick_tile 1944 5282 (by decide)
      (packed_gain_8192 27902528 27935296 12 1944 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1917 primes in (27935296, 27968064].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell27935296 :
    ThetaTickBand 9 27935296 27968064 27928801048855034060 27961668783504894185 := by
  exact
    tick_tile 1917 5285 (by decide)
      (packed_gain_8192 27935296 27968064 12 1917 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1879 primes in (27968064, 28000832].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell27968064 :
    ThetaTickBand 9 27968064 28000832 27961668783504894185 27993887195589349778 := by
  exact
    tick_tile 1879 5288 (by decide)
      (packed_gain_8192 27968064 28000832 12 1879 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1952 primes in (28000832, 28033600].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell28000832 :
    ThetaTickBand 9 28000832 28033600 27993887195589349778 28027359593110016306 := by
  exact
    tick_tile 1952 5291 (by decide)
      (packed_gain_8192 28000832 28033600 12 1952 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1879 primes in (28033600, 28066368].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell28033600 :
    ThetaTickBand 9 28033600 28066368 28027359593110016306 28059582402737721395 := by
  exact
    tick_tile 1879 5294 (by decide)
      (packed_gain_8192 28033600 28066368 12 1879 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1938 primes in (28066368, 28099136].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell28066368 :
    ThetaTickBand 9 28066368 28099136 28059582402737721395 28092819262068209207 := by
  exact
    tick_tile 1938 5297 (by decide)
      (packed_gain_8192 28066368 28099136 12 1938 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1877 primes in (28099136, 28131904].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell28099136 :
    ThetaTickBand 9 28099136 28131904 28092819262068209207 28125012156289431233 := by
  exact
    tick_tile 1877 5300 (by decide)
      (packed_gain_8192 28099136 28131904 12 1877 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1922 primes in (28131904, 28164672].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell28131904 :
    ThetaTickBand 9 28131904 28164672 28125012156289431233 28157979096446760237 := by
  exact
    tick_tile 1922 5303 (by decide)
      (packed_gain_8192 28131904 28164672 12 1922 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1863 primes in (28164672, 28197440].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell28164672 :
    ThetaTickBand 9 28164672 28197440 28157979096446760237 28189936212554754678 := by
  exact
    tick_tile 1863 5307 (by decide)
      (packed_gain_8192 28164672 28197440 12 1863 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1958 primes in (28197440, 28230208].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell28197440 :
    ThetaTickBand 9 28197440 28230208 28189936212554754678 28223525194828147774 := by
  exact
    tick_tile 1958 5310 (by decide)
      (packed_gain_8192 28197440 28230208 12 1958 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1906 primes in (28230208, 28262976].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell28230208 :
    ThetaTickBand 9 28230208 28262976 28223525194828147774 28256224343723747962 := by
  exact
    tick_tile 1906 5313 (by decide)
      (packed_gain_8192 28230208 28262976 12 1906 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1950 primes in (28262976, 28295744].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell28262976 :
    ThetaTickBand 9 28262976 28295744 28256224343723747962 28289680613816767762 := by
  exact
    tick_tile 1950 5316 (by decide)
      (packed_gain_8192 28262976 28295744 12 1950 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1933 primes in (28295744, 28328512].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell28295744 :
    ThetaTickBand 9 28295744 28328512 28289680613816767762 28322847452975693125 := by
  exact
    tick_tile 1933 5319 (by decide)
      (packed_gain_8192 28295744 28328512 12 1933 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1870 primes in (28328512, 28361280].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell28328512 :
    ThetaTickBand 9 28328512 28361280 28322847452975693125 28354935492353659345 := by
  exact
    tick_tile 1870 5322 (by decide)
      (packed_gain_8192 28328512 28361280 12 1870 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1894 primes in (28361280, 28394048].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell28361280 :
    ThetaTickBand 9 28361280 28394048 28354935492353659345 28387437546383785301 := by
  exact
    tick_tile 1894 5325 (by decide)
      (packed_gain_8192 28361280 28394048 12 1894 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- Join the certified tiles on [27345472, 28394048] at matching entrance ticks.
Each half gives the same coefficient on its closed interval. -/
public theorem window27345472 :
    ThetaTickBand 9 27345472 28394048 27338151820194272382 28387437546383785301 := by
  have hllll := tick_join cell27345472 cell27378240
  have hlllr := tick_join cell27411008 cell27443776
  have hlll := tick_join hllll hlllr
  have hllrl := tick_join cell27476544 cell27509312
  have hllrr := tick_join cell27542080 cell27574848
  have hllr := tick_join hllrl hllrr
  have hll := tick_join hlll hllr
  have hlrll := tick_join cell27607616 cell27640384
  have hlrlr := tick_join cell27673152 cell27705920
  have hlrl := tick_join hlrll hlrlr
  have hlrrl := tick_join cell27738688 cell27771456
  have hlrrr := tick_join cell27804224 cell27836992
  have hlrr := tick_join hlrrl hlrrr
  have hlr := tick_join hlrl hlrr
  have hl := tick_join hll hlr
  have hrlll := tick_join cell27869760 cell27902528
  have hrllr := tick_join cell27935296 cell27968064
  have hrll := tick_join hrlll hrllr
  have hrlrl := tick_join cell28000832 cell28033600
  have hrlrr := tick_join cell28066368 cell28099136
  have hrlr := tick_join hrlrl hrlrr
  have hrl := tick_join hrll hrlr
  have hrrll := tick_join cell28131904 cell28164672
  have hrrlr := tick_join cell28197440 cell28230208
  have hrrl := tick_join hrrll hrrlr
  have hrrrl := tick_join cell28262976 cell28295744
  have hrrrr := tick_join cell28328512 cell28361280
  have hrrr := tick_join hrrrl hrrrr
  have hrr := tick_join hrrl hrrr
  have hr := tick_join hrl hrr
  have h := tick_join hl hr
  exact h

end PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal
