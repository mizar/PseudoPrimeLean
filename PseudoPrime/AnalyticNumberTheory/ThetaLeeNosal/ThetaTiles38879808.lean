/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal.ThetaTickBand
import all PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal.ThetaPackedBasis8192

/-! # Packed theta tiles from 38879808 to 39928384 -/

namespace PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal

/-- The packed sieve counts 1861 primes in (38879808, 38912576].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell38879808 :
    ThetaTickBand 9 38879808 38912576 38872054161857327086 38904576971051574275 := by
  exact
    tick_tile 1861 6235 (by decide)
      (packed_gain_8192 38879808 38912576 12 1861 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1914 primes in (38912576, 38945344].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell38912576 :
    ThetaTickBand 9 38912576 38945344 38904576971051574275 38938027619916467051 := by
  exact
    tick_tile 1914 6237 (by decide)
      (packed_gain_8192 38912576 38945344 12 1914 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1833 primes in (38945344, 38978112].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell38945344 :
    ThetaTickBand 9 38945344 38978112 38938027619916467051 38970064188598972958 := by
  exact
    tick_tile 1833 6240 (by decide)
      (packed_gain_8192 38945344 38978112 12 1833 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1858 primes in (38978112, 39010880].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell38978112 :
    ThetaTickBand 9 38978112 39010880 38970064188598972958 39002539261632177930 := by
  exact
    tick_tile 1858 6243 (by decide)
      (packed_gain_8192 38978112 39010880 12 1858 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1879 primes in (39010880, 39043648].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell39010880 :
    ThetaTickBand 9 39010880 39043648 39002539261632177930 39035382962319295780 := by
  exact
    tick_tile 1879 6245 (by decide)
      (packed_gain_8192 39010880 39043648 12 1879 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1855 primes in (39043648, 39076416].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell39043648 :
    ThetaTickBand 9 39043648 39076416 39035382962319295780 39067808716017386155 := by
  exact
    tick_tile 1855 6248 (by decide)
      (packed_gain_8192 39043648 39076416 12 1855 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1880 primes in (39076416, 39109184].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell39076416 :
    ThetaTickBand 9 39076416 39109184 39067808716017386155 39100673051567926955 := by
  exact
    tick_tile 1880 6251 (by decide)
      (packed_gain_8192 39076416 39109184 12 1880 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1898 primes in (39109184, 39141952].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell39109184 :
    ThetaTickBand 9 39109184 39141952 39100673051567926955 39133853636481801145 := by
  exact
    tick_tile 1898 6253 (by decide)
      (packed_gain_8192 39109184 39141952 12 1898 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1876 primes in (39141952, 39174720].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell39141952 :
    ThetaTickBand 9 39141952 39174720 39133853636481801145 39166651191359728705 := by
  exact
    tick_tile 1876 6256 (by decide)
      (packed_gain_8192 39141952 39174720 12 1876 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1865 primes in (39174720, 39207488].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell39174720 :
    ThetaTickBand 9 39174720 39207488 39166651191359728705 39199257996992271830 := by
  exact
    tick_tile 1865 6258 (by decide)
      (packed_gain_8192 39174720 39207488 12 1865 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1889 primes in (39207488, 39240256].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell39207488 :
    ThetaTickBand 9 39207488 39240256 39199257996992271830 39232285986875786619 := by
  exact
    tick_tile 1889 6261 (by decide)
      (packed_gain_8192 39207488 39240256 12 1889 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1864 primes in (39240256, 39273024].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell39240256 :
    ThetaTickBand 9 39240256 39273024 39232285986875786619 39264878424326694523 := by
  exact
    tick_tile 1864 6264 (by decide)
      (packed_gain_8192 39240256 39273024 12 1864 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1947 primes in (39273024, 39305792].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell39273024 :
    ThetaTickBand 9 39273024 39305792 39264878424326694523 39298923759432294880 := by
  exact
    tick_tile 1947 6266 (by decide)
      (packed_gain_8192 39273024 39305792 12 1947 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1889 primes in (39305792, 39338560].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell39305792 :
    ThetaTickBand 9 39305792 39338560 39298923759432294880 39331956478967346434 := by
  exact
    tick_tile 1889 6269 (by decide)
      (packed_gain_8192 39305792 39338560 12 1889 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1858 primes in (39338560, 39371328].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell39338560 :
    ThetaTickBand 9 39338560 39371328 39331956478967346434 39364448653196923092 := by
  exact
    tick_tile 1858 6272 (by decide)
      (packed_gain_8192 39338560 39371328 12 1858 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1891 primes in (39371328, 39404096].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell39371328 :
    ThetaTickBand 9 39371328 39404096 39364448653196923092 39397519496190152717 := by
  exact
    tick_tile 1891 6274 (by decide)
      (packed_gain_8192 39371328 39404096 12 1891 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1874 primes in (39404096, 39436864].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell39404096 :
    ThetaTickBand 9 39404096 39436864 39397519496190152717 39430294592563228657 := by
  exact
    tick_tile 1874 6277 (by decide)
      (packed_gain_8192 39404096 39436864 12 1874 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1876 primes in (39436864, 39469632].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell39436864 :
    ThetaTickBand 9 39436864 39469632 39430294592563228657 39463106226704084437 := by
  exact
    tick_tile 1876 6279 (by decide)
      (packed_gain_8192 39436864 39469632 12 1876 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1880 primes in (39469632, 39502400].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell39469632 :
    ThetaTickBand 9 39469632 39502400 39463106226704084437 39495989382678005237 := by
  exact
    tick_tile 1880 6282 (by decide)
      (packed_gain_8192 39469632 39502400 12 1880 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1895 primes in (39502400, 39535168].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell39502400 :
    ThetaTickBand 9 39502400 39535168 39495989382678005237 39529136476353729862 := by
  exact
    tick_tile 1895 6285 (by decide)
      (packed_gain_8192 39502400 39535168 12 1895 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1859 primes in (39535168, 39567936].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell39535168 :
    ThetaTickBand 9 39535168 39567936 39529136476353729862 39561655403612826712 := by
  exact
    tick_tile 1859 6287 (by decide)
      (packed_gain_8192 39535168 39567936 12 1859 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1880 primes in (39567936, 39600704].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell39567936 :
    ThetaTickBand 9 39567936 39600704 39561655403612826712 39594543234518308632 := by
  exact
    tick_tile 1880 6290 (by decide)
      (packed_gain_8192 39567936 39600704 12 1880 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1944 primes in (39600704, 39633472].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell39600704 :
    ThetaTickBand 9 39600704 39633472 39594543234518308632 39628552259742667008 := by
  exact
    tick_tile 1944 6292 (by decide)
      (packed_gain_8192 39600704 39633472 12 1944 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1855 primes in (39633472, 39666240].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell39633472 :
    ThetaTickBand 9 39633472 39666240 39628552259742667008 39661005821031599078 := by
  exact
    tick_tile 1855 6295 (by decide)
      (packed_gain_8192 39633472 39666240 12 1855 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1883 primes in (39666240, 39699008].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell39666240 :
    ThetaTickBand 9 39666240 39699008 39661005821031599078 39693950802820898462 := by
  exact
    tick_tile 1883 6298 (by decide)
      (packed_gain_8192 39666240 39699008 12 1883 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1840 primes in (39699008, 39731776].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell39699008 :
    ThetaTickBand 9 39699008 39731776 39693950802820898462 39726144974887556782 := by
  exact
    tick_tile 1840 6300 (by decide)
      (packed_gain_8192 39699008 39731776 12 1840 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1875 primes in (39731776, 39764544].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell39731776 :
    ThetaTickBand 9 39731776 39764544 39726144974887556782 39758953082237790532 := by
  exact
    tick_tile 1875 6303 (by decide)
      (packed_gain_8192 39731776 39764544 12 1875 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1883 primes in (39764544, 39797312].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell39764544 :
    ThetaTickBand 9 39764544 39797312 39758953082237790532 39791902722240702248 := by
  exact
    tick_tile 1883 6305 (by decide)
      (packed_gain_8192 39764544 39797312 12 1883 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1859 primes in (39797312, 39830080].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell39797312 :
    ThetaTickBand 9 39797312 39830080 39791902722240702248 39824433928991114761 := by
  exact
    tick_tile 1859 6308 (by decide)
      (packed_gain_8192 39797312 39830080 12 1859 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1869 primes in (39830080, 39862848].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell39830080 :
    ThetaTickBand 9 39830080 39862848 39824433928991114761 39857141665978485010 := by
  exact
    tick_tile 1869 6311 (by decide)
      (packed_gain_8192 39830080 39862848 12 1869 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1838 primes in (39862848, 39895616].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell39862848 :
    ThetaTickBand 9 39862848 39895616 39857141665978485010 39889308421857051208 := by
  exact
    tick_tile 1838 6313 (by decide)
      (packed_gain_8192 39862848 39895616 12 1838 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1895 primes in (39895616, 39928384].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell39895616 :
    ThetaTickBand 9 39895616 39928384 39889308421857051208 39922474289272932383 := by
  exact
    tick_tile 1895 6316 (by decide)
      (packed_gain_8192 39895616 39928384 12 1895 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- Join the certified tiles on [38879808, 39928384] at matching entrance ticks.
Each half gives the same coefficient on its closed interval. -/
public theorem window38879808 :
    ThetaTickBand 9 38879808 39928384 38872054161857327086 39922474289272932383 := by
  have hllll := tick_join cell38879808 cell38912576
  have hlllr := tick_join cell38945344 cell38978112
  have hlll := tick_join hllll hlllr
  have hllrl := tick_join cell39010880 cell39043648
  have hllrr := tick_join cell39076416 cell39109184
  have hllr := tick_join hllrl hllrr
  have hll := tick_join hlll hllr
  have hlrll := tick_join cell39141952 cell39174720
  have hlrlr := tick_join cell39207488 cell39240256
  have hlrl := tick_join hlrll hlrlr
  have hlrrl := tick_join cell39273024 cell39305792
  have hlrrr := tick_join cell39338560 cell39371328
  have hlrr := tick_join hlrrl hlrrr
  have hlr := tick_join hlrl hlrr
  have hl := tick_join hll hlr
  have hrlll := tick_join cell39404096 cell39436864
  have hrllr := tick_join cell39469632 cell39502400
  have hrll := tick_join hrlll hrllr
  have hrlrl := tick_join cell39535168 cell39567936
  have hrlrr := tick_join cell39600704 cell39633472
  have hrlr := tick_join hrlrl hrlrr
  have hrl := tick_join hrll hrlr
  have hrrll := tick_join cell39666240 cell39699008
  have hrrlr := tick_join cell39731776 cell39764544
  have hrrl := tick_join hrrll hrrlr
  have hrrrl := tick_join cell39797312 cell39830080
  have hrrrr := tick_join cell39862848 cell39895616
  have hrrr := tick_join hrrrl hrrrr
  have hrr := tick_join hrrl hrrr
  have hr := tick_join hrl hrr
  have h := tick_join hl hr
  exact h

end PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal
