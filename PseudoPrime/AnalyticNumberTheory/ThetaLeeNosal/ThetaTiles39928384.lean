/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal.ThetaTickBand
import all PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal.ThetaPackedBasis8192

/-! # Packed theta tiles from 39928384 to 40976960 -/

namespace PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal

/-- The packed sieve counts 1827 primes in (39928384, 39961152].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell39928384 :
    ThetaTickBand 9 39928384 39961152 39922474289272932383 39954451535827004069 := by
  exact
    tick_tile 1827 6318 (by decide)
      (packed_gain_8192 39928384 39961152 12 1827 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1866 primes in (39961152, 39993920].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell39961152 :
    ThetaTickBand 9 39961152 39993920 39954451535827004069 39987112914434669081 := by
  exact
    tick_tile 1866 6321 (by decide)
      (packed_gain_8192 39961152 39993920 12 1866 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1861 primes in (39993920, 40026688].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell39993920 :
    ThetaTickBand 9 39993920 40026688 39987112914434669081 40019688301321880697 := by
  exact
    tick_tile 1861 6324 (by decide)
      (packed_gain_8192 39993920 40026688 12 1861 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1857 primes in (40026688, 40059456].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell40026688 :
    ThetaTickBand 9 40026688 40059456 40019688301321880697 40052195192093889477 := by
  exact
    tick_tile 1857 6326 (by decide)
      (packed_gain_8192 40026688 40059456 12 1857 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1865 primes in (40059456, 40092224].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell40059456 :
    ThetaTickBand 9 40059456 40092224 40052195192093889477 40084843649448817387 := by
  exact
    tick_tile 1865 6329 (by decide)
      (packed_gain_8192 40059456 40092224 12 1865 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1912 primes in (40092224, 40124992].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell40092224 :
    ThetaTickBand 9 40092224 40124992 40084843649448817387 40118316446235067643 := by
  exact
    tick_tile 1912 6331 (by decide)
      (packed_gain_8192 40092224 40124992 12 1912 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1873 primes in (40124992, 40157760].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell40124992 :
    ThetaTickBand 9 40124992 40157760 40118316446235067643 40151108012139264912 := by
  exact
    tick_tile 1873 6334 (by decide)
      (packed_gain_8192 40124992 40157760 12 1873 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1869 primes in (40157760, 40190528].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell40157760 :
    ThetaTickBand 9 40157760 40190528 40151108012139264912 40183831073612647794 := by
  exact
    tick_tile 1869 6337 (by decide)
      (packed_gain_8192 40157760 40190528 12 1869 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1847 primes in (40190528, 40223296].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell40190528 :
    ThetaTickBand 9 40190528 40223296 40183831073612647794 40216170458313363005 := by
  exact
    tick_tile 1847 6339 (by decide)
      (packed_gain_8192 40190528 40223296 12 1847 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1856 primes in (40223296, 40256064].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell40223296 :
    ThetaTickBand 9 40223296 40256064 40216170458313363005 40248668937775877053 := by
  exact
    tick_tile 1856 6342 (by decide)
      (packed_gain_8192 40223296 40256064 12 1856 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1932 primes in (40256064, 40288832].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell40256064 :
    ThetaTickBand 9 40256064 40288832 40248668937775877053 40282499747054238169 := by
  exact
    tick_tile 1932 6344 (by decide)
      (packed_gain_8192 40256064 40288832 12 1932 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1897 primes in (40288832, 40321600].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell40288832 :
    ThetaTickBand 9 40288832 40321600 40282499747054238169 40315719222685279932 := by
  exact
    tick_tile 1897 6347 (by decide)
      (packed_gain_8192 40288832 40321600 12 1897 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1879 primes in (40321600, 40354368].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell40321600 :
    ThetaTickBand 9 40321600 40354368 40315719222685279932 40348625017214336198 := by
  exact
    tick_tile 1879 6349 (by decide)
      (packed_gain_8192 40321600 40354368 12 1879 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1883 primes in (40354368, 40387136].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell40354368 :
    ThetaTickBand 9 40354368 40387136 40348625017214336198 40381602390728143718 := by
  exact
    tick_tile 1883 6352 (by decide)
      (packed_gain_8192 40354368 40387136 12 1883 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1835 primes in (40387136, 40419904].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell40387136 :
    ThetaTickBand 9 40387136 40419904 40381602390728143718 40413740619353675278 := by
  exact
    tick_tile 1835 6355 (by decide)
      (packed_gain_8192 40387136 40419904 12 1835 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1865 primes in (40419904, 40452672].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell40419904 :
    ThetaTickBand 9 40419904 40452672 40413740619353675278 40446405780863852108 := by
  exact
    tick_tile 1865 6357 (by decide)
      (packed_gain_8192 40419904 40452672 12 1865 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1881 primes in (40452672, 40485440].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell40452672 :
    ThetaTickBand 9 40452672 40485440 40446405780863852108 40479352703639391287 := by
  exact
    tick_tile 1881 6360 (by decide)
      (packed_gain_8192 40452672 40485440 12 1881 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1876 primes in (40485440, 40518208].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell40485440 :
    ThetaTickBand 9 40485440 40518208 40479352703639391287 40512213566839649947 := by
  exact
    tick_tile 1876 6362 (by decide)
      (packed_gain_8192 40485440 40518208 12 1876 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1860 primes in (40518208, 40550976].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell40518208 :
    ThetaTickBand 9 40518208 40550976 40512213566839649947 40544795671239490867 := by
  exact
    tick_tile 1860 6365 (by decide)
      (packed_gain_8192 40518208 40550976 12 1860 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1822 primes in (40550976, 40583744].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell40550976 :
    ThetaTickBand 9 40550976 40583744 40544795671239490867 40576713592200393385 := by
  exact
    tick_tile 1822 6367 (by decide)
      (packed_gain_8192 40550976 40583744 12 1822 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1867 primes in (40583744, 40616512].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell40583744 :
    ThetaTickBand 9 40583744 40616512 40576713592200393385 40609421333809316127 := by
  exact
    tick_tile 1867 6370 (by decide)
      (packed_gain_8192 40583744 40616512 12 1867 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1857 primes in (40616512, 40649280].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell40616512 :
    ThetaTickBand 9 40616512 40649280 40609421333809316127 40641955384888679628 := by
  exact
    tick_tile 1857 6373 (by decide)
      (packed_gain_8192 40616512 40649280 12 1857 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1864 primes in (40649280, 40682048].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell40649280 :
    ThetaTickBand 9 40649280 40682048 40641955384888679628 40674613576366171972 := by
  exact
    tick_tile 1864 6375 (by decide)
      (packed_gain_8192 40649280 40682048 12 1864 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1891 primes in (40682048, 40714816].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell40682048 :
    ThetaTickBand 9 40682048 40714816 40674613576366171972 40707746344150997950 := by
  exact
    tick_tile 1891 6378 (by decide)
      (packed_gain_8192 40682048 40714816 12 1891 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1923 primes in (40714816, 40747584].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell40714816 :
    ThetaTickBand 9 40714816 40747584 40707746344150997950 40741441340936358538 := by
  exact
    tick_tile 1923 6380 (by decide)
      (packed_gain_8192 40714816 40747584 12 1923 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1885 primes in (40747584, 40780352].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell40747584 :
    ThetaTickBand 9 40747584 40780352 40741441340936358538 40774472013673944178 := by
  exact
    tick_tile 1885 6383 (by decide)
      (packed_gain_8192 40747584 40780352 12 1885 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1882 primes in (40780352, 40813120].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell40780352 :
    ThetaTickBand 9 40780352 40813120 40774472013673944178 40807451629738829302 := by
  exact
    tick_tile 1882 6385 (by decide)
      (packed_gain_8192 40780352 40813120 12 1882 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1901 primes in (40813120, 40845888].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell40813120 :
    ThetaTickBand 9 40813120 40845888 40807451629738829302 40840765722248163813 := by
  exact
    tick_tile 1901 6388 (by decide)
      (packed_gain_8192 40813120 40845888 12 1901 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1876 primes in (40845888, 40878656].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell40845888 :
    ThetaTickBand 9 40845888 40878656 40840765722248163813 40873643206699922137 := by
  exact
    tick_tile 1876 6391 (by decide)
      (packed_gain_8192 40845888 40878656 12 1876 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1792 primes in (40878656, 40911424].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell40878656 :
    ThetaTickBand 9 40878656 40911424 40873643206699922137 40905050001075854553 := by
  exact
    tick_tile 1792 6393 (by decide)
      (packed_gain_8192 40878656 40911424 12 1792 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1847 primes in (40911424, 40944192].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell40911424 :
    ThetaTickBand 9 40911424 40944192 40905050001075854553 40937422222126289555 := by
  exact
    tick_tile 1847 6396 (by decide)
      (packed_gain_8192 40911424 40944192 12 1847 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1863 primes in (40944192, 40976960].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell40944192 :
    ThetaTickBand 9 40944192 40976960 40937422222126289555 40970076365466374732 := by
  exact
    tick_tile 1863 6398 (by decide)
      (packed_gain_8192 40944192 40976960 12 1863 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- Join the certified tiles on [39928384, 40976960] at matching entrance ticks.
Each half gives the same coefficient on its closed interval. -/
public theorem window39928384 :
    ThetaTickBand 9 39928384 40976960 39922474289272932383 40970076365466374732 := by
  have hllll := tick_join cell39928384 cell39961152
  have hlllr := tick_join cell39993920 cell40026688
  have hlll := tick_join hllll hlllr
  have hllrl := tick_join cell40059456 cell40092224
  have hllrr := tick_join cell40124992 cell40157760
  have hllr := tick_join hllrl hllrr
  have hll := tick_join hlll hllr
  have hlrll := tick_join cell40190528 cell40223296
  have hlrlr := tick_join cell40256064 cell40288832
  have hlrl := tick_join hlrll hlrlr
  have hlrrl := tick_join cell40321600 cell40354368
  have hlrrr := tick_join cell40387136 cell40419904
  have hlrr := tick_join hlrrl hlrrr
  have hlr := tick_join hlrl hlrr
  have hl := tick_join hll hlr
  have hrlll := tick_join cell40452672 cell40485440
  have hrllr := tick_join cell40518208 cell40550976
  have hrll := tick_join hrlll hrllr
  have hrlrl := tick_join cell40583744 cell40616512
  have hrlrr := tick_join cell40649280 cell40682048
  have hrlr := tick_join hrlrl hrlrr
  have hrl := tick_join hrll hrlr
  have hrrll := tick_join cell40714816 cell40747584
  have hrrlr := tick_join cell40780352 cell40813120
  have hrrl := tick_join hrrll hrrlr
  have hrrrl := tick_join cell40845888 cell40878656
  have hrrrr := tick_join cell40911424 cell40944192
  have hrrr := tick_join hrrrl hrrrr
  have hrr := tick_join hrrl hrrr
  have hr := tick_join hrl hrr
  have h := tick_join hl hr
  exact h

end PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal
