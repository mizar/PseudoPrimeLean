/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal.ThetaTickBand
import all PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal.ThetaPackedBasis8192

/-! # Packed theta tiles from 26296896 to 27345472 -/

namespace PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal

/-- The packed sieve counts 1940 primes in (26296896, 26329664].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell26296896 :
    ThetaTickBand 9 26296896 26329664 26288821961573869208 26321966786800412348 := by
  exact
    tick_tile 1940 5128 (by decide)
      (packed_gain_8192 26296896 26329664 12 1940 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1895 primes in (26329664, 26362432].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell26329664 :
    ThetaTickBand 9 26329664 26362432 26321966786800412348 26354345148576530773 := by
  exact
    tick_tile 1895 5131 (by decide)
      (packed_gain_8192 26329664 26362432 12 1895 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1932 primes in (26362432, 26395200].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell26362432 :
    ThetaTickBand 9 26362432 26395200 26354345148576530773 26387358102874041373 := by
  exact
    tick_tile 1932 5134 (by decide)
      (packed_gain_8192 26362432 26395200 12 1932 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1991 primes in (26395200, 26427968].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell26395200 :
    ThetaTickBand 9 26395200 26427968 26387358102874041373 26421381689889588117 := by
  exact
    tick_tile 1991 5137 (by decide)
      (packed_gain_8192 26395200 26427968 12 1991 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1860 primes in (26427968, 26460736].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell26427968 :
    ThetaTickBand 9 26427968 26460736 26421381689889588117 26453168965682727597 := by
  exact
    tick_tile 1860 5140 (by decide)
      (packed_gain_8192 26427968 26460736 12 1860 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1933 primes in (26460736, 26493504].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell26460736 :
    ThetaTickBand 9 26460736 26493504 26453168965682727597 26486206201655802413 := by
  exact
    tick_tile 1933 5144 (by decide)
      (packed_gain_8192 26460736 26493504 12 1933 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1927 primes in (26493504, 26526272].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell26493504 :
    ThetaTickBand 9 26493504 26526272 26486206201655802413 26519143275204907335 := by
  exact
    tick_tile 1927 5147 (by decide)
      (packed_gain_8192 26493504 26526272 12 1927 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1968 primes in (26526272, 26559040].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell26526272 :
    ThetaTickBand 9 26526272 26559040 26519143275204907335 26552783569823878263 := by
  exact
    tick_tile 1968 5150 (by decide)
      (packed_gain_8192 26526272 26559040 12 1968 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1911 primes in (26559040, 26591808].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell26559040 :
    ThetaTickBand 9 26559040 26591808 26552783569823878263 26585451885479522568 := by
  exact
    tick_tile 1911 5153 (by decide)
      (packed_gain_8192 26559040 26591808 12 1911 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1882 primes in (26591808, 26624576].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell26591808 :
    ThetaTickBand 9 26591808 26624576 26585451885479522568 26617626769716970466 := by
  exact
    tick_tile 1882 5156 (by decide)
      (packed_gain_8192 26591808 26624576 12 1882 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1944 primes in (26624576, 26657344].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell26624576 :
    ThetaTickBand 9 26624576 26657344 26617626769716970466 26650864006442906378 := by
  exact
    tick_tile 1944 5159 (by decide)
      (packed_gain_8192 26624576 26657344 12 1944 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1910 primes in (26657344, 26690112].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell26657344 :
    ThetaTickBand 9 26657344 26690112 26650864006442906378 26683522282123683248 := by
  exact
    tick_tile 1910 5163 (by decide)
      (packed_gain_8192 26657344 26690112 12 1910 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1919 primes in (26690112, 26722880].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell26690112 :
    ThetaTickBand 9 26690112 26722880 26683522282123683248 26716336801686521577 := by
  exact
    tick_tile 1919 5166 (by decide)
      (packed_gain_8192 26690112 26722880 12 1919 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1868 primes in (26722880, 26755648].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell26722880 :
    ThetaTickBand 9 26722880 26755648 26716336801686521577 26748281522527433345 := by
  exact
    tick_tile 1868 5169 (by decide)
      (packed_gain_8192 26722880 26755648 12 1868 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1907 primes in (26755648, 26788416].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell26755648 :
    ThetaTickBand 9 26755648 26788416 26748281522527433345 26780895525003761324 := by
  exact
    tick_tile 1907 5172 (by decide)
      (packed_gain_8192 26755648 26788416 12 1907 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1933 primes in (26788416, 26821184].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell26788416 :
    ThetaTickBand 9 26788416 26821184 26780895525003761324 26813956552058455768 := by
  exact
    tick_tile 1933 5175 (by decide)
      (packed_gain_8192 26788416 26821184 12 1933 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1902 primes in (26821184, 26853952].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell26821184 :
    ThetaTickBand 9 26821184 26853952 26813956552058455768 26846489696348900992 := by
  exact
    tick_tile 1902 5178 (by decide)
      (packed_gain_8192 26821184 26853952 12 1902 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1943 primes in (26853952, 26886720].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell26853952 :
    ThetaTickBand 9 26853952 26886720 26846489696348900992 26879726505766777782 := by
  exact
    tick_tile 1943 5182 (by decide)
      (packed_gain_8192 26853952 26886720 12 1943 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1917 primes in (26886720, 26919488].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell26886720 :
    ThetaTickBand 9 26886720 26919488 26879726505766777782 26912520898870981956 := by
  exact
    tick_tile 1917 5185 (by decide)
      (packed_gain_8192 26886720 26919488 12 1917 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1918 primes in (26919488, 26952256].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell26919488 :
    ThetaTickBand 9 26919488 26952256 26912520898870981956 26945334735155221540 := by
  exact
    tick_tile 1918 5188 (by decide)
      (packed_gain_8192 26919488 26952256 12 1918 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1931 primes in (26952256, 26985024].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell26952256 :
    ThetaTickBand 9 26952256 26985024 26945334735155221540 26978373329102124108 := by
  exact
    tick_tile 1931 5191 (by decide)
      (packed_gain_8192 26952256 26985024 12 1931 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1915 primes in (26985024, 27017792].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell26985024 :
    ThetaTickBand 9 26985024 27017792 26978373329102124108 27011140496441920123 := by
  exact
    tick_tile 1915 5194 (by decide)
      (packed_gain_8192 26985024 27017792 12 1915 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1892 primes in (27017792, 27050560].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell27017792 :
    ThetaTickBand 9 27017792 27050560 27011140496441920123 27043516411403653499 := by
  exact
    tick_tile 1892 5197 (by decide)
      (packed_gain_8192 27017792 27050560 12 1892 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1951 primes in (27050560, 27083328].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell27050560 :
    ThetaTickBand 9 27050560 27083328 27043516411403653499 27076904299216518138 := by
  exact
    tick_tile 1951 5201 (by decide)
      (packed_gain_8192 27050560 27083328 12 1951 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1927 primes in (27083328, 27116096].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell27083328 :
    ThetaTickBand 9 27083328 27116096 27076904299216518138 27109883802332140659 := by
  exact
    tick_tile 1927 5204 (by decide)
      (packed_gain_8192 27083328 27116096 12 1927 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1941 primes in (27116096, 27148864].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell27116096 :
    ThetaTickBand 9 27116096 27148864 27109883802332140659 27143105254002115071 := by
  exact
    tick_tile 1941 5207 (by decide)
      (packed_gain_8192 27116096 27148864 12 1941 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1915 primes in (27148864, 27181632].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell27148864 :
    ThetaTickBand 9 27148864 27181632 27143105254002115071 27175884011357904881 := by
  exact
    tick_tile 1915 5210 (by decide)
      (packed_gain_8192 27148864 27181632 12 1915 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1868 primes in (27181632, 27214400].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell27181632 :
    ThetaTickBand 9 27181632 27214400 27175884011357904881 27207860529714825241 := by
  exact
    tick_tile 1868 5213 (by decide)
      (packed_gain_8192 27181632 27214400 12 1868 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1908 primes in (27214400, 27247168].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell27214400 :
    ThetaTickBand 9 27214400 27247168 27207860529714825241 27240524068160377333 := by
  exact
    tick_tile 1908 5216 (by decide)
      (packed_gain_8192 27214400 27247168 12 1908 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1879 primes in (27247168, 27279936].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell27247168 :
    ThetaTickBand 9 27247168 27279936 27240524068160377333 27272693408529868070 := by
  exact
    tick_tile 1879 5219 (by decide)
      (packed_gain_8192 27247168 27279936 12 1879 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1909 primes in (27279936, 27312704].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell27279936 :
    ThetaTickBand 9 27279936 27312704 27272693408529868070 27305378661373375998 := by
  exact
    tick_tile 1909 5223 (by decide)
      (packed_gain_8192 27279936 27312704 12 1909 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1914 primes in (27312704, 27345472].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell27312704 :
    ThetaTickBand 9 27312704 27345472 27305378661373375998 27338151820194272382 := by
  exact
    tick_tile 1914 5226 (by decide)
      (packed_gain_8192 27312704 27345472 12 1914 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- Join the certified tiles on [26296896, 27345472] at matching entrance ticks.
Each half gives the same coefficient on its closed interval. -/
public theorem window26296896 :
    ThetaTickBand 9 26296896 27345472 26288821961573869208 27338151820194272382 := by
  have hllll := tick_join cell26296896 cell26329664
  have hlllr := tick_join cell26362432 cell26395200
  have hlll := tick_join hllll hlllr
  have hllrl := tick_join cell26427968 cell26460736
  have hllrr := tick_join cell26493504 cell26526272
  have hllr := tick_join hllrl hllrr
  have hll := tick_join hlll hllr
  have hlrll := tick_join cell26559040 cell26591808
  have hlrlr := tick_join cell26624576 cell26657344
  have hlrl := tick_join hlrll hlrlr
  have hlrrl := tick_join cell26690112 cell26722880
  have hlrrr := tick_join cell26755648 cell26788416
  have hlrr := tick_join hlrrl hlrrr
  have hlr := tick_join hlrl hlrr
  have hl := tick_join hll hlr
  have hrlll := tick_join cell26821184 cell26853952
  have hrllr := tick_join cell26886720 cell26919488
  have hrll := tick_join hrlll hrllr
  have hrlrl := tick_join cell26952256 cell26985024
  have hrlrr := tick_join cell27017792 cell27050560
  have hrlr := tick_join hrlrl hrlrr
  have hrl := tick_join hrll hrlr
  have hrrll := tick_join cell27083328 cell27116096
  have hrrlr := tick_join cell27148864 cell27181632
  have hrrl := tick_join hrrll hrrlr
  have hrrrl := tick_join cell27214400 cell27247168
  have hrrrr := tick_join cell27279936 cell27312704
  have hrrr := tick_join hrrrl hrrrr
  have hrr := tick_join hrrl hrrr
  have hr := tick_join hrl hrr
  have h := tick_join hl hr
  exact h

end PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal
