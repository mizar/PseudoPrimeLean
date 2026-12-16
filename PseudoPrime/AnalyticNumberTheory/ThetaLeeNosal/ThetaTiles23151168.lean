/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal.ThetaTickBand
import all PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal.ThetaPackedBasis8192

/-! # Packed theta tiles from 23151168 to 24199744 -/

namespace PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal

/-- The packed sieve counts 1974 primes in (23151168, 23183936].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell23151168 :
    ThetaTickBand 9 23151168 23183936 23144563846142344126 23178038061243299566 := by
  exact
    tick_tile 1974 4811 (by decide)
      (packed_gain_8192 23151168 23183936 12 1974 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1881 primes in (23183936, 23216704].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell23183936 :
    ThetaTickBand 9 23183936 23216704 23178038061243299566 23209937884079583331 := by
  exact
    tick_tile 1881 4814 (by decide)
      (packed_gain_8192 23183936 23216704 12 1881 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1928 primes in (23216704, 23249472].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell23216704 :
    ThetaTickBand 9 23216704 23249472 23209937884079583331 23242637501520070043 := by
  exact
    tick_tile 1928 4818 (by decide)
      (packed_gain_8192 23216704 23249472 12 1928 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1976 primes in (23249472, 23282240].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell23249472 :
    ThetaTickBand 9 23249472 23282240 23242637501520070043 23276154004133380019 := by
  exact
    tick_tile 1976 4821 (by decide)
      (packed_gain_8192 23249472 23282240 12 1976 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1951 primes in (23282240, 23315008].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell23282240 :
    ThetaTickBand 9 23282240 23315008 23276154004133380019 23309249209544707802 := by
  exact
    tick_tile 1951 4825 (by decide)
      (packed_gain_8192 23282240 23315008 12 1951 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1906 primes in (23315008, 23347776].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell23315008 :
    ThetaTickBand 9 23315008 23347776 23309249209544707802 23341583751303758540 := by
  exact
    tick_tile 1906 4828 (by decide)
      (packed_gain_8192 23315008 23347776 12 1906 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1970 primes in (23347776, 23380544].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell23347776 :
    ThetaTickBand 9 23347776 23380544 23341583751303758540 23375006794365017850 := by
  exact
    tick_tile 1970 4831 (by decide)
      (packed_gain_8192 23347776 23380544 12 1970 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1876 primes in (23380544, 23413312].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell23380544 :
    ThetaTickBand 9 23380544 23413312 23375006794365017850 23406837662965385806 := by
  exact
    tick_tile 1876 4835 (by decide)
      (packed_gain_8192 23380544 23413312 12 1876 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1931 primes in (23413312, 23446080].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell23413312 :
    ThetaTickBand 9 23413312 23446080 23406837662965385806 23439604443201512694 := by
  exact
    tick_tile 1931 4838 (by decide)
      (packed_gain_8192 23413312 23446080 12 1931 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1965 primes in (23446080, 23478848].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell23446080 :
    ThetaTickBand 9 23446080 23478848 23439604443201512694 23472950910631815354 := by
  exact
    tick_tile 1965 4842 (by decide)
      (packed_gain_8192 23446080 23478848 12 1965 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1904 primes in (23478848, 23511616].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell23478848 :
    ThetaTickBand 9 23478848 23511616 23472950910631815354 23505264853481440490 := by
  exact
    tick_tile 1904 4845 (by decide)
      (packed_gain_8192 23478848 23511616 12 1904 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1940 primes in (23511616, 23544384].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell23511616 :
    ThetaTickBand 9 23511616 23544384 23505264853481440490 23538192478968928370 := by
  exact
    tick_tile 1940 4848 (by decide)
      (packed_gain_8192 23511616 23544384 12 1940 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1922 primes in (23544384, 23577152].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell23544384 :
    ThetaTickBand 9 23544384 23577152 23538192478968928370 23570817266158937980 := by
  exact
    tick_tile 1922 4852 (by decide)
      (packed_gain_8192 23544384 23577152 12 1922 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1920 primes in (23577152, 23609920].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell23577152 :
    ThetaTickBand 9 23577152 23609920 23570817266158937980 23603410773654074620 := by
  exact
    tick_tile 1920 4855 (by decide)
      (packed_gain_8192 23577152 23609920 12 1920 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1934 primes in (23609920, 23642688].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell23609920 :
    ThetaTickBand 9 23609920 23642688 23603410773654074620 23636244634978748696 := by
  exact
    tick_tile 1934 4859 (by decide)
      (packed_gain_8192 23609920 23642688 12 1934 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1950 primes in (23642688, 23675456].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell23642688 :
    ThetaTickBand 9 23642688 23675456 23636244634978748696 23669352835649388596 := by
  exact
    tick_tile 1950 4862 (by decide)
      (packed_gain_8192 23642688 23675456 12 1950 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1917 primes in (23675456, 23708224].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell23675456 :
    ThetaTickBand 9 23675456 23708224 23669352835649388596 23701903398732459242 := by
  exact
    tick_tile 1917 4865 (by decide)
      (packed_gain_8192 23675456 23708224 12 1917 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1893 primes in (23708224, 23740992].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell23708224 :
    ThetaTickBand 9 23708224 23740992 23701903398732459242 23734049061176503475 := by
  exact
    tick_tile 1893 4869 (by decide)
      (packed_gain_8192 23708224 23740992 12 1893 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1935 primes in (23740992, 23773760].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell23740992 :
    ThetaTickBand 9 23740992 23773760 23734049061176503475 23766910612089857195 := by
  exact
    tick_tile 1935 4872 (by decide)
      (packed_gain_8192 23740992 23773760 12 1935 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1927 primes in (23773760, 23806528].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell23773760 :
    ThetaTickBand 9 23773760 23806528 23766910612089857195 23799638959031522332 := by
  exact
    tick_tile 1927 4875 (by decide)
      (packed_gain_8192 23773760 23806528 12 1927 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1911 primes in (23806528, 23839296].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell23806528 :
    ThetaTickBand 9 23806528 23839296 23799638959031522332 23832098192471235139 := by
  exact
    tick_tile 1911 4879 (by decide)
      (packed_gain_8192 23806528 23839296 12 1911 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1913 primes in (23839296, 23872064].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell23839296 :
    ThetaTickBand 9 23839296 23872064 23832098192471235139 23864594027899403442 := by
  exact
    tick_tile 1913 4882 (by decide)
      (packed_gain_8192 23839296 23872064 12 1913 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1947 primes in (23872064, 23904832].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell23872064 :
    ThetaTickBand 9 23872064 23904832 23864594027899403442 23897670090128686053 := by
  exact
    tick_tile 1947 4885 (by decide)
      (packed_gain_8192 23872064 23904832 12 1947 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1944 primes in (23904832, 23937600].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell23904832 :
    ThetaTickBand 9 23904832 23937600 23897670090128686053 23930697853885302261 := by
  exact
    tick_tile 1944 4889 (by decide)
      (packed_gain_8192 23904832 23937600 12 1944 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1914 primes in (23937600, 23970368].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell23937600 :
    ThetaTickBand 9 23937600 23970368 23930697853885302261 23963218551276761307 := by
  exact
    tick_tile 1914 4892 (by decide)
      (packed_gain_8192 23937600 23970368 12 1914 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1935 primes in (23970368, 24003136].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell23970368 :
    ThetaTickBand 9 23970368 24003136 23963218551276761307 23996098705203047847 := by
  exact
    tick_tile 1935 4895 (by decide)
      (packed_gain_8192 23970368 24003136 12 1935 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1918 primes in (24003136, 24035904].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell24003136 :
    ThetaTickBand 9 24003136 24035904 23996098705203047847 24028692608985659935 := by
  exact
    tick_tile 1918 4899 (by decide)
      (packed_gain_8192 24003136 24035904 12 1918 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1961 primes in (24035904, 24068672].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell24035904 :
    ThetaTickBand 9 24035904 24068672 24028692608985659935 24062019915949221631 := by
  exact
    tick_tile 1961 4902 (by decide)
      (packed_gain_8192 24035904 24068672 12 1961 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1896 primes in (24068672, 24101440].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell24068672 :
    ThetaTickBand 9 24068672 24101440 24062019915949221631 24094245126266939455 := by
  exact
    tick_tile 1896 4905 (by decide)
      (packed_gain_8192 24068672 24101440 12 1896 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1914 primes in (24101440, 24134208].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell24101440 :
    ThetaTickBand 9 24101440 24134208 24094245126266939455 24126778875012135901 := by
  exact
    tick_tile 1914 4909 (by decide)
      (packed_gain_8192 24101440 24134208 12 1914 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1982 primes in (24134208, 24166976].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell24134208 :
    ThetaTickBand 9 24134208 24166976 24126778875012135901 24160471172099510153 := by
  exact
    tick_tile 1982 4912 (by decide)
      (packed_gain_8192 24134208 24166976 12 1982 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1910 primes in (24166976, 24199744].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell24166976 :
    ThetaTickBand 9 24166976 24199744 24160471172099510153 24192942122569246093 := by
  exact
    tick_tile 1910 4915 (by decide)
      (packed_gain_8192 24166976 24199744 12 1910 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- Join the certified tiles on [23151168, 24199744] at matching entrance ticks.
Each half gives the same coefficient on its closed interval. -/
public theorem window23151168 :
    ThetaTickBand 9 23151168 24199744 23144563846142344126 24192942122569246093 := by
  have hllll := tick_join cell23151168 cell23183936
  have hlllr := tick_join cell23216704 cell23249472
  have hlll := tick_join hllll hlllr
  have hllrl := tick_join cell23282240 cell23315008
  have hllrr := tick_join cell23347776 cell23380544
  have hllr := tick_join hllrl hllrr
  have hll := tick_join hlll hllr
  have hlrll := tick_join cell23413312 cell23446080
  have hlrlr := tick_join cell23478848 cell23511616
  have hlrl := tick_join hlrll hlrlr
  have hlrrl := tick_join cell23544384 cell23577152
  have hlrrr := tick_join cell23609920 cell23642688
  have hlrr := tick_join hlrrl hlrrr
  have hlr := tick_join hlrl hlrr
  have hl := tick_join hll hlr
  have hrlll := tick_join cell23675456 cell23708224
  have hrllr := tick_join cell23740992 cell23773760
  have hrll := tick_join hrlll hrllr
  have hrlrl := tick_join cell23806528 cell23839296
  have hrlrr := tick_join cell23872064 cell23904832
  have hrlr := tick_join hrlrl hrlrr
  have hrl := tick_join hrll hrlr
  have hrrll := tick_join cell23937600 cell23970368
  have hrrlr := tick_join cell24003136 cell24035904
  have hrrl := tick_join hrrll hrrlr
  have hrrrl := tick_join cell24068672 cell24101440
  have hrrrr := tick_join cell24134208 cell24166976
  have hrrr := tick_join hrrrl hrrrr
  have hrr := tick_join hrrl hrrr
  have hr := tick_join hrl hrr
  have h := tick_join hl hr
  exact h

end PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal
