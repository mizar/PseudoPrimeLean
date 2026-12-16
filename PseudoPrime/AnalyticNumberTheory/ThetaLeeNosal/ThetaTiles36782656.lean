/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal.ThetaTickBand
import all PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal.ThetaPackedBasis8192

/-! # Packed theta tiles from 36782656 to 37831232 -/

namespace PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal

/-- The packed sieve counts 1886 primes in (36782656, 36815424].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell36782656 :
    ThetaTickBand 9 36782656 36815424 36772750871833463255 36805606004585076023 := by
  exact
    tick_tile 1886 6064 (by decide)
      (packed_gain_8192 36782656 36815424 12 1886 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1836 primes in (36815424, 36848192].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell36815424 :
    ThetaTickBand 9 36815424 36848192 36805606004585076023 36837591745356536519 := by
  exact
    tick_tile 1836 6067 (by decide)
      (packed_gain_8192 36815424 36848192 12 1836 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1890 primes in (36848192, 36880960].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell36848192 :
    ThetaTickBand 9 36848192 36880960 36837591745356536519 36870519924656239619 := by
  exact
    tick_tile 1890 6070 (by decide)
      (packed_gain_8192 36848192 36880960 12 1890 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1773 primes in (36880960, 36913728].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell36880960 :
    ThetaTickBand 9 36880960 36913728 36870519924656239619 36901411268800183742 := by
  exact
    tick_tile 1773 6072 (by decide)
      (packed_gain_8192 36880960 36913728 12 1773 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1925 primes in (36913728, 36946496].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell36913728 :
    ThetaTickBand 9 36913728 36946496 36901411268800183742 36934952649763498967 := by
  exact
    tick_tile 1925 6075 (by decide)
      (packed_gain_8192 36913728 36946496 12 1925 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1884 primes in (36946496, 36979264].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell36946496 :
    ThetaTickBand 9 36946496 36979264 36934952649763498967 36967781314475594927 := by
  exact
    tick_tile 1884 6078 (by decide)
      (packed_gain_8192 36946496 36979264 12 1884 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1896 primes in (36979264, 37012032].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell36979264 :
    ThetaTickBand 9 36979264 37012032 36967781314475594927 37000820759701663055 := by
  exact
    tick_tile 1896 6081 (by decide)
      (packed_gain_8192 36979264 37012032 12 1896 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1891 primes in (37012032, 37044800].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell37012032 :
    ThetaTickBand 9 37012032 37044800 37000820759701663055 37033774750387970878 := by
  exact
    tick_tile 1891 6083 (by decide)
      (packed_gain_8192 37012032 37044800 12 1891 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1878 primes in (37044800, 37077568].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell37044800 :
    ThetaTickBand 9 37044800 37077568 37033774750387970878 37066503855068127910 := by
  exact
    tick_tile 1878 6086 (by decide)
      (packed_gain_8192 37044800 37077568 12 1878 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1921 primes in (37077568, 37110336].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell37077568 :
    ThetaTickBand 9 37077568 37110336 37066503855068127910 37099984046500251471 := by
  exact
    tick_tile 1921 6089 (by decide)
      (packed_gain_8192 37077568 37110336 12 1921 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1940 primes in (37110336, 37143104].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell37110336 :
    ThetaTickBand 9 37110336 37143104 37099984046500251471 37133797093414000831 := by
  exact
    tick_tile 1940 6091 (by decide)
      (packed_gain_8192 37110336 37143104 12 1940 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1851 primes in (37143104, 37175872].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell37143104 :
    ThetaTickBand 9 37143104 37175872 37133797093414000831 37166060556696824134 := by
  exact
    tick_tile 1851 6094 (by decide)
      (packed_gain_8192 37143104 37175872 12 1851 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1887 primes in (37175872, 37208640].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell37175872 :
    ThetaTickBand 9 37175872 37208640 37166060556696824134 37198953174086155537 := by
  exact
    tick_tile 1887 6097 (by decide)
      (packed_gain_8192 37175872 37208640 12 1887 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1849 primes in (37208640, 37241408].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell37208640 :
    ThetaTickBand 9 37208640 37241408 37198953174086155537 37231185035780329147 := by
  exact
    tick_tile 1849 6099 (by decide)
      (packed_gain_8192 37208640 37241408 12 1849 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1843 primes in (37241408, 37274176].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell37241408 :
    ThetaTickBand 9 37241408 37274176 37231185035780329147 37263313927172701021 := by
  exact
    tick_tile 1843 6102 (by decide)
      (packed_gain_8192 37241408 37274176 12 1843 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1871 primes in (37274176, 37306944].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell37274176 :
    ThetaTickBand 9 37274176 37306944 37263313927172701021 37295932585779529013 := by
  exact
    tick_tile 1871 6105 (by decide)
      (packed_gain_8192 37274176 37306944 12 1871 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1890 primes in (37306944, 37339712].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell37306944 :
    ThetaTickBand 9 37306944 37339712 37295932585779529013 37328884147130319893 := by
  exact
    tick_tile 1890 6107 (by decide)
      (packed_gain_8192 37306944 37339712 12 1890 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1887 primes in (37339712, 37372480].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell37339712 :
    ThetaTickBand 9 37339712 37372480 37328884147130319893 37361785060628668199 := by
  exact
    tick_tile 1887 6110 (by decide)
      (packed_gain_8192 37339712 37372480 12 1887 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1915 primes in (37372480, 37405248].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell37372480 :
    ThetaTickBand 9 37372480 37405248 37361785060628668199 37395175849243855549 := by
  exact
    tick_tile 1915 6113 (by decide)
      (packed_gain_8192 37372480 37405248 12 1915 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1839 primes in (37405248, 37438016].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell37405248 :
    ThetaTickBand 9 37405248 37438016 37395175849243855549 37427243079332004721 := by
  exact
    tick_tile 1839 6115 (by decide)
      (packed_gain_8192 37405248 37438016 12 1839 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1871 primes in (37438016, 37470784].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell37438016 :
    ThetaTickBand 9 37438016 37470784 37427243079332004721 37459869941331335173 := by
  exact
    tick_tile 1871 6118 (by decide)
      (packed_gain_8192 37438016 37470784 12 1871 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1909 primes in (37470784, 37503552].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell37470784 :
    ThetaTickBand 9 37470784 37503552 37459869941331335173 37493161124158634020 := by
  exact
    tick_tile 1909 6121 (by decide)
      (packed_gain_8192 37470784 37503552 12 1909 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1908 primes in (37503552, 37536320].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell37503552 :
    ThetaTickBand 9 37503552 37536320 37493161124158634020 37526436534956467300 := by
  exact
    tick_tile 1908 6124 (by decide)
      (packed_gain_8192 37503552 37536320 12 1908 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1865 primes in (37536320, 37569088].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell37536320 :
    ThetaTickBand 9 37536320 37569088 37526436534956467300 37558963656198626630 := by
  exact
    tick_tile 1865 6126 (by decide)
      (packed_gain_8192 37536320 37569088 12 1865 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1859 primes in (37569088, 37601856].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell37569088 :
    ThetaTickBand 9 37569088 37601856 37558963656198626630 37591387753810518759 := by
  exact
    tick_tile 1859 6129 (by decide)
      (packed_gain_8192 37569088 37601856 12 1859 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1892 primes in (37601856, 37634624].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell37601856 :
    ThetaTickBand 9 37601856 37634624 37591387753810518759 37624389075655012751 := by
  exact
    tick_tile 1892 6132 (by decide)
      (packed_gain_8192 37601856 37634624 12 1892 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1893 primes in (37634624, 37667392].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell37634624 :
    ThetaTickBand 9 37634624 37667392 37624389075655012751 37657409487956201162 := by
  exact
    tick_tile 1893 6134 (by decide)
      (packed_gain_8192 37634624 37667392 12 1893 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1866 primes in (37667392, 37700160].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell37667392 :
    ThetaTickBand 9 37667392 37700160 37657409487956201162 37689960550563144206 := by
  exact
    tick_tile 1866 6137 (by decide)
      (packed_gain_8192 37667392 37700160 12 1866 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1894 primes in (37700160, 37732928].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell37700160 :
    ThetaTickBand 9 37700160 37732928 37689960550563144206 37723001699300517718 := by
  exact
    tick_tile 1894 6140 (by decide)
      (packed_gain_8192 37700160 37732928 12 1894 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1855 primes in (37732928, 37765696].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell37732928 :
    ThetaTickBand 9 37732928 37765696 37723001699300517718 37755364096856032003 := by
  exact
    tick_tile 1855 6142 (by decide)
      (packed_gain_8192 37732928 37765696 12 1855 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1882 primes in (37765696, 37798464].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell37765696 :
    ThetaTickBand 9 37765696 37798464 37755364096856032003 37788199184741806379 := by
  exact
    tick_tile 1882 6145 (by decide)
      (packed_gain_8192 37765696 37798464 12 1882 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1857 primes in (37798464, 37831232].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell37798464 :
    ThetaTickBand 9 37798464 37831232 37788199184741806379 37820599710389482085 := by
  exact
    tick_tile 1857 6148 (by decide)
      (packed_gain_8192 37798464 37831232 12 1857 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- Join the certified tiles on [36782656, 37831232] at matching entrance ticks.
Each half gives the same coefficient on its closed interval. -/
public theorem window36782656 :
    ThetaTickBand 9 36782656 37831232 36772750871833463255 37820599710389482085 := by
  have hllll := tick_join cell36782656 cell36815424
  have hlllr := tick_join cell36848192 cell36880960
  have hlll := tick_join hllll hlllr
  have hllrl := tick_join cell36913728 cell36946496
  have hllrr := tick_join cell36979264 cell37012032
  have hllr := tick_join hllrl hllrr
  have hll := tick_join hlll hllr
  have hlrll := tick_join cell37044800 cell37077568
  have hlrlr := tick_join cell37110336 cell37143104
  have hlrl := tick_join hlrll hlrlr
  have hlrrl := tick_join cell37175872 cell37208640
  have hlrrr := tick_join cell37241408 cell37274176
  have hlrr := tick_join hlrrl hlrrr
  have hlr := tick_join hlrl hlrr
  have hl := tick_join hll hlr
  have hrlll := tick_join cell37306944 cell37339712
  have hrllr := tick_join cell37372480 cell37405248
  have hrll := tick_join hrlll hrllr
  have hrlrl := tick_join cell37438016 cell37470784
  have hrlrr := tick_join cell37503552 cell37536320
  have hrlr := tick_join hrlrl hrlrr
  have hrl := tick_join hrll hrlr
  have hrrll := tick_join cell37569088 cell37601856
  have hrrlr := tick_join cell37634624 cell37667392
  have hrrl := tick_join hrrll hrrlr
  have hrrrl := tick_join cell37700160 cell37732928
  have hrrrr := tick_join cell37765696 cell37798464
  have hrrr := tick_join hrrrl hrrrr
  have hrr := tick_join hrrl hrrr
  have hr := tick_join hrl hrr
  have h := tick_join hl hr
  exact h

end PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal
