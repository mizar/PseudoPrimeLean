/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal.ThetaTickBand
import all PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal.ThetaPackedBasis8192

/-! # Packed theta tiles from 33636928 to 34685504 -/

namespace PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal

/-- The packed sieve counts 1915 primes in (33636928, 33669696].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell33636928 :
    ThetaTickBand 9 33636928 33669696 33631008672812874144 33664197796460573939 := by
  exact
    tick_tile 1915 5799 (by decide)
      (packed_gain_8192 33636928 33669696 12 1915 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1889 primes in (33669696, 33702464].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell33669696 :
    ThetaTickBand 9 33669696 33702464 33664197796460573939 33696938149887030693 := by
  exact
    tick_tile 1889 5802 (by decide)
      (packed_gain_8192 33669696 33702464 12 1889 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1877 primes in (33702464, 33735232].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell33702464 :
    ThetaTickBand 9 33702464 33735232 33696938149887030693 33729472343824662218 := by
  exact
    tick_tile 1877 5805 (by decide)
      (packed_gain_8192 33702464 33735232 12 1877 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1915 primes in (33735232, 33768000].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell33735232 :
    ThetaTickBand 9 33735232 33768000 33729472343824662218 33762667055812181068 := by
  exact
    tick_tile 1915 5808 (by decide)
      (packed_gain_8192 33735232 33768000 12 1915 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1885 primes in (33768000, 33800768].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell33768000 :
    ThetaTickBand 9 33768000 33800768 33762667055812181068 33795343576204639868 := by
  exact
    tick_tile 1885 5811 (by decide)
      (packed_gain_8192 33768000 33800768 12 1885 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1922 primes in (33800768, 33833536].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell33800768 :
    ThetaTickBand 9 33800768 33833536 33795343576204639868 33828663356578261980 := by
  exact
    tick_tile 1922 5813 (by decide)
      (packed_gain_8192 33800768 33833536 12 1922 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1899 primes in (33833536, 33866304].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell33833536 :
    ThetaTickBand 9 33833536 33866304 33828663356578261980 33861586249063146942 := by
  exact
    tick_tile 1899 5816 (by decide)
      (packed_gain_8192 33833536 33866304 12 1899 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1896 primes in (33866304, 33899072].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell33866304 :
    ThetaTickBand 9 33866304 33899072 33861586249063146942 33894458965916646822 := by
  exact
    tick_tile 1896 5819 (by decide)
      (packed_gain_8192 33866304 33899072 12 1896 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1881 primes in (33899072, 33931840].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell33899072 :
    ThetaTickBand 9 33899072 33931840 33894458965916646822 33927073432751613960 := by
  exact
    tick_tile 1881 5822 (by decide)
      (packed_gain_8192 33899072 33931840 12 1881 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1833 primes in (33931840, 33964608].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell33931840 :
    ThetaTickBand 9 33931840 33964608 33927073432751613960 33958857403269713721 := by
  exact
    tick_tile 1833 5825 (by decide)
      (packed_gain_8192 33931840 33964608 12 1833 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1888 primes in (33964608, 33997376].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell33964608 :
    ThetaTickBand 9 33964608 33997376 33958857403269713721 33991596888413899289 := by
  exact
    tick_tile 1888 5827 (by decide)
      (packed_gain_8192 33964608 33997376 12 1888 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1867 primes in (33997376, 34030144].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell33997376 :
    ThetaTickBand 9 33997376 34030144 33991596888413899289 34023974016213431766 := by
  exact
    tick_tile 1867 5830 (by decide)
      (packed_gain_8192 33997376 34030144 12 1867 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1862 primes in (34030144, 34062912].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell34030144 :
    ThetaTickBand 9 34030144 34062912 34023974016213431766 34056266228515024240 := by
  exact
    tick_tile 1862 5833 (by decide)
      (packed_gain_8192 34030144 34062912 12 1862 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1887 primes in (34062912, 34095680].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell34062912 :
    ThetaTickBand 9 34062912 34095680 34056266228515024240 34088993825473123603 := by
  exact
    tick_tile 1887 5836 (by decide)
      (packed_gain_8192 34062912 34095680 12 1887 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1884 primes in (34095680, 34128448].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell34095680 :
    ThetaTickBand 9 34095680 34128448 34088993825473123603 34121671202340094867 := by
  exact
    tick_tile 1884 5839 (by decide)
      (packed_gain_8192 34095680 34128448 12 1884 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1864 primes in (34128448, 34161216].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell34128448 :
    ThetaTickBand 9 34128448 34161216 34121671202340094867 34154003475670973083 := by
  exact
    tick_tile 1864 5841 (by decide)
      (packed_gain_8192 34128448 34161216 12 1864 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1860 primes in (34161216, 34193984].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell34161216 :
    ThetaTickBand 9 34161216 34193984 34154003475670973083 34186268150887107703 := by
  exact
    tick_tile 1860 5844 (by decide)
      (packed_gain_8192 34161216 34193984 12 1860 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1888 primes in (34193984, 34226752].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell34193984 :
    ThetaTickBand 9 34193984 34226752 34186268150887107703 34219020340399586711 := by
  exact
    tick_tile 1888 5847 (by decide)
      (packed_gain_8192 34193984 34226752 12 1888 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1854 primes in (34226752, 34259520].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell34226752 :
    ThetaTickBand 9 34226752 34259520 34219020340399586711 34251184488093464525 := by
  exact
    tick_tile 1854 5850 (by decide)
      (packed_gain_8192 34226752 34259520 12 1854 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1905 primes in (34259520, 34292288].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell34259520 :
    ThetaTickBand 9 34259520 34292288 34251184488093464525 34284235232244543410 := by
  exact
    tick_tile 1905 5853 (by decide)
      (packed_gain_8192 34259520 34292288 12 1905 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1853 primes in (34292288, 34325056].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell34292288 :
    ThetaTickBand 9 34292288 34325056 34284235232244543410 34316385574513627364 := by
  exact
    tick_tile 1853 5855 (by decide)
      (packed_gain_8192 34292288 34325056 12 1853 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1859 primes in (34325056, 34357824].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell34325056 :
    ThetaTickBand 9 34325056 34357824 34316385574513627364 34348641793970343619 := by
  exact
    tick_tile 1859 5858 (by decide)
      (packed_gain_8192 34325056 34357824 12 1859 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1885 primes in (34357824, 34390592].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell34357824 :
    ThetaTickBand 9 34357824 34390592 34348641793970343619 34381350947008002964 := by
  exact
    tick_tile 1885 5861 (by decide)
      (packed_gain_8192 34357824 34390592 12 1885 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1869 primes in (34390592, 34423360].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell34390592 :
    ThetaTickBand 9 34390592 34423360 34381350947008002964 34413784243275948208 := by
  exact
    tick_tile 1869 5864 (by decide)
      (packed_gain_8192 34390592 34423360 12 1869 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1900 primes in (34423360, 34456128].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell34423360 :
    ThetaTickBand 9 34423360 34456128 34413784243275948208 34446757299813800208 := by
  exact
    tick_tile 1900 5867 (by decide)
      (packed_gain_8192 34423360 34456128 12 1900 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1906 primes in (34456128, 34488896].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell34456128 :
    ThetaTickBand 9 34456128 34488896 34446757299813800208 34479836294011534962 := by
  exact
    tick_tile 1906 5869 (by decide)
      (packed_gain_8192 34456128 34488896 12 1906 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1908 primes in (34488896, 34521664].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell34488896 :
    ThetaTickBand 9 34488896 34521664 34479836294011534962 34512951810891598182 := by
  exact
    tick_tile 1908 5872 (by decide)
      (packed_gain_8192 34488896 34521664 12 1908 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1886 primes in (34521664, 34554432].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell34521664 :
    ThetaTickBand 9 34521664 34554432 34512951810891598182 34545687282276362538 := by
  exact
    tick_tile 1886 5875 (by decide)
      (packed_gain_8192 34521664 34554432 12 1886 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1887 primes in (34554432, 34587200].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell34554432 :
    ThetaTickBand 9 34554432 34587200 34545687282276362538 34578441899505238362 := by
  exact
    tick_tile 1887 5878 (by decide)
      (packed_gain_8192 34554432 34587200 12 1887 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1888 primes in (34587200, 34619968].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell34587200 :
    ThetaTickBand 9 34587200 34619968 34578441899505238362 34611215662673562042 := by
  exact
    tick_tile 1888 5881 (by decide)
      (packed_gain_8192 34587200 34619968 12 1888 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1866 primes in (34619968, 34652736].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell34619968 :
    ThetaTickBand 9 34619968 34652736 34611215662673562042 34643609312921650224 := by
  exact
    tick_tile 1866 5883 (by decide)
      (packed_gain_8192 34619968 34652736 12 1866 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1843 primes in (34652736, 34685504].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell34652736 :
    ThetaTickBand 9 34652736 34685504 34643609312921650224 34675605428105908311 := by
  exact
    tick_tile 1843 5886 (by decide)
      (packed_gain_8192 34652736 34685504 12 1843 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- Join the certified tiles on [33636928, 34685504] at matching entrance ticks.
Each half gives the same coefficient on its closed interval. -/
public theorem window33636928 :
    ThetaTickBand 9 33636928 34685504 33631008672812874144 34675605428105908311 := by
  have hllll := tick_join cell33636928 cell33669696
  have hlllr := tick_join cell33702464 cell33735232
  have hlll := tick_join hllll hlllr
  have hllrl := tick_join cell33768000 cell33800768
  have hllrr := tick_join cell33833536 cell33866304
  have hllr := tick_join hllrl hllrr
  have hll := tick_join hlll hllr
  have hlrll := tick_join cell33899072 cell33931840
  have hlrlr := tick_join cell33964608 cell33997376
  have hlrl := tick_join hlrll hlrlr
  have hlrrl := tick_join cell34030144 cell34062912
  have hlrrr := tick_join cell34095680 cell34128448
  have hlrr := tick_join hlrrl hlrrr
  have hlr := tick_join hlrl hlrr
  have hl := tick_join hll hlr
  have hrlll := tick_join cell34161216 cell34193984
  have hrllr := tick_join cell34226752 cell34259520
  have hrll := tick_join hrlll hrllr
  have hrlrl := tick_join cell34292288 cell34325056
  have hrlrr := tick_join cell34357824 cell34390592
  have hrlr := tick_join hrlrl hrlrr
  have hrl := tick_join hrll hrlr
  have hrrll := tick_join cell34423360 cell34456128
  have hrrlr := tick_join cell34488896 cell34521664
  have hrrl := tick_join hrrll hrrlr
  have hrrrl := tick_join cell34554432 cell34587200
  have hrrrr := tick_join cell34619968 cell34652736
  have hrrr := tick_join hrrrl hrrrr
  have hrr := tick_join hrrl hrrr
  have hr := tick_join hrl hrr
  have h := tick_join hl hr
  exact h

end PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal
