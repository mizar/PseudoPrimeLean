/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal.ThetaTickBand
import all PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal.ThetaPackedBasis8192

/-! # Packed theta tiles from 37831232 to 38879808 -/

namespace PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal

/-- The packed sieve counts 1890 primes in (37831232, 37864000].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell37831232 :
    ThetaTickBand 9 37831232 37864000 37820599710389482085 37853577650496610115 := by
  exact
    tick_tile 1890 6150 (by decide)
      (packed_gain_8192 37831232 37864000 12 1890 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1845 primes in (37864000, 37896768].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell37864000 :
    ThetaTickBand 9 37864000 37896768 37853577650496610115 37885771998920895335 := by
  exact
    tick_tile 1845 6153 (by decide)
      (packed_gain_8192 37864000 37896768 12 1845 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1883 primes in (37896768, 37929536].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell37896768 :
    ThetaTickBand 9 37896768 37929536 37885771998920895335 37918631057624294767 := by
  exact
    tick_tile 1883 6156 (by decide)
      (packed_gain_8192 37896768 37929536 12 1883 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1866 primes in (37929536, 37962304].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell37929536 :
    ThetaTickBand 9 37929536 37962304 37918631057624294767 37951195072666021159 := by
  exact
    tick_tile 1866 6158 (by decide)
      (packed_gain_8192 37929536 37962304 12 1866 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1865 primes in (37962304, 37995072].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell37962304 :
    ThetaTickBand 9 37962304 37995072 37951195072666021159 37983743246934117294 := by
  exact
    tick_tile 1865 6161 (by decide)
      (packed_gain_8192 37962304 37995072 12 1865 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1879 primes in (37995072, 38027840].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell37995072 :
    ThetaTickBand 9 37995072 38027840 37983743246934117294 38016537371800972508 := by
  exact
    tick_tile 1879 6164 (by decide)
      (packed_gain_8192 37995072 38027840 12 1879 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1894 primes in (38027840, 38060608].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell38027840 :
    ThetaTickBand 9 38027840 38060608 38016537371800972508 38049594923826615130 := by
  exact
    tick_tile 1894 6166 (by decide)
      (packed_gain_8192 38027840 38060608 12 1894 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1894 primes in (38060608, 38093376].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell38060608 :
    ThetaTickBand 9 38060608 38093376 38049594923826615130 38082654107079883396 := by
  exact
    tick_tile 1894 6169 (by decide)
      (packed_gain_8192 38060608 38093376 12 1894 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1894 primes in (38093376, 38126144].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell38093376 :
    ThetaTickBand 9 38093376 38126144 38082654107079883396 38115714920133608532 := by
  exact
    tick_tile 1894 6171 (by decide)
      (packed_gain_8192 38093376 38126144 12 1894 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1877 primes in (38126144, 38158912].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell38126144 :
    ThetaTickBand 9 38126144 38158912 38115714920133608532 38148480602582662065 := by
  exact
    tick_tile 1877 6174 (by decide)
      (packed_gain_8192 38126144 38158912 12 1877 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1921 primes in (38158912, 38191680].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell38158912 :
    ThetaTickBand 9 38158912 38191680 38148480602582662065 38182016017231446939 := by
  exact
    tick_tile 1921 6177 (by decide)
      (packed_gain_8192 38158912 38191680 12 1921 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1856 primes in (38191680, 38224448].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell38191680 :
    ThetaTickBand 9 38191680 38224448 38182016017231446939 38214418302270371867 := by
  exact
    tick_tile 1856 6179 (by decide)
      (packed_gain_8192 38191680 38224448 12 1856 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1904 primes in (38224448, 38257216].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell38224448 :
    ThetaTickBand 9 38224448 38257216 38214418302270371867 38247660210106331515 := by
  exact
    tick_tile 1904 6182 (by decide)
      (packed_gain_8192 38224448 38257216 12 1904 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1894 primes in (38257216, 38289984].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell38257216 :
    ThetaTickBand 9 38257216 38289984 38247660210106331515 38280729150754832119 := by
  exact
    tick_tile 1894 6185 (by decide)
      (packed_gain_8192 38257216 38289984 12 1894 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1903 primes in (38289984, 38322752].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell38289984 :
    ThetaTickBand 9 38289984 38322752 38280729150754832119 38313956858922185566 := by
  exact
    tick_tile 1903 6187 (by decide)
      (packed_gain_8192 38289984 38322752 12 1903 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1866 primes in (38322752, 38355520].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell38322752 :
    ThetaTickBand 9 38322752 38355520 38313956858922185566 38346540117129775492 := by
  exact
    tick_tile 1866 6190 (by decide)
      (packed_gain_8192 38322752 38355520 12 1866 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1872 primes in (38355520, 38388288].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell38355520 :
    ThetaTickBand 9 38355520 38388288 38346540117129775492 38379229744240940308 := by
  exact
    tick_tile 1872 6193 (by decide)
      (packed_gain_8192 38355520 38388288 12 1872 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1875 primes in (38388288, 38421056].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell38388288 :
    ThetaTickBand 9 38388288 38421056 38379229744240940308 38411973359310205933 := by
  exact
    tick_tile 1875 6195 (by decide)
      (packed_gain_8192 38388288 38421056 12 1875 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1882 primes in (38421056, 38453824].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell38421056 :
    ThetaTickBand 9 38421056 38453824 38411973359310205933 38444840822502181165 := by
  exact
    tick_tile 1882 6198 (by decide)
      (packed_gain_8192 38421056 38453824 12 1882 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1861 primes in (38453824, 38486592].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell38453824 :
    ThetaTickBand 9 38453824 38486592 38444840822502181165 38477343125271375881 := by
  exact
    tick_tile 1861 6201 (by decide)
      (packed_gain_8192 38453824 38486592 12 1861 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1916 primes in (38486592, 38519360].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell38486592 :
    ThetaTickBand 9 38486592 38519360 38477343125271375881 38510807632608074853 := by
  exact
    tick_tile 1916 6203 (by decide)
      (packed_gain_8192 38486592 38519360 12 1916 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1841 primes in (38519360, 38552128].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell38519360 :
    ThetaTickBand 9 38519360 38552128 38510807632608074853 38542963769752442649 := by
  exact
    tick_tile 1841 6206 (by decide)
      (packed_gain_8192 38519360 38552128 12 1841 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1833 primes in (38552128, 38584896].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell38552128 :
    ThetaTickBand 9 38552128 38584896 38542963769752442649 38574981731519600457 := by
  exact
    tick_tile 1833 6209 (by decide)
      (packed_gain_8192 38552128 38584896 12 1833 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1889 primes in (38584896, 38617664].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell38584896 :
    ThetaTickBand 9 38584896 38617664 38574981731519600457 38607979478480575332 := by
  exact
    tick_tile 1889 6211 (by decide)
      (packed_gain_8192 38584896 38617664 12 1889 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1860 primes in (38617664, 38650432].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell38617664 :
    ThetaTickBand 9 38617664 38650432 38607979478480575332 38640472220890929912 := by
  exact
    tick_tile 1860 6214 (by decide)
      (packed_gain_8192 38617664 38650432 12 1860 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1876 primes in (38650432, 38683200].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell38650432 :
    ThetaTickBand 9 38650432 38683200 38640472220890929912 38673246061042934948 := by
  exact
    tick_tile 1876 6216 (by decide)
      (packed_gain_8192 38650432 38683200 12 1876 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1922 primes in (38683200, 38715968].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell38683200 :
    ThetaTickBand 9 38683200 38715968 38673246061042934948 38706825151966962326 := by
  exact
    tick_tile 1922 6219 (by decide)
      (packed_gain_8192 38683200 38715968 12 1922 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1889 primes in (38715968, 38748736].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell38715968 :
    ThetaTickBand 9 38715968 38748736 38706825151966962326 38739829301281618200 := by
  exact
    tick_tile 1889 6222 (by decide)
      (packed_gain_8192 38715968 38748736 12 1889 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1869 primes in (38748736, 38781504].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell38748736 :
    ThetaTickBand 9 38748736 38781504 38739829301281618200 38772485595573841578 := by
  exact
    tick_tile 1869 6224 (by decide)
      (packed_gain_8192 38748736 38781504 12 1869 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1889 primes in (38781504, 38814272].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell38781504 :
    ThetaTickBand 9 38781504 38814272 38772485595573841578 38805492937524937549 := by
  exact
    tick_tile 1889 6227 (by decide)
      (packed_gain_8192 38781504 38814272 12 1889 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1888 primes in (38814272, 38847040].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell38814272 :
    ThetaTickBand 9 38814272 38847040 38805492937524937549 38838484413228794253 := by
  exact
    tick_tile 1888 6230 (by decide)
      (packed_gain_8192 38814272 38847040 12 1888 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1921 primes in (38847040, 38879808].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell38847040 :
    ThetaTickBand 9 38847040 38879808 38838484413228794253 38872054161857327086 := by
  exact
    tick_tile 1921 6232 (by decide)
      (packed_gain_8192 38847040 38879808 12 1921 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- Join the certified tiles on [37831232, 38879808] at matching entrance ticks.
Each half gives the same coefficient on its closed interval. -/
public theorem window37831232 :
    ThetaTickBand 9 37831232 38879808 37820599710389482085 38872054161857327086 := by
  have hllll := tick_join cell37831232 cell37864000
  have hlllr := tick_join cell37896768 cell37929536
  have hlll := tick_join hllll hlllr
  have hllrl := tick_join cell37962304 cell37995072
  have hllrr := tick_join cell38027840 cell38060608
  have hllr := tick_join hllrl hllrr
  have hll := tick_join hlll hllr
  have hlrll := tick_join cell38093376 cell38126144
  have hlrlr := tick_join cell38158912 cell38191680
  have hlrl := tick_join hlrll hlrlr
  have hlrrl := tick_join cell38224448 cell38257216
  have hlrrr := tick_join cell38289984 cell38322752
  have hlrr := tick_join hlrrl hlrrr
  have hlr := tick_join hlrl hlrr
  have hl := tick_join hll hlr
  have hrlll := tick_join cell38355520 cell38388288
  have hrllr := tick_join cell38421056 cell38453824
  have hrll := tick_join hrlll hrllr
  have hrlrl := tick_join cell38486592 cell38519360
  have hrlrr := tick_join cell38552128 cell38584896
  have hrlr := tick_join hrlrl hrlrr
  have hrl := tick_join hrll hrlr
  have hrrll := tick_join cell38617664 cell38650432
  have hrrlr := tick_join cell38683200 cell38715968
  have hrrl := tick_join hrrll hrrlr
  have hrrrl := tick_join cell38748736 cell38781504
  have hrrrr := tick_join cell38814272 cell38847040
  have hrrr := tick_join hrrrl hrrrr
  have hrr := tick_join hrrl hrrr
  have hr := tick_join hrl hrr
  have h := tick_join hl hr
  exact h

end PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal
