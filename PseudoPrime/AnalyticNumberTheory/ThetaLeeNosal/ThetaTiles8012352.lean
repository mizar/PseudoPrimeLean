/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal.ThetaTickBand
import all PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal.ThetaPackedBasis4096

/-! # Packed theta tiles from 8012352 to 8536640 -/

namespace PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal

/-- The packed sieve counts 1028 primes in (8012352, 8028736].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell8012352 :
    ThetaTickBand 8 8012352 8028736 8008923416212929618 8025265012975992302 := by
  exact
    tick_tile 1028 2830 (by decide)
      (packed_gain_4096 8012352 8028736 11 1028 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1021 primes in (8028736, 8045120].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell8028736 :
    ThetaTickBand 8 8028736 8045120 8025265012975992302 8041497419906120897 := by
  exact
    tick_tile 1021 2833 (by decide)
      (packed_gain_4096 8028736 8045120 11 1021 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1043 primes in (8045120, 8061504].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell8045120 :
    ThetaTickBand 8 8045120 8061504 8041497419906120897 8058081720856173418 := by
  exact
    tick_tile 1043 2836 (by decide)
      (packed_gain_4096 8045120 8061504 11 1043 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1018 primes in (8061504, 8077888].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell8061504 :
    ThetaTickBand 8 8061504 8077888 8058081720856173418 8074270578355617080 := by
  exact
    tick_tile 1018 2839 (by decide)
      (packed_gain_4096 8061504 8077888 11 1018 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1010 primes in (8077888, 8094272].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell8077888 :
    ThetaTickBand 8 8077888 8094272 8074270578355617080 8090334265408915380 := by
  exact
    tick_tile 1010 2842 (by decide)
      (packed_gain_4096 8077888 8094272 11 1010 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1010 primes in (8094272, 8110656].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell8094272 :
    ThetaTickBand 8 8094272 8110656 8090334265408915380 8106399998659020000 := by
  exact
    tick_tile 1010 2845 (by decide)
      (packed_gain_4096 8094272 8110656 11 1010 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1065 primes in (8110656, 8127040].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell8110656 :
    ThetaTickBand 8 8110656 8127040 8106399998659020000 8123342751722540010 := by
  exact
    tick_tile 1065 2847 (by decide)
      (packed_gain_4096 8110656 8127040 11 1065 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 997 primes in (8127040, 8143424].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell8127040 :
    ThetaTickBand 8 8127040 8143424 8123342751722540010 8139205726932112309 := by
  exact
    tick_tile 997 2850 (by decide)
      (packed_gain_4096 8127040 8143424 11 997 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1044 primes in (8143424, 8159808].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell8143424 :
    ThetaTickBand 8 8143424 8159808 8139205726932112309 8155818607953974905 := by
  exact
    tick_tile 1044 2853 (by decide)
      (packed_gain_4096 8143424 8159808 11 1044 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1023 primes in (8159808, 8176192].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell8159808 :
    ThetaTickBand 8 8159808 8176192 8155818607953974905 8172099377945257207 := by
  exact
    tick_tile 1023 2856 (by decide)
      (packed_gain_4096 8159808 8176192 11 1023 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1037 primes in (8176192, 8192576].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell8176192 :
    ThetaTickBand 8 8176192 8192576 8172099377945257207 8188605034212664375 := by
  exact
    tick_tile 1037 2859 (by decide)
      (packed_gain_4096 8176192 8192576 11 1037 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1044 primes in (8192576, 8208960].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell8192576 :
    ThetaTickBand 8 8192576 8208960 8188605034212664375 8205224197475887963 := by
  exact
    tick_tile 1044 2862 (by decide)
      (packed_gain_4096 8192576 8208960 11 1044 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1022 primes in (8208960, 8225344].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell8208960 :
    ThetaTickBand 8 8208960 8225344 8205224197475887963 8221495190130356249 := by
  exact
    tick_tile 1022 2865 (by decide)
      (packed_gain_4096 8208960 8225344 11 1022 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1053 primes in (8225344, 8241728].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell8225344 :
    ThetaTickBand 8 8225344 8241728 8221495190130356249 8238261824907096071 := by
  exact
    tick_tile 1053 2867 (by decide)
      (packed_gain_4096 8225344 8241728 11 1053 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1012 primes in (8241728, 8258112].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell8241728 :
    ThetaTickBand 8 8241728 8258112 8238261824907096071 8254377641190323567 := by
  exact
    tick_tile 1012 2870 (by decide)
      (packed_gain_4096 8241728 8258112 11 1012 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1020 primes in (8258112, 8274496].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell8258112 :
    ThetaTickBand 8 8258112 8274496 8254377641190323567 8270622881869201967 := by
  exact
    tick_tile 1020 2873 (by decide)
      (packed_gain_4096 8258112 8274496 11 1020 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1031 primes in (8274496, 8290880].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell8274496 :
    ThetaTickBand 8 8274496 8290880 8270622881869201967 8287045359782935749 := by
  exact
    tick_tile 1031 2876 (by decide)
      (packed_gain_4096 8274496 8290880 11 1031 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1035 primes in (8290880, 8307264].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell8290880 :
    ThetaTickBand 8 8290880 8307264 8287045359782935749 8303533599767305524 := by
  exact
    tick_tile 1035 2879 (by decide)
      (packed_gain_4096 8290880 8307264 11 1035 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1030 primes in (8307264, 8323648].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell8307264 :
    ThetaTickBand 8 8307264 8323648 8303533599767305524 8319944219789500964 := by
  exact
    tick_tile 1030 2882 (by decide)
      (packed_gain_4096 8307264 8323648 11 1030 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1015 primes in (8323648, 8340032].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell8323648 :
    ThetaTickBand 8 8323648 8340032 8319944219789500964 8336117849962793514 := by
  exact
    tick_tile 1015 2885 (by decide)
      (packed_gain_4096 8323648 8340032 11 1015 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1054 primes in (8340032, 8356416].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell8340032 :
    ThetaTickBand 8 8340032 8356416 8336117849962793514 8352915002417318496 := by
  exact
    tick_tile 1054 2887 (by decide)
      (packed_gain_4096 8340032 8356416 11 1054 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1004 primes in (8356416, 8372800].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell8356416 :
    ThetaTickBand 8 8356416 8372800 8352915002417318496 8368917296193525440 := by
  exact
    tick_tile 1004 2890 (by decide)
      (packed_gain_4096 8356416 8372800 11 1004 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1038 primes in (8372800, 8389184].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell8372800 :
    ThetaTickBand 8 8372800 8389184 8368917296193525440 8385463533135565880 := by
  exact
    tick_tile 1038 2893 (by decide)
      (packed_gain_4096 8372800 8389184 11 1038 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1018 primes in (8389184, 8405568].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell8389184 :
    ThetaTickBand 8 8389184 8405568 8385463533135565880 8401692951119286780 := by
  exact
    tick_tile 1018 2896 (by decide)
      (packed_gain_4096 8389184 8405568 11 1018 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1030 primes in (8405568, 8421952].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell8405568 :
    ThetaTickBand 8 8405568 8421952 8401692951119286780 8418115688164835510 := by
  exact
    tick_tile 1030 2899 (by decide)
      (packed_gain_4096 8405568 8421952 11 1030 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1012 primes in (8421952, 8438336].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell8421952 :
    ThetaTickBand 8 8421952 8438336 8418115688164835510 8434253396558278718 := by
  exact
    tick_tile 1012 2902 (by decide)
      (packed_gain_4096 8421952 8438336 11 1012 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1003 primes in (8438336, 8454720].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell8438336 :
    ThetaTickBand 8 8438336 8454720 8434253396558278718 8450249537066724461 := by
  exact
    tick_tile 1003 2904 (by decide)
      (packed_gain_4096 8438336 8454720 11 1003 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1015 primes in (8454720, 8471104].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell8454720 :
    ThetaTickBand 8 8454720 8471104 8450249537066724461 8466439025856669911 := by
  exact
    tick_tile 1015 2907 (by decide)
      (packed_gain_4096 8454720 8471104 11 1015 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1057 primes in (8471104, 8487488].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell8471104 :
    ThetaTickBand 8 8471104 8487488 8466439025856669911 8483300470694341485 := by
  exact
    tick_tile 1057 2910 (by decide)
      (packed_gain_4096 8471104 8487488 11 1057 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1029 primes in (8487488, 8503872].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell8487488 :
    ThetaTickBand 8 8487488 8503872 8483300470694341485 8499717242779956729 := by
  exact
    tick_tile 1029 2913 (by decide)
      (packed_gain_4096 8487488 8503872 11 1029 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1035 primes in (8503872, 8520256].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell8503872 :
    ThetaTickBand 8 8503872 8520256 8499717242779956729 8516231735166342519 := by
  exact
    tick_tile 1035 2916 (by decide)
      (packed_gain_4096 8503872 8520256 11 1035 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1047 primes in (8520256, 8536640].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell8520256 :
    ThetaTickBand 8 8520256 8536640 8516231735166342519 8532939714754773657 := by
  exact
    tick_tile 1047 2918 (by decide)
      (packed_gain_4096 8520256 8536640 11 1047 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- Join the certified tiles on [8012352, 8536640] at matching entrance ticks.
Each half gives the same coefficient on its closed interval. -/
public theorem window8012352 :
    ThetaTickBand 8 8012352 8536640 8008923416212929618 8532939714754773657 := by
  have hllll := tick_join cell8012352 cell8028736
  have hlllr := tick_join cell8045120 cell8061504
  have hlll := tick_join hllll hlllr
  have hllrl := tick_join cell8077888 cell8094272
  have hllrr := tick_join cell8110656 cell8127040
  have hllr := tick_join hllrl hllrr
  have hll := tick_join hlll hllr
  have hlrll := tick_join cell8143424 cell8159808
  have hlrlr := tick_join cell8176192 cell8192576
  have hlrl := tick_join hlrll hlrlr
  have hlrrl := tick_join cell8208960 cell8225344
  have hlrrr := tick_join cell8241728 cell8258112
  have hlrr := tick_join hlrrl hlrrr
  have hlr := tick_join hlrl hlrr
  have hl := tick_join hll hlr
  have hrlll := tick_join cell8274496 cell8290880
  have hrllr := tick_join cell8307264 cell8323648
  have hrll := tick_join hrlll hrllr
  have hrlrl := tick_join cell8340032 cell8356416
  have hrlrr := tick_join cell8372800 cell8389184
  have hrlr := tick_join hrlrl hrlrr
  have hrl := tick_join hrll hrlr
  have hrrll := tick_join cell8405568 cell8421952
  have hrrlr := tick_join cell8438336 cell8454720
  have hrrl := tick_join hrrll hrrlr
  have hrrrl := tick_join cell8471104 cell8487488
  have hrrrr := tick_join cell8503872 cell8520256
  have hrrr := tick_join hrrrl hrrrr
  have hrr := tick_join hrrl hrrr
  have hr := tick_join hrl hrr
  have h := tick_join hl hr
  exact h

end PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal
