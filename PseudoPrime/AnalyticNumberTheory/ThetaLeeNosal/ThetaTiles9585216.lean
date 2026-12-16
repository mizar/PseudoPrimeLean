/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal.ThetaTickBand
import all PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal.ThetaPackedBasis4096

/-! # Packed theta tiles from 9585216 to 10109504 -/

namespace PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal

/-- The packed sieve counts 1021 primes in (9585216, 9601600].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell9585216 :
    ThetaTickBand 8 9585216 9601600 9581681690802389608 9598095012355362807 := by
  exact
    tick_tile 1021 3096 (by decide)
      (packed_gain_4096 9585216 9601600 11 1021 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1017 primes in (9601600, 9617984].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell9601600 :
    ThetaTickBand 8 9601600 9617984 9598095012355362807 9614445767380229037 := by
  exact
    tick_tile 1017 3098 (by decide)
      (packed_gain_4096 9601600 9617984 11 1017 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1009 primes in (9617984, 9634368].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell9617984 :
    ThetaTickBand 8 9617984 9634368 9614445767380229037 9630669622593045339 := by
  exact
    tick_tile 1009 3101 (by decide)
      (packed_gain_4096 9617984 9634368 11 1009 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1035 primes in (9634368, 9650752].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell9634368 :
    ThetaTickBand 8 9634368 9650752 9630669622593045339 9647313296412169314 := by
  exact
    tick_tile 1035 3103 (by decide)
      (packed_gain_4096 9634368 9650752 11 1035 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1016 primes in (9650752, 9667136].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell9650752 :
    ThetaTickBand 8 9650752 9667136 9647313296412169314 9663653159692560274 := by
  exact
    tick_tile 1016 3106 (by decide)
      (packed_gain_4096 9650752 9667136 11 1016 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1031 primes in (9667136, 9683520].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell9667136 :
    ThetaTickBand 8 9667136 9683520 9663653159692560274 9680236008981742717 := by
  exact
    tick_tile 1031 3109 (by decide)
      (packed_gain_4096 9667136 9683520 11 1031 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 992 primes in (9683520, 9699904].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell9683520 :
    ThetaTickBand 8 9683520 9699904 9680236008981742717 9696193251754838205 := by
  exact
    tick_tile 992 3111 (by decide)
      (packed_gain_4096 9683520 9699904 11 992 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1014 primes in (9699904, 9716288].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell9699904 :
    ThetaTickBand 8 9699904 9716288 9696193251754838205 9712506105072984135 := by
  exact
    tick_tile 1014 3114 (by decide)
      (packed_gain_4096 9699904 9716288 11 1014 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1026 primes in (9716288, 9732672].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell9716288 :
    ThetaTickBand 8 9716288 9732672 9712506105072984135 9729013741451100075 := by
  exact
    tick_tile 1026 3117 (by decide)
      (packed_gain_4096 9716288 9732672 11 1026 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1031 primes in (9732672, 9749056].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell9732672 :
    ThetaTickBand 8 9732672 9749056 9729013741451100075 9745603561438169381 := by
  exact
    tick_tile 1031 3119 (by decide)
      (packed_gain_4096 9732672 9749056 11 1031 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1007 primes in (9749056, 9765440].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell9749056 :
    ThetaTickBand 8 9749056 9765440 9745603561438169381 9761808891177981388 := by
  exact
    tick_tile 1007 3122 (by decide)
      (packed_gain_4096 9749056 9765440 11 1007 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1000 primes in (9765440, 9781824].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell9765440 :
    ThetaTickBand 8 9765440 9781824 9761808891177981388 9777903251253098388 := by
  exact
    tick_tile 1000 3124 (by decide)
      (packed_gain_4096 9765440 9781824 11 1000 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1026 primes in (9781824, 9798208].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell9781824 :
    ThetaTickBand 8 9781824 9798208 9777903251253098388 9794417784521391060 := by
  exact
    tick_tile 1026 3127 (by decide)
      (packed_gain_4096 9781824 9798208 11 1026 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1016 primes in (9798208, 9814592].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell9798208 :
    ThetaTickBand 8 9798208 9814592 9794417784521391060 9810773057596166332 := by
  exact
    tick_tile 1016 3130 (by decide)
      (packed_gain_4096 9798208 9814592 11 1016 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1037 primes in (9814592, 9830976].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell9814592 :
    ThetaTickBand 8 9814592 9830976 9810773057596166332 9827468114927136506 := by
  exact
    tick_tile 1037 3132 (by decide)
      (packed_gain_4096 9814592 9830976 11 1037 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 992 primes in (9830976, 9847360].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell9830976 :
    ThetaTickBand 8 9830976 9847360 9827468114927136506 9843440354493513690 := by
  exact
    tick_tile 992 3135 (by decide)
      (packed_gain_4096 9830976 9847360 11 992 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1013 primes in (9847360, 9863744].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell9847360 :
    ThetaTickBand 8 9847360 9863744 9843440354493513690 9859752402545014486 := by
  exact
    tick_tile 1013 3138 (by decide)
      (packed_gain_4096 9847360 9863744 11 1013 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1002 primes in (9863744, 9880128].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell9863744 :
    ThetaTickBand 8 9863744 9880128 9859752402545014486 9875888986061794978 := by
  exact
    tick_tile 1002 3140 (by decide)
      (packed_gain_4096 9863744 9880128 11 1002 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1025 primes in (9880128, 9896512].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell9880128 :
    ThetaTickBand 8 9880128 9896512 9875888986061794978 9892397670805032003 := by
  exact
    tick_tile 1025 3143 (by decide)
      (packed_gain_4096 9880128 9896512 11 1025 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 993 primes in (9896512, 9912896].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell9896512 :
    ThetaTickBand 8 9896512 9912896 9892397670805032003 9908392607144909478 := by
  exact
    tick_tile 993 3145 (by decide)
      (packed_gain_4096 9896512 9912896 11 993 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1007 primes in (9912896, 9929280].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell9912896 :
    ThetaTickBand 8 9912896 9929280 9908392607144909478 9924614716143009121 := by
  exact
    tick_tile 1007 3148 (by decide)
      (packed_gain_4096 9912896 9929280 11 1007 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1029 primes in (9929280, 9945664].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell9929280 :
    ThetaTickBand 8 9929280 9945664 9924614716143009121 9941192929135155577 := by
  exact
    tick_tile 1029 3151 (by decide)
      (packed_gain_4096 9929280 9945664 11 1029 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 999 primes in (9945664, 9962048].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell9945664 :
    ThetaTickBand 8 9945664 9962048 9941192929135155577 9957289458369896959 := by
  exact
    tick_tile 999 3153 (by decide)
      (packed_gain_4096 9945664 9962048 11 999 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1017 primes in (9962048, 9978432].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell9962048 :
    ThetaTickBand 8 9962048 9978432 9957289458369896959 9973677694585712089 := by
  exact
    tick_tile 1017 3156 (by decide)
      (packed_gain_4096 9962048 9978432 11 1017 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 991 primes in (9978432, 9994816].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell9978432 :
    ThetaTickBand 8 9978432 9994816 9973677694585712089 9989648587677081639 := by
  exact
    tick_tile 991 3158 (by decide)
      (packed_gain_4096 9978432 9994816 11 991 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1002 primes in (9994816, 10011200].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell9994816 :
    ThetaTickBand 8 9994816 10011200 9989648587677081639 10005798399935339739 := by
  exact
    tick_tile 1002 3161 (by decide)
      (packed_gain_4096 9994816 10011200 11 1002 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1035 primes in (10011200, 10027584].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell10011200 :
    ThetaTickBand 8 10011200 10027584 10005798399935339739 10022481787442630889 := by
  exact
    tick_tile 1035 3164 (by decide)
      (packed_gain_4096 10011200 10027584 11 1035 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1019 primes in (10027584, 10043968].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell10027584 :
    ThetaTickBand 8 10027584 10043968 10022481787442630889 10038908933752177757 := by
  exact
    tick_tile 1019 3166 (by decide)
      (packed_gain_4096 10027584 10043968 11 1019 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1026 primes in (10043968, 10060352].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell10043968 :
    ThetaTickBand 8 10043968 10060352 10038908933752177757 10055450600925524201 := by
  exact
    tick_tile 1026 3169 (by decide)
      (packed_gain_4096 10043968 10060352 11 1026 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1014 primes in (10060352, 10076736].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell10060352 :
    ThetaTickBand 8 10060352 10076736 10055450600925524201 10071800450887418585 := by
  exact
    tick_tile 1014 3171 (by decide)
      (packed_gain_4096 10060352 10076736 11 1014 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1021 primes in (10076736, 10093120].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell10076736 :
    ThetaTickBand 8 10076736 10093120 10071800450887418585 10088264830862458445 := by
  exact
    tick_tile 1021 3174 (by decide)
      (packed_gain_4096 10076736 10093120 11 1021 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1012 primes in (10093120, 10109504].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell10093120 :
    ThetaTickBand 8 10093120 10109504 10088264830862458445 10104585723027758893 := by
  exact
    tick_tile 1012 3176 (by decide)
      (packed_gain_4096 10093120 10109504 11 1012 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- Join the certified tiles on [9585216, 10109504] at matching entrance ticks.
Each half gives the same coefficient on its closed interval. -/
public theorem window9585216 :
    ThetaTickBand 8 9585216 10109504 9581681690802389608 10104585723027758893 := by
  have hllll := tick_join cell9585216 cell9601600
  have hlllr := tick_join cell9617984 cell9634368
  have hlll := tick_join hllll hlllr
  have hllrl := tick_join cell9650752 cell9667136
  have hllrr := tick_join cell9683520 cell9699904
  have hllr := tick_join hllrl hllrr
  have hll := tick_join hlll hllr
  have hlrll := tick_join cell9716288 cell9732672
  have hlrlr := tick_join cell9749056 cell9765440
  have hlrl := tick_join hlrll hlrlr
  have hlrrl := tick_join cell9781824 cell9798208
  have hlrrr := tick_join cell9814592 cell9830976
  have hlrr := tick_join hlrrl hlrrr
  have hlr := tick_join hlrl hlrr
  have hl := tick_join hll hlr
  have hrlll := tick_join cell9847360 cell9863744
  have hrllr := tick_join cell9880128 cell9896512
  have hrll := tick_join hrlll hrllr
  have hrlrl := tick_join cell9912896 cell9929280
  have hrlrr := tick_join cell9945664 cell9962048
  have hrlr := tick_join hrlrl hrlrr
  have hrl := tick_join hrll hrlr
  have hrrll := tick_join cell9978432 cell9994816
  have hrrlr := tick_join cell10011200 cell10027584
  have hrrl := tick_join hrrll hrrlr
  have hrrrl := tick_join cell10043968 cell10060352
  have hrrrr := tick_join cell10076736 cell10093120
  have hrrr := tick_join hrrrl hrrrr
  have hrr := tick_join hrrl hrrr
  have hr := tick_join hrl hrr
  have h := tick_join hl hr
  exact h

end PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal
