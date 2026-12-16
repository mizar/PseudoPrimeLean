/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal.ThetaTickBand
import all PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal.ThetaPackedBasis4096

/-! # Packed theta tiles from 12730944 to 13255232 -/

namespace PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal

/-- The packed sieve counts 1034 primes in (12730944, 12747328].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell12730944 :
    ThetaTickBand 8 12730944 12747328 12727516263794227212 12744432033929418106 := by
  exact
    tick_tile 1034 3568 (by decide)
      (packed_gain_4096 12730944 12747328 11 1034 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1009 primes in (12747328, 12763712].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell12747328 :
    ThetaTickBand 8 12747328 12763712 12744432033929418106 12760940112915460786 := by
  exact
    tick_tile 1009 3570 (by decide)
      (packed_gain_4096 12747328 12763712 11 1009 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1009 primes in (12763712, 12780096].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell12763712 :
    ThetaTickBand 8 12763712 12780096 12760940112915460786 12777449487681308747 := by
  exact
    tick_tile 1009 3572 (by decide)
      (packed_gain_4096 12763712 12780096 11 1009 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 989 primes in (12780096, 12796480].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell12780096 :
    ThetaTickBand 8 12780096 12796480 12777449487681308747 12793632888551266871 := by
  exact
    tick_tile 989 3574 (by decide)
      (packed_gain_4096 12780096 12796480 11 989 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1006 primes in (12796480, 12812864].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell12796480 :
    ThetaTickBand 8 12796480 12812864 12793632888551266871 12810095755707438963 := by
  exact
    tick_tile 1006 3577 (by decide)
      (packed_gain_4096 12796480 12812864 11 1006 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1009 primes in (12812864, 12829248].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell12812864 :
    ThetaTickBand 8 12812864 12829248 12810095755707438963 12826609007548621006 := by
  exact
    tick_tile 1009 3579 (by decide)
      (packed_gain_4096 12812864 12829248 11 1009 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 988 primes in (12829248, 12845632].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell12829248 :
    ThetaTickBand 8 12829248 12845632 12826609007548621006 12842779836378083794 := by
  exact
    tick_tile 988 3581 (by decide)
      (packed_gain_4096 12829248 12845632 11 988 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1018 primes in (12845632, 12862016].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell12845632 :
    ThetaTickBand 8 12845632 12862016 12842779836378083794 12859442984026408500 := by
  exact
    tick_tile 1018 3584 (by decide)
      (packed_gain_4096 12845632 12862016 11 1018 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1004 primes in (12862016, 12878400].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell12862016 :
    ThetaTickBand 8 12862016 12878400 12859442984026408500 12875878252211384944 := by
  exact
    tick_tile 1004 3586 (by decide)
      (packed_gain_4096 12862016 12878400 11 1004 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 992 primes in (12878400, 12894784].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell12878400 :
    ThetaTickBand 8 12878400 12894784 12875878252211384944 12892118345756532112 := by
  exact
    tick_tile 992 3588 (by decide)
      (packed_gain_4096 12878400 12894784 11 992 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 973 primes in (12894784, 12911168].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell12894784 :
    ThetaTickBand 8 12894784 12911168 12892118345756532112 12908048626181169495 := by
  exact
    tick_tile 973 3590 (by decide)
      (packed_gain_4096 12894784 12911168 11 973 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 981 primes in (12911168, 12927552].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell12911168 :
    ThetaTickBand 8 12911168 12927552 12908048626181169495 12924111130906572711 := by
  exact
    tick_tile 981 3593 (by decide)
      (packed_gain_4096 12911168 12927552 11 981 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 989 primes in (12927552, 12943936].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell12927552 :
    ThetaTickBand 8 12927552 12943936 12924111130906572711 12940305878639852186 := by
  exact
    tick_tile 989 3595 (by decide)
      (packed_gain_4096 12927552 12943936 11 989 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1004 primes in (12943936, 12960320].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell12943936 :
    ThetaTickBand 8 12943936 12960320 12940305878639852186 12956747521013830938 := by
  exact
    tick_tile 1004 3597 (by decide)
      (packed_gain_4096 12943936 12960320 11 1004 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 987 primes in (12960320, 12976704].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell12960320 :
    ThetaTickBand 8 12960320 12976704 12956747521013830938 12972912017479397163 := by
  exact
    tick_tile 987 3600 (by decide)
      (packed_gain_4096 12960320 12976704 11 987 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 986 primes in (12976704, 12993088].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell12976704 :
    ThetaTickBand 8 12976704 12993088 12972912017479397163 12989061382107807873 := by
  exact
    tick_tile 986 3602 (by decide)
      (packed_gain_4096 12976704 12993088 11 986 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1029 primes in (12993088, 13009472].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell12993088 :
    ThetaTickBand 8 12993088 13009472 12989061382107807873 13005916327583377074 := by
  exact
    tick_tile 1029 3604 (by decide)
      (packed_gain_4096 12993088 13009472 11 1029 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 995 primes in (13009472, 13025856].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell13009472 :
    ThetaTickBand 8 13009472 13025856 13005916327583377074 13022215609218588689 := by
  exact
    tick_tile 995 3606 (by decide)
      (packed_gain_4096 13009472 13025856 11 995 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 982 primes in (13025856, 13042240].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell13025856 :
    ThetaTickBand 8 13025856 13042240 13022215609218588689 13038303171134967227 := by
  exact
    tick_tile 982 3609 (by decide)
      (packed_gain_4096 13025856 13042240 11 982 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 986 primes in (13042240, 13058624].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell13042240 :
    ThetaTickBand 8 13042240 13058624 13038303171134967227 13054457501984067231 := by
  exact
    tick_tile 986 3611 (by decide)
      (packed_gain_4096 13042240 13058624 11 986 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 984 primes in (13058624, 13075008].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell13058624 :
    ThetaTickBand 8 13058624 13075008 13054457501984067231 13070580300462359943 := by
  exact
    tick_tile 984 3613 (by decide)
      (packed_gain_4096 13058624 13075008 11 984 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 983 primes in (13075008, 13091392].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell13075008 :
    ThetaTickBand 8 13075008 13091392 13070580300462359943 13086687946163030961 := by
  exact
    tick_tile 983 3615 (by decide)
      (packed_gain_4096 13075008 13091392 11 983 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1002 primes in (13091392, 13107776].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell13091392 :
    ThetaTickBand 8 13091392 13107776 13086687946163030961 13103108184244563405 := by
  exact
    tick_tile 1002 3618 (by decide)
      (packed_gain_4096 13091392 13107776 11 1002 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 980 primes in (13107776, 13124160].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell13107776 :
    ThetaTickBand 8 13107776 13124160 13103108184244563405 13119169126120397785 := by
  exact
    tick_tile 980 3620 (by decide)
      (packed_gain_4096 13107776 13124160 11 980 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1016 primes in (13124160, 13140544].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell13124160 :
    ThetaTickBand 8 13124160 13140544 13119169126120397785 13135821330929866185 := by
  exact
    tick_tile 1016 3622 (by decide)
      (packed_gain_4096 13124160 13140544 11 1016 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 988 primes in (13140544, 13156928].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell13140544 :
    ThetaTickBand 8 13140544 13156928 13135821330929866185 13152015849339254569 := by
  exact
    tick_tile 988 3624 (by decide)
      (packed_gain_4096 13140544 13156928 11 988 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 979 primes in (13156928, 13173312].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell13156928 :
    ThetaTickBand 8 13156928 13173312 13152015849339254569 13168064066703961063 := by
  exact
    tick_tile 979 3627 (by decide)
      (packed_gain_4096 13156928 13173312 11 979 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1030 primes in (13173312, 13189696].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell13173312 :
    ThetaTickBand 8 13173312 13189696 13168064066703961063 13184949581288469213 := by
  exact
    tick_tile 1030 3629 (by decide)
      (packed_gain_4096 13173312 13189696 11 1030 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1007 primes in (13189696, 13206080].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell13189696 :
    ThetaTickBand 8 13189696 13206080 13184949581288469213 13201459292307149674 := by
  exact
    tick_tile 1007 3631 (by decide)
      (packed_gain_4096 13189696 13206080 11 1007 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1004 primes in (13206080, 13222464].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell13206080 :
    ThetaTickBand 8 13206080 13222464 13201459292307149674 13217921064803372642 := by
  exact
    tick_tile 1004 3634 (by decide)
      (packed_gain_4096 13206080 13222464 11 1004 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 996 primes in (13222464, 13238848].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell13222464 :
    ThetaTickBand 8 13222464 13238848 13217921064803372642 13234252902627296402 := by
  exact
    tick_tile 996 3636 (by decide)
      (packed_gain_4096 13222464 13238848 11 996 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 997 primes in (13238848, 13255232].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell13238848 :
    ThetaTickBand 8 13238848 13255232 13234252902627296402 13250602372390393268 := by
  exact
    tick_tile 997 3638 (by decide)
      (packed_gain_4096 13238848 13255232 11 997 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- Join the certified tiles on [12730944, 13255232] at matching entrance ticks.
Each half gives the same coefficient on its closed interval. -/
public theorem window12730944 :
    ThetaTickBand 8 12730944 13255232 12727516263794227212 13250602372390393268 := by
  have hllll := tick_join cell12730944 cell12747328
  have hlllr := tick_join cell12763712 cell12780096
  have hlll := tick_join hllll hlllr
  have hllrl := tick_join cell12796480 cell12812864
  have hllrr := tick_join cell12829248 cell12845632
  have hllr := tick_join hllrl hllrr
  have hll := tick_join hlll hllr
  have hlrll := tick_join cell12862016 cell12878400
  have hlrlr := tick_join cell12894784 cell12911168
  have hlrl := tick_join hlrll hlrlr
  have hlrrl := tick_join cell12927552 cell12943936
  have hlrrr := tick_join cell12960320 cell12976704
  have hlrr := tick_join hlrrl hlrrr
  have hlr := tick_join hlrl hlrr
  have hl := tick_join hll hlr
  have hrlll := tick_join cell12993088 cell13009472
  have hrllr := tick_join cell13025856 cell13042240
  have hrll := tick_join hrlll hrllr
  have hrlrl := tick_join cell13058624 cell13075008
  have hrlrr := tick_join cell13091392 cell13107776
  have hrlr := tick_join hrlrl hrlrr
  have hrl := tick_join hrll hrlr
  have hrrll := tick_join cell13124160 cell13140544
  have hrrlr := tick_join cell13156928 cell13173312
  have hrrl := tick_join hrrll hrrlr
  have hrrrl := tick_join cell13189696 cell13206080
  have hrrrr := tick_join cell13222464 cell13238848
  have hrrr := tick_join hrrrl hrrrr
  have hrr := tick_join hrrl hrrr
  have hr := tick_join hrl hrr
  have h := tick_join hl hr
  exact h

end PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal
