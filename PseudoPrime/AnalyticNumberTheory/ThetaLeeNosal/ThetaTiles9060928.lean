/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal.ThetaTickBand
import all PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal.ThetaPackedBasis4096

/-! # Packed theta tiles from 9060928 to 9585216 -/

namespace PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal

/-- The packed sieve counts 1016 primes in (9060928, 9077312].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell9060928 :
    ThetaTickBand 8 9060928 9077312 9056897536725662272 9073173329007748952 := by
  exact
    tick_tile 1016 3010 (by decide)
      (packed_gain_4096 9060928 9077312 11 1016 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1043 primes in (9077312, 9093696].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell9077312 :
    ThetaTickBand 8 9077312 9093696 9073173329007748952 9089883530939441333 := by
  exact
    tick_tile 1043 3012 (by decide)
      (packed_gain_4096 9077312 9093696 11 1043 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1022 primes in (9093696, 9110080].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell9093696 :
    ThetaTickBand 8 9093696 9110080 9089883530939441333 9106259128146216573 := by
  exact
    tick_tile 1022 3015 (by decide)
      (packed_gain_4096 9093696 9110080 11 1022 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 997 primes in (9110080, 9126464].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell9110080 :
    ThetaTickBand 8 9110080 9126464 9106259128146216573 9122235941980880081 := by
  exact
    tick_tile 997 3018 (by decide)
      (packed_gain_4096 9110080 9126464 11 997 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1041 primes in (9126464, 9142848].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell9126464 :
    ThetaTickBand 8 9126464 9142848 9122235941980880081 9138919720418168840 := by
  exact
    tick_tile 1041 3021 (by decide)
      (packed_gain_4096 9126464 9142848 11 1041 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1011 primes in (9142848, 9159232].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell9142848 :
    ThetaTickBand 8 9142848 9159232 9138919720418168840 9155124510540133415 := by
  exact
    tick_tile 1011 3023 (by decide)
      (packed_gain_4096 9142848 9159232 11 1011 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1016 primes in (9159232, 9175616].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell9159232 :
    ThetaTickBand 8 9159232 9175616 9155124510540133415 9171411260791806271 := by
  exact
    tick_tile 1016 3026 (by decide)
      (packed_gain_4096 9159232 9175616 11 1016 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1044 primes in (9175616, 9192000].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell9175616 :
    ThetaTickBand 8 9175616 9192000 9171411260791806271 9188148731524297363 := by
  exact
    tick_tile 1044 3029 (by decide)
      (packed_gain_4096 9175616 9192000 11 1044 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1017 primes in (9192000, 9208384].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell9192000 :
    ThetaTickBand 8 9192000 9208384 9188148731524297363 9204455150970320908 := by
  exact
    tick_tile 1017 3031 (by decide)
      (packed_gain_4096 9192000 9208384 11 1017 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1044 primes in (9208384, 9224768].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell9208384 :
    ThetaTickBand 8 9208384 9224768 9204455150970320908 9221196343382000596 := by
  exact
    tick_tile 1044 3034 (by decide)
      (packed_gain_4096 9208384 9224768 11 1044 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1032 primes in (9224768, 9241152].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell9224768 :
    ThetaTickBand 8 9224768 9241152 9221196343382000596 9237746942809105204 := by
  exact
    tick_tile 1032 3037 (by decide)
      (packed_gain_4096 9224768 9241152 11 1032 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1037 primes in (9241152, 9257536].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell9241152 :
    ThetaTickBand 8 9241152 9257536 9237746942809105204 9254379569344738274 := by
  exact
    tick_tile 1037 3039 (by decide)
      (packed_gain_4096 9241152 9257536 11 1037 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1007 primes in (9257536, 9273920].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell9257536 :
    ThetaTickBand 8 9257536 9273920 9254379569344738274 9270532804222217881 := by
  exact
    tick_tile 1007 3042 (by decide)
      (packed_gain_4096 9257536 9273920 11 1007 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1014 primes in (9273920, 9290304].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell9273920 :
    ThetaTickBand 8 9273920 9290304 9270532804222217881 9286800118554185905 := by
  exact
    tick_tile 1014 3045 (by decide)
      (packed_gain_4096 9273920 9290304 11 1014 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1031 primes in (9290304, 9306688].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell9290304 :
    ThetaTickBand 8 9290304 9306688 9286800118554185905 9303341978649585410 := by
  exact
    tick_tile 1031 3048 (by decide)
      (packed_gain_4096 9290304 9306688 11 1031 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1003 primes in (9306688, 9323072].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell9306688 :
    ThetaTickBand 8 9306688 9323072 9303341978649585410 9319436360243400067 := by
  exact
    tick_tile 1003 3050 (by decide)
      (packed_gain_4096 9306688 9323072 11 1003 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1037 primes in (9323072, 9339456].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell9323072 :
    ThetaTickBand 8 9323072 9339456 9319436360243400067 9336078137656631963 := by
  exact
    tick_tile 1037 3053 (by decide)
      (packed_gain_4096 9323072 9339456 11 1037 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1021 primes in (9339456, 9355840].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell9339456 :
    ThetaTickBand 8 9339456 9355840 9336078137656631963 9352464939218355983 := by
  exact
    tick_tile 1021 3056 (by decide)
      (packed_gain_4096 9339456 9355840 11 1021 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1036 primes in (9355840, 9372224].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell9355840 :
    ThetaTickBand 8 9355840 9372224 9352464939218355983 9369094302326513671 := by
  exact
    tick_tile 1036 3058 (by decide)
      (packed_gain_4096 9355840 9372224 11 1036 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1009 primes in (9372224, 9388608].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell9372224 :
    ThetaTickBand 8 9372224 9388608 9369094302326513671 9385292039368939951 := by
  exact
    tick_tile 1009 3061 (by decide)
      (packed_gain_4096 9372224 9388608 11 1009 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1004 primes in (9388608, 9404992].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell9388608 :
    ThetaTickBand 8 9388608 9404992 9385292039368939951 9401411262848207575 := by
  exact
    tick_tile 1004 3064 (by decide)
      (packed_gain_4096 9388608 9404992 11 1004 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1015 primes in (9404992, 9421376].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell9404992 :
    ThetaTickBand 8 9404992 9421376 9401411262848207575 9417708860057611330 := by
  exact
    tick_tile 1015 3066 (by decide)
      (packed_gain_4096 9404992 9421376 11 1015 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1005 primes in (9421376, 9437760].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell9421376 :
    ThetaTickBand 8 9421376 9437760 9417708860057611330 9433847637868584595 := by
  exact
    tick_tile 1005 3069 (by decide)
      (packed_gain_4096 9421376 9437760 11 1005 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1023 primes in (9437760, 9454144].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell9437760 :
    ThetaTickBand 8 9437760 9454144 9433847637868584595 9450277252362492133 := by
  exact
    tick_tile 1023 3072 (by decide)
      (packed_gain_4096 9437760 9454144 11 1023 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1011 primes in (9454144, 9470528].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell9454144 :
    ThetaTickBand 8 9454144 9470528 9450277252362492133 9466515897683324176 := by
  exact
    tick_tile 1011 3074 (by decide)
      (packed_gain_4096 9454144 9470528 11 1011 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1006 primes in (9470528, 9486912].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell9470528 :
    ThetaTickBand 8 9470528 9486912 9466515897683324176 9482675975058484798 := by
  exact
    tick_tile 1006 3077 (by decide)
      (packed_gain_4096 9470528 9486912 11 1006 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1030 primes in (9486912, 9503296].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell9486912 :
    ThetaTickBand 8 9486912 9503296 9482675975058484798 9499223361442581198 := by
  exact
    tick_tile 1030 3080 (by decide)
      (packed_gain_4096 9486912 9503296 11 1030 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1020 primes in (9503296, 9519680].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell9503296 :
    ThetaTickBand 8 9503296 9519680 9499223361442581198 9515611853554917018 := by
  exact
    tick_tile 1020 3082 (by decide)
      (packed_gain_4096 9503296 9519680 11 1020 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1022 primes in (9519680, 9536064].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell9519680 :
    ThetaTickBand 8 9519680 9536064 9515611853554917018 9532034240301010458 := by
  exact
    tick_tile 1022 3085 (by decide)
      (packed_gain_4096 9519680 9536064 11 1022 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1011 primes in (9536064, 9552448].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell9536064 :
    ThetaTickBand 8 9536064 9552448 9532034240301010458 9548281607801219856 := by
  exact
    tick_tile 1011 3088 (by decide)
      (packed_gain_4096 9536064 9552448 11 1011 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1011 primes in (9552448, 9568832].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell9552448 :
    ThetaTickBand 8 9552448 9568832 9548281607801219856 9564530710595594019 := by
  exact
    tick_tile 1011 3090 (by decide)
      (packed_gain_4096 9552448 9568832 11 1011 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1067 primes in (9568832, 9585216].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell9568832 :
    ThetaTickBand 8 9568832 9585216 9564530710595594019 9581681690802389608 := by
  exact
    tick_tile 1067 3093 (by decide)
      (packed_gain_4096 9568832 9585216 11 1067 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- Join the certified tiles on [9060928, 9585216] at matching entrance ticks.
Each half gives the same coefficient on its closed interval. -/
public theorem window9060928 :
    ThetaTickBand 8 9060928 9585216 9056897536725662272 9581681690802389608 := by
  have hllll := tick_join cell9060928 cell9077312
  have hlllr := tick_join cell9093696 cell9110080
  have hlll := tick_join hllll hlllr
  have hllrl := tick_join cell9126464 cell9142848
  have hllrr := tick_join cell9159232 cell9175616
  have hllr := tick_join hllrl hllrr
  have hll := tick_join hlll hllr
  have hlrll := tick_join cell9192000 cell9208384
  have hlrlr := tick_join cell9224768 cell9241152
  have hlrl := tick_join hlrll hlrlr
  have hlrrl := tick_join cell9257536 cell9273920
  have hlrrr := tick_join cell9290304 cell9306688
  have hlrr := tick_join hlrrl hlrrr
  have hlr := tick_join hlrl hlrr
  have hl := tick_join hll hlr
  have hrlll := tick_join cell9323072 cell9339456
  have hrllr := tick_join cell9355840 cell9372224
  have hrll := tick_join hrlll hrllr
  have hrlrl := tick_join cell9388608 cell9404992
  have hrlrr := tick_join cell9421376 cell9437760
  have hrlr := tick_join hrlrl hrlrr
  have hrl := tick_join hrll hrlr
  have hrrll := tick_join cell9454144 cell9470528
  have hrrlr := tick_join cell9486912 cell9503296
  have hrrl := tick_join hrrll hrrlr
  have hrrrl := tick_join cell9519680 cell9536064
  have hrrrr := tick_join cell9552448 cell9568832
  have hrrr := tick_join hrrrl hrrrr
  have hrr := tick_join hrrl hrrr
  have hr := tick_join hrl hrr
  have h := tick_join hl hr
  exact h

end PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal
