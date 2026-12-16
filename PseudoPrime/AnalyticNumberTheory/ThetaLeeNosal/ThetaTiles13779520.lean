/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal.ThetaTickBand
import all PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal.ThetaPackedBasis4096

/-! # Packed theta tiles from 13779520 to 14303808 -/

namespace PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal

/-- The packed sieve counts 1044 primes in (13779520, 13795904].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell13779520 :
    ThetaTickBand 8 13779520 13795904 13774132952052563155 13791294948135870139 := by
  exact
    tick_tile 1044 3712 (by decide)
      (packed_gain_4096 13779520 13795904 11 1044 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 990 primes in (13795904, 13812288].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell13795904 :
    ThetaTickBand 8 13795904 13812288 13791294948135870139 13807570431033516199 := by
  exact
    tick_tile 990 3714 (by decide)
      (packed_gain_4096 13795904 13812288 11 990 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 977 primes in (13812288, 13828672].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell13812288 :
    ThetaTickBand 8 13812288 13828672 13807570431033516199 13823633354878471790 := by
  exact
    tick_tile 977 3716 (by decide)
      (packed_gain_4096 13812288 13828672 11 977 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1012 primes in (13828672, 13845056].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell13828672 :
    ThetaTickBand 8 13828672 13845056 13823633354878471790 13840272915600357826 := by
  exact
    tick_tile 1012 3718 (by decide)
      (packed_gain_4096 13828672 13845056 11 1012 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1006 primes in (13845056, 13861440].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell13845056 :
    ThetaTickBand 8 13845056 13861440 13840272915600357826 13856815013717615650 := by
  exact
    tick_tile 1006 3720 (by decide)
      (packed_gain_4096 13845056 13861440 11 1006 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 996 primes in (13861440, 13877824].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell13861440 :
    ThetaTickBand 8 13861440 13877824 13856815013717615650 13873193855100402706 := by
  exact
    tick_tile 996 3723 (by decide)
      (packed_gain_4096 13861440 13877824 11 996 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1006 primes in (13877824, 13894208].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell13877824 :
    ThetaTickBand 8 13877824 13894208 13873193855100402706 13889738330692677000 := by
  exact
    tick_tile 1006 3725 (by decide)
      (packed_gain_4096 13877824 13894208 11 1006 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1028 primes in (13894208, 13910592].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell13894208 :
    ThetaTickBand 8 13894208 13910592 13889738330692677000 13906645828826644548 := by
  exact
    tick_tile 1028 3727 (by decide)
      (packed_gain_4096 13894208 13910592 11 1028 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1003 primes in (13910592, 13926976].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell13910592 :
    ThetaTickBand 8 13910592 13926976 13906645828826644548 13923143334431684573 := by
  exact
    tick_tile 1003 3729 (by decide)
      (packed_gain_4096 13910592 13926976 11 1003 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 982 primes in (13926976, 13943360].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell13926976 :
    ThetaTickBand 8 13926976 13943360 13923143334431684573 13939296584575646053 := by
  exact
    tick_tile 982 3731 (by decide)
      (packed_gain_4096 13926976 13943360 11 982 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 975 primes in (13943360, 13959744].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell13943360 :
    ThetaTickBand 8 13943360 13959744 13939296584575646053 13955335835678832403 := by
  exact
    tick_tile 975 3734 (by decide)
      (packed_gain_4096 13943360 13959744 11 975 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 968 primes in (13959744, 13976128].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell13959744 :
    ThetaTickBand 8 13959744 13976128 13955335835678832403 13971261069935045619 := by
  exact
    tick_tile 968 3736 (by decide)
      (packed_gain_4096 13959744 13976128 11 968 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 978 primes in (13976128, 13992512].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell13976128 :
    ThetaTickBand 8 13976128 13992512 13971261069935045619 13987351968208027623 := by
  exact
    tick_tile 978 3738 (by decide)
      (packed_gain_4096 13976128 13992512 11 978 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 984 primes in (13992512, 14008896].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell13992512 :
    ThetaTickBand 8 13992512 14008896 13987351968208027623 14003542736451548727 := by
  exact
    tick_tile 984 3740 (by decide)
      (packed_gain_4096 13992512 14008896 11 984 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1001 primes in (14008896, 14025280].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell14008896 :
    ThetaTickBand 8 14008896 14025280 14003542736451548727 14020014394579646900 := by
  exact
    tick_tile 1001 3742 (by decide)
      (packed_gain_4096 14008896 14025280 11 1001 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1007 primes in (14025280, 14041664].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell14025280 :
    ThetaTickBand 8 14025280 14041664 14020014394579646900 14036585960873412354 := by
  exact
    tick_tile 1007 3745 (by decide)
      (packed_gain_4096 14025280 14041664 11 1007 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 960 primes in (14041664, 14058048].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell14041664 :
    ThetaTickBand 8 14041664 14058048 14036585960873412354 14052385198378740354 := by
  exact
    tick_tile 960 3747 (by decide)
      (packed_gain_4096 14041664 14058048 11 960 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1022 primes in (14058048, 14074432].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell14058048 :
    ThetaTickBand 8 14058048 14074432 14052385198378740354 14069205994943478674 := by
  exact
    tick_tile 1022 3749 (by decide)
      (packed_gain_4096 14058048 14074432 11 1022 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 995 primes in (14074432, 14090816].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell14074432 :
    ThetaTickBand 8 14074432 14090816 14069205994943478674 14085583565243686424 := by
  exact
    tick_tile 995 3751 (by decide)
      (packed_gain_4096 14074432 14090816 11 995 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 996 primes in (14090816, 14107200].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell14090816 :
    ThetaTickBand 8 14090816 14107200 14085583565243686424 14101978753964995544 := by
  exact
    tick_tile 996 3753 (by decide)
      (packed_gain_4096 14090816 14107200 11 996 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1010 primes in (14107200, 14123584].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell14107200 :
    ThetaTickBand 8 14107200 14123584 14101978753964995544 14118605570578030254 := by
  exact
    tick_tile 1010 3755 (by decide)
      (packed_gain_4096 14107200 14123584 11 1010 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1015 primes in (14123584, 14139968].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell14123584 :
    ThetaTickBand 8 14123584 14139968 14118605570578030254 14135315875993774299 := by
  exact
    tick_tile 1015 3758 (by decide)
      (packed_gain_4096 14123584 14139968 11 1015 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 977 primes in (14139968, 14156352].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell14139968 :
    ThetaTickBand 8 14139968 14156352 14135315875993774299 14151401706290787554 := by
  exact
    tick_tile 977 3760 (by decide)
      (packed_gain_4096 14139968 14156352 11 977 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 993 primes in (14156352, 14172736].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell14156352 :
    ThetaTickBand 8 14156352 14172736 14151401706290787554 14167752120558783275 := by
  exact
    tick_tile 993 3762 (by decide)
      (packed_gain_4096 14156352 14172736 11 993 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 973 primes in (14172736, 14189120].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell14172736 :
    ThetaTickBand 8 14172736 14189120 14167752120558783275 14183774346806933124 := by
  exact
    tick_tile 973 3764 (by decide)
      (packed_gain_4096 14172736 14189120 11 973 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 968 primes in (14189120, 14205504].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell14189120 :
    ThetaTickBand 8 14189120 14205504 14183774346806933124 14199715357281396308 := by
  exact
    tick_tile 968 3766 (by decide)
      (packed_gain_4096 14189120 14205504 11 968 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1000 primes in (14205504, 14221888].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell14205504 :
    ThetaTickBand 8 14205504 14221888 14199715357281396308 14216184497320066308 := by
  exact
    tick_tile 1000 3769 (by decide)
      (packed_gain_4096 14205504 14221888 11 1000 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1007 primes in (14221888, 14238272].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell14221888 :
    ThetaTickBand 8 14221888 14238272 14216184497320066308 14232770082079450185 := by
  exact
    tick_tile 1007 3771 (by decide)
      (packed_gain_4096 14221888 14238272 11 1007 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 984 primes in (14238272, 14254656].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell14238272 :
    ThetaTickBand 8 14238272 14254656 14232770082079450185 14248977983017329225 := by
  exact
    tick_tile 984 3773 (by decide)
      (packed_gain_4096 14238272 14254656 11 984 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1006 primes in (14254656, 14271040].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell14254656 :
    ThetaTickBand 8 14254656 14271040 14248977983017329225 14265549412616656927 := by
  exact
    tick_tile 1006 3775 (by decide)
      (packed_gain_4096 14254656 14271040 11 1006 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1014 primes in (14271040, 14287424].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell14271040 :
    ThetaTickBand 8 14271040 14287424 14265549412616656927 14282253787702372075 := by
  exact
    tick_tile 1014 3777 (by decide)
      (packed_gain_4096 14271040 14287424 11 1014 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 984 primes in (14287424, 14303808].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell14287424 :
    ThetaTickBand 8 14287424 14303808 14282253787702372075 14298465079463803795 := by
  exact
    tick_tile 984 3779 (by decide)
      (packed_gain_4096 14287424 14303808 11 984 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- Join the certified tiles on [13779520, 14303808] at matching entrance ticks.
Each half gives the same coefficient on its closed interval. -/
public theorem window13779520 :
    ThetaTickBand 8 13779520 14303808 13774132952052563155 14298465079463803795 := by
  have hllll := tick_join cell13779520 cell13795904
  have hlllr := tick_join cell13812288 cell13828672
  have hlll := tick_join hllll hlllr
  have hllrl := tick_join cell13845056 cell13861440
  have hllrr := tick_join cell13877824 cell13894208
  have hllr := tick_join hllrl hllrr
  have hll := tick_join hlll hllr
  have hlrll := tick_join cell13910592 cell13926976
  have hlrlr := tick_join cell13943360 cell13959744
  have hlrl := tick_join hlrll hlrlr
  have hlrrl := tick_join cell13976128 cell13992512
  have hlrrr := tick_join cell14008896 cell14025280
  have hlrr := tick_join hlrrl hlrrr
  have hlr := tick_join hlrl hlrr
  have hl := tick_join hll hlr
  have hrlll := tick_join cell14041664 cell14058048
  have hrllr := tick_join cell14074432 cell14090816
  have hrll := tick_join hrlll hrllr
  have hrlrl := tick_join cell14107200 cell14123584
  have hrlrr := tick_join cell14139968 cell14156352
  have hrlr := tick_join hrlrl hrlrr
  have hrl := tick_join hrll hrlr
  have hrrll := tick_join cell14172736 cell14189120
  have hrrlr := tick_join cell14205504 cell14221888
  have hrrl := tick_join hrrll hrrlr
  have hrrrl := tick_join cell14238272 cell14254656
  have hrrrr := tick_join cell14271040 cell14287424
  have hrrr := tick_join hrrrl hrrrr
  have hrr := tick_join hrrl hrrr
  have hr := tick_join hrl hrr
  have h := tick_join hl hr
  exact h

end PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal
