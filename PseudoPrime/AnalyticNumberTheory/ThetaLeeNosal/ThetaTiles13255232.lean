/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal.ThetaTickBand
import all PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal.ThetaPackedBasis4096

/-! # Packed theta tiles from 13255232 to 13779520 -/

namespace PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal

/-- The packed sieve counts 980 primes in (13255232, 13271616].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell13255232 :
    ThetaTickBand 8 13255232 13271616 13250602372390393268 13266674276766106328 := by
  exact
    tick_tile 980 3640 (by decide)
      (packed_gain_4096 13255232 13271616 11 980 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1006 primes in (13271616, 13288000].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell13271616 :
    ThetaTickBand 8 13271616 13288000 13266674276766106328 13283173821116774418 := by
  exact
    tick_tile 1006 3643 (by decide)
      (packed_gain_4096 13271616 13288000 11 1006 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 995 primes in (13288000, 13304384].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell13288000 :
    ThetaTickBand 8 13288000 13304384 13283173821116774418 13299494180325785753 := by
  exact
    tick_tile 995 3645 (by decide)
      (packed_gain_4096 13288000 13304384 11 995 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1022 primes in (13304384, 13320768].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell13304384 :
    ThetaTickBand 8 13304384 13320768 13299494180325785753 13316258662633332097 := by
  exact
    tick_tile 1022 3647 (by decide)
      (packed_gain_4096 13304384 13320768 11 1022 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 987 primes in (13320768, 13337152].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell13320768 :
    ThetaTickBand 8 13320768 13337152 13316258662633332097 13332450233252893987 := by
  exact
    tick_tile 987 3649 (by decide)
      (packed_gain_4096 13320768 13337152 11 987 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 989 primes in (13337152, 13353536].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell13337152 :
    ThetaTickBand 8 13337152 13353536 13332450233252893987 13348675828873318319 := by
  exact
    tick_tile 989 3652 (by decide)
      (packed_gain_4096 13337152 13353536 11 989 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1017 primes in (13353536, 13369920].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell13353536 :
    ThetaTickBand 8 13353536 13369920 13348675828873318319 13365362042391033638 := by
  exact
    tick_tile 1017 3654 (by decide)
      (packed_gain_4096 13353536 13369920 11 1017 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 993 primes in (13369920, 13386304].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell13369920 :
    ThetaTickBand 8 13369920 13386304 13365362042391033638 13381655700730767194 := by
  exact
    tick_tile 993 3656 (by decide)
      (packed_gain_4096 13369920 13386304 11 993 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1005 primes in (13386304, 13402688].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell13386304 :
    ThetaTickBand 8 13386304 13402688 13381655700730767194 13398147492096003074 := by
  exact
    tick_tile 1005 3658 (by decide)
      (packed_gain_4096 13386304 13402688 11 1005 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 973 primes in (13402688, 13419072].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell13402688 :
    ThetaTickBand 8 13402688 13419072 13398147492096003074 13414115361855048929 := by
  exact
    tick_tile 973 3660 (by decide)
      (packed_gain_4096 13402688 13419072 11 973 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1003 primes in (13419072, 13435456].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell13419072 :
    ThetaTickBand 8 13419072 13435456 13414115361855048929 13430576785937074330 := by
  exact
    tick_tile 1003 3663 (by decide)
      (packed_gain_4096 13419072 13435456 11 1003 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 983 primes in (13435456, 13451840].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell13435456 :
    ThetaTickBand 8 13435456 13451840 13430576785937074330 13446711165706638306 := by
  exact
    tick_tile 983 3665 (by decide)
      (packed_gain_4096 13435456 13451840 11 983 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 978 primes in (13451840, 13468224].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell13451840 :
    ThetaTickBand 8 13451840 13468224 13446711165706638306 13462764670305937962 := by
  exact
    tick_tile 978 3667 (by decide)
      (packed_gain_4096 13451840 13468224 11 978 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1002 primes in (13468224, 13484608].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell13468224 :
    ThetaTickBand 8 13468224 13484608 13462764670305937962 13479213345550056972 := by
  exact
    tick_tile 1002 3669 (by decide)
      (packed_gain_4096 13468224 13484608 11 1002 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 998 primes in (13484608, 13500992].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell13484608 :
    ThetaTickBand 8 13484608 13500992 13479213345550056972 13495597570664123908 := by
  exact
    tick_tile 998 3672 (by decide)
      (packed_gain_4096 13484608 13500992 11 998 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 978 primes in (13500992, 13517376].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell13500992 :
    ThetaTickBand 8 13500992 13517376 13495597570664123908 13511654642055419782 := by
  exact
    tick_tile 978 3674 (by decide)
      (packed_gain_4096 13500992 13517376 11 978 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 999 primes in (13517376, 13533760].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell13517376 :
    ThetaTickBand 8 13517376 13533760 13511654642055419782 13528057708647449674 := by
  exact
    tick_tile 999 3676 (by decide)
      (packed_gain_4096 13517376 13533760 11 999 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 985 primes in (13533760, 13550144].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell13533760 :
    ThetaTickBand 8 13533760 13550144 13528057708647449674 13544232095436883334 := by
  exact
    tick_tile 985 3678 (by decide)
      (packed_gain_4096 13533760 13550144 11 985 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 990 primes in (13550144, 13566528].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell13550144 :
    ThetaTickBand 8 13550144 13566528 13544232095436883334 13560489783284097554 := by
  exact
    tick_tile 990 3681 (by decide)
      (packed_gain_4096 13550144 13566528 11 990 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1007 primes in (13566528, 13582912].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell13566528 :
    ThetaTickBand 8 13566528 13582912 13560489783284097554 13577027860172450972 := by
  exact
    tick_tile 1007 3683 (by decide)
      (packed_gain_4096 13566528 13582912 11 1007 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1000 primes in (13582912, 13599296].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell13582912 :
    ThetaTickBand 8 13582912 13599296 13577027860172450972 13593452181919794972 := by
  exact
    tick_tile 1000 3685 (by decide)
      (packed_gain_4096 13582912 13599296 11 1000 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1035 primes in (13599296, 13615680].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell13599296 :
    ThetaTickBand 8 13599296 13615680 13593452181919794972 13610452602271735017 := by
  exact
    tick_tile 1035 3687 (by decide)
      (packed_gain_4096 13599296 13615680 11 1035 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 983 primes in (13615680, 13632064].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell13615680 :
    ThetaTickBand 8 13615680 13632064 13610452602271735017 13626600078423032932 := by
  exact
    tick_tile 983 3689 (by decide)
      (packed_gain_4096 13615680 13632064 11 983 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 991 primes in (13632064, 13648448].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell13632064 :
    ThetaTickBand 8 13632064 13648448 13626600078423032932 13642880162228880255 := by
  exact
    tick_tile 991 3692 (by decide)
      (packed_gain_4096 13632064 13648448 11 991 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1008 primes in (13648448, 13664832].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell13648448 :
    ThetaTickBand 8 13648448 13664832 13642880162228880255 13659440731692695919 := by
  exact
    tick_tile 1008 3694 (by decide)
      (packed_gain_4096 13648448 13664832 11 1008 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1026 primes in (13664832, 13681216].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell13664832 :
    ThetaTickBand 8 13664832 13681216 13659440731692695919 13676298256508922963 := by
  exact
    tick_tile 1026 3696 (by decide)
      (packed_gain_4096 13664832 13681216 11 1026 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 992 primes in (13681216, 13697600].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell13681216 :
    ThetaTickBand 8 13681216 13697600 13676298256508922963 13692598338573147475 := by
  exact
    tick_tile 992 3698 (by decide)
      (packed_gain_4096 13681216 13697600 11 992 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 991 primes in (13697600, 13713984].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell13697600 :
    ThetaTickBand 8 13697600 13713984 13692598338573147475 13708883175147809953 := by
  exact
    tick_tile 991 3701 (by decide)
      (packed_gain_4096 13697600 13713984 11 991 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1001 primes in (13713984, 13730368].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell13713984 :
    ThetaTickBand 8 13713984 13730368 13708883175147809953 13725333535600898515 := by
  exact
    tick_tile 1001 3703 (by decide)
      (packed_gain_4096 13713984 13730368 11 1001 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 982 primes in (13730368, 13746752].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell13730368 :
    ThetaTickBand 8 13730368 13746752 13725333535600898515 13741472823886183469 := by
  exact
    tick_tile 982 3705 (by decide)
      (packed_gain_4096 13730368 13746752 11 982 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1001 primes in (13746752, 13763136].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell13746752 :
    ThetaTickBand 8 13746752 13763136 13741472823886183469 13757925573134831181 := by
  exact
    tick_tile 1001 3707 (by decide)
      (packed_gain_4096 13746752 13763136 11 1001 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 986 primes in (13763136, 13779520].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell13763136 :
    ThetaTickBand 8 13763136 13779520 13757925573134831181 13774132952052563155 := by
  exact
    tick_tile 986 3709 (by decide)
      (packed_gain_4096 13763136 13779520 11 986 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- Join the certified tiles on [13255232, 13779520] at matching entrance ticks.
Each half gives the same coefficient on its closed interval. -/
public theorem window13255232 :
    ThetaTickBand 8 13255232 13779520 13250602372390393268 13774132952052563155 := by
  have hllll := tick_join cell13255232 cell13271616
  have hlllr := tick_join cell13288000 cell13304384
  have hlll := tick_join hllll hlllr
  have hllrl := tick_join cell13320768 cell13337152
  have hllrr := tick_join cell13353536 cell13369920
  have hllr := tick_join hllrl hllrr
  have hll := tick_join hlll hllr
  have hlrll := tick_join cell13386304 cell13402688
  have hlrlr := tick_join cell13419072 cell13435456
  have hlrl := tick_join hlrll hlrlr
  have hlrrl := tick_join cell13451840 cell13468224
  have hlrrr := tick_join cell13484608 cell13500992
  have hlrr := tick_join hlrrl hlrrr
  have hlr := tick_join hlrl hlrr
  have hl := tick_join hll hlr
  have hrlll := tick_join cell13517376 cell13533760
  have hrllr := tick_join cell13550144 cell13566528
  have hrll := tick_join hrlll hrllr
  have hrlrl := tick_join cell13582912 cell13599296
  have hrlrr := tick_join cell13615680 cell13632064
  have hrlr := tick_join hrlrl hrlrr
  have hrl := tick_join hrll hrlr
  have hrrll := tick_join cell13648448 cell13664832
  have hrrlr := tick_join cell13681216 cell13697600
  have hrrl := tick_join hrrll hrrlr
  have hrrrl := tick_join cell13713984 cell13730368
  have hrrrr := tick_join cell13746752 cell13763136
  have hrrr := tick_join hrrrl hrrrr
  have hrr := tick_join hrrl hrrr
  have hr := tick_join hrl hrr
  have h := tick_join hl hr
  exact h

end PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal
