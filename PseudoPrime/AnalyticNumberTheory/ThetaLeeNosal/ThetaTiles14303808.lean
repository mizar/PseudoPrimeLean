/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal.ThetaTickBand
import all PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal.ThetaPackedBasis4096

/-! # Packed theta tiles from 14303808 to 14828096 -/

namespace PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal

/-- The packed sieve counts 1011 primes in (14303808, 14320192].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell14303808 :
    ThetaTickBand 8 14303808 14320192 14298465079463803795 14315122351834767391 := by
  exact
    tick_tile 1011 3782 (by decide)
      (packed_gain_4096 14303808 14320192 11 1011 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 990 primes in (14320192, 14336576].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell14320192 :
    ThetaTickBand 8 14320192 14336576 14315122351834767391 14331434760638098141 := by
  exact
    tick_tile 990 3784 (by decide)
      (packed_gain_4096 14320192 14336576 11 990 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1025 primes in (14336576, 14352960].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell14336576 :
    ThetaTickBand 8 14336576 14352960 14331434760638098141 14348325042639721716 := by
  exact
    tick_tile 1025 3786 (by decide)
      (packed_gain_4096 14336576 14352960 11 1025 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1001 primes in (14352960, 14369344].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell14352960 :
    ThetaTickBand 8 14352960 14369344 14348325042639721716 14364820987964608744 := by
  exact
    tick_tile 1001 3788 (by decide)
      (packed_gain_4096 14352960 14369344 11 1001 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1017 primes in (14369344, 14385728].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell14369344 :
    ThetaTickBand 8 14369344 14385728 14364820987964608744 14381581764749116258 := by
  exact
    tick_tile 1017 3790 (by decide)
      (packed_gain_4096 14369344 14385728 11 1017 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1004 primes in (14385728, 14402112].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell14385728 :
    ThetaTickBand 8 14385728 14402112 14381581764749116258 14398129437482380310 := by
  exact
    tick_tile 1004 3792 (by decide)
      (packed_gain_4096 14385728 14402112 11 1004 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 986 primes in (14402112, 14418496].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell14402112 :
    ThetaTickBand 8 14402112 14418496 14398129437482380310 14414381560797262408 := by
  exact
    tick_tile 986 3795 (by decide)
      (packed_gain_4096 14402112 14418496 11 986 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 980 primes in (14418496, 14434880].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell14418496 :
    ThetaTickBand 8 14418496 14434880 14414381560797262408 14430535902734341908 := by
  exact
    tick_tile 980 3797 (by decide)
      (packed_gain_4096 14418496 14434880 11 980 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 986 primes in (14434880, 14451264].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell14434880 :
    ThetaTickBand 8 14434880 14451264 14430535902734341908 14446790268578890980 := by
  exact
    tick_tile 986 3799 (by decide)
      (packed_gain_4096 14434880 14451264 11 986 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 986 primes in (14451264, 14467648].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell14451264 :
    ThetaTickBand 8 14451264 14467648 14446790268578890980 14463045752923357482 := by
  exact
    tick_tile 986 3801 (by decide)
      (packed_gain_4096 14451264 14467648 11 986 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1020 primes in (14467648, 14484032].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell14467648 :
    ThetaTickBand 8 14467648 14484032 14463045752923357482 14479862926962467262 := by
  exact
    tick_tile 1020 3803 (by decide)
      (packed_gain_4096 14467648 14484032 11 1020 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 962 primes in (14484032, 14500416].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell14484032 :
    ThetaTickBand 8 14484032 14500416 14479862926962467262 14495724919111184600 := by
  exact
    tick_tile 962 3805 (by decide)
      (packed_gain_4096 14484032 14500416 11 962 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 988 primes in (14500416, 14516800].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell14500416 :
    ThetaTickBand 8 14500416 14516800 14495724919111184600 14512016730691608356 := by
  exact
    tick_tile 988 3807 (by decide)
      (packed_gain_4096 14500416 14516800 11 988 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 993 primes in (14516800, 14533184].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell14516800 :
    ThetaTickBand 8 14516800 14533184 14512016730691608356 14528392112022658535 := by
  exact
    tick_tile 993 3810 (by decide)
      (packed_gain_4096 14516800 14533184 11 993 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 988 primes in (14533184, 14549568].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell14533184 :
    ThetaTickBand 8 14533184 14549568 14528392112022658535 14544686153658003983 := by
  exact
    tick_tile 988 3812 (by decide)
      (packed_gain_4096 14533184 14549568 11 988 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1005 primes in (14549568, 14565952].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell14549568 :
    ThetaTickBand 8 14549568 14565952 14544686153658003983 14561261690624412818 := by
  exact
    tick_tile 1005 3814 (by decide)
      (packed_gain_4096 14549568 14565952 11 1005 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1008 primes in (14565952, 14582336].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell14565952 :
    ThetaTickBand 8 14565952 14582336 14561261690624412818 14577887841150381746 := by
  exact
    tick_tile 1008 3816 (by decide)
      (packed_gain_4096 14565952 14582336 11 1008 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1013 primes in (14582336, 14598720].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell14582336 :
    ThetaTickBand 8 14582336 14598720 14577887841150381746 14594597601324437292 := by
  exact
    tick_tile 1013 3818 (by decide)
      (packed_gain_4096 14582336 14598720 11 1013 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 960 primes in (14598720, 14615104].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell14598720 :
    ThetaTickBand 8 14598720 14615104 14594597601324437292 14610434187334417452 := by
  exact
    tick_tile 960 3820 (by decide)
      (packed_gain_4096 14598720 14615104 11 960 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 971 primes in (14615104, 14631488].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell14615104 :
    ThetaTickBand 8 14615104 14631488 14610434187334417452 14626453323171221040 := by
  exact
    tick_tile 971 3822 (by decide)
      (packed_gain_4096 14615104 14631488 11 971 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 977 primes in (14631488, 14647872].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell14631488 :
    ThetaTickBand 8 14631488 14647872 14626453323171221040 14642572538812039889 := by
  exact
    tick_tile 977 3825 (by decide)
      (packed_gain_4096 14631488 14647872 11 977 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 990 primes in (14647872, 14664256].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell14647872 :
    ThetaTickBand 8 14647872 14664256 14642572538812039889 14658907345059658649 := by
  exact
    tick_tile 990 3827 (by decide)
      (packed_gain_4096 14647872 14664256 11 990 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1013 primes in (14664256, 14680640].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell14664256 :
    ThetaTickBand 8 14664256 14680640 14658907345059658649 14675622778928747306 := by
  exact
    tick_tile 1013 3829 (by decide)
      (packed_gain_4096 14664256 14680640 11 1013 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1004 primes in (14680640, 14697024].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell14680640 :
    ThetaTickBand 8 14680640 14697024 14675622778928747306 14692190827266362938 := by
  exact
    tick_tile 1004 3831 (by decide)
      (packed_gain_4096 14680640 14697024 11 1004 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 977 primes in (14697024, 14713408].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell14697024 :
    ThetaTickBand 8 14697024 14713408 14692190827266362938 14708314410269720964 := by
  exact
    tick_tile 977 3833 (by decide)
      (packed_gain_4096 14697024 14713408 11 977 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1007 primes in (14713408, 14729792].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell14713408 :
    ThetaTickBand 8 14713408 14729792 14708314410269720964 14724934209898859628 := by
  exact
    tick_tile 1007 3835 (by decide)
      (packed_gain_4096 14713408 14729792 11 1007 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 985 primes in (14729792, 14746176].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell14729792 :
    ThetaTickBand 8 14729792 14746176 14724934209898859628 14741192011813592363 := by
  exact
    tick_tile 985 3837 (by decide)
      (packed_gain_4096 14729792 14746176 11 985 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1006 primes in (14746176, 14762560].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell14746176 :
    ThetaTickBand 8 14746176 14762560 14741192011813592363 14757797545102061567 := by
  exact
    tick_tile 1006 3840 (by decide)
      (packed_gain_4096 14746176 14762560 11 1006 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1024 primes in (14762560, 14778944].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell14762560 :
    ThetaTickBand 8 14762560 14778944 14757797545102061567 14774701332360841215 := by
  exact
    tick_tile 1024 3842 (by decide)
      (packed_gain_4096 14762560 14778944 11 1024 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 976 primes in (14778944, 14795328].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell14778944 :
    ThetaTickBand 8 14778944 14795328 14774701332360841215 14790813837148376495 := by
  exact
    tick_tile 976 3844 (by decide)
      (packed_gain_4096 14778944 14795328 11 976 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 999 primes in (14795328, 14811712].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell14795328 :
    ThetaTickBand 8 14795328 14811712 14790813837148376495 14807307149179315703 := by
  exact
    tick_tile 999 3846 (by decide)
      (packed_gain_4096 14795328 14811712 11 999 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 983 primes in (14811712, 14828096].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell14811712 :
    ThetaTickBand 8 14811712 14828096 14807307149179315703 14823537391932477382 := by
  exact
    tick_tile 983 3848 (by decide)
      (packed_gain_4096 14811712 14828096 11 983 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- Join the certified tiles on [14303808, 14828096] at matching entrance ticks.
Each half gives the same coefficient on its closed interval. -/
public theorem window14303808 :
    ThetaTickBand 8 14303808 14828096 14298465079463803795 14823537391932477382 := by
  have hllll := tick_join cell14303808 cell14320192
  have hlllr := tick_join cell14336576 cell14352960
  have hlll := tick_join hllll hlllr
  have hllrl := tick_join cell14369344 cell14385728
  have hllrr := tick_join cell14402112 cell14418496
  have hllr := tick_join hllrl hllrr
  have hll := tick_join hlll hllr
  have hlrll := tick_join cell14434880 cell14451264
  have hlrlr := tick_join cell14467648 cell14484032
  have hlrl := tick_join hlrll hlrlr
  have hlrrl := tick_join cell14500416 cell14516800
  have hlrrr := tick_join cell14533184 cell14549568
  have hlrr := tick_join hlrrl hlrrr
  have hlr := tick_join hlrl hlrr
  have hl := tick_join hll hlr
  have hrlll := tick_join cell14565952 cell14582336
  have hrllr := tick_join cell14598720 cell14615104
  have hrll := tick_join hrlll hrllr
  have hrlrl := tick_join cell14631488 cell14647872
  have hrlrr := tick_join cell14664256 cell14680640
  have hrlr := tick_join hrlrl hrlrr
  have hrl := tick_join hrll hrlr
  have hrrll := tick_join cell14697024 cell14713408
  have hrrlr := tick_join cell14729792 cell14746176
  have hrrl := tick_join hrrll hrrlr
  have hrrrl := tick_join cell14762560 cell14778944
  have hrrrr := tick_join cell14795328 cell14811712
  have hrrr := tick_join hrrrl hrrrr
  have hrr := tick_join hrrl hrrr
  have hr := tick_join hrl hrr
  have h := tick_join hl hr
  exact h

end PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal
