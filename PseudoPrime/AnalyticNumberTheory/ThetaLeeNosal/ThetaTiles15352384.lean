/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal.ThetaTickBand
import all PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal.ThetaPackedBasis4096

/-! # Packed theta tiles from 15352384 to 15876672 -/

namespace PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal

/-- The packed sieve counts 999 primes in (15352384, 15368768].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell15352384 :
    ThetaTickBand 8 15352384 15368768 15346977169413529632 15363507403656456681 := by
  exact
    tick_tile 999 3918 (by decide)
      (packed_gain_4096 15352384 15368768 11 999 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 945 primes in (15368768, 15385152].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell15368768 :
    ThetaTickBand 8 15368768 15385152 15363507403656456681 15379145119579877076 := by
  exact
    tick_tile 945 3920 (by decide)
      (packed_gain_4096 15368768 15385152 11 945 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 960 primes in (15385152, 15401536].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell15385152 :
    ThetaTickBand 8 15385152 15401536 15379145119579877076 15395032075955119956 := by
  exact
    tick_tile 960 3922 (by decide)
      (packed_gain_4096 15385152 15401536 11 960 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 997 primes in (15401536, 15417920].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell15401536 :
    ThetaTickBand 8 15401536 15417920 15395032075955119956 15411532403106425297 := by
  exact
    tick_tile 997 3924 (by decide)
      (packed_gain_4096 15401536 15417920 11 997 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 980 primes in (15417920, 15434304].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell15417920 :
    ThetaTickBand 8 15417920 15434304 15411532403106425297 15427752422417201557 := by
  exact
    tick_tile 980 3926 (by decide)
      (packed_gain_4096 15417920 15434304 11 980 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 967 primes in (15434304, 15450688].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell15434304 :
    ThetaTickBand 8 15434304 15450688 15427752422417201557 15443758305034112733 := by
  exact
    tick_tile 967 3928 (by decide)
      (packed_gain_4096 15434304 15450688 11 967 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1007 primes in (15450688, 15467072].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell15450688 :
    ThetaTickBand 8 15450688 15467072 15443758305034112733 15460427339863372722 := by
  exact
    tick_tile 1007 3930 (by decide)
      (packed_gain_4096 15450688 15467072 11 1007 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 977 primes in (15467072, 15483456].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell15467072 :
    ThetaTickBand 8 15467072 15483456 15460427339863372722 15476600816647924388 := by
  exact
    tick_tile 977 3932 (by decide)
      (packed_gain_4096 15467072 15483456 11 977 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1005 primes in (15483456, 15499840].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell15483456 :
    ThetaTickBand 8 15483456 15499840 15476600816647924388 15493238875717767188 := by
  exact
    tick_tile 1005 3934 (by decide)
      (packed_gain_4096 15483456 15499840 11 1005 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1008 primes in (15499840, 15516224].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell15499840 :
    ThetaTickBand 8 15499840 15516224 15493238875717767188 15509927666695712372 := by
  exact
    tick_tile 1008 3936 (by decide)
      (packed_gain_4096 15499840 15516224 11 1008 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1005 primes in (15516224, 15532608].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell15516224 :
    ThetaTickBand 8 15516224 15532608 15509927666695712372 15526567850412450737 := by
  exact
    tick_tile 1005 3939 (by decide)
      (packed_gain_4096 15516224 15532608 11 1005 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 983 primes in (15532608, 15548992].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell15532608 :
    ThetaTickBand 8 15532608 15548992 15526567850412450737 15542844808815037309 := by
  exact
    tick_tile 983 3941 (by decide)
      (packed_gain_4096 15532608 15548992 11 983 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1024 primes in (15548992, 15565376].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell15548992 :
    ThetaTickBand 8 15548992 15565376 15542844808815037309 15559801743287672701 := by
  exact
    tick_tile 1024 3943 (by decide)
      (packed_gain_4096 15548992 15565376 11 1024 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 986 primes in (15565376, 15581760].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell15565376 :
    ThetaTickBand 8 15565376 15581760 15559801743287672701 15576130454887248049 := by
  exact
    tick_tile 986 3945 (by decide)
      (packed_gain_4096 15565376 15581760 11 986 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1005 primes in (15581760, 15598144].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell15581760 :
    ThetaTickBand 8 15581760 15598144 15576130454887248049 15592774874364489754 := by
  exact
    tick_tile 1005 3947 (by decide)
      (packed_gain_4096 15581760 15598144 11 1005 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 987 primes in (15598144, 15614528].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell15598144 :
    ThetaTickBand 8 15598144 15614528 15592774874364489754 15609122222041265254 := by
  exact
    tick_tile 987 3949 (by decide)
      (packed_gain_4096 15598144 15614528 11 987 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 990 primes in (15614528, 15630912].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell15614528 :
    ThetaTickBand 8 15614528 15630912 15609122222041265254 15625520296951653304 := by
  exact
    tick_tile 990 3951 (by decide)
      (packed_gain_4096 15614528 15630912 11 990 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 981 primes in (15630912, 15647296].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell15630912 :
    ThetaTickBand 8 15630912 15647296 15625520296951653304 15641770327151979472 := by
  exact
    tick_tile 981 3953 (by decide)
      (packed_gain_4096 15630912 15647296 11 981 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 989 primes in (15647296, 15663680].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell15647296 :
    ThetaTickBand 8 15647296 15663680 15641770327151979472 15658153911414898894 := by
  exact
    tick_tile 989 3955 (by decide)
      (packed_gain_4096 15647296 15663680 11 989 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1002 primes in (15663680, 15680064].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell15663680 :
    ThetaTickBand 8 15663680 15680064 15658153911414898894 15674753899654263502 := by
  exact
    tick_tile 1002 3957 (by decide)
      (packed_gain_4096 15663680 15680064 11 1002 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 979 primes in (15680064, 15696448].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell15680064 :
    ThetaTickBand 8 15680064 15696448 15674753899654263502 15690973873544607715 := by
  exact
    tick_tile 979 3959 (by decide)
      (packed_gain_4096 15680064 15696448 11 979 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1003 primes in (15696448, 15712832].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell15696448 :
    ThetaTickBand 8 15696448 15712832 15690973873544607715 15707592524295592396 := by
  exact
    tick_tile 1003 3961 (by decide)
      (packed_gain_4096 15696448 15712832 11 1003 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 969 primes in (15712832, 15729216].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell15712832 :
    ThetaTickBand 8 15712832 15729216 15707592524295592396 15723648841631192632 := by
  exact
    tick_tile 969 3963 (by decide)
      (packed_gain_4096 15712832 15729216 11 969 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 992 primes in (15729216, 15745600].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell15729216 :
    ThetaTickBand 8 15729216 15745600 15723648841631192632 15740087303820433016 := by
  exact
    tick_tile 992 3966 (by decide)
      (packed_gain_4096 15729216 15745600 11 992 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 989 primes in (15745600, 15761984].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell15745600 :
    ThetaTickBand 8 15745600 15761984 15740087303820433016 15756477082552414459 := by
  exact
    tick_tile 989 3968 (by decide)
      (packed_gain_4096 15745600 15761984 11 989 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 963 primes in (15761984, 15778368].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell15761984 :
    ThetaTickBand 8 15761984 15778368 15756477082552414459 15772436988945791185 := by
  exact
    tick_tile 963 3970 (by decide)
      (packed_gain_4096 15761984 15778368 11 963 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 988 primes in (15778368, 15794752].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell15778368 :
    ThetaTickBand 8 15778368 15794752 15772436988945791185 15788812249576013809 := by
  exact
    tick_tile 988 3972 (by decide)
      (packed_gain_4096 15778368 15794752 11 988 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 986 primes in (15794752, 15811136].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell15794752 :
    ThetaTickBand 8 15794752 15811136 15788812249576013809 15805155385206511659 := by
  exact
    tick_tile 986 3974 (by decide)
      (packed_gain_4096 15794752 15811136 11 986 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 993 primes in (15811136, 15827520].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell15811136 :
    ThetaTickBand 8 15811136 15827520 15805155385206511659 15821615576643360135 := by
  exact
    tick_tile 993 3976 (by decide)
      (packed_gain_4096 15811136 15827520 11 993 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 988 primes in (15827520, 15843904].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell15827520 :
    ThetaTickBand 8 15827520 15843904 15821615576643360135 15837993910187859295 := by
  exact
    tick_tile 988 3978 (by decide)
      (packed_gain_4096 15827520 15843904 11 988 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1032 primes in (15843904, 15860288].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell15843904 :
    ThetaTickBand 8 15843904 15860288 15837993910187859295 15855102710883937711 := by
  exact
    tick_tile 1032 3980 (by decide)
      (packed_gain_4096 15843904 15860288 11 1032 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 999 primes in (15860288, 15876672].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell15860288 :
    ThetaTickBand 8 15860288 15876672 15855102710883937711 15871665460293836074 := by
  exact
    tick_tile 999 3982 (by decide)
      (packed_gain_4096 15860288 15876672 11 999 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- Join the certified tiles on [15352384, 15876672] at matching entrance ticks.
Each half gives the same coefficient on its closed interval. -/
public theorem window15352384 :
    ThetaTickBand 8 15352384 15876672 15346977169413529632 15871665460293836074 := by
  have hllll := tick_join cell15352384 cell15368768
  have hlllr := tick_join cell15385152 cell15401536
  have hlll := tick_join hllll hlllr
  have hllrl := tick_join cell15417920 cell15434304
  have hllrr := tick_join cell15450688 cell15467072
  have hllr := tick_join hllrl hllrr
  have hll := tick_join hlll hllr
  have hlrll := tick_join cell15483456 cell15499840
  have hlrlr := tick_join cell15516224 cell15532608
  have hlrl := tick_join hlrll hlrlr
  have hlrrl := tick_join cell15548992 cell15565376
  have hlrrr := tick_join cell15581760 cell15598144
  have hlrr := tick_join hlrrl hlrrr
  have hlr := tick_join hlrl hlrr
  have hl := tick_join hll hlr
  have hrlll := tick_join cell15614528 cell15630912
  have hrllr := tick_join cell15647296 cell15663680
  have hrll := tick_join hrlll hrllr
  have hrlrl := tick_join cell15680064 cell15696448
  have hrlrr := tick_join cell15712832 cell15729216
  have hrlr := tick_join hrlrl hrlrr
  have hrl := tick_join hrll hrlr
  have hrrll := tick_join cell15745600 cell15761984
  have hrrlr := tick_join cell15778368 cell15794752
  have hrrl := tick_join hrrll hrrlr
  have hrrrl := tick_join cell15811136 cell15827520
  have hrrrr := tick_join cell15843904 cell15860288
  have hrrr := tick_join hrrrl hrrrr
  have hrr := tick_join hrrl hrrr
  have hr := tick_join hrl hrr
  have h := tick_join hl hr
  exact h

end PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal
