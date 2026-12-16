/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal.ThetaTickBand
import all PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal.ThetaPackedBasis4096

/-! # Packed theta tiles from 14828096 to 15352384 -/

namespace PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal

/-- The packed sieve counts 1022 primes in (14828096, 14844480].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell14828096 :
    ThetaTickBand 8 14828096 14844480 14823537391932477382 14840412690658217200 := by
  exact
    tick_tile 1022 3850 (by decide)
      (packed_gain_4096 14828096 14844480 11 1022 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 971 primes in (14844480, 14860864].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell14844480 :
    ThetaTickBand 8 14844480 14860864 14840412690658217200 14856446947823724410 := by
  exact
    tick_tile 971 3852 (by decide)
      (packed_gain_4096 14844480 14860864 11 971 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 992 primes in (14860864, 14877248].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell14860864 :
    ThetaTickBand 8 14860864 14877248 14856446947823724410 14872829075015940922 := by
  exact
    tick_tile 992 3854 (by decide)
      (packed_gain_4096 14860864 14877248 11 992 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 971 primes in (14877248, 14893632].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell14877248 :
    ThetaTickBand 8 14877248 14893632 14872829075015940922 14888865472898283788 := by
  exact
    tick_tile 971 3857 (by decide)
      (packed_gain_4096 14877248 14893632 11 971 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 974 primes in (14893632, 14910016].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell14893632 :
    ThetaTickBand 8 14893632 14910016 14888865472898283788 14904952488654649848 := by
  exact
    tick_tile 974 3859 (by decide)
      (packed_gain_4096 14893632 14910016 11 974 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 974 primes in (14910016, 14926400].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell14910016 :
    ThetaTickBand 8 14910016 14926400 14904952488654649848 14921040575043337354 := by
  exact
    tick_tile 974 3861 (by decide)
      (packed_gain_4096 14910016 14926400 11 974 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1012 primes in (14926400, 14942784].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell14926400 :
    ThetaTickBand 8 14926400 14942784 14921040575043337354 14937757439188587150 := by
  exact
    tick_tile 1012 3863 (by decide)
      (packed_gain_4096 14926400 14942784 11 1012 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1006 primes in (14942784, 14959168].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell14942784 :
    ThetaTickBand 8 14942784 14959168 14937757439188587150 14954376296688648152 := by
  exact
    tick_tile 1006 3865 (by decide)
      (packed_gain_4096 14942784 14959168 11 1006 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 953 primes in (14959168, 14975552].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell14959168 :
    ThetaTickBand 8 14959168 14975552 14954376296688648152 14970120652361195545 := by
  exact
    tick_tile 953 3867 (by decide)
      (packed_gain_4096 14959168 14975552 11 953 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 988 primes in (14975552, 14991936].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell14975552 :
    ThetaTickBand 8 14975552 14991936 14970120652361195545 14986444318765488533 := by
  exact
    tick_tile 988 3869 (by decide)
      (packed_gain_4096 14975552 14991936 11 988 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 993 primes in (14991936, 15008320].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell14991936 :
    ThetaTickBand 8 14991936 15008320 14986444318765488533 15002851680606701930 := by
  exact
    tick_tile 993 3871 (by decide)
      (packed_gain_4096 14991936 15008320 11 993 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 993 primes in (15008320, 15024704].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell15008320 :
    ThetaTickBand 8 15008320 15024704 15002851680606701930 15019260127043162789 := by
  exact
    tick_tile 993 3874 (by decide)
      (packed_gain_4096 15008320 15024704 11 993 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1004 primes in (15024704, 15041088].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell15024704 :
    ThetaTickBand 8 15024704 15041088 15019260127043162789 15035851434150094005 := by
  exact
    tick_tile 1004 3876 (by decide)
      (packed_gain_4096 15024704 15041088 11 1004 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 996 primes in (15041088, 15057472].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell15041088 :
    ThetaTickBand 8 15041088 15057472 15035851434150094005 15052311625083774393 := by
  exact
    tick_tile 996 3878 (by decide)
      (packed_gain_4096 15041088 15057472 11 996 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 966 primes in (15057472, 15073856].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell15057472 :
    ThetaTickBand 8 15057472 15073856 15052311625083774393 15068277078754407321 := by
  exact
    tick_tile 966 3880 (by decide)
      (packed_gain_4096 15057472 15073856 11 966 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1005 primes in (15073856, 15090240].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell15073856 :
    ThetaTickBand 8 15073856 15090240 15068277078754407321 15084888193299297171 := by
  exact
    tick_tile 1005 3882 (by decide)
      (packed_gain_4096 15073856 15090240 11 1005 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 984 primes in (15090240, 15106624].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell15090240 :
    ThetaTickBand 8 15090240 15106624 15084888193299297171 15101153278778122131 := by
  exact
    tick_tile 984 3884 (by decide)
      (packed_gain_4096 15090240 15106624 11 984 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 983 primes in (15106624, 15123008].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell15106624 :
    ThetaTickBand 8 15106624 15123008 15101153278778122131 15117402901280247659 := by
  exact
    tick_tile 983 3886 (by decide)
      (packed_gain_4096 15106624 15123008 11 983 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 990 primes in (15123008, 15139392].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell15123008 :
    ThetaTickBand 8 15123008 15139392 15117402901280247659 15133769311273091669 := by
  exact
    tick_tile 990 3888 (by decide)
      (packed_gain_4096 15123008 15139392 11 990 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 980 primes in (15139392, 15155776].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell15139392 :
    ThetaTickBand 8 15139392 15155776 15133769311273091669 15149971464963419869 := by
  exact
    tick_tile 980 3890 (by decide)
      (packed_gain_4096 15139392 15155776 11 980 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1030 primes in (15155776, 15172160].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell15155776 :
    ThetaTickBand 8 15155776 15172160 15149971464963419869 15167001373011058479 := by
  exact
    tick_tile 1030 3893 (by decide)
      (packed_gain_4096 15155776 15172160 11 1030 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 950 primes in (15172160, 15188544].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell15172160 :
    ThetaTickBand 8 15172160 15188544 15167001373011058479 15182709595961129929 := by
  exact
    tick_tile 950 3895 (by decide)
      (packed_gain_4096 15172160 15188544 11 950 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 972 primes in (15188544, 15204928].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell15188544 :
    ThetaTickBand 8 15188544 15204928 15182709595961129929 15198782637088054045 := by
  exact
    tick_tile 972 3897 (by decide)
      (packed_gain_4096 15188544 15204928 11 972 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 996 primes in (15204928, 15221312].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell15204928 :
    ThetaTickBand 8 15204928 15221312 15198782637088054045 15215253618711253945 := by
  exact
    tick_tile 996 3899 (by decide)
      (packed_gain_4096 15204928 15221312 11 996 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1000 primes in (15221312, 15237696].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell15221312 :
    ThetaTickBand 8 15221312 15237696 15215253618711253945 15231791825819816945 := by
  exact
    tick_tile 1000 3901 (by decide)
      (packed_gain_4096 15221312 15237696 11 1000 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1002 primes in (15237696, 15254080].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell15237696 :
    ThetaTickBand 8 15237696 15254080 15231791825819816945 15248364187297799261 := by
  exact
    tick_tile 1002 3903 (by decide)
      (packed_gain_4096 15237696 15254080 11 1002 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1004 primes in (15254080, 15270464].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell15254080 :
    ThetaTickBand 8 15254080 15270464 15248364187297799261 15264970706282579509 := by
  exact
    tick_tile 1004 3905 (by decide)
      (packed_gain_4096 15254080 15270464 11 1004 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 994 primes in (15270464, 15286848].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell15270464 :
    ThetaTickBand 8 15270464 15286848 15264970706282579509 15281412888732138865 := by
  exact
    tick_tile 994 3907 (by decide)
      (packed_gain_4096 15270464 15286848 11 994 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1001 primes in (15286848, 15303232].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell15286848 :
    ThetaTickBand 8 15286848 15303232 15281412888732138865 15297971934591287658 := by
  exact
    tick_tile 1001 3909 (by decide)
      (packed_gain_4096 15286848 15303232 11 1001 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 994 primes in (15303232, 15319616].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell15303232 :
    ThetaTickBand 8 15303232 15319616 15297971934591287658 15314416247658820932 := by
  exact
    tick_tile 994 3911 (by decide)
      (packed_gain_4096 15303232 15319616 11 994 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 975 primes in (15319616, 15336000].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell15319616 :
    ThetaTickBand 8 15319616 15336000 15314416247658820932 15330547276058270532 := by
  exact
    tick_tile 975 3914 (by decide)
      (packed_gain_4096 15319616 15336000 11 975 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 993 primes in (15336000, 15352384].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell15336000 :
    ThetaTickBand 8 15336000 15352384 15330547276058270532 15346977169413529632 := by
  exact
    tick_tile 993 3916 (by decide)
      (packed_gain_4096 15336000 15352384 11 993 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- Join the certified tiles on [14828096, 15352384] at matching entrance ticks.
Each half gives the same coefficient on its closed interval. -/
public theorem window14828096 :
    ThetaTickBand 8 14828096 15352384 14823537391932477382 15346977169413529632 := by
  have hllll := tick_join cell14828096 cell14844480
  have hlllr := tick_join cell14860864 cell14877248
  have hlll := tick_join hllll hlllr
  have hllrl := tick_join cell14893632 cell14910016
  have hllrr := tick_join cell14926400 cell14942784
  have hllr := tick_join hllrl hllrr
  have hll := tick_join hlll hllr
  have hlrll := tick_join cell14959168 cell14975552
  have hlrlr := tick_join cell14991936 cell15008320
  have hlrl := tick_join hlrll hlrlr
  have hlrrl := tick_join cell15024704 cell15041088
  have hlrrr := tick_join cell15057472 cell15073856
  have hlrr := tick_join hlrrl hlrrr
  have hlr := tick_join hlrl hlrr
  have hl := tick_join hll hlr
  have hrlll := tick_join cell15090240 cell15106624
  have hrllr := tick_join cell15123008 cell15139392
  have hrll := tick_join hrlll hrllr
  have hrlrl := tick_join cell15155776 cell15172160
  have hrlrr := tick_join cell15188544 cell15204928
  have hrlr := tick_join hrlrl hrlrr
  have hrl := tick_join hrll hrlr
  have hrrll := tick_join cell15221312 cell15237696
  have hrrlr := tick_join cell15254080 cell15270464
  have hrrl := tick_join hrrll hrrlr
  have hrrrl := tick_join cell15286848 cell15303232
  have hrrrr := tick_join cell15319616 cell15336000
  have hrrr := tick_join hrrrl hrrrr
  have hrr := tick_join hrrl hrrr
  have hr := tick_join hrl hrr
  have h := tick_join hl hr
  exact h

end PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal
