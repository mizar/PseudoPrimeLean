/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal.ThetaTickBand
import all PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal.ThetaPackedBasis8192

/-! # Packed theta tiles from 17449536 to 17973824 -/

namespace PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal

/-- The packed sieve counts 953 primes in (17449536, 17465920].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell17449536 :
    ThetaTickBand 8 17449536 17465920 17445309407012229416 17461200513720554694 := by
  exact
    tick_tile 953 4177 (by decide)
      (packed_gain_8192 17449536 17465920 11 953 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1026 primes in (17465920, 17482304].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell17465920 :
    ThetaTickBand 8 17465920 17482304 17461200513720554694 17478309845355627150 := by
  exact
    tick_tile 1026 4179 (by decide)
      (packed_gain_8192 17465920 17482304 11 1026 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 989 primes in (17482304, 17498688].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell17482304 :
    ThetaTickBand 8 17482304 17498688 17478309845355627150 17494803101012613965 := by
  exact
    tick_tile 989 4181 (by decide)
      (packed_gain_8192 17482304 17498688 11 989 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 996 primes in (17498688, 17515072].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell17498688 :
    ThetaTickBand 8 17498688 17515072 17494803101012613965 17511414026444074517 := by
  exact
    tick_tile 996 4183 (by decide)
      (packed_gain_8192 17498688 17515072 11 996 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 980 primes in (17515072, 17531456].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell17515072 :
    ThetaTickBand 8 17515072 17531456 17511414026444074517 17527759026714128777 := by
  exact
    tick_tile 980 4185 (by decide)
      (packed_gain_8192 17515072 17531456 11 980 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 984 primes in (17531456, 17547840].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell17531456 :
    ThetaTickBand 8 17531456 17547840 17527759026714128777 17544171661145711201 := by
  exact
    tick_tile 984 4187 (by decide)
      (packed_gain_8192 17531456 17547840 11 984 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 979 primes in (17547840, 17564224].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell17547840 :
    ThetaTickBand 8 17547840 17564224 17544171661145711201 17560501812367244108 := by
  exact
    tick_tile 979 4189 (by decide)
      (packed_gain_8192 17547840 17564224 11 979 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 998 primes in (17564224, 17580608].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell17564224 :
    ThetaTickBand 8 17564224 17580608 17560501812367244108 17577149823130178200 := by
  exact
    tick_tile 998 4190 (by decide)
      (packed_gain_8192 17564224 17580608 11 998 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 988 primes in (17580608, 17596992].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell17580608 :
    ThetaTickBand 8 17580608 17596992 17577149823130178200 17593631941114080524 := by
  exact
    tick_tile 988 4192 (by decide)
      (packed_gain_8192 17580608 17596992 11 988 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 960 primes in (17596992, 17613376].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell17596992 :
    ThetaTickBand 8 17596992 17613376 17593631941114080524 17609647848534950924 := by
  exact
    tick_tile 960 4194 (by decide)
      (packed_gain_8192 17596992 17613376 11 960 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 993 primes in (17613376, 17629760].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell17613376 :
    ThetaTickBand 8 17613376 17629760 17609647848534950924 17626215226609241882 := by
  exact
    tick_tile 993 4196 (by decide)
      (packed_gain_8192 17613376 17629760 11 993 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 993 primes in (17629760, 17646144].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell17629760 :
    ThetaTickBand 8 17629760 17646144 17626215226609241882 17642783527628886242 := by
  exact
    tick_tile 993 4198 (by decide)
      (packed_gain_8192 17629760 17646144 11 993 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 952 primes in (17646144, 17662528].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell17646144 :
    ThetaTickBand 8 17646144 17662528 17642783527628886242 17658668623668107658 := by
  exact
    tick_tile 952 4200 (by decide)
      (packed_gain_8192 17646144 17662528 11 952 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 953 primes in (17662528, 17678912].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell17662528 :
    ThetaTickBand 8 17662528 17678912 17658668623668107658 17674571289790664840 := by
  exact
    tick_tile 953 4202 (by decide)
      (packed_gain_8192 17662528 17678912 11 953 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1009 primes in (17678912, 17695296].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell17678912 :
    ThetaTickBand 8 17678912 17695296 17674571289790664840 17691409360378252817 := by
  exact
    tick_tile 1009 4204 (by decide)
      (packed_gain_8192 17678912 17695296 11 1009 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 971 primes in (17695296, 17711680].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell17695296 :
    ThetaTickBand 8 17695296 17711680 17691409360378252817 17707614190552797048 := by
  exact
    tick_tile 971 4206 (by decide)
      (packed_gain_8192 17695296 17711680 11 971 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 969 primes in (17711680, 17728064].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell17711680 :
    ThetaTickBand 8 17711680 17728064 17707614190552797048 17723786539410026721 := by
  exact
    tick_tile 969 4208 (by decide)
      (packed_gain_8192 17711680 17728064 11 969 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 985 primes in (17728064, 17744448].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell17728064 :
    ThetaTickBand 8 17728064 17744448 17723786539410026721 17740226834165241391 := by
  exact
    tick_tile 985 4210 (by decide)
      (packed_gain_8192 17728064 17744448 11 985 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 951 primes in (17744448, 17760832].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell17744448 :
    ThetaTickBand 8 17744448 17760832 17740226834165241391 17756100524603660716 := by
  exact
    tick_tile 951 4212 (by decide)
      (packed_gain_8192 17744448 17760832 11 951 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 985 primes in (17760832, 17777216].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell17760832 :
    ThetaTickBand 8 17760832 17777216 17756100524603660716 17772542637128853076 := by
  exact
    tick_tile 985 4214 (by decide)
      (packed_gain_8192 17760832 17777216 11 985 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1019 primes in (17777216, 17793600].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell17777216 :
    ThetaTickBand 8 17777216 17793600 17772542637128853076 17789553233541899270 := by
  exact
    tick_tile 1019 4216 (by decide)
      (packed_gain_8192 17777216 17793600 11 1019 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 987 primes in (17793600, 17809984].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell17793600 :
    ThetaTickBand 8 17793600 17809984 17789553233541899270 17806030548987649058 := by
  exact
    tick_tile 987 4218 (by decide)
      (packed_gain_8192 17793600 17809984 11 987 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 954 primes in (17809984, 17826368].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell17809984 :
    ThetaTickBand 8 17809984 17826368 17806030548987649058 17821957828437251792 := by
  exact
    tick_tile 954 4220 (by decide)
      (packed_gain_8192 17809984 17826368 11 954 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 959 primes in (17826368, 17842752].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell17826368 :
    ThetaTickBand 8 17826368 17842752 17821957828437251792 17837969473944725793 := by
  exact
    tick_tile 959 4222 (by decide)
      (packed_gain_8192 17826368 17842752 11 959 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 967 primes in (17842752, 17859136].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell17842752 :
    ThetaTickBand 8 17842752 17859136 17837969473944725793 17854115577315934859 := by
  exact
    tick_tile 967 4224 (by decide)
      (packed_gain_8192 17842752 17859136 11 967 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1011 primes in (17859136, 17875520].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell17859136 :
    ThetaTickBand 8 17859136 17875520 17854115577315934859 17870997281353006439 := by
  exact
    tick_tile 1011 4226 (by decide)
      (packed_gain_8192 17859136 17875520 11 1011 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 960 primes in (17875520, 17891904].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell17875520 :
    ThetaTickBand 8 17875520 17891904 17870997281353006439 17887028266373600039 := by
  exact
    tick_tile 960 4227 (by decide)
      (packed_gain_8192 17875520 17891904 11 960 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 995 primes in (17891904, 17908288].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell17891904 :
    ThetaTickBand 8 17891904 17908288 17887028266373600039 17903644625940307974 := by
  exact
    tick_tile 995 4229 (by decide)
      (packed_gain_8192 17891904 17908288 11 995 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 968 primes in (17908288, 17924672].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell17908288 :
    ThetaTickBand 8 17908288 17924672 17903644625940307974 17919810975315052158 := by
  exact
    tick_tile 968 4231 (by decide)
      (packed_gain_8192 17908288 17924672 11 968 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1003 primes in (17924672, 17941056].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell17924672 :
    ThetaTickBand 8 17924672 17941056 17919810975315052158 17936562768969955566 := by
  exact
    tick_tile 1003 4233 (by decide)
      (packed_gain_8192 17924672 17941056 11 1003 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1011 primes in (17941056, 17957440].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell17941056 :
    ThetaTickBand 8 17941056 17957440 17936562768969955566 17953449099780033918 := by
  exact
    tick_tile 1011 4235 (by decide)
      (packed_gain_8192 17941056 17957440 11 1011 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1004 primes in (17957440, 17973824].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell17957440 :
    ThetaTickBand 8 17957440 17973824 17953449099780033918 17970219428777936518 := by
  exact
    tick_tile 1004 4237 (by decide)
      (packed_gain_8192 17957440 17973824 11 1004 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- Join the certified tiles on [17449536, 17973824] at matching entrance ticks.
Each half gives the same coefficient on its closed interval. -/
public theorem window17449536 :
    ThetaTickBand 8 17449536 17973824 17445309407012229416 17970219428777936518 := by
  have hllll := tick_join cell17449536 cell17465920
  have hlllr := tick_join cell17482304 cell17498688
  have hlll := tick_join hllll hlllr
  have hllrl := tick_join cell17515072 cell17531456
  have hllrr := tick_join cell17547840 cell17564224
  have hllr := tick_join hllrl hllrr
  have hll := tick_join hlll hllr
  have hlrll := tick_join cell17580608 cell17596992
  have hlrlr := tick_join cell17613376 cell17629760
  have hlrl := tick_join hlrll hlrlr
  have hlrrl := tick_join cell17646144 cell17662528
  have hlrrr := tick_join cell17678912 cell17695296
  have hlrr := tick_join hlrrl hlrrr
  have hlr := tick_join hlrl hlrr
  have hl := tick_join hll hlr
  have hrlll := tick_join cell17711680 cell17728064
  have hrllr := tick_join cell17744448 cell17760832
  have hrll := tick_join hrlll hrllr
  have hrlrl := tick_join cell17777216 cell17793600
  have hrlrr := tick_join cell17809984 cell17826368
  have hrlr := tick_join hrlrl hrlrr
  have hrl := tick_join hrll hrlr
  have hrrll := tick_join cell17842752 cell17859136
  have hrrlr := tick_join cell17875520 cell17891904
  have hrrl := tick_join hrrll hrrlr
  have hrrrl := tick_join cell17908288 cell17924672
  have hrrrr := tick_join cell17941056 cell17957440
  have hrrr := tick_join hrrrl hrrrr
  have hrr := tick_join hrrl hrrr
  have hr := tick_join hrl hrr
  have h := tick_join hl hr
  exact h

end PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal
