/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal.ThetaTickBand
import all PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal.ThetaPackedBasis8192

/-! # Packed theta tiles from 42025536 to 42488128 -/

namespace PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal

/-- The packed sieve counts 1845 primes in (42025536, 42058304].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell42025536 :
    ThetaTickBand 9 42025536 42058304 42016507444713410679 42048894183552993909 := by
  exact
    tick_tile 1845 6482 (by decide)
      (packed_gain_8192 42025536 42058304 12 1845 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1865 primes in (42058304, 42091072].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell42058304 :
    ThetaTickBand 9 42058304 42091072 42048894183552993909 42081633451748678659 := by
  exact
    tick_tile 1865 6485 (by decide)
      (packed_gain_8192 42058304 42091072 12 1865 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1855 primes in (42091072, 42123840].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell42091072 :
    ThetaTickBand 9 42091072 42123840 42081633451748678659 42114198618940431484 := by
  exact
    tick_tile 1855 6487 (by decide)
      (packed_gain_8192 42091072 42123840 12 1855 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1910 primes in (42123840, 42156608].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell42123840 :
    ThetaTickBand 9 42123840 42156608 42114198618940431484 42147730816511059964 := by
  exact
    tick_tile 1910 6490 (by decide)
      (packed_gain_8192 42123840 42156608 12 1910 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1869 primes in (42156608, 42189376].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell42156608 :
    ThetaTickBand 9 42156608 42189376 42147730816511059964 42180544666273720574 := by
  exact
    tick_tile 1869 6492 (by decide)
      (packed_gain_8192 42156608 42189376 12 1869 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1875 primes in (42189376, 42222144].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell42189376 :
    ThetaTickBand 9 42189376 42222144 42180544666273720574 42213465314260908074 := by
  exact
    tick_tile 1875 6495 (by decide)
      (packed_gain_8192 42189376 42222144 12 1875 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1894 primes in (42222144, 42254912].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell42222144 :
    ThetaTickBand 9 42222144 42254912 42213465314260908074 42246721028566832420 := by
  exact
    tick_tile 1894 6497 (by decide)
      (packed_gain_8192 42222144 42254912 12 1894 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1870 primes in (42254912, 42287680].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell42254912 :
    ThetaTickBand 9 42254912 42287680 42246721028566832420 42279556790591185840 := by
  exact
    tick_tile 1870 6500 (by decide)
      (packed_gain_8192 42254912 42287680 12 1870 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1921 primes in (42287680, 42320448].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell42287680 :
    ThetaTickBand 9 42287680 42320448 42279556790591185840 42313289562433808902 := by
  exact
    tick_tile 1921 6502 (by decide)
      (packed_gain_8192 42287680 42320448 12 1921 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1840 primes in (42320448, 42353216].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell42320448 :
    ThetaTickBand 9 42320448 42353216 42313289562433808902 42345601398903824742 := by
  exact
    tick_tile 1840 6505 (by decide)
      (packed_gain_8192 42320448 42353216 12 1840 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1891 primes in (42353216, 42385984].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell42353216 :
    ThetaTickBand 9 42353216 42385984 42345601398903824742 42378810298662405440 := by
  exact
    tick_tile 1891 6507 (by decide)
      (packed_gain_8192 42353216 42385984 12 1891 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1828 primes in (42385984, 42418752].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell42385984 :
    ThetaTickBand 9 42385984 42418752 42378810298662405440 42410914234081847052 := by
  exact
    tick_tile 1828 6510 (by decide)
      (packed_gain_8192 42385984 42418752 12 1828 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1865 primes in (42418752, 42451520].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell42418752 :
    ThetaTickBand 9 42418752 42451520 42410914234081847052 42443669416708918772 := by
  exact
    tick_tile 1865 6512 (by decide)
      (packed_gain_8192 42418752 42451520 12 1865 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1888 primes in (42451520, 42484288].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell42451520 :
    ThetaTickBand 9 42451520 42484288 42443669416708918772 42476830008344478260 := by
  exact
    tick_tile 1888 6515 (by decide)
      (packed_gain_8192 42451520 42484288 12 1888 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 116 primes in (42484288, 42486336].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell42484288 :
    ThetaTickBand 9 42484288 42486336 42476830008344478260 42478867507067267012 := by
  exact
    tick_tile 116 6517 (by decide)
      (packed_gain_8192 42484288 42486336 8 116 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 66 primes in (42486336, 42487360].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell42486336 :
    ThetaTickBand 9 42486336 42487360 42478867507067267012 42480026776762948406 := by
  exact
    tick_tile 66 6518 (by decide)
      (packed_gain_8192 42486336 42487360 7 66 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 21 primes in (42487360, 42487872].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell42487360 :
    ThetaTickBand 9 42487360 42487872 42480026776762948406 42480395635808531420 := by
  exact
    tick_tile 21 6518 (by decide)
      (packed_gain_8192 42487360 42487872 6 21 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 15 primes in (42487872, 42488128].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell42487872 :
    ThetaTickBand 9 42487872 42488128 42480395635808531420 42480659106736104515 := by
  exact
    tick_tile 15 6518 (by decide)
      (packed_gain_8192 42487872 42488128 5 15 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- Join the certified tiles on [42025536, 42488128] at matching entrance ticks.
Each half gives the same coefficient on its closed interval. -/
public theorem window42025536 :
    ThetaTickBand 9 42025536 42488128 42016507444713410679 42480659106736104515 := by
  have hlll := tick_join cell42025536 cell42058304
  have hllr := tick_join cell42091072 cell42123840
  have hll := tick_join hlll hllr
  have hlrl := tick_join cell42156608 cell42189376
  have hlrrr := tick_join cell42254912 cell42287680
  have hlrr := tick_join cell42222144 hlrrr
  have hlr := tick_join hlrl hlrr
  have hl := tick_join hll hlr
  have hrll := tick_join cell42320448 cell42353216
  have hrlr := tick_join cell42385984 cell42418752
  have hrl := tick_join hrll hrlr
  have hrrl := tick_join cell42451520 cell42484288
  have hrrrr := tick_join cell42487360 cell42487872
  have hrrr := tick_join cell42486336 hrrrr
  have hrr := tick_join hrrl hrrr
  have hr := tick_join hrl hrr
  have h := tick_join hl hr
  exact h

end PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal
