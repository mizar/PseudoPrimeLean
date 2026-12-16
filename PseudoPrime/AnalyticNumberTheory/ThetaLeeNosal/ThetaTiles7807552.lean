/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal.ThetaTickBand
import all PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal.ThetaPackedBasis4096

/-! # Packed theta tiles from 7807552 to 8012352 -/

namespace PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal

/-- The packed sieve counts 527 primes in (7807552, 7815744].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell7807552 :
    ThetaTickBand 7 7807552 7815744 7803846919108623690 7812210726222856439 := by
  exact
    tick_tile 527 2794 (by decide)
      (packed_gain_4096 7807552 7815744 10 527 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 516 primes in (7815744, 7823936].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell7815744 :
    ThetaTickBand 7 7815744 7823936 7812210726222856439 7820400497786618843 := by
  exact
    tick_tile 516 2795 (by decide)
      (packed_gain_4096 7815744 7823936 10 516 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 500 primes in (7823936, 7832128].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell7823936 :
    ThetaTickBand 7 7823936 7832128 7820400497786618843 7828336846675512343 := by
  exact
    tick_tile 500 2797 (by decide)
      (packed_gain_4096 7823936 7832128 10 500 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 526 primes in (7832128, 7840320].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell7832128 :
    ThetaTickBand 7 7832128 7840320 7828336846675512343 7836686436080550435 := by
  exact
    tick_tile 526 2798 (by decide)
      (packed_gain_4096 7832128 7840320 10 526 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 545 primes in (7840320, 7848512].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell7840320 :
    ThetaTickBand 7 7840320 7848512 7836686436080550435 7845338196266564010 := by
  exact
    tick_tile 545 2800 (by decide)
      (packed_gain_4096 7840320 7848512 10 545 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1031 primes in (7848512, 7864896].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell7848512 :
    ThetaTickBand 7 7848512 7864896 7845338196266564010 7861706180528835994 := by
  exact
    tick_tile 1031 2801 (by decide)
      (packed_gain_4096 7848512 7864896 11 1031 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1043 primes in (7864896, 7881280].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell7864896 :
    ThetaTickBand 7 7864896 7881280 7861706180528835994 7878266850954523669 := by
  exact
    tick_tile 1043 2804 (by decide)
      (packed_gain_4096 7864896 7881280 11 1043 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1031 primes in (7881280, 7897664].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell7881280 :
    ThetaTickBand 7 7881280 7897664 7878266850954523669 7894639131863691430 := by
  exact
    tick_tile 1031 2807 (by decide)
      (packed_gain_4096 7881280 7897664 11 1031 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1026 primes in (7897664, 7914048].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell7897664 :
    ThetaTickBand 7 7897664 7914048 7894639131863691430 7910934143432207590 := by
  exact
    tick_tile 1026 2810 (by decide)
      (packed_gain_4096 7897664 7914048 11 1026 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1030 primes in (7914048, 7930432].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell7914048 :
    ThetaTickBand 7 7914048 7930432 7910934143432207590 7927294817810884920 := by
  exact
    tick_tile 1030 2813 (by decide)
      (packed_gain_4096 7914048 7930432 11 1030 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1041 primes in (7930432, 7946816].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell7930432 :
    ThetaTickBand 7 7930432 7946816 7927294817810884920 7943832370615620264 := by
  exact
    tick_tile 1041 2816 (by decide)
      (packed_gain_4096 7930432 7946816 11 1041 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1012 primes in (7946816, 7963200].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell7946816 :
    ThetaTickBand 7 7946816 7963200 7943832370615620264 7959911311515358024 := by
  exact
    tick_tile 1012 2819 (by decide)
      (packed_gain_4096 7946816 7963200 11 1012 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1039 primes in (7963200, 7979584].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell7963200 :
    ThetaTickBand 7 7963200 7979584 7959911311515358024 7976421375638452207 := by
  exact
    tick_tile 1039 2821 (by decide)
      (packed_gain_4096 7963200 7979584 11 1039 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1026 primes in (7979584, 7995968].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell7979584 :
    ThetaTickBand 7 7979584 7995968 7976421375638452207 7992726973728879769 := by
  exact
    tick_tile 1026 2824 (by decide)
      (packed_gain_4096 7979584 7995968 11 1026 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1019 primes in (7995968, 8012352].
Replay the logarithm tick and the integer coverage tests for coefficient 7. -/
private theorem cell7995968 :
    ThetaTickBand 7 7995968 8012352 7992726973728879769 8008923416212929618 := by
  exact
    tick_tile 1019 2827 (by decide)
      (packed_gain_4096 7995968 8012352 11 1019 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- Join the certified tiles on [7807552, 8012352] at matching entrance ticks.
Each half gives the same coefficient on its closed interval. -/
public theorem window7807552 :
    ThetaTickBand 7 7807552 8012352 7803846919108623690 8008923416212929618 := by
  have hllr := tick_join cell7815744 cell7823936
  have hll := tick_join cell7807552 hllr
  have hlrl := tick_join cell7832128 cell7840320
  have hlrr := tick_join cell7848512 cell7864896
  have hlr := tick_join hlrl hlrr
  have hl := tick_join hll hlr
  have hrll := tick_join cell7881280 cell7897664
  have hrlr := tick_join cell7914048 cell7930432
  have hrl := tick_join hrll hrlr
  have hrrl := tick_join cell7946816 cell7963200
  have hrrr := tick_join cell7979584 cell7995968
  have hrr := tick_join hrrl hrrr
  have hr := tick_join hrl hrr
  have h := tick_join hl hr
  exact h

end PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal
