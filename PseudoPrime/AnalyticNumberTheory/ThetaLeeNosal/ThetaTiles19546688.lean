/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal.ThetaTickBand
import all PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal.ThetaPackedBasis8192

/-! # Packed theta tiles from 19546688 to 20005440 -/

namespace PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal

/-- The packed sieve counts 942 primes in (19546688, 19563072].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell19546688 :
    ThetaTickBand 8 19546688 19563072 19541175494941787668 19556990088869043292 := by
  exact
    tick_tile 942 4421 (by decide)
      (packed_gain_8192 19546688 19563072 11 942 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 957 primes in (19563072, 19579456].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell19563072 :
    ThetaTickBand 8 19563072 19579456 19556990088869043292 19573057309308059698 := by
  exact
    tick_tile 957 4423 (by decide)
      (packed_gain_8192 19563072 19579456 11 957 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 975 primes in (19579456, 19595840].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell19579456 :
    ThetaTickBand 8 19579456 19595840 19573057309308059698 19589427550672683598 := by
  exact
    tick_tile 975 4424 (by decide)
      (packed_gain_8192 19579456 19595840 11 975 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 986 primes in (19595840, 19612224].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell19595840 :
    ThetaTickBand 8 19595840 19612224 19589427550672683598 19605983306596863258 := by
  exact
    tick_tile 986 4426 (by decide)
      (packed_gain_8192 19595840 19612224 11 986 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1002 primes in (19612224, 19628608].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell19612224 :
    ThetaTickBand 8 19612224 19628608 19605983306596863258 19622808553085263410 := by
  exact
    tick_tile 1002 4428 (by decide)
      (packed_gain_8192 19612224 19628608 11 1002 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 951 primes in (19628608, 19644992].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell19628608 :
    ThetaTickBand 8 19628608 19644992 19622808553085263410 19638778218779791812 := by
  exact
    tick_tile 951 4430 (by decide)
      (packed_gain_8192 19628608 19644992 11 951 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 970 primes in (19644992, 19661376].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell19644992 :
    ThetaTickBand 8 19644992 19661376 19638778218779791812 19655067751137552172 := by
  exact
    tick_tile 970 4432 (by decide)
      (packed_gain_8192 19644992 19661376 11 970 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 970 primes in (19661376, 19677760].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell19661376 :
    ThetaTickBand 8 19661376 19677760 19655067751137552172 19671358092002675182 := by
  exact
    tick_tile 970 4434 (by decide)
      (packed_gain_8192 19661376 19677760 11 970 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 974 primes in (19677760, 19694144].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell19677760 :
    ThetaTickBand 8 19677760 19694144 19671358092002675182 19687716420677780968 := by
  exact
    tick_tile 974 4435 (by decide)
      (packed_gain_8192 19677760 19694144 11 974 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1010 primes in (19694144, 19710528].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell19694144 :
    ThetaTickBand 8 19694144 19710528 19687716420677780968 19704680209710844018 := by
  exact
    tick_tile 1010 4437 (by decide)
      (packed_gain_8192 19694144 19710528 11 1010 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 959 primes in (19710528, 19726912].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell19710528 :
    ThetaTickBand 8 19710528 19726912 19704680209710844018 19720788208663335247 := by
  exact
    tick_tile 959 4439 (by decide)
      (packed_gain_8192 19710528 19726912 11 959 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 975 primes in (19726912, 19743296].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell19726912 :
    ThetaTickBand 8 19726912 19743296 19720788208663335247 19737165764102303347 := by
  exact
    tick_tile 975 4441 (by decide)
      (packed_gain_8192 19726912 19743296 11 975 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 981 primes in (19743296, 19759680].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell19743296 :
    ThetaTickBand 8 19743296 19759680 19737165764102303347 19753644918674890069 := by
  exact
    tick_tile 981 4443 (by decide)
      (packed_gain_8192 19743296 19759680 11 981 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 991 primes in (19759680, 19776064].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell19759680 :
    ThetaTickBand 8 19759680 19776064 19753644918674890069 19770292878244127066 := by
  exact
    tick_tile 991 4445 (by decide)
      (packed_gain_8192 19759680 19776064 11 991 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 985 primes in (19776064, 19792448].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell19776064 :
    ThetaTickBand 8 19776064 19792448 19770292878244127066 19786840858993319571 := by
  exact
    tick_tile 985 4447 (by decide)
      (packed_gain_8192 19776064 19792448 11 985 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 994 primes in (19792448, 19808832].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell19792448 :
    ThetaTickBand 8 19792448 19808832 19786840858993319571 19803540862405806217 := by
  exact
    tick_tile 994 4448 (by decide)
      (packed_gain_8192 19792448 19808832 11 994 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 977 primes in (19808832, 19825216].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell19808832 :
    ThetaTickBand 8 19808832 19825216 19803540862405806217 19819956060147391105 := by
  exact
    tick_tile 977 4450 (by decide)
      (packed_gain_8192 19808832 19825216 11 977 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 942 primes in (19825216, 19841600].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell19825216 :
    ThetaTickBand 8 19825216 19841600 19819956060147391105 19835783979100903885 := by
  exact
    tick_tile 942 4452 (by decide)
      (packed_gain_8192 19825216 19841600 11 942 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1004 primes in (19841600, 19857984].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell19841600 :
    ThetaTickBand 8 19841600 19857984 19835783979100903885 19852654479650599265 := by
  exact
    tick_tile 1004 4454 (by decide)
      (packed_gain_8192 19841600 19857984 11 1004 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 966 primes in (19857984, 19874368].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell19857984 :
    ThetaTickBand 8 19857984 19874368 19852654479650599265 19868887252183365425 := by
  exact
    tick_tile 966 4456 (by decide)
      (packed_gain_8192 19857984 19874368 11 966 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 992 primes in (19874368, 19890752].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell19874368 :
    ThetaTickBand 8 19874368 19890752 19868887252183365425 19885557749282714737 := by
  exact
    tick_tile 992 4458 (by decide)
      (packed_gain_8192 19874368 19890752 11 992 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 945 primes in (19890752, 19907136].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell19890752 :
    ThetaTickBand 8 19890752 19907136 19885557749282714737 19901439192594291832 := by
  exact
    tick_tile 945 4459 (by decide)
      (packed_gain_8192 19890752 19907136 11 945 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 996 primes in (19907136, 19923520].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell19907136 :
    ThetaTickBand 8 19907136 19923520 19901439192594291832 19918178549193285964 := by
  exact
    tick_tile 996 4461 (by decide)
      (packed_gain_8192 19907136 19923520 11 996 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 989 primes in (19923520, 19939904].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell19923520 :
    ThetaTickBand 8 19923520 19939904 19918178549193285964 19934801079168084521 := by
  exact
    tick_tile 989 4463 (by decide)
      (packed_gain_8192 19923520 19939904 11 989 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 971 primes in (19939904, 19956288].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell19939904 :
    ThetaTickBand 8 19939904 19956288 19934801079168084521 19951121873904171915 := by
  exact
    tick_tile 971 4465 (by decide)
      (packed_gain_8192 19939904 19956288 11 971 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 960 primes in (19956288, 19972672].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell19956288 :
    ThetaTickBand 8 19956288 19972672 19951121873904171915 19967258566548674955 := by
  exact
    tick_tile 960 4467 (by decide)
      (packed_gain_8192 19956288 19972672 11 960 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 988 primes in (19972672, 19989056].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell19972672 :
    ThetaTickBand 8 19972672 19989056 19967258566548674955 19983866723534716615 := by
  exact
    tick_tile 988 4469 (by decide)
      (packed_gain_8192 19972672 19989056 11 988 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 983 primes in (19989056, 20005440].
Replay the logarithm tick and the integer coverage tests for coefficient 8. -/
private theorem cell19989056 :
    ThetaTickBand 8 19989056 20005440 19983866723534716615 20000391637181309823 := by
  exact
    tick_tile 983 4470 (by decide)
      (packed_gain_8192 19989056 20005440 11 983 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- Join the certified tiles on [19546688, 20005440] at matching entrance ticks.
Each half gives the same coefficient on its closed interval. -/
public theorem window19546688 :
    ThetaTickBand 8 19546688 20005440 19541175494941787668 20000391637181309823 := by
  have hlllr := tick_join cell19563072 cell19579456
  have hlll := tick_join cell19546688 hlllr
  have hllrl := tick_join cell19595840 cell19612224
  have hllrr := tick_join cell19628608 cell19644992
  have hllr := tick_join hllrl hllrr
  have hll := tick_join hlll hllr
  have hlrlr := tick_join cell19677760 cell19694144
  have hlrl := tick_join cell19661376 hlrlr
  have hlrrl := tick_join cell19710528 cell19726912
  have hlrrr := tick_join cell19743296 cell19759680
  have hlrr := tick_join hlrrl hlrrr
  have hlr := tick_join hlrl hlrr
  have hl := tick_join hll hlr
  have hrllr := tick_join cell19792448 cell19808832
  have hrll := tick_join cell19776064 hrllr
  have hrlrl := tick_join cell19825216 cell19841600
  have hrlrr := tick_join cell19857984 cell19874368
  have hrlr := tick_join hrlrl hrlrr
  have hrl := tick_join hrll hrlr
  have hrrlr := tick_join cell19907136 cell19923520
  have hrrl := tick_join cell19890752 hrrlr
  have hrrrl := tick_join cell19939904 cell19956288
  have hrrrr := tick_join cell19972672 cell19989056
  have hrrr := tick_join hrrrl hrrrr
  have hrr := tick_join hrrl hrrr
  have hr := tick_join hrl hrr
  have h := tick_join hl hr
  exact h

end PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal
