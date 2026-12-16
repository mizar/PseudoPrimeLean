/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal.ThetaTickBand
import all PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal.ThetaPackedBasis8192

/-! # Packed theta tiles from 21054016 to 22102592 -/

namespace PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal

/-- The packed sieve counts 1932 primes in (21054016, 21086784].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell21054016 :
    ThetaTickBand 9 21054016 21086784 21048495988110095097 21081074534910357777 := by
  exact
    tick_tile 1932 4588 (by decide)
      (packed_gain_8192 21054016 21086784 12 1932 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1935 primes in (21086784, 21119552].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell21086784 :
    ThetaTickBand 9 21086784 21119552 21081074534910357777 21113706678698306637 := by
  exact
    tick_tile 1935 4592 (by decide)
      (packed_gain_8192 21086784 21119552 12 1935 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1940 primes in (21119552, 21152320].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell21119552 :
    ThetaTickBand 9 21119552 21152320 21113706678698306637 21146426155492667737 := by
  exact
    tick_tile 1940 4595 (by decide)
      (packed_gain_8192 21119552 21152320 12 1940 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1911 primes in (21152320, 21185088].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell21152320 :
    ThetaTickBand 9 21152320 21185088 21146426155492667737 21178659489233935396 := by
  exact
    tick_tile 1911 4599 (by decide)
      (packed_gain_8192 21152320 21185088 12 1911 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1938 primes in (21185088, 21217856].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell21185088 :
    ThetaTickBand 9 21185088 21217856 21178659489233935396 21211351238646683404 := by
  exact
    tick_tile 1938 4602 (by decide)
      (packed_gain_8192 21185088 21217856 12 1938 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1913 primes in (21217856, 21250624].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell21217856 :
    ThetaTickBand 9 21217856 21250624 21211351238646683404 21243624224153300545 := by
  exact
    tick_tile 1913 4606 (by decide)
      (packed_gain_8192 21217856 21250624 12 1913 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 2002 primes in (21250624, 21283392].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell21250624 :
    ThetaTickBand 9 21250624 21283392 21243624224153300545 21277401760024561727 := by
  exact
    tick_tile 2002 4609 (by decide)
      (packed_gain_8192 21250624 21283392 12 2002 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1946 primes in (21283392, 21316160].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell21283392 :
    ThetaTickBand 9 21283392 21316160 21277401760024561727 21310237467500304647 := by
  exact
    tick_tile 1946 4613 (by decide)
      (packed_gain_8192 21283392 21316160 12 1946 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1931 primes in (21316160, 21348928].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell21316160 :
    ThetaTickBand 9 21316160 21348928 21310237467500304647 21342823043389262749 := by
  exact
    tick_tile 1931 4616 (by decide)
      (packed_gain_8192 21316160 21348928 12 1931 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1933 primes in (21348928, 21381696].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell21348928 :
    ThetaTickBand 9 21348928 21381696 21342823043389262749 21375445337545278663 := by
  exact
    tick_tile 1933 4620 (by decide)
      (packed_gain_8192 21348928 21381696 12 1933 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1952 primes in (21381696, 21414464].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell21381696 :
    ThetaTickBand 9 21381696 21414464 21375445337545278663 21408391278123228999 := by
  exact
    tick_tile 1952 4624 (by decide)
      (packed_gain_8192 21381696 21414464 12 1952 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1934 primes in (21414464, 21447232].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell21414464 :
    ThetaTickBand 9 21414464 21447232 21408391278123228999 21441036374331424713 := by
  exact
    tick_tile 1934 4627 (by decide)
      (packed_gain_8192 21414464 21447232 12 1934 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1987 primes in (21447232, 21480000].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell21447232 :
    ThetaTickBand 9 21447232 21480000 21441036374331424713 21474579124651334829 := by
  exact
    tick_tile 1987 4631 (by decide)
      (packed_gain_8192 21447232 21480000 12 1987 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1910 primes in (21480000, 21512768].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell21480000 :
    ThetaTickBand 9 21480000 21512768 21474579124651334829 21506824944438957519 := by
  exact
    tick_tile 1910 4634 (by decide)
      (packed_gain_8192 21480000 21512768 12 1910 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1922 primes in (21512768, 21545536].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell21512768 :
    ThetaTickBand 9 21512768 21545536 21506824944438957519 21539276294533362939 := by
  exact
    tick_tile 1922 4638 (by decide)
      (packed_gain_8192 21512768 21545536 12 1922 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1936 primes in (21545536, 21578304].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell21545536 :
    ThetaTickBand 9 21545536 21578304 21539276294533362939 21571966969469869515 := by
  exact
    tick_tile 1936 4641 (by decide)
      (packed_gain_8192 21545536 21578304 12 1936 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1978 primes in (21578304, 21611072].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell21578304 :
    ThetaTickBand 9 21578304 21611072 21571966969469869515 21605369848903180183 := by
  exact
    tick_tile 1978 4645 (by decide)
      (packed_gain_8192 21578304 21611072 12 1978 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1914 primes in (21611072, 21643840].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell21611072 :
    ThetaTickBand 9 21611072 21643840 21605369848903180183 21637694851868279467 := by
  exact
    tick_tile 1914 4648 (by decide)
      (packed_gain_8192 21611072 21643840 12 1914 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1941 primes in (21643840, 21676608].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell21643840 :
    ThetaTickBand 9 21643840 21676608 21637694851868279467 21670478790893474107 := by
  exact
    tick_tile 1941 4652 (by decide)
      (packed_gain_8192 21643840 21676608 12 1941 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1961 primes in (21676608, 21709376].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell21676608 :
    ThetaTickBand 9 21676608 21709376 21670478790893474107 21703603501010053395 := by
  exact
    tick_tile 1961 4655 (by decide)
      (packed_gain_8192 21676608 21709376 12 1961 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1958 primes in (21709376, 21742144].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell21709376 :
    ThetaTickBand 9 21709376 21742144 21703603501010053395 21736680493270950133 := by
  exact
    tick_tile 1958 4659 (by decide)
      (packed_gain_8192 21709376 21742144 12 1958 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1922 primes in (21742144, 21774912].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell21742144 :
    ThetaTickBand 9 21742144 21774912 21736680493270950133 21769152226906365189 := by
  exact
    tick_tile 1922 4662 (by decide)
      (packed_gain_8192 21742144 21774912 12 1922 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1939 primes in (21774912, 21807680].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell21774912 :
    ThetaTickBand 9 21774912 21807680 21769152226906365189 21801914091172485269 := by
  exact
    tick_tile 1939 4666 (by decide)
      (packed_gain_8192 21774912 21807680 12 1939 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1956 primes in (21807680, 21840448].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell21807680 :
    ThetaTickBand 9 21807680 21840448 21801914091172485269 21834966132719839325 := by
  exact
    tick_tile 1956 4669 (by decide)
      (packed_gain_8192 21807680 21840448 12 1956 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1947 primes in (21840448, 21873216].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell21840448 :
    ThetaTickBand 9 21840448 21873216 21834966132719839325 21867869016985981127 := by
  exact
    tick_tile 1947 4673 (by decide)
      (packed_gain_8192 21840448 21873216 12 1947 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1938 primes in (21873216, 21905984].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell21873216 :
    ThetaTickBand 9 21873216 21905984 21867869016985981127 21900622712447442785 := by
  exact
    tick_tile 1938 4676 (by decide)
      (packed_gain_8192 21873216 21905984 12 1938 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1985 primes in (21905984, 21938752].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell21905984 :
    ThetaTickBand 9 21905984 21938752 21900622712447442785 21934173714658000535 := by
  exact
    tick_tile 1985 4680 (by decide)
      (packed_gain_8192 21905984 21938752 12 1985 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1941 primes in (21938752, 21971520].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell21938752 :
    ThetaTickBand 9 21938752 21971520 21934173714658000535 21966983917198047548 := by
  exact
    tick_tile 1941 4683 (by decide)
      (packed_gain_8192 21938752 21971520 12 1941 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1931 primes in (21971520, 22004288].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell21971520 :
    ThetaTickBand 9 21971520 22004288 21966983917198047548 21999627962813533849 := by
  exact
    tick_tile 1931 4687 (by decide)
      (packed_gain_8192 21971520 22004288 12 1931 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1966 primes in (22004288, 22037056].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell22004288 :
    ThetaTickBand 9 22004288 22037056 21999627962813533849 22032866620664649627 := by
  exact
    tick_tile 1966 4690 (by decide)
      (packed_gain_8192 22004288 22037056 12 1966 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1927 primes in (22037056, 22069824].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell22037056 :
    ThetaTickBand 9 22037056 22069824 22032866620664649627 22065448791355393818 := by
  exact
    tick_tile 1927 4694 (by decide)
      (packed_gain_8192 22037056 22069824 12 1927 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1891 primes in (22069824, 22102592].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell22069824 :
    ThetaTickBand 9 22069824 22102592 22065448791355393818 22097425075278662447 := by
  exact
    tick_tile 1891 4697 (by decide)
      (packed_gain_8192 22069824 22102592 12 1891 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- Join the certified tiles on [21054016, 22102592] at matching entrance ticks.
Each half gives the same coefficient on its closed interval. -/
public theorem window21054016 :
    ThetaTickBand 9 21054016 22102592 21048495988110095097 22097425075278662447 := by
  have hllll := tick_join cell21054016 cell21086784
  have hlllr := tick_join cell21119552 cell21152320
  have hlll := tick_join hllll hlllr
  have hllrl := tick_join cell21185088 cell21217856
  have hllrr := tick_join cell21250624 cell21283392
  have hllr := tick_join hllrl hllrr
  have hll := tick_join hlll hllr
  have hlrll := tick_join cell21316160 cell21348928
  have hlrlr := tick_join cell21381696 cell21414464
  have hlrl := tick_join hlrll hlrlr
  have hlrrl := tick_join cell21447232 cell21480000
  have hlrrr := tick_join cell21512768 cell21545536
  have hlrr := tick_join hlrrl hlrrr
  have hlr := tick_join hlrl hlrr
  have hl := tick_join hll hlr
  have hrlll := tick_join cell21578304 cell21611072
  have hrllr := tick_join cell21643840 cell21676608
  have hrll := tick_join hrlll hrllr
  have hrlrl := tick_join cell21709376 cell21742144
  have hrlrr := tick_join cell21774912 cell21807680
  have hrlr := tick_join hrlrl hrlrr
  have hrl := tick_join hrll hrlr
  have hrrll := tick_join cell21840448 cell21873216
  have hrrlr := tick_join cell21905984 cell21938752
  have hrrl := tick_join hrrll hrrlr
  have hrrrl := tick_join cell21971520 cell22004288
  have hrrrr := tick_join cell22037056 cell22069824
  have hrrr := tick_join hrrrl hrrrr
  have hrr := tick_join hrrl hrrr
  have hr := tick_join hrl hrr
  have h := tick_join hl hr
  exact h

end PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal
