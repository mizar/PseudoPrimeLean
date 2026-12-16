/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal.ThetaTickBand
import all PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal.ThetaPackedBasis8192

/-! # Packed theta tiles from 31539776 to 32588352 -/

namespace PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal

/-- The packed sieve counts 1944 primes in (31539776, 31572544].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell31539776 :
    ThetaTickBand 9 31539776 31572544 31532185569463007206 31565752150963967158 := by
  exact
    tick_tile 1944 5616 (by decide)
      (packed_gain_8192 31539776 31572544 12 1944 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1888 primes in (31572544, 31605312].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell31572544 :
    ThetaTickBand 9 31572544 31605312 31565752150963967158 31598353754387993942 := by
  exact
    tick_tile 1888 5618 (by decide)
      (packed_gain_8192 31572544 31605312 12 1888 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1913 primes in (31605312, 31638080].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell31605312 :
    ThetaTickBand 9 31605312 31638080 31598353754387993942 31631389037141507896 := by
  exact
    tick_tile 1913 5621 (by decide)
      (packed_gain_8192 31605312 31638080 12 1913 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1882 primes in (31638080, 31670848].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell31638080 :
    ThetaTickBand 9 31638080 31670848 31631389037141507896 31663890936157626024 := by
  exact
    tick_tile 1882 5624 (by decide)
      (packed_gain_8192 31638080 31670848 12 1882 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1942 primes in (31670848, 31703616].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell31670848 :
    ThetaTickBand 9 31670848 31703616 31663890936157626024 31697431037727338184 := by
  exact
    tick_tile 1942 5627 (by decide)
      (packed_gain_8192 31670848 31703616 12 1942 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1852 primes in (31703616, 31736384].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell31703616 :
    ThetaTickBand 9 31703616 31736384 31697431037727338184 31729418672723409308 := by
  exact
    tick_tile 1852 5630 (by decide)
      (packed_gain_8192 31703616 31736384 12 1852 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1882 primes in (31736384, 31769152].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell31736384 :
    ThetaTickBand 9 31736384 31769152 31729418672723409308 31761926409997723558 := by
  exact
    tick_tile 1882 5633 (by decide)
      (packed_gain_8192 31736384 31769152 12 1882 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1897 primes in (31769152, 31801920].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell31769152 :
    ThetaTickBand 9 31769152 31801920 31761926409997723558 31794695199363775479 := by
  exact
    tick_tile 1897 5636 (by decide)
      (packed_gain_8192 31769152 31801920 12 1897 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1927 primes in (31801920, 31834688].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell31801920 :
    ThetaTickBand 9 31801920 31834688 31794695199363775479 31827984195255199563 := by
  exact
    tick_tile 1927 5639 (by decide)
      (packed_gain_8192 31801920 31834688 12 1927 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1926 primes in (31834688, 31867456].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell31834688 :
    ThetaTickBand 9 31834688 31867456 31827984195255199563 31861257899334817809 := by
  exact
    tick_tile 1926 5642 (by decide)
      (packed_gain_8192 31834688 31867456 12 1926 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1879 primes in (31867456, 31900224].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell31867456 :
    ThetaTickBand 9 31867456 31900224 31861257899334817809 31893721561078603008 := by
  exact
    tick_tile 1879 5645 (by decide)
      (packed_gain_8192 31867456 31900224 12 1879 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1883 primes in (31900224, 31932992].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell31900224 :
    ThetaTickBand 9 31900224 31932992 31893721561078603008 31926256266063900684 := by
  exact
    tick_tile 1883 5648 (by decide)
      (packed_gain_8192 31900224 31932992 12 1883 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1914 primes in (31932992, 31965760].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell31932992 :
    ThetaTickBand 9 31932992 31965760 31926256266063900684 31959328557489902886 := by
  exact
    tick_tile 1914 5650 (by decide)
      (packed_gain_8192 31932992 31965760 12 1914 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1893 primes in (31965760, 31998528].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell31965760 :
    ThetaTickBand 9 31965760 31998528 31959328557489902886 31992039927812617878 := by
  exact
    tick_tile 1893 5653 (by decide)
      (packed_gain_8192 31965760 31998528 12 1893 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1875 primes in (31998528, 32031296].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell31998528 :
    ThetaTickBand 9 31998528 32031296 31992039927812617878 32024442178674429753 := by
  exact
    tick_tile 1875 5656 (by decide)
      (packed_gain_8192 31998528 32031296 12 1875 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1897 primes in (32031296, 32064064].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell32031296 :
    ThetaTickBand 9 32031296 32064064 32024442178674429753 32057226557567445279 := by
  exact
    tick_tile 1897 5659 (by decide)
      (packed_gain_8192 32031296 32064064 12 1897 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1885 primes in (32064064, 32096832].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell32064064 :
    ThetaTickBand 9 32064064 32096832 32057226557567445279 32089805477132667894 := by
  exact
    tick_tile 1885 5662 (by decide)
      (packed_gain_8192 32064064 32096832 12 1885 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1934 primes in (32096832, 32129600].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell32096832 :
    ThetaTickBand 9 32096832 32129600 32089805477132667894 32123233251204958264 := by
  exact
    tick_tile 1934 5665 (by decide)
      (packed_gain_8192 32096832 32129600 12 1934 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1914 primes in (32129600, 32162368].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell32129600 :
    ThetaTickBand 9 32129600 32162368 32123233251204958264 32156317292912826514 := by
  exact
    tick_tile 1914 5668 (by decide)
      (packed_gain_8192 32129600 32162368 12 1914 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1853 primes in (32162368, 32195136].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell32162368 :
    ThetaTickBand 9 32162368 32195136 32156317292912826514 32188348820842651097 := by
  exact
    tick_tile 1853 5671 (by decide)
      (packed_gain_8192 32162368 32195136 12 1853 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1857 primes in (32195136, 32227904].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell32195136 :
    ThetaTickBand 9 32195136 32227904 32188348820842651097 32220451384935724181 := by
  exact
    tick_tile 1857 5674 (by decide)
      (packed_gain_8192 32195136 32227904 12 1857 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1933 primes in (32227904, 32260672].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell32227904 :
    ThetaTickBand 9 32227904 32260672 32220451384935724181 32253869752085447172 := by
  exact
    tick_tile 1933 5676 (by decide)
      (packed_gain_8192 32227904 32260672 12 1933 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1902 primes in (32260672, 32293440].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell32260672 :
    ThetaTickBand 9 32260672 32293440 32253869752085447172 32286754113361939488 := by
  exact
    tick_tile 1902 5679 (by decide)
      (packed_gain_8192 32260672 32293440 12 1902 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1896 primes in (32293440, 32326208].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell32293440 :
    ThetaTickBand 9 32293440 32326208 32286754113361939488 32319536663157416376 := by
  exact
    tick_tile 1896 5682 (by decide)
      (packed_gain_8192 32293440 32326208 12 1896 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1909 primes in (32326208, 32358976].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell32326208 :
    ThetaTickBand 9 32326208 32358976 32319536663157416376 32352545923686635052 := by
  exact
    tick_tile 1909 5685 (by decide)
      (packed_gain_8192 32326208 32358976 12 1909 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1887 primes in (32358976, 32391744].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell32358976 :
    ThetaTickBand 9 32358976 32391744 32352545923686635052 32385176685246636732 := by
  exact
    tick_tile 1887 5688 (by decide)
      (packed_gain_8192 32358976 32391744 12 1887 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1920 primes in (32391744, 32424512].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell32391744 :
    ThetaTickBand 9 32391744 32424512 32385176685246636732 32418380039045542332 := by
  exact
    tick_tile 1920 5691 (by decide)
      (packed_gain_8192 32391744 32424512 12 1920 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1881 primes in (32424512, 32457280].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell32424512 :
    ThetaTickBand 9 32424512 32457280 32418380039045542332 32450910851269403448 := by
  exact
    tick_tile 1881 5694 (by decide)
      (packed_gain_8192 32424512 32457280 12 1881 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1911 primes in (32457280, 32490048].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell32457280 :
    ThetaTickBand 9 32457280 32490048 32450910851269403448 32483962426094699475 := by
  exact
    tick_tile 1911 5697 (by decide)
      (packed_gain_8192 32457280 32490048 12 1911 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1895 primes in (32490048, 32522816].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell32490048 :
    ThetaTickBand 9 32490048 32522816 32483962426094699475 32516739185695468815 := by
  exact
    tick_tile 1895 5700 (by decide)
      (packed_gain_8192 32490048 32522816 12 1895 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1899 primes in (32522816, 32555584].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell32522816 :
    ThetaTickBand 9 32522816 32555584 32516739185695468815 32549587047863248125 := by
  exact
    tick_tile 1899 5702 (by decide)
      (packed_gain_8192 32522816 32555584 12 1899 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1914 primes in (32555584, 32588352].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell32555584 :
    ThetaTickBand 9 32555584 32588352 32549587047863248125 32582696299273801311 := by
  exact
    tick_tile 1914 5705 (by decide)
      (packed_gain_8192 32555584 32588352 12 1914 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- Join the certified tiles on [31539776, 32588352] at matching entrance ticks.
Each half gives the same coefficient on its closed interval. -/
public theorem window31539776 :
    ThetaTickBand 9 31539776 32588352 31532185569463007206 32582696299273801311 := by
  have hllll := tick_join cell31539776 cell31572544
  have hlllr := tick_join cell31605312 cell31638080
  have hlll := tick_join hllll hlllr
  have hllrl := tick_join cell31670848 cell31703616
  have hllrr := tick_join cell31736384 cell31769152
  have hllr := tick_join hllrl hllrr
  have hll := tick_join hlll hllr
  have hlrll := tick_join cell31801920 cell31834688
  have hlrlr := tick_join cell31867456 cell31900224
  have hlrl := tick_join hlrll hlrlr
  have hlrrl := tick_join cell31932992 cell31965760
  have hlrrr := tick_join cell31998528 cell32031296
  have hlrr := tick_join hlrrl hlrrr
  have hlr := tick_join hlrl hlrr
  have hl := tick_join hll hlr
  have hrlll := tick_join cell32064064 cell32096832
  have hrllr := tick_join cell32129600 cell32162368
  have hrll := tick_join hrlll hrllr
  have hrlrl := tick_join cell32195136 cell32227904
  have hrlrr := tick_join cell32260672 cell32293440
  have hrlr := tick_join hrlrl hrlrr
  have hrl := tick_join hrll hrlr
  have hrrll := tick_join cell32326208 cell32358976
  have hrrlr := tick_join cell32391744 cell32424512
  have hrrl := tick_join hrrll hrrlr
  have hrrrl := tick_join cell32457280 cell32490048
  have hrrrr := tick_join cell32522816 cell32555584
  have hrrr := tick_join hrrrl hrrrr
  have hrr := tick_join hrrl hrrr
  have hr := tick_join hrl hrr
  have h := tick_join hl hr
  exact h

end PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal
