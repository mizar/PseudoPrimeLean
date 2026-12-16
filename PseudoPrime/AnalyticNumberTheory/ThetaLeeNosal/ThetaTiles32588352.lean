/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal.ThetaTickBand
import all PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal.ThetaPackedBasis8192

/-! # Packed theta tiles from 32588352 to 33636928 -/

namespace PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal

/-- The packed sieve counts 1899 primes in (32588352, 32621120].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell32588352 :
    ThetaTickBand 9 32588352 32621120 32582696299273801311 32615547984213511497 := by
  exact
    tick_tile 1899 5708 (by decide)
      (packed_gain_8192 32588352 32621120 12 1899 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1861 primes in (32621120, 32653888].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell32621120 :
    ThetaTickBand 9 32621120 32653888 32615547984213511497 32647744159766529943 := by
  exact
    tick_tile 1861 5711 (by decide)
      (packed_gain_8192 32621120 32653888 12 1861 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1904 primes in (32653888, 32686656].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell32653888 :
    ThetaTickBand 9 32653888 32686656 32647744159766529943 32680686167131445095 := by
  exact
    tick_tile 1904 5714 (by decide)
      (packed_gain_8192 32653888 32686656 12 1904 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1907 primes in (32686656, 32719424].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell32686656 :
    ThetaTickBand 9 32686656 32719424 32680686167131445095 32713681991575286817 := by
  exact
    tick_tile 1907 5717 (by decide)
      (packed_gain_8192 32686656 32719424 12 1907 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1902 primes in (32719424, 32752192].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell32719424 :
    ThetaTickBand 9 32719424 32752192 32713681991575286817 32746593209339946387 := by
  exact
    tick_tile 1902 5720 (by decide)
      (packed_gain_8192 32719424 32752192 12 1902 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1872 primes in (32752192, 32784960].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell32752192 :
    ThetaTickBand 9 32752192 32784960 32746593209339946387 32778987196470586275 := by
  exact
    tick_tile 1872 5722 (by decide)
      (packed_gain_8192 32752192 32784960 12 1872 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1889 primes in (32784960, 32817728].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell32784960 :
    ThetaTickBand 9 32784960 32817728 32778987196470586275 32811677248609812045 := by
  exact
    tick_tile 1889 5725 (by decide)
      (packed_gain_8192 32784960 32817728 12 1889 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1858 primes in (32817728, 32850496].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell32817728 :
    ThetaTickBand 9 32817728 32850496 32811677248609812045 32843832686820043191 := by
  exact
    tick_tile 1858 5728 (by decide)
      (packed_gain_8192 32817728 32850496 12 1858 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1899 primes in (32850496, 32883264].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell32850496 :
    ThetaTickBand 9 32850496 32883264 32843832686820043191 32876699585657380641 := by
  exact
    tick_tile 1899 5731 (by decide)
      (packed_gain_8192 32850496 32883264 12 1899 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1879 primes in (32883264, 32916032].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell32883264 :
    ThetaTickBand 9 32883264 32916032 32876699585657380641 32909222208070512413 := by
  exact
    tick_tile 1879 5734 (by decide)
      (packed_gain_8192 32883264 32916032 12 1879 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1940 primes in (32916032, 32948800].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell32916032 :
    ThetaTickBand 9 32916032 32948800 32909222208070512413 32942802579343594833 := by
  exact
    tick_tile 1940 5737 (by decide)
      (packed_gain_8192 32916032 32948800 12 1940 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1915 primes in (32948800, 32981568].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell32948800 :
    ThetaTickBand 9 32948800 32981568 32942802579343594833 32975952118984656378 := by
  exact
    tick_tile 1915 5740 (by decide)
      (packed_gain_8192 32948800 32981568 12 1915 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1884 primes in (32981568, 33014336].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell32981568 :
    ThetaTickBand 9 32981568 33014336 32975952118984656378 33008566906580979018 := by
  exact
    tick_tile 1884 5742 (by decide)
      (packed_gain_8192 32981568 33014336 12 1884 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1871 primes in (33014336, 33047104].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell33014336 :
    ThetaTickBand 9 33014336 33047104 33008566906580979018 33040958502754104960 := by
  exact
    tick_tile 1871 5745 (by decide)
      (packed_gain_8192 33014336 33047104 12 1871 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1871 primes in (33047104, 33079872].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell33047104 :
    ThetaTickBand 9 33047104 33079872 33040958502754104960 33073351957405265913 := by
  exact
    tick_tile 1871 5748 (by decide)
      (packed_gain_8192 33047104 33079872 12 1871 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1911 primes in (33079872, 33112640].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell33079872 :
    ThetaTickBand 9 33079872 33112640 33073351957405265913 33106439843755734408 := by
  exact
    tick_tile 1911 5751 (by decide)
      (packed_gain_8192 33079872 33112640 12 1911 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1879 primes in (33112640, 33145408].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell33112640 :
    ThetaTickBand 9 33112640 33145408 33106439843755734408 33138975528524568332 := by
  exact
    tick_tile 1879 5754 (by decide)
      (packed_gain_8192 33112640 33145408 12 1879 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1914 primes in (33145408, 33178176].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell33145408 :
    ThetaTickBand 9 33145408 33178176 33138975528524568332 33172119146315832224 := by
  exact
    tick_tile 1914 5757 (by decide)
      (packed_gain_8192 33145408 33178176 12 1914 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1875 primes in (33178176, 33210944].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell33178176 :
    ThetaTickBand 9 33178176 33210944 33172119146315832224 33204589276637850974 := by
  exact
    tick_tile 1875 5760 (by decide)
      (packed_gain_8192 33178176 33210944 12 1875 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1898 primes in (33210944, 33243712].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell33210944 :
    ThetaTickBand 9 33210944 33243712 33204589276637850974 33237459580788862470 := by
  exact
    tick_tile 1898 5762 (by decide)
      (packed_gain_8192 33210944 33243712 12 1898 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1906 primes in (33243712, 33276480].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell33243712 :
    ThetaTickBand 9 33243712 33276480 33237459580788862470 33270470311644428294 := by
  exact
    tick_tile 1906 5765 (by decide)
      (packed_gain_8192 33243712 33276480 12 1906 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1910 primes in (33276480, 33309248].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell33276480 :
    ThetaTickBand 9 33276480 33309248 33270470311644428294 33303552201654019354 := by
  exact
    tick_tile 1910 5768 (by decide)
      (packed_gain_8192 33276480 33309248 12 1910 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1922 primes in (33309248, 33342016].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell33309248 :
    ThetaTickBand 9 33309248 33342016 33303552201654019354 33336843827578624790 := by
  exact
    tick_tile 1922 5771 (by decide)
      (packed_gain_8192 33309248 33342016 12 1922 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1891 primes in (33342016, 33374784].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell33342016 :
    ThetaTickBand 9 33342016 33374784 33336843827578624790 33369600351004190201 := by
  exact
    tick_tile 1891 5774 (by decide)
      (packed_gain_8192 33342016 33374784 12 1891 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1909 primes in (33374784, 33407552].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell33374784 :
    ThetaTickBand 9 33374784 33407552 33369600351004190201 33402670551372958018 := by
  exact
    tick_tile 1909 5777 (by decide)
      (packed_gain_8192 33374784 33407552 12 1909 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1893 primes in (33407552, 33440320].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell33407552 :
    ThetaTickBand 9 33407552 33440320 33402670551372958018 33435465436218146713 := by
  exact
    tick_tile 1893 5779 (by decide)
      (packed_gain_8192 33407552 33440320 12 1893 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1899 primes in (33440320, 33473088].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell33440320 :
    ThetaTickBand 9 33440320 33473088 33435465436218146713 33468366128283614986 := by
  exact
    tick_tile 1899 5782 (by decide)
      (packed_gain_8192 33440320 33473088 12 1899 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1879 primes in (33473088, 33505856].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell33473088 :
    ThetaTickBand 9 33473088 33505856 33468366128283614986 33500922154917408357 := by
  exact
    tick_tile 1879 5785 (by decide)
      (packed_gain_8192 33473088 33505856 12 1879 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1843 primes in (33505856, 33538624].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell33505856 :
    ThetaTickBand 9 33505856 33538624 33500922154917408357 33532856239443012240 := by
  exact
    tick_tile 1843 5788 (by decide)
      (packed_gain_8192 33505856 33538624 12 1843 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1931 primes in (33538624, 33571392].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell33538624 :
    ThetaTickBand 9 33538624 33571392 33532856239443012240 33566317007325352184 := by
  exact
    tick_tile 1931 5791 (by decide)
      (packed_gain_8192 33538624 33571392 12 1931 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1869 primes in (33571392, 33604160].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell33571392 :
    ThetaTickBand 9 33571392 33604160 33566317007325352184 33598705253779395440 := by
  exact
    tick_tile 1869 5794 (by decide)
      (packed_gain_8192 33571392 33604160 12 1869 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1864 primes in (33604160, 33636928].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell33604160 :
    ThetaTickBand 9 33604160 33636928 33598705253779395440 33631008672812874144 := by
  exact
    tick_tile 1864 5796 (by decide)
      (packed_gain_8192 33604160 33636928 12 1864 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- Join the certified tiles on [32588352, 33636928] at matching entrance ticks.
Each half gives the same coefficient on its closed interval. -/
public theorem window32588352 :
    ThetaTickBand 9 32588352 33636928 32582696299273801311 33631008672812874144 := by
  have hllll := tick_join cell32588352 cell32621120
  have hlllr := tick_join cell32653888 cell32686656
  have hlll := tick_join hllll hlllr
  have hllrl := tick_join cell32719424 cell32752192
  have hllrr := tick_join cell32784960 cell32817728
  have hllr := tick_join hllrl hllrr
  have hll := tick_join hlll hllr
  have hlrll := tick_join cell32850496 cell32883264
  have hlrlr := tick_join cell32916032 cell32948800
  have hlrl := tick_join hlrll hlrlr
  have hlrrl := tick_join cell32981568 cell33014336
  have hlrrr := tick_join cell33047104 cell33079872
  have hlrr := tick_join hlrrl hlrrr
  have hlr := tick_join hlrl hlrr
  have hl := tick_join hll hlr
  have hrlll := tick_join cell33112640 cell33145408
  have hrllr := tick_join cell33178176 cell33210944
  have hrll := tick_join hrlll hrllr
  have hrlrl := tick_join cell33243712 cell33276480
  have hrlrr := tick_join cell33309248 cell33342016
  have hrlr := tick_join hrlrl hrlrr
  have hrl := tick_join hrll hrlr
  have hrrll := tick_join cell33374784 cell33407552
  have hrrlr := tick_join cell33440320 cell33473088
  have hrrl := tick_join hrrll hrrlr
  have hrrrl := tick_join cell33505856 cell33538624
  have hrrrr := tick_join cell33571392 cell33604160
  have hrrr := tick_join hrrrl hrrrr
  have hrr := tick_join hrrl hrrr
  have hr := tick_join hrl hrr
  have h := tick_join hl hr
  exact h

end PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal
