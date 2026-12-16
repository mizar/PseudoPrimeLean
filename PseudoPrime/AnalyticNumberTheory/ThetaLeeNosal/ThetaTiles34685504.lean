/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal.ThetaTickBand
import all PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal.ThetaPackedBasis8192

/-! # Packed theta tiles from 34685504 to 35734080 -/

namespace PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal

/-- The packed sieve counts 1878 primes in (34685504, 34718272].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell34685504 :
    ThetaTickBand 9 34685504 34718272 34675605428105908311 34708210949354871753 := by
  exact
    tick_tile 1878 5889 (by decide)
      (packed_gain_8192 34685504 34718272 12 1878 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1855 primes in (34718272, 34751040].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell34718272 :
    ThetaTickBand 9 34718272 34751040 34708210949354871753 34740418900067738143 := by
  exact
    tick_tile 1855 5892 (by decide)
      (packed_gain_8192 34718272 34751040 12 1855 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1898 primes in (34751040, 34783808].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell34751040 :
    ThetaTickBand 9 34751040 34783808 34740418900067738143 34773375240687612451 := by
  exact
    tick_tile 1898 5895 (by decide)
      (packed_gain_8192 34751040 34783808 12 1898 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1911 primes in (34783808, 34816576].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell34783808 :
    ThetaTickBand 9 34783808 34816576 34773375240687612451 34806559110728401282 := by
  exact
    tick_tile 1911 5897 (by decide)
      (packed_gain_8192 34783808 34816576 12 1911 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1831 primes in (34816576, 34849344].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell34816576 :
    ThetaTickBand 9 34816576 34849344 34806559110728401282 34838355531789991777 := by
  exact
    tick_tile 1831 5900 (by decide)
      (packed_gain_8192 34816576 34849344 12 1831 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1964 primes in (34849344, 34882112].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell34849344 :
    ThetaTickBand 9 34849344 34882112 34838355531789991777 34872463425682562329 := by
  exact
    tick_tile 1964 5903 (by decide)
      (packed_gain_8192 34849344 34882112 12 1964 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1890 primes in (34882112, 34914880].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell34882112 :
    ThetaTickBand 9 34882112 34914880 34872463425682562329 34905287971447549039 := by
  exact
    tick_tile 1890 5906 (by decide)
      (packed_gain_8192 34882112 34914880 12 1890 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1890 primes in (34914880, 34947648].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell34914880 :
    ThetaTickBand 9 34914880 34947648 34905287971447549039 34938114291701725159 := by
  exact
    tick_tile 1890 5908 (by decide)
      (packed_gain_8192 34914880 34947648 12 1890 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1907 primes in (34947648, 34980416].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell34947648 :
    ThetaTickBand 9 34947648 34980416 34938114291701725159 34971237663894053841 := by
  exact
    tick_tile 1907 5911 (by decide)
      (packed_gain_8192 34947648 34980416 12 1907 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1854 primes in (34980416, 35013184].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell34980416 :
    ThetaTickBand 9 34980416 35013184 34971237663894053841 35003442197296353009 := by
  exact
    tick_tile 1854 5914 (by decide)
      (packed_gain_8192 34980416 35013184 12 1854 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1857 primes in (35013184, 35045952].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell35013184 :
    ThetaTickBand 9 35013184 35045952 35003442197296353009 35035700580104366451 := by
  exact
    tick_tile 1857 5917 (by decide)
      (packed_gain_8192 35013184 35045952 12 1857 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1884 primes in (35045952, 35078720].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell35045952 :
    ThetaTickBand 9 35045952 35078720 35035700580104366451 35068429748346816447 := by
  exact
    tick_tile 1884 5919 (by decide)
      (packed_gain_8192 35045952 35078720 12 1884 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1898 primes in (35078720, 35111488].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell35078720 :
    ThetaTickBand 9 35078720 35111488 35068429748346816447 35101403900459069487 := by
  exact
    tick_tile 1898 5922 (by decide)
      (packed_gain_8192 35078720 35111488 12 1898 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1856 primes in (35111488, 35144256].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell35111488 :
    ThetaTickBand 9 35111488 35144256 35101403900459069487 35133650114768321327 := by
  exact
    tick_tile 1856 5925 (by decide)
      (packed_gain_8192 35111488 35144256 12 1856 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1903 primes in (35144256, 35177024].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell35144256 :
    ThetaTickBand 9 35144256 35177024 35133650114768321327 35166714683607076671 := by
  exact
    tick_tile 1903 5928 (by decide)
      (packed_gain_8192 35144256 35177024 12 1903 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1886 primes in (35177024, 35209792].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell35177024 :
    ThetaTickBand 9 35177024 35209792 35166714683607076671 35199485635151005301 := by
  exact
    tick_tile 1886 5931 (by decide)
      (packed_gain_8192 35177024 35209792 12 1886 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1900 primes in (35209792, 35242560].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell35209792 :
    ThetaTickBand 9 35209792 35242560 35199485635151005301 35232501617869262401 := by
  exact
    tick_tile 1900 5933 (by decide)
      (packed_gain_8192 35209792 35242560 12 1900 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1881 primes in (35242560, 35275328].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell35242560 :
    ThetaTickBand 9 35242560 35275328 35232501617869262401 35265189189931682104 := by
  exact
    tick_tile 1881 5936 (by decide)
      (packed_gain_8192 35242560 35275328 12 1881 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1886 primes in (35275328, 35308096].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell35275328 :
    ThetaTickBand 9 35275328 35308096 35265189189931682104 35297965402938375408 := by
  exact
    tick_tile 1886 5939 (by decide)
      (packed_gain_8192 35275328 35308096 12 1886 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1904 primes in (35308096, 35340864].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell35308096 :
    ThetaTickBand 9 35308096 35340864 35297965402938375408 35331056199544637264 := by
  exact
    tick_tile 1904 5942 (by decide)
      (packed_gain_8192 35308096 35340864 12 1904 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1858 primes in (35340864, 35373632].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell35340864 :
    ThetaTickBand 9 35340864 35373632 35331056199544637264 35363349256412640018 := by
  exact
    tick_tile 1858 5944 (by decide)
      (packed_gain_8192 35340864 35373632 12 1858 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1939 primes in (35373632, 35406400].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell35373632 :
    ThetaTickBand 9 35373632 35406400 35363349256412640018 35397051933762516119 := by
  exact
    tick_tile 1939 5947 (by decide)
      (packed_gain_8192 35373632 35406400 12 1939 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1869 primes in (35406400, 35439168].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell35406400 :
    ThetaTickBand 9 35406400 35439168 35397051933762516119 35429539637591180714 := by
  exact
    tick_tile 1869 5950 (by decide)
      (packed_gain_8192 35406400 35439168 12 1869 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1875 primes in (35439168, 35471936].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell35439168 :
    ThetaTickBand 9 35439168 35471936 35429539637591180714 35462133369317551964 := by
  exact
    tick_tile 1875 5953 (by decide)
      (packed_gain_8192 35439168 35471936 12 1875 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1872 primes in (35471936, 35504704].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell35471936 :
    ThetaTickBand 9 35471936 35504704 35462133369317551964 35494676680124230844 := by
  exact
    tick_tile 1872 5955 (by decide)
      (packed_gain_8192 35471936 35504704 12 1872 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1899 primes in (35504704, 35537472].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell35504704 :
    ThetaTickBand 9 35504704 35537472 35494676680124230844 35527691117892382313 := by
  exact
    tick_tile 1899 5958 (by decide)
      (packed_gain_8192 35504704 35537472 12 1899 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1898 primes in (35537472, 35570240].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell35537472 :
    ThetaTickBand 9 35537472 35570240 35527691117892382313 35560689920152163775 := by
  exact
    tick_tile 1898 5961 (by decide)
      (packed_gain_8192 35537472 35570240 12 1898 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1853 primes in (35570240, 35603008].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell35570240 :
    ThetaTickBand 9 35570240 35603008 35560689920152163775 35592908054797290596 := by
  exact
    tick_tile 1853 5964 (by decide)
      (packed_gain_8192 35570240 35603008 12 1853 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1883 primes in (35603008, 35635776].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell35603008 :
    ThetaTickBand 9 35603008 35635776 35592908054797290596 35625649532281989082 := by
  exact
    tick_tile 1883 5966 (by decide)
      (packed_gain_8192 35603008 35635776 12 1883 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1917 primes in (35635776, 35668544].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell35635776 :
    ThetaTickBand 9 35635776 35668544 35625649532281989082 35658983961501723574 := by
  exact
    tick_tile 1917 5969 (by decide)
      (packed_gain_8192 35635776 35668544 12 1917 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1867 primes in (35668544, 35701312].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell35668544 :
    ThetaTickBand 9 35668544 35701312 35658983961501723574 35691450680272244716 := by
  exact
    tick_tile 1867 5972 (by decide)
      (packed_gain_8192 35668544 35701312 12 1867 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- The packed sieve counts 1868 primes in (35701312, 35734080].
Replay the logarithm tick and the integer coverage tests for coefficient 9. -/
private theorem cell35701312 :
    ThetaTickBand 9 35701312 35734080 35691450680272244716 35723936504128486912 := by
  exact
    tick_tile 1868 5975 (by decide)
      (packed_gain_8192 35701312 35734080 12 1868 (by decide) (by decide) (by decide)
        (by decide +kernel))
      (by decide) (by decide +kernel) (by decide +kernel)

/-- Join the certified tiles on [34685504, 35734080] at matching entrance ticks.
Each half gives the same coefficient on its closed interval. -/
public theorem window34685504 :
    ThetaTickBand 9 34685504 35734080 34675605428105908311 35723936504128486912 := by
  have hllll := tick_join cell34685504 cell34718272
  have hlllr := tick_join cell34751040 cell34783808
  have hlll := tick_join hllll hlllr
  have hllrl := tick_join cell34816576 cell34849344
  have hllrr := tick_join cell34882112 cell34914880
  have hllr := tick_join hllrl hllrr
  have hll := tick_join hlll hllr
  have hlrll := tick_join cell34947648 cell34980416
  have hlrlr := tick_join cell35013184 cell35045952
  have hlrl := tick_join hlrll hlrlr
  have hlrrl := tick_join cell35078720 cell35111488
  have hlrrr := tick_join cell35144256 cell35177024
  have hlrr := tick_join hlrrl hlrrr
  have hlr := tick_join hlrl hlrr
  have hl := tick_join hll hlr
  have hrlll := tick_join cell35209792 cell35242560
  have hrllr := tick_join cell35275328 cell35308096
  have hrll := tick_join hrlll hrllr
  have hrlrl := tick_join cell35340864 cell35373632
  have hrlrr := tick_join cell35406400 cell35439168
  have hrlr := tick_join hrlrl hrlrr
  have hrl := tick_join hrll hrlr
  have hrrll := tick_join cell35471936 cell35504704
  have hrrlr := tick_join cell35537472 cell35570240
  have hrrl := tick_join hrrll hrrlr
  have hrrrl := tick_join cell35603008 cell35635776
  have hrrrr := tick_join cell35668544 cell35701312
  have hrrr := tick_join hrrrl hrrrr
  have hrr := tick_join hrrl hrrr
  have hr := tick_join hrl hrr
  have h := tick_join hl hr
  exact h

end PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal
