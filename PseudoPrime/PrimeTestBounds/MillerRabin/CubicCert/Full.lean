/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedPackedCubic

import PseudoPrime.PrimeTestBounds.MillerRabin.CubicCert.Block0
import PseudoPrime.PrimeTestBounds.MillerRabin.CubicCert.Block1024
import PseudoPrime.PrimeTestBounds.MillerRabin.CubicCert.Block2048
import PseudoPrime.PrimeTestBounds.MillerRabin.CubicCert.Block3072
import PseudoPrime.PrimeTestBounds.MillerRabin.CubicCert.Block4096
import PseudoPrime.PrimeTestBounds.MillerRabin.CubicCert.Block5120
import PseudoPrime.PrimeTestBounds.MillerRabin.CubicCert.Block6144
import PseudoPrime.PrimeTestBounds.MillerRabin.CubicCert.Block7168
import PseudoPrime.PrimeTestBounds.MillerRabin.CubicCert.Block8192
import PseudoPrime.PrimeTestBounds.MillerRabin.CubicCert.Block9216
import PseudoPrime.PrimeTestBounds.MillerRabin.CubicCert.Block10240
import PseudoPrime.PrimeTestBounds.MillerRabin.CubicCert.Block11264
import PseudoPrime.PrimeTestBounds.MillerRabin.CubicCert.Block12288
import PseudoPrime.PrimeTestBounds.MillerRabin.CubicCert.Block13312
import PseudoPrime.PrimeTestBounds.MillerRabin.CubicCert.Block14336
import PseudoPrime.PrimeTestBounds.MillerRabin.CubicCert.Block15360
import PseudoPrime.PrimeTestBounds.MillerRabin.CubicCert.Block16384
import PseudoPrime.PrimeTestBounds.MillerRabin.CubicCert.Block17408
import PseudoPrime.PrimeTestBounds.MillerRabin.CubicCert.Block18432
import PseudoPrime.PrimeTestBounds.MillerRabin.CubicCert.Block19456
import PseudoPrime.PrimeTestBounds.MillerRabin.CubicCert.Block20480
import PseudoPrime.PrimeTestBounds.MillerRabin.CubicCert.Block21504
import PseudoPrime.PrimeTestBounds.MillerRabin.CubicCert.Block22528
import PseudoPrime.PrimeTestBounds.MillerRabin.CubicCert.Block23552
import PseudoPrime.PrimeTestBounds.MillerRabin.CubicCert.Block24576
import PseudoPrime.PrimeTestBounds.MillerRabin.CubicCert.Block25600
import PseudoPrime.PrimeTestBounds.MillerRabin.CubicCert.Block26624
import PseudoPrime.PrimeTestBounds.MillerRabin.CubicCert.Block27648
import PseudoPrime.PrimeTestBounds.MillerRabin.CubicCert.Block28672
import PseudoPrime.PrimeTestBounds.MillerRabin.CubicCert.Block29696
import PseudoPrime.PrimeTestBounds.MillerRabin.CubicCert.Block30720
import PseudoPrime.PrimeTestBounds.MillerRabin.CubicCert.Block31744
import PseudoPrime.PrimeTestBounds.MillerRabin.CubicCert.Block32768
import PseudoPrime.PrimeTestBounds.MillerRabin.CubicCert.Block33792
import PseudoPrime.PrimeTestBounds.MillerRabin.CubicCert.Block34816
import PseudoPrime.PrimeTestBounds.MillerRabin.CubicCert.Block35840
import PseudoPrime.PrimeTestBounds.MillerRabin.CubicCert.Block36864
import PseudoPrime.PrimeTestBounds.MillerRabin.CubicCert.Block37888
import PseudoPrime.PrimeTestBounds.MillerRabin.CubicCert.Block38912
import PseudoPrime.PrimeTestBounds.MillerRabin.CubicCert.Block39936
import PseudoPrime.PrimeTestBounds.MillerRabin.CubicCert.Block40960
import PseudoPrime.PrimeTestBounds.MillerRabin.CubicCert.Block41984
import PseudoPrime.PrimeTestBounds.MillerRabin.CubicCert.Block43008
import PseudoPrime.PrimeTestBounds.MillerRabin.CubicCert.Block44032
import PseudoPrime.PrimeTestBounds.MillerRabin.CubicCert.Block45056
import PseudoPrime.PrimeTestBounds.MillerRabin.CubicCert.Block46080
import PseudoPrime.PrimeTestBounds.MillerRabin.CubicCert.Block47104
import PseudoPrime.PrimeTestBounds.MillerRabin.CubicCert.Block48128
import PseudoPrime.PrimeTestBounds.MillerRabin.CubicCert.Block49152
import PseudoPrime.PrimeTestBounds.MillerRabin.CubicCert.Block50176
import PseudoPrime.PrimeTestBounds.MillerRabin.CubicCert.Block51200
import PseudoPrime.PrimeTestBounds.MillerRabin.CubicCert.Block52224
import PseudoPrime.PrimeTestBounds.MillerRabin.CubicCert.Block53248
import PseudoPrime.PrimeTestBounds.MillerRabin.CubicCert.Block54272
import PseudoPrime.PrimeTestBounds.MillerRabin.CubicCert.Block55296
import PseudoPrime.PrimeTestBounds.MillerRabin.CubicCert.Block56320
import PseudoPrime.PrimeTestBounds.MillerRabin.CubicCert.Block57344
import PseudoPrime.PrimeTestBounds.MillerRabin.CubicCert.Block58368
import PseudoPrime.PrimeTestBounds.MillerRabin.CubicCert.Block59392
import PseudoPrime.PrimeTestBounds.MillerRabin.CubicCert.Block60416
import PseudoPrime.PrimeTestBounds.MillerRabin.CubicCert.Block61440
import PseudoPrime.PrimeTestBounds.MillerRabin.CubicCert.Block62464
import PseudoPrime.PrimeTestBounds.MillerRabin.CubicCert.Block63488
import PseudoPrime.PrimeTestBounds.MillerRabin.CubicCert.Block64512
import PseudoPrime.PrimeTestBounds.MillerRabin.CubicCert.Block65536

/-! # Assemble the verified cubic spline samples -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin.CubicCert

/-- Concatenate exact interval words by congruence on the two operands. -/
private theorem join_intervals {start m n x y : ℕ} (hLeft : refinedPackInterval start m = x)
    (hRight : refinedPackInterval (start + m) n = y) :
    refinedPackInterval start (m + n) = x + (2 ^ 128) ^ m * y :=
  (refined_pack_interval_add start m n).trans
    (congrArg₂ (fun u v : ℕ ↦ u + (2 ^ 128) ^ m * v) hLeft hRight)

/-- Concatenate the packed words of adjacent cubic intervals. -/
private def word0_2048 : ℕ :=
  cubicWord0 + (2 ^ 128) ^ 1024 * cubicWord1024

/-- Assemble the exact packed samples on the union of two verified intervals. -/
private theorem interval0_2048 : refinedPackInterval 0 2048 = word0_2048 :=
  join_intervals cubic_interval_0 cubic_interval_1024

/-- Concatenate the packed words of adjacent cubic intervals. -/
private def word2048_2048 : ℕ :=
  cubicWord2048 + (2 ^ 128) ^ 1024 * cubicWord3072

/-- Assemble the exact packed samples on the union of two verified intervals. -/
private theorem interval2048_2048 : refinedPackInterval 2048 2048 = word2048_2048 :=
  join_intervals cubic_interval_2048 cubic_interval_3072

/-- Concatenate the packed words of adjacent cubic intervals. -/
private def word0_4096 : ℕ :=
  word0_2048 + (2 ^ 128) ^ 2048 * word2048_2048

/-- Assemble the exact packed samples on the union of two verified intervals. -/
private theorem interval0_4096 : refinedPackInterval 0 4096 = word0_4096 :=
  join_intervals interval0_2048 interval2048_2048

/-- Concatenate the packed words of adjacent cubic intervals. -/
private def word4096_2048 : ℕ :=
  cubicWord4096 + (2 ^ 128) ^ 1024 * cubicWord5120

/-- Assemble the exact packed samples on the union of two verified intervals. -/
private theorem interval4096_2048 : refinedPackInterval 4096 2048 = word4096_2048 :=
  join_intervals cubic_interval_4096 cubic_interval_5120

/-- Concatenate the packed words of adjacent cubic intervals. -/
private def word6144_2048 : ℕ :=
  cubicWord6144 + (2 ^ 128) ^ 1024 * cubicWord7168

/-- Assemble the exact packed samples on the union of two verified intervals. -/
private theorem interval6144_2048 : refinedPackInterval 6144 2048 = word6144_2048 :=
  join_intervals cubic_interval_6144 cubic_interval_7168

/-- Concatenate the packed words of adjacent cubic intervals. -/
private def word4096_4096 : ℕ :=
  word4096_2048 + (2 ^ 128) ^ 2048 * word6144_2048

/-- Assemble the exact packed samples on the union of two verified intervals. -/
private theorem interval4096_4096 : refinedPackInterval 4096 4096 = word4096_4096 :=
  join_intervals interval4096_2048 interval6144_2048

/-- Concatenate the packed words of adjacent cubic intervals. -/
private def word0_8192 : ℕ :=
  word0_4096 + (2 ^ 128) ^ 4096 * word4096_4096

/-- Assemble the exact packed samples on the union of two verified intervals. -/
private theorem interval0_8192 : refinedPackInterval 0 8192 = word0_8192 :=
  join_intervals interval0_4096 interval4096_4096

/-- Concatenate the packed words of adjacent cubic intervals. -/
private def word8192_2048 : ℕ :=
  cubicWord8192 + (2 ^ 128) ^ 1024 * cubicWord9216

/-- Assemble the exact packed samples on the union of two verified intervals. -/
private theorem interval8192_2048 : refinedPackInterval 8192 2048 = word8192_2048 :=
  join_intervals cubic_interval_8192 cubic_interval_9216

/-- Concatenate the packed words of adjacent cubic intervals. -/
private def word10240_2048 : ℕ :=
  cubicWord10240 + (2 ^ 128) ^ 1024 * cubicWord11264

/-- Assemble the exact packed samples on the union of two verified intervals. -/
private theorem interval10240_2048 : refinedPackInterval 10240 2048 = word10240_2048 :=
  join_intervals cubic_interval_10240 cubic_interval_11264

/-- Concatenate the packed words of adjacent cubic intervals. -/
private def word8192_4096 : ℕ :=
  word8192_2048 + (2 ^ 128) ^ 2048 * word10240_2048

/-- Assemble the exact packed samples on the union of two verified intervals. -/
private theorem interval8192_4096 : refinedPackInterval 8192 4096 = word8192_4096 :=
  join_intervals interval8192_2048 interval10240_2048

/-- Concatenate the packed words of adjacent cubic intervals. -/
private def word12288_2048 : ℕ :=
  cubicWord12288 + (2 ^ 128) ^ 1024 * cubicWord13312

/-- Assemble the exact packed samples on the union of two verified intervals. -/
private theorem interval12288_2048 : refinedPackInterval 12288 2048 = word12288_2048 :=
  join_intervals cubic_interval_12288 cubic_interval_13312

/-- Concatenate the packed words of adjacent cubic intervals. -/
private def word14336_2048 : ℕ :=
  cubicWord14336 + (2 ^ 128) ^ 1024 * cubicWord15360

/-- Assemble the exact packed samples on the union of two verified intervals. -/
private theorem interval14336_2048 : refinedPackInterval 14336 2048 = word14336_2048 :=
  join_intervals cubic_interval_14336 cubic_interval_15360

/-- Concatenate the packed words of adjacent cubic intervals. -/
private def word12288_4096 : ℕ :=
  word12288_2048 + (2 ^ 128) ^ 2048 * word14336_2048

/-- Assemble the exact packed samples on the union of two verified intervals. -/
private theorem interval12288_4096 : refinedPackInterval 12288 4096 = word12288_4096 :=
  join_intervals interval12288_2048 interval14336_2048

/-- Concatenate the packed words of adjacent cubic intervals. -/
private def word8192_8192 : ℕ :=
  word8192_4096 + (2 ^ 128) ^ 4096 * word12288_4096

/-- Assemble the exact packed samples on the union of two verified intervals. -/
private theorem interval8192_8192 : refinedPackInterval 8192 8192 = word8192_8192 :=
  join_intervals interval8192_4096 interval12288_4096

/-- Concatenate the packed words of adjacent cubic intervals. -/
private def word0_16384 : ℕ :=
  word0_8192 + (2 ^ 128) ^ 8192 * word8192_8192

/-- Assemble the exact packed samples on the union of two verified intervals. -/
private theorem interval0_16384 : refinedPackInterval 0 16384 = word0_16384 :=
  join_intervals interval0_8192 interval8192_8192

/-- Concatenate the packed words of adjacent cubic intervals. -/
private def word16384_2048 : ℕ :=
  cubicWord16384 + (2 ^ 128) ^ 1024 * cubicWord17408

/-- Assemble the exact packed samples on the union of two verified intervals. -/
private theorem interval16384_2048 : refinedPackInterval 16384 2048 = word16384_2048 :=
  join_intervals cubic_interval_16384 cubic_interval_17408

/-- Concatenate the packed words of adjacent cubic intervals. -/
private def word18432_2048 : ℕ :=
  cubicWord18432 + (2 ^ 128) ^ 1024 * cubicWord19456

/-- Assemble the exact packed samples on the union of two verified intervals. -/
private theorem interval18432_2048 : refinedPackInterval 18432 2048 = word18432_2048 :=
  join_intervals cubic_interval_18432 cubic_interval_19456

/-- Concatenate the packed words of adjacent cubic intervals. -/
private def word16384_4096 : ℕ :=
  word16384_2048 + (2 ^ 128) ^ 2048 * word18432_2048

/-- Assemble the exact packed samples on the union of two verified intervals. -/
private theorem interval16384_4096 : refinedPackInterval 16384 4096 = word16384_4096 :=
  join_intervals interval16384_2048 interval18432_2048

/-- Concatenate the packed words of adjacent cubic intervals. -/
private def word20480_2048 : ℕ :=
  cubicWord20480 + (2 ^ 128) ^ 1024 * cubicWord21504

/-- Assemble the exact packed samples on the union of two verified intervals. -/
private theorem interval20480_2048 : refinedPackInterval 20480 2048 = word20480_2048 :=
  join_intervals cubic_interval_20480 cubic_interval_21504

/-- Concatenate the packed words of adjacent cubic intervals. -/
private def word22528_2048 : ℕ :=
  cubicWord22528 + (2 ^ 128) ^ 1024 * cubicWord23552

/-- Assemble the exact packed samples on the union of two verified intervals. -/
private theorem interval22528_2048 : refinedPackInterval 22528 2048 = word22528_2048 :=
  join_intervals cubic_interval_22528 cubic_interval_23552

/-- Concatenate the packed words of adjacent cubic intervals. -/
private def word20480_4096 : ℕ :=
  word20480_2048 + (2 ^ 128) ^ 2048 * word22528_2048

/-- Assemble the exact packed samples on the union of two verified intervals. -/
private theorem interval20480_4096 : refinedPackInterval 20480 4096 = word20480_4096 :=
  join_intervals interval20480_2048 interval22528_2048

/-- Concatenate the packed words of adjacent cubic intervals. -/
private def word16384_8192 : ℕ :=
  word16384_4096 + (2 ^ 128) ^ 4096 * word20480_4096

/-- Assemble the exact packed samples on the union of two verified intervals. -/
private theorem interval16384_8192 : refinedPackInterval 16384 8192 = word16384_8192 :=
  join_intervals interval16384_4096 interval20480_4096

/-- Concatenate the packed words of adjacent cubic intervals. -/
private def word24576_2048 : ℕ :=
  cubicWord24576 + (2 ^ 128) ^ 1024 * cubicWord25600

/-- Assemble the exact packed samples on the union of two verified intervals. -/
private theorem interval24576_2048 : refinedPackInterval 24576 2048 = word24576_2048 :=
  join_intervals cubic_interval_24576 cubic_interval_25600

/-- Concatenate the packed words of adjacent cubic intervals. -/
private def word26624_2048 : ℕ :=
  cubicWord26624 + (2 ^ 128) ^ 1024 * cubicWord27648

/-- Assemble the exact packed samples on the union of two verified intervals. -/
private theorem interval26624_2048 : refinedPackInterval 26624 2048 = word26624_2048 :=
  join_intervals cubic_interval_26624 cubic_interval_27648

/-- Concatenate the packed words of adjacent cubic intervals. -/
private def word24576_4096 : ℕ :=
  word24576_2048 + (2 ^ 128) ^ 2048 * word26624_2048

/-- Assemble the exact packed samples on the union of two verified intervals. -/
private theorem interval24576_4096 : refinedPackInterval 24576 4096 = word24576_4096 :=
  join_intervals interval24576_2048 interval26624_2048

/-- Concatenate the packed words of adjacent cubic intervals. -/
private def word28672_2048 : ℕ :=
  cubicWord28672 + (2 ^ 128) ^ 1024 * cubicWord29696

/-- Assemble the exact packed samples on the union of two verified intervals. -/
private theorem interval28672_2048 : refinedPackInterval 28672 2048 = word28672_2048 :=
  join_intervals cubic_interval_28672 cubic_interval_29696

/-- Concatenate the packed words of adjacent cubic intervals. -/
private def word30720_2048 : ℕ :=
  cubicWord30720 + (2 ^ 128) ^ 1024 * cubicWord31744

/-- Assemble the exact packed samples on the union of two verified intervals. -/
private theorem interval30720_2048 : refinedPackInterval 30720 2048 = word30720_2048 :=
  join_intervals cubic_interval_30720 cubic_interval_31744

/-- Concatenate the packed words of adjacent cubic intervals. -/
private def word28672_4096 : ℕ :=
  word28672_2048 + (2 ^ 128) ^ 2048 * word30720_2048

/-- Assemble the exact packed samples on the union of two verified intervals. -/
private theorem interval28672_4096 : refinedPackInterval 28672 4096 = word28672_4096 :=
  join_intervals interval28672_2048 interval30720_2048

/-- Concatenate the packed words of adjacent cubic intervals. -/
private def word24576_8192 : ℕ :=
  word24576_4096 + (2 ^ 128) ^ 4096 * word28672_4096

/-- Assemble the exact packed samples on the union of two verified intervals. -/
private theorem interval24576_8192 : refinedPackInterval 24576 8192 = word24576_8192 :=
  join_intervals interval24576_4096 interval28672_4096

/-- Concatenate the packed words of adjacent cubic intervals. -/
private def word16384_16384 : ℕ :=
  word16384_8192 + (2 ^ 128) ^ 8192 * word24576_8192

/-- Assemble the exact packed samples on the union of two verified intervals. -/
private theorem interval16384_16384 : refinedPackInterval 16384 16384 = word16384_16384 :=
  join_intervals interval16384_8192 interval24576_8192

/-- Concatenate the packed words of adjacent cubic intervals. -/
private def word0_32768 : ℕ :=
  word0_16384 + (2 ^ 128) ^ 16384 * word16384_16384

/-- Assemble the exact packed samples on the union of two verified intervals. -/
private theorem interval0_32768 : refinedPackInterval 0 32768 = word0_32768 :=
  join_intervals interval0_16384 interval16384_16384

/-- Concatenate the packed words of adjacent cubic intervals. -/
private def word32768_2048 : ℕ :=
  cubicWord32768 + (2 ^ 128) ^ 1024 * cubicWord33792

/-- Assemble the exact packed samples on the union of two verified intervals. -/
private theorem interval32768_2048 : refinedPackInterval 32768 2048 = word32768_2048 :=
  join_intervals cubic_interval_32768 cubic_interval_33792

/-- Concatenate the packed words of adjacent cubic intervals. -/
private def word34816_2048 : ℕ :=
  cubicWord34816 + (2 ^ 128) ^ 1024 * cubicWord35840

/-- Assemble the exact packed samples on the union of two verified intervals. -/
private theorem interval34816_2048 : refinedPackInterval 34816 2048 = word34816_2048 :=
  join_intervals cubic_interval_34816 cubic_interval_35840

/-- Concatenate the packed words of adjacent cubic intervals. -/
private def word32768_4096 : ℕ :=
  word32768_2048 + (2 ^ 128) ^ 2048 * word34816_2048

/-- Assemble the exact packed samples on the union of two verified intervals. -/
private theorem interval32768_4096 : refinedPackInterval 32768 4096 = word32768_4096 :=
  join_intervals interval32768_2048 interval34816_2048

/-- Concatenate the packed words of adjacent cubic intervals. -/
private def word36864_2048 : ℕ :=
  cubicWord36864 + (2 ^ 128) ^ 1024 * cubicWord37888

/-- Assemble the exact packed samples on the union of two verified intervals. -/
private theorem interval36864_2048 : refinedPackInterval 36864 2048 = word36864_2048 :=
  join_intervals cubic_interval_36864 cubic_interval_37888

/-- Concatenate the packed words of adjacent cubic intervals. -/
private def word38912_2048 : ℕ :=
  cubicWord38912 + (2 ^ 128) ^ 1024 * cubicWord39936

/-- Assemble the exact packed samples on the union of two verified intervals. -/
private theorem interval38912_2048 : refinedPackInterval 38912 2048 = word38912_2048 :=
  join_intervals cubic_interval_38912 cubic_interval_39936

/-- Concatenate the packed words of adjacent cubic intervals. -/
private def word36864_4096 : ℕ :=
  word36864_2048 + (2 ^ 128) ^ 2048 * word38912_2048

/-- Assemble the exact packed samples on the union of two verified intervals. -/
private theorem interval36864_4096 : refinedPackInterval 36864 4096 = word36864_4096 :=
  join_intervals interval36864_2048 interval38912_2048

/-- Concatenate the packed words of adjacent cubic intervals. -/
private def word32768_8192 : ℕ :=
  word32768_4096 + (2 ^ 128) ^ 4096 * word36864_4096

/-- Assemble the exact packed samples on the union of two verified intervals. -/
private theorem interval32768_8192 : refinedPackInterval 32768 8192 = word32768_8192 :=
  join_intervals interval32768_4096 interval36864_4096

/-- Concatenate the packed words of adjacent cubic intervals. -/
private def word40960_2048 : ℕ :=
  cubicWord40960 + (2 ^ 128) ^ 1024 * cubicWord41984

/-- Assemble the exact packed samples on the union of two verified intervals. -/
private theorem interval40960_2048 : refinedPackInterval 40960 2048 = word40960_2048 :=
  join_intervals cubic_interval_40960 cubic_interval_41984

/-- Concatenate the packed words of adjacent cubic intervals. -/
private def word43008_2048 : ℕ :=
  cubicWord43008 + (2 ^ 128) ^ 1024 * cubicWord44032

/-- Assemble the exact packed samples on the union of two verified intervals. -/
private theorem interval43008_2048 : refinedPackInterval 43008 2048 = word43008_2048 :=
  join_intervals cubic_interval_43008 cubic_interval_44032

/-- Concatenate the packed words of adjacent cubic intervals. -/
private def word40960_4096 : ℕ :=
  word40960_2048 + (2 ^ 128) ^ 2048 * word43008_2048

/-- Assemble the exact packed samples on the union of two verified intervals. -/
private theorem interval40960_4096 : refinedPackInterval 40960 4096 = word40960_4096 :=
  join_intervals interval40960_2048 interval43008_2048

/-- Concatenate the packed words of adjacent cubic intervals. -/
private def word45056_2048 : ℕ :=
  cubicWord45056 + (2 ^ 128) ^ 1024 * cubicWord46080

/-- Assemble the exact packed samples on the union of two verified intervals. -/
private theorem interval45056_2048 : refinedPackInterval 45056 2048 = word45056_2048 :=
  join_intervals cubic_interval_45056 cubic_interval_46080

/-- Concatenate the packed words of adjacent cubic intervals. -/
private def word47104_2048 : ℕ :=
  cubicWord47104 + (2 ^ 128) ^ 1024 * cubicWord48128

/-- Assemble the exact packed samples on the union of two verified intervals. -/
private theorem interval47104_2048 : refinedPackInterval 47104 2048 = word47104_2048 :=
  join_intervals cubic_interval_47104 cubic_interval_48128

/-- Concatenate the packed words of adjacent cubic intervals. -/
private def word45056_4096 : ℕ :=
  word45056_2048 + (2 ^ 128) ^ 2048 * word47104_2048

/-- Assemble the exact packed samples on the union of two verified intervals. -/
private theorem interval45056_4096 : refinedPackInterval 45056 4096 = word45056_4096 :=
  join_intervals interval45056_2048 interval47104_2048

/-- Concatenate the packed words of adjacent cubic intervals. -/
private def word40960_8192 : ℕ :=
  word40960_4096 + (2 ^ 128) ^ 4096 * word45056_4096

/-- Assemble the exact packed samples on the union of two verified intervals. -/
private theorem interval40960_8192 : refinedPackInterval 40960 8192 = word40960_8192 :=
  join_intervals interval40960_4096 interval45056_4096

/-- Concatenate the packed words of adjacent cubic intervals. -/
private def word32768_16384 : ℕ :=
  word32768_8192 + (2 ^ 128) ^ 8192 * word40960_8192

/-- Assemble the exact packed samples on the union of two verified intervals. -/
private theorem interval32768_16384 : refinedPackInterval 32768 16384 = word32768_16384 :=
  join_intervals interval32768_8192 interval40960_8192

/-- Concatenate the packed words of adjacent cubic intervals. -/
private def word49152_2048 : ℕ :=
  cubicWord49152 + (2 ^ 128) ^ 1024 * cubicWord50176

/-- Assemble the exact packed samples on the union of two verified intervals. -/
private theorem interval49152_2048 : refinedPackInterval 49152 2048 = word49152_2048 :=
  join_intervals cubic_interval_49152 cubic_interval_50176

/-- Concatenate the packed words of adjacent cubic intervals. -/
private def word51200_2048 : ℕ :=
  cubicWord51200 + (2 ^ 128) ^ 1024 * cubicWord52224

/-- Assemble the exact packed samples on the union of two verified intervals. -/
private theorem interval51200_2048 : refinedPackInterval 51200 2048 = word51200_2048 :=
  join_intervals cubic_interval_51200 cubic_interval_52224

/-- Concatenate the packed words of adjacent cubic intervals. -/
private def word49152_4096 : ℕ :=
  word49152_2048 + (2 ^ 128) ^ 2048 * word51200_2048

/-- Assemble the exact packed samples on the union of two verified intervals. -/
private theorem interval49152_4096 : refinedPackInterval 49152 4096 = word49152_4096 :=
  join_intervals interval49152_2048 interval51200_2048

/-- Concatenate the packed words of adjacent cubic intervals. -/
private def word53248_2048 : ℕ :=
  cubicWord53248 + (2 ^ 128) ^ 1024 * cubicWord54272

/-- Assemble the exact packed samples on the union of two verified intervals. -/
private theorem interval53248_2048 : refinedPackInterval 53248 2048 = word53248_2048 :=
  join_intervals cubic_interval_53248 cubic_interval_54272

/-- Concatenate the packed words of adjacent cubic intervals. -/
private def word55296_2048 : ℕ :=
  cubicWord55296 + (2 ^ 128) ^ 1024 * cubicWord56320

/-- Assemble the exact packed samples on the union of two verified intervals. -/
private theorem interval55296_2048 : refinedPackInterval 55296 2048 = word55296_2048 :=
  join_intervals cubic_interval_55296 cubic_interval_56320

/-- Concatenate the packed words of adjacent cubic intervals. -/
private def word53248_4096 : ℕ :=
  word53248_2048 + (2 ^ 128) ^ 2048 * word55296_2048

/-- Assemble the exact packed samples on the union of two verified intervals. -/
private theorem interval53248_4096 : refinedPackInterval 53248 4096 = word53248_4096 :=
  join_intervals interval53248_2048 interval55296_2048

/-- Concatenate the packed words of adjacent cubic intervals. -/
private def word49152_8192 : ℕ :=
  word49152_4096 + (2 ^ 128) ^ 4096 * word53248_4096

/-- Assemble the exact packed samples on the union of two verified intervals. -/
private theorem interval49152_8192 : refinedPackInterval 49152 8192 = word49152_8192 :=
  join_intervals interval49152_4096 interval53248_4096

/-- Concatenate the packed words of adjacent cubic intervals. -/
private def word57344_2048 : ℕ :=
  cubicWord57344 + (2 ^ 128) ^ 1024 * cubicWord58368

/-- Assemble the exact packed samples on the union of two verified intervals. -/
private theorem interval57344_2048 : refinedPackInterval 57344 2048 = word57344_2048 :=
  join_intervals cubic_interval_57344 cubic_interval_58368

/-- Concatenate the packed words of adjacent cubic intervals. -/
private def word59392_2048 : ℕ :=
  cubicWord59392 + (2 ^ 128) ^ 1024 * cubicWord60416

/-- Assemble the exact packed samples on the union of two verified intervals. -/
private theorem interval59392_2048 : refinedPackInterval 59392 2048 = word59392_2048 :=
  join_intervals cubic_interval_59392 cubic_interval_60416

/-- Concatenate the packed words of adjacent cubic intervals. -/
private def word57344_4096 : ℕ :=
  word57344_2048 + (2 ^ 128) ^ 2048 * word59392_2048

/-- Assemble the exact packed samples on the union of two verified intervals. -/
private theorem interval57344_4096 : refinedPackInterval 57344 4096 = word57344_4096 :=
  join_intervals interval57344_2048 interval59392_2048

/-- Concatenate the packed words of adjacent cubic intervals. -/
private def word61440_2048 : ℕ :=
  cubicWord61440 + (2 ^ 128) ^ 1024 * cubicWord62464

/-- Assemble the exact packed samples on the union of two verified intervals. -/
private theorem interval61440_2048 : refinedPackInterval 61440 2048 = word61440_2048 :=
  join_intervals cubic_interval_61440 cubic_interval_62464

/-- Concatenate the packed words of adjacent cubic intervals. -/
private def word64512_2048 : ℕ :=
  cubicWord64512 + (2 ^ 128) ^ 1024 * cubicWord65536

/-- Assemble the exact packed samples on the union of two verified intervals. -/
private theorem interval64512_2048 : refinedPackInterval 64512 2048 = word64512_2048 :=
  join_intervals cubic_interval_64512 cubic_interval_65536

/-- Concatenate the packed words of adjacent cubic intervals. -/
private def word63488_3072 : ℕ :=
  cubicWord63488 + (2 ^ 128) ^ 1024 * word64512_2048

/-- Assemble the exact packed samples on the union of two verified intervals. -/
private theorem interval63488_3072 : refinedPackInterval 63488 3072 = word63488_3072 :=
  join_intervals cubic_interval_63488 interval64512_2048

/-- Concatenate the packed words of adjacent cubic intervals. -/
private def word61440_5120 : ℕ :=
  word61440_2048 + (2 ^ 128) ^ 2048 * word63488_3072

/-- Assemble the exact packed samples on the union of two verified intervals. -/
private theorem interval61440_5120 : refinedPackInterval 61440 5120 = word61440_5120 :=
  join_intervals interval61440_2048 interval63488_3072

/-- Concatenate the packed words of adjacent cubic intervals. -/
private def word57344_9216 : ℕ :=
  word57344_4096 + (2 ^ 128) ^ 4096 * word61440_5120

/-- Assemble the exact packed samples on the union of two verified intervals. -/
private theorem interval57344_9216 : refinedPackInterval 57344 9216 = word57344_9216 :=
  join_intervals interval57344_4096 interval61440_5120

/-- Concatenate the packed words of adjacent cubic intervals. -/
private def word49152_17408 : ℕ :=
  word49152_8192 + (2 ^ 128) ^ 8192 * word57344_9216

/-- Assemble the exact packed samples on the union of two verified intervals. -/
private theorem interval49152_17408 : refinedPackInterval 49152 17408 = word49152_17408 :=
  join_intervals interval49152_8192 interval57344_9216

/-- Concatenate the packed words of adjacent cubic intervals. -/
private def word32768_33792 : ℕ :=
  word32768_16384 + (2 ^ 128) ^ 16384 * word49152_17408

/-- Assemble the exact packed samples on the union of two verified intervals. -/
private theorem interval32768_33792 : refinedPackInterval 32768 33792 = word32768_33792 :=
  join_intervals interval32768_16384 interval49152_17408

/-- Concatenate the packed words of adjacent cubic intervals. -/
private def word0_66560 : ℕ :=
  word0_32768 + (2 ^ 128) ^ 32768 * word32768_33792

/-- Assemble the exact packed samples on the union of two verified intervals. -/
private theorem interval0_66560 : refinedPackInterval 0 66560 = word0_66560 :=
  join_intervals interval0_32768 interval32768_33792

/-- The packed word of all cubic samples, for assembly of the convolution input. -/
public def cubicWord : ℕ :=
  word0_66560

/-- All 66,560 cubic samples agree with the packed word. -/
public theorem cubic_interval_full : refinedPackInterval 0 66560 = cubicWord :=
  interval0_66560

end PseudoPrime.PrimeTestBounds.MillerRabin.CubicCert
