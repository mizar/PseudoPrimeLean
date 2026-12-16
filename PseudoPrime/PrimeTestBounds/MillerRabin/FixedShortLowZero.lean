/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/


module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortInterpolation
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortGammaLower
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortGammaUpper

/-! # Low grid 0 with ten input heights per coarse cell -/

public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The symmetric sequence of 160 signed block sums evaluated at 2^96.
Each block combines ten entries from low grid zero. -/
private def lowZeroPacked : ℤ :=
  (((((0x000000000000000000000000000000000000000000000000000000000000000000
        * 2 ^ 528 +
        (0x000000000000000000000000000000000000000000000000000000000000000000
         * 2 ^ 264 +
         0x0000008990f3ffffffffffffffffff51c8c8ffffffffffffffffffa052fe000000))
       * 2 ^ 1056 +
       ((0x0000000000002cb3b1ffffffffffffffffffe81b36000000000000000000679013
         * 2 ^ 264 +
         0x000000000000000000282dcf0000000000000000003cc779ffffffffffffffffff)
        * 2 ^ 528 +
        (0xedd02ffffffffffffffffffff617f8ffffffffffffffffffd6ed61ffffffffffff
         * 2 ^ 264 +
         0xffffffc5e948ffffffffffffffffffdf3dda000000000000000000b0613fffffff)))
      * 2 ^ 2112 +
      (((0xfffffffffffff9328100000000000000000033a0a4ffffffffffffffffff5e007e
         * 2 ^ 264 +
         0xffffffffffffffffff7909420000000000000000006fffb9000000000000000001)
        * 2 ^ 528 +
        (0x6990d9000000000000000000d43b6affffffffffffffffffc8bfe8ffffffffffff
         * 2 ^ 264 +
         0xffffff47ab01fffffffffffffffffe403d37fffffffffffffffffd4c57a8ffffff))
       * 2 ^ 1056 +
       ((0xfffffffffffe2e43a40000000000000000004ae55f000000000000000002c98fcb
         * 2 ^ 264 +
         0x000000000000000003664af5000000000000000002ef5027000000000000000001)
        * 2 ^ 528 +
        (0xa3e83800000000000000000122b554ffffffffffffffffff25a9eaffffffffffff
         * 2 ^ 264 +
         0xfffffbf382e6fffffffffffffffff951834cfffffffffffffffff907c41effffff))))
     * 2 ^ 3960 +
     (((0xfffffffffffc50a6c5000000000000000001c6ae76000000000000000009871cde
        * 2 ^ 528 +
        (0x0000000000000000126b8b7500000000000000001d56283e00000000000000002b
         * 2 ^ 264 +
         0x4ccc6300000000000000003d4d7bcb000000000000000054b5539f000000000000))
       * 2 ^ 1056 +
       ((0x00006f89faf100000000000000008bc5bd500000000000000000a78f03b3000000
         * 2 ^ 264 +
         0x0000000000c1f64a400000000000000000d85f9f350000000000000000ebee8961)
        * 2 ^ 528 +
        (0x0000000000000000fe7586da000000000000000110f40a8f000000000000000122
         * 2 ^ 264 +
         0xb377ac000000000000000132fd546d0000000000000001420ea0ce000000000000)))
      * 2 ^ 2112 +
      (((0x000150c604f100000000000000015eb05f3c00000000000000016b60bdc1000000
         * 2 ^ 264 +
         0x000000000177240a220000000000000001814bab3c00000000000000018a45f4cc)
        * 2 ^ 528 +
        (0x000000000000000191b6f4e1000000000000000197e912f200000000000000019c
         * 2 ^ 264 +
         0xb46bed0000000000000001a0764ed60000000000000001a30eaee5000000000000))
       * 2 ^ 1056 +
       ((0x0001a48038de0000000000000001a534999a0000000000000001a5571051000000
         * 2 ^ 264 +
         0x0000000001a4dc86b60000000000000001a37ebcb30000000000000001a135ecdb)
        * 2 ^ 528 +
        (0x00000000000000019e4b42fd00000000000000019b2ff81c000000000000000198
         * 2 ^ 264 +
         0x17954200000000000000019568adfd000000000000000193195366000000000000)))))
    * 2 ^ 7920 +
    ((((0x000191ab196500000000000000019104fc1a0000000000000001909f9556000000
        * 2 ^ 528 +
        (0x0000000001909f955600000000000000019104fc1a000000000000000191ab1965
         * 2 ^ 264 +
         0x00000000000000019319536600000000000000019568adfd000000000000000198))
       * 2 ^ 1056 +
       ((0x17954200000000000000019b2ff81c00000000000000019e4b42fd000000000000
         * 2 ^ 264 +
         0x0001a135ecdb0000000000000001a37ebcb30000000000000001a4dc86b6000000)
        * 2 ^ 528 +
        (0x0000000001a55710510000000000000001a534999a0000000000000001a48038de
         * 2 ^ 264 +
         0x0000000000000001a30eaee50000000000000001a0764ed600000000000000019c)))
      * 2 ^ 2112 +
      (((0xb46bed000000000000000197e912f2000000000000000191b6f4e1000000000000
         * 2 ^ 264 +
         0x00018a45f4cc0000000000000001814bab3c000000000000000177240a22000000)
        * 2 ^ 528 +
        (0x00000000016b60bdc100000000000000015eb05f3c000000000000000150c604f1
         * 2 ^ 264 +
         0x0000000000000001420ea0ce000000000000000132fd546d000000000000000122))
       * 2 ^ 1056 +
       ((0xb377ac000000000000000110f40a8f0000000000000000fe7586da000000000000
         * 2 ^ 264 +
         0x0000ebee89610000000000000000d85f9f350000000000000000c1f64a40000000)
        * 2 ^ 528 +
        (0x0000000000a78f03b300000000000000008bc5bd5000000000000000006f89faf1
         * 2 ^ 264 +
         0x000000000000000054b5539f00000000000000003d4d7bcb00000000000000002b))))
     * 2 ^ 3960 +
     (((0x4ccc6300000000000000001d56283e0000000000000000126b8b75000000000000
        * 2 ^ 528 +
        (0x000009871cde000000000000000001c6ae75fffffffffffffffffc50a6c4ffffff
         * 2 ^ 264 +
         0xfffffffffff907c41efffffffffffffffff951834cfffffffffffffffffbf382e6))
       * 2 ^ 1056 +
       ((0xffffffffffffffffff25a9eb00000000000000000122b555000000000000000001
         * 2 ^ 264 +
         0xa3e838000000000000000002ef5027000000000000000003664af5000000000000)
        * 2 ^ 528 +
        (0x000002c98fcb0000000000000000004ae55efffffffffffffffffe2e43a3ffffff
         * 2 ^ 264 +
         0xfffffffffffd4c57a8fffffffffffffffffe403d37ffffffffffffffffff47ab01)))
      * 2 ^ 2112 +
      (((0xffffffffffffffffffc8bfe9000000000000000000d43b6b000000000000000001
         * 2 ^ 264 +
         0x6990d90000000000000000006fffb8ffffffffffffffffff790941ffffffffffff)
        * 2 ^ 528 +
        (0xffffff5e007f00000000000000000033a0a4fffffffffffffffffff93281000000
         * 2 ^ 264 +
         0x000000000000b0613fffffffffffffffffffdf3dd9ffffffffffffffffffc5e948))
       * 2 ^ 1056 +
       ((0xffffffffffffffffffd6ed61fffffffffffffffffff617f8ffffffffffffffffff
         * 2 ^ 264 +
         0xedd0300000000000000000003cc77a000000000000000000282dcf000000000000)
        * 2 ^ 528 +
        (0x000000679012ffffffffffffffffffe81b360000000000000000002cb3b1ffffff
         * 2 ^ 264 +
         0xffffffffffffa052fdffffffffffffffffff51c8c90000000000000000008990f4))))))

/-- Decode a signed height from the centered base representation and
extend the sequence by zero outside the 160 coarse cells. -/
private def lowZeroHeight (i : ℕ) : ℤ :=
  if i < 160 then signedDigit (2 ^ 96) (2 ^ 95) 160 lowZeroPacked i else 0

private theorem low_zero_mirror : MirrorGrid 160 lowZeroHeight 7068913745 := by
  have h : ∀ i : Fin 160, lowZeroHeight (160 - 1 - i.val) = lowZeroHeight i.val ∧
      |lowZeroHeight i.val| ≤ 7068913745 := by decide +kernel
  exact ⟨fun i hi ↦ (h ⟨i, hi⟩).1, fun i hi ↦ (h ⟨i, hi⟩).2, by decide⟩

private theorem low_zero_pack : signedPack (2 ^ 96) 160 lowZeroHeight = lowZeroPacked := by
  decide +kernel

private theorem low_zero_energy :
    expandedLag 160 10 (lowZeroPacked ^ 2) 0 = 26301329439700797868320 := by
  decide +kernel

private theorem low_zero_peak :
    ∀ j : Fin 160, squareDrop 160 (lowZeroPacked ^ 2) j.val ≤ 47869938795057162165 := by
  decide +kernel

-- The 160 coarse slopes each use ten 88-bit digits of a checked column.
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
-- Kernel evaluation includes 1600 digit extractions from the common table.
private theorem low_zero_dot :
    gammaDot (10 * 160) (fun k ↦ squareDrop 160 (lowZeroPacked ^ 2) (k / 10)) =
      2660592663926784342752065129581653404257492 := by
  rw [gamma_dot_blocks (by decide : 0 < 10)]
  decide +kernel

private theorem low_zero_budget :
    gammaBudget (10 * 160) 6 26301329439700797868320 47869938795057162165
      (fun k ↦ squareDrop 160 (lowZeroPacked ^ 2) (k / 10)) ≤ -114689546551169065056039 := by
  rw [gammaBudget, low_zero_dot]
  decide +kernel

/-- The fine staircase for low comparison zero repeats each signed
block sum ten times. Its autocorrelation uses the common mesh of 1/100. -/
def lowGridZero (i : ℕ) : ℝ :=
  (lowZeroHeight (i / 10) : ℝ)

/-- Low row zero has the stated positive energy. Its normalized gamma
correction times the energy is at most the checked integer. Apply the
mirror-square formula with six retained drops and the certified dot product. -/
theorem low_zero_gamma :
    (∑ i ∈ Finset.range 1600, lowGridZero i ^ 2) = 26301329439700797868320 ∧
    26301329439700797868320 * compactEvenGamma (gridCorrelation 1600 (1 / 100) lowGridZero) ≤
      -114689546551169065056039 := by
  have hz (i : ℕ) (hi : 160 ≤ i) : lowZeroHeight i = 0 := by
    rw [lowZeroHeight, ite_eq_right (not_lt.mpr hi)]
  have hv := congrArg (fun v : ℤ ↦ v ^ 2) low_zero_pack
  have hs : 0 < 10 := by decide
  have he := low_zero_mirror.expanded hz hs hv 0
  rw [low_zero_energy] at he
  constructor
  · have ht := congrArg (fun x : ℤ ↦ (x : ℝ)) he
    simpa only [lagNumerator, Nat.sub_zero, Nat.add_zero, Int.cast_sum, Int.cast_mul,
      Int.cast_ofNat, lowGridZero, sq] using ht
  · have hu := low_zero_mirror.expanded_gamma hz hs hv (m := 6) (W := 26301329439700797868320)
      (D := 47869938795057162165) (by decide) (by decide) (by decide) low_zero_energy
      (fun j hj ↦ low_zero_peak ⟨j, hj⟩)
    have hb := hu.trans (Rat.cast_le.mpr low_zero_budget)
    simpa only [lowGridZero, Nat.cast_ofNat, Rat.cast_neg, Rat.cast_ofNat] using! hb

end PseudoPrime.PrimeTestBounds.MillerRabin
