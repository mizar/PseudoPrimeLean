/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortRow
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortGammaLower
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortGammaUpper

/-! # Signed height and gamma certificates for the FixedShort grids -/

public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Magnitude block 0 of the packed heights for low row 0,
starting at bit 0 of the signed polynomial's absolute value. -/
private def lowRow0Part0 : ℤ :=
  (((((0x00000000000000018a45f4cc000000000000000191b6f4e1000000000000 * 2 ^ 240 +
                    0x000197e912f200000000000000019cb46bed0000000000000001a0764ed6) *
                  2 ^ 720 +
                (0x0000000000000001a30eaee50000000000000001a48038de000000000000 * 2 ^ 480 +
                  (0x0001a534999a0000000000000001a55710510000000000000001a4dc86b6 * 2 ^ 240 +
                    0x0000000000000001a37ebcb30000000000000001a135ecdb000000000000))) *
              2 ^ 1200 +
            ((0x00019e4b42fd00000000000000019b2ff81c000000000000000198179542 * 2 ^ 240 +
                  0x00000000000000019568adfd000000000000000193195366000000000000) *
                2 ^ 720 +
              (0x000191ab196500000000000000019104fc1a0000000000000001909f9556 * 2 ^ 480 +
                (0x0000000000000001909f955600000000000000019104fc1a000000000000 * 2 ^ 240 +
                  0x000191ab196500000000000000019319536600000000000000019568adfd)))) *
          2 ^ 2400 +
        (((0x00000000000000019817954200000000000000019b2ff81c000000000000 * 2 ^ 240 +
                  0x00019e4b42fd0000000000000001a135ecdb0000000000000001a37ebcb3) *
                2 ^ 720 +
              (0x0000000000000001a4dc86b60000000000000001a5571051000000000000 * 2 ^ 480 +
                (0x0001a534999a0000000000000001a48038de0000000000000001a30eaee5 * 2 ^ 240 +
                  0x0000000000000001a0764ed600000000000000019cb46bed000000000000))) *
            2 ^ 1200 +
          ((0x000197e912f2000000000000000191b6f4e100000000000000018a45f4cc * 2 ^ 240 +
                0x0000000000000001814bab3c000000000000000177240a22000000000000) *
              2 ^ 720 +
            (0x00016b60bdc100000000000000015eb05f3c000000000000000150c604f1 * 2 ^ 480 +
              (0x0000000000000001420ea0ce000000000000000132fd546d000000000000 * 2 ^ 240 +
                0x000122b377ac000000000000000110f40a8f0000000000000000fe7586da))))) *
      2 ^ 4800 +
    ((((0x0000000000000000ebee89610000000000000000d85f9f35000000000000 * 2 ^ 240 +
                  0x0000c1f64a400000000000000000a78f03b300000000000000008bc5bd50) *
                2 ^ 720 +
              (0x00000000000000006f89faf1000000000000000054b5539f000000000000 * 2 ^ 480 +
                (0x00003d4d7bcb00000000000000002b4ccc6300000000000000001d56283e * 2 ^ 240 +
                  0x0000000000000000126b8b75000000000000000009871cde000000000000))) *
            2 ^ 1200 +
          ((0x000001c6ae75fffffffffffffffffc50a6c4fffffffffffffffff907c41e * 2 ^ 240 +
                0xfffffffffffffffff951834cfffffffffffffffffbf382e6ffffffffffff) *
              2 ^ 720 +
            (0xffffff25a9eb00000000000000000122b555000000000000000001a3e838 * 2 ^ 480 +
              (0x000000000000000002ef5027000000000000000003664af5000000000000 * 2 ^ 240 +
                0x000002c98fcb0000000000000000004ae55efffffffffffffffffe2e43a3)))) *
        2 ^ 2400 +
      (((0xfffffffffffffffffd4c57a8fffffffffffffffffe403d37ffffffffffff * 2 ^ 240 +
                0xffffff47ab01ffffffffffffffffffc8bfe9000000000000000000d43b6b) *
              2 ^ 720 +
            (0x0000000000000000016990d90000000000000000006fffb8ffffffffffff * 2 ^ 480 +
              (0xffffff790941ffffffffffffffffff5e007f00000000000000000033a0a4 * 2 ^ 240 +
                0xfffffffffffffffffff93281000000000000000000b0613fffffffffffff))) *
          2 ^ 1200 +
        ((0xffffffdf3dd9ffffffffffffffffffc5e948ffffffffffffffffffd6ed61 * 2 ^ 240 +
              0xfffffffffffffffffff617f8ffffffffffffffffffedd030000000000000) *
            2 ^ 720 +
          (0x0000003cc77a000000000000000000282dcf000000000000000000679012 * 2 ^ 480 +
            (0xffffffffffffffffffe81b360000000000000000002cb3b1ffffffffffff * 2 ^ 240 +
              0xffffffa052fdffffffffffffffffff51c8c90000000000000000008990f4))))))

/-- Magnitude block 1 of the packed heights for low row 0,
starting at bit 9600 of the signed polynomial's absolute value. -/
private def lowRow0Part1 : ℤ :=
  (((((0x000000000000000000000000000000000000000000000000000000000000 * 2 ^ 240 +
                    0x000000000000000000000000000000000000000000000000000000000000) *
                  2 ^ 720 +
                (0x000000000000000000000000000000000000000000000000000000000000 * 2 ^ 480 +
                  (0x000000000000000000000000000000000000000000000000000000000000 * 2 ^ 240 +
                    0x000000000000000000000000000000000000000000000000000000000000))) *
              2 ^ 1200 +
            ((0x000000000000000000000000000000000000000000000000000000000000 * 2 ^ 240 +
                  0x000000000000000000000000000000000000000000000000000000000000) *
                2 ^ 720 +
              (0x000000000000000000000000000000000000000000000000000000000000 * 2 ^ 480 +
                (0x000000000000000000000000000000000000000000000000000000000000 * 2 ^ 240 +
                  0x000000000000000000000000000000000000000000000000000000000000)))) *
          2 ^ 2400 +
        (((0x000000000000000000000000000000000000000000000000000000000000 * 2 ^ 240 +
                  0x000000000000000000000000000000000000000000000000000000000000) *
                2 ^ 720 +
              (0x000000000000000000000000000000000000000000000000000000000000 * 2 ^ 480 +
                (0x000000000000000000000000000000000000000000000000000000000000 * 2 ^ 240 +
                  0x000000000000000000000000000000000000000000000000000000000000))) *
            2 ^ 1200 +
          ((0x000000000000000000000000000000000000000000000000000000000000 * 2 ^ 240 +
                0x0000000000000000008990f3ffffffffffffffffff51c8c8ffffffffffff) *
              2 ^ 720 +
            (0xffffffa052fe0000000000000000002cb3b1ffffffffffffffffffe81b36 * 2 ^ 480 +
              (0x000000000000000000679013000000000000000000282dcf000000000000 * 2 ^ 240 +
                0x0000003cc779ffffffffffffffffffedd02ffffffffffffffffffff617f8))))) *
      2 ^ 4800 +
    ((((0xffffffffffffffffffd6ed61ffffffffffffffffffc5e948ffffffffffff * 2 ^ 240 +
                  0xffffffdf3dda000000000000000000b0613ffffffffffffffffffff93281) *
                2 ^ 720 +
              (0x00000000000000000033a0a4ffffffffffffffffff5e007effffffffffff * 2 ^ 480 +
                (0xffffff7909420000000000000000006fffb90000000000000000016990d9 * 2 ^ 240 +
                  0x000000000000000000d43b6affffffffffffffffffc8bfe8ffffffffffff))) *
            2 ^ 1200 +
          ((0xffffff47ab01fffffffffffffffffe403d37fffffffffffffffffd4c57a8 * 2 ^ 240 +
                0xfffffffffffffffffe2e43a40000000000000000004ae55f000000000000) *
              2 ^ 720 +
            (0x000002c98fcb000000000000000003664af5000000000000000002ef5027 * 2 ^ 480 +
              (0x000000000000000001a3e83800000000000000000122b554ffffffffffff * 2 ^ 240 +
                0xffffff25a9eafffffffffffffffffbf382e6fffffffffffffffff951834c)))) *
        2 ^ 2400 +
      (((0xfffffffffffffffff907c41efffffffffffffffffc50a6c5000000000000 * 2 ^ 240 +
                0x000001c6ae76000000000000000009871cde0000000000000000126b8b75) *
              2 ^ 720 +
            (0x00000000000000001d56283e00000000000000002b4ccc63000000000000 * 2 ^ 480 +
              (0x00003d4d7bcb000000000000000054b5539f00000000000000006f89faf1 * 2 ^ 240 +
                0x00000000000000008bc5bd500000000000000000a78f03b3000000000000))) *
          2 ^ 1200 +
        ((0x0000c1f64a400000000000000000d85f9f350000000000000000ebee8961 * 2 ^ 240 +
              0x0000000000000000fe7586da000000000000000110f40a8f000000000000) *
            2 ^ 720 +
          (0x000122b377ac000000000000000132fd546d0000000000000001420ea0ce * 2 ^ 480 +
            (0x000000000000000150c604f100000000000000015eb05f3c000000000000 * 2 ^ 240 +
              0x00016b60bdc1000000000000000177240a220000000000000001814bab3c))))))

/-- The 160 mirrored heights of low row 0 evaluated at 2^96.
Each entry combines 10 consecutive original heights. -/
private def lowRow0Packed : ℤ :=
  (lowRow0Part0 * 2 ^ 0 + lowRow0Part1 * 2 ^ 9600)

/-- Row 0 of the low comparisons, with stride 10, energy, drop bound
and the outward integer bound on the scaled gamma correction. -/
def lowRow0 : ShortRow :=
  ⟨160, 10, lowRow0Packed, 7068913745, 26301329439700797868320, 47869938795057162165, 6,
    -114689546551169065056039⟩

-- The finite sums and symmetry check visit up to 2100 entries.
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
-- Decode signed digits and check the grouped gamma contribution in the kernel.
/-- The energy, normalized knots and gamma estimate of low row 0 follow
from checking the packed square, the height bound and the signed products. -/
theorem low_row_0_valid : lowRow0.Valid := by exact ShortRow.valid_of_check (by decide +kernel)

/-- Magnitude block 0 of the packed heights for low row 1,
starting at bit 0 of the signed polynomial's absolute value. -/
private def lowRow1Part0 : ℤ :=
  (((((0x00000000000000019d3836ed00000000000000019791c366000000000000 * 2 ^ 240 +
                    0x00019102eddf00000000000000018989cc16000000000000000181135cbb) *
                  2 ^ 720 +
                (0x000000000000000177dd898b00000000000000016e26f739000000000000 * 2 ^ 480 +
                  (0x0001646fd06c00000000000000015b4cc80800000000000000015292aff0 * 2 ^ 240 +
                    0x00000000000000014a84853f0000000000000001434be15d000000000000))) *
              2 ^ 1200 +
            ((0x00013cf1eb92000000000000000137635613000000000000000132b6b911 * 2 ^ 240 +
                  0x00000000000000012ef647ba00000000000000012c1ceb41000000000000) *
                2 ^ 720 +
              (0x00012a0bf7bd000000000000000128b3f301000000000000000127fc50de * 2 ^ 480 +
                (0x000000000000000127fc50de000000000000000128b3f301000000000000 * 2 ^ 240 +
                  0x00012a0bf7bd00000000000000012c1ceb4100000000000000012ef647ba)))) *
          2 ^ 2400 +
        (((0x000000000000000132b6b911000000000000000137635613000000000000 * 2 ^ 240 +
                  0x00013cf1eb920000000000000001434be15d00000000000000014a84853f) *
                2 ^ 720 +
              (0x00000000000000015292aff000000000000000015b4cc808000000000000 * 2 ^ 480 +
                (0x0001646fd06c00000000000000016e26f739000000000000000177dd898b * 2 ^ 240 +
                  0x000000000000000181135cbb00000000000000018989cc16000000000000))) *
            2 ^ 1200 +
          ((0x00019102eddf00000000000000019791c36600000000000000019d3836ed * 2 ^ 240 +
                0x0000000000000001a170c5a10000000000000001a3e8f88e000000000000) *
              2 ^ 720 +
            (0x0001a4e48c8e0000000000000001a43eb9d50000000000000001a1a3b35a * 2 ^ 480 +
              (0x00000000000000019d94e9a2000000000000000197a00b26000000000000 * 2 ^ 240 +
                0x00018fca83440000000000000001861f7bf100000000000000017adc7f5a))))) *
      2 ^ 4800 +
    ((((0x00000000000000016e34b060000000000000000161271ddd000000000000 * 2 ^ 240 +
                  0x0001522562910000000000000001414584e900000000000000012f62a2ea) *
                2 ^ 720 +
              (0x00000000000000011c311b06000000000000000107f0ac37000000000000 * 2 ^ 480 +
                (0x0000f16dd8800000000000000000d977765a0000000000000000bfa9c592 * 2 ^ 240 +
                  0x0000000000000000a588425100000000000000008abb1768000000000000))) *
            2 ^ 1200 +
          ((0x00006fe2bdfe0000000000000000547b7b1100000000000000003a01cb1a * 2 ^ 240 +
                0x0000000000000000232f4c450000000000000000114dc2f9000000000000) *
              2 ^ 720 +
            (0x000004b62ed1fffffffffffffffffdbbbc05fffffffffffffffffb8db4c4 * 2 ^ 480 +
              (0xfffffffffffffffffb5f5bc0fffffffffffffffffe0695e7000000000000 * 2 ^ 240 +
                0x00000073083d00000000000000000175520a00000000000000000178b9a7)))) *
        2 ^ 2400 +
      (((0x0000000000000000003fbd24ffffffffffffffffffd27cab000000000000 * 2 ^ 240 +
                0x00000052fec2ffffffffffffffffffb96501ffffffffffffffffff8f8511) *
              2 ^ 720 +
            (0x0000000000000000007c4e93ffffffffffffffffffe2443d000000000000 * 2 ^ 480 +
              (0x0000004f104b000000000000000000376451000000000000000000273917 * 2 ^ 240 +
                0xffffffffffffffffff09ee85ffffffffffffffffffe8c6d6000000000000))) *
          2 ^ 1200 +
        ((0x0000004e8922000000000000000000dd254bffffffffffffffffffb5cc65 * 2 ^ 240 +
              0xffffffffffffffffff6a71ab0000000000000000001fae79000000000000) *
            2 ^ 720 +
          (0x000000435879ffffffffffffffffffeba608ffffffffffffffffff9ca2ee * 2 ^ 480 +
            (0x00000000000000000063a0e4000000000000000000001f7dffffffffffff * 2 ^ 240 +
              0xfffffffd7f23ffffffffffffffffffe454b00000000000000000000f03b3))))))

/-- Magnitude block 1 of the packed heights for low row 1,
starting at bit 9600 of the signed polynomial's absolute value. -/
private def lowRow1Part1 : ℤ :=
  (((((0x000000000000000000000000000000000000000000000000000000000000 * 2 ^ 240 +
                    0x000000000000000000000000000000000000000000000000000000000000) *
                  2 ^ 720 +
                (0x000000000000000000000000000000000000000000000000000000000000 * 2 ^ 480 +
                  (0x000000000000000000000000000000000000000000000000000000000000 * 2 ^ 240 +
                    0x000000000000000000000000000000000000000000000000000000000000))) *
              2 ^ 1200 +
            ((0x000000000000000000000000000000000000000000000000000000000000 * 2 ^ 240 +
                  0x000000000000000000000000000000000000000000000000000000000000) *
                2 ^ 720 +
              (0x000000000000000000000000000000000000000000000000000000000000 * 2 ^ 480 +
                (0x000000000000000000000000000000000000000000000000000000000000 * 2 ^ 240 +
                  0x000000000000000000000000000000000000000000000000000000000000)))) *
          2 ^ 2400 +
        (((0x000000000000000000000000000000000000000000000000000000000000 * 2 ^ 240 +
                  0x000000000000000000000000000000000000000000000000000000000000) *
                2 ^ 720 +
              (0x000000000000000000000000000000000000000000000000000000000000 * 2 ^ 480 +
                (0x000000000000000000000000000000000000000000000000000000000000 * 2 ^ 240 +
                  0x000000000000000000000000000000000000000000000000000000000000))) *
            2 ^ 1200 +
          ((0x000000000000000000000000000000000000000000000000000000000000 * 2 ^ 240 +
                0x0000000000000000000f03b2ffffffffffffffffffe454afffffffffffff) *
              2 ^ 720 +
            (0xfffffffd7f24000000000000000000001f7e00000000000000000063a0e3 * 2 ^ 480 +
              (0xffffffffffffffffff9ca2edffffffffffffffffffeba609000000000000 * 2 ^ 240 +
                0x00000043587a0000000000000000001fae78ffffffffffffffffff6a71aa))))) *
      2 ^ 4800 +
    ((((0xffffffffffffffffffb5cc66000000000000000000dd254c000000000000 * 2 ^ 240 +
                  0x0000004e8921ffffffffffffffffffe8c6d5ffffffffffffffffff09ee86) *
                2 ^ 720 +
              (0x000000000000000000273918000000000000000000376451000000000000 * 2 ^ 480 +
                (0x0000004f104affffffffffffffffffe2443d0000000000000000007c4e93 * 2 ^ 240 +
                  0xffffffffffffffffff8f8510ffffffffffffffffffb96502000000000000))) *
            2 ^ 1200 +
          ((0x00000052fec2ffffffffffffffffffd27cab0000000000000000003fbd25 * 2 ^ 240 +
                0x00000000000000000178b9a700000000000000000175520a000000000000) *
              2 ^ 720 +
            (0x00000073083cfffffffffffffffffe0695e6fffffffffffffffffb5f5bc0 * 2 ^ 480 +
              (0xfffffffffffffffffb8db4c4fffffffffffffffffdbbbc06000000000000 * 2 ^ 240 +
                0x000004b62ed20000000000000000114dc2f90000000000000000232f4c45)))) *
        2 ^ 2400 +
      (((0x00000000000000003a01cb1a0000000000000000547b7b11000000000000 * 2 ^ 240 +
                0x00006fe2bdfe00000000000000008abb17680000000000000000a5884251) *
              2 ^ 720 +
            (0x0000000000000000bfa9c5920000000000000000d977765a000000000000 * 2 ^ 480 +
              (0x0000f16dd880000000000000000107f0ac3700000000000000011c311b06 * 2 ^ 240 +
                0x00000000000000012f62a2ea0000000000000001414584e9000000000000))) *
          2 ^ 1200 +
        ((0x000152256291000000000000000161271ddd00000000000000016e34b060 * 2 ^ 240 +
              0x00000000000000017adc7f5a0000000000000001861f7bf1000000000000) *
            2 ^ 720 +
          (0x00018fca8344000000000000000197a00b2600000000000000019d94e9a2 * 2 ^ 480 +
            (0x0000000000000001a1a3b35a0000000000000001a43eb9d5000000000000 * 2 ^ 240 +
              0x0001a4e48c8e0000000000000001a3e8f88e0000000000000001a170c5a1))))))

/-- The 160 mirrored heights of low row 1 evaluated at 2^96.
Each entry combines 10 consecutive original heights. -/
private def lowRow1Packed : ℤ :=
  (lowRow1Part0 * 2 ^ 0 + lowRow1Part1 * 2 ^ 9600)

/-- Row 1 of the low comparisons, with stride 10, energy, drop bound
and the outward integer bound on the scaled gamma correction. -/
def lowRow1 : ShortRow :=
  ⟨160, 10, lowRow1Packed, 7061408910, 28113903511095333377740, 48075113048283048797, 6,
    -125076631337494467191514⟩

-- The finite sums and symmetry check visit up to 2100 entries.
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
-- Decode signed digits and check the grouped gamma contribution in the kernel.
/-- The energy, normalized knots and gamma estimate of low row 1 follow
from checking the packed square, the height bound and the signed products. -/
theorem low_row_1_valid : lowRow1.Valid := by exact ShortRow.valid_of_check (by decide +kernel)

/-- Magnitude block 0 of the packed heights for low row 5,
starting at bit 0 of the signed polynomial's absolute value. -/
private def lowRow5Part0 : ℤ :=
  (((((0xffffffffffffffff5d7780b9ffffffffffffffff635e2f24ffffffffffff * 2 ^ 240 +
                    0xffff68e0a4f3ffffffffffffffff6e028c6dffffffffffffffff72c71fb8) *
                  2 ^ 720 +
                (0xffffffffffffffff7730e84affffffffffffffff7b430731ffffffffffff * 2 ^ 480 +
                  (0xffff7f009526ffffffffffffffff826bab30ffffffffffffffff8585f36f * 2 ^ 240 +
                    0xffffffffffffffff8851de79ffffffffffffffff8ad1447affffffffffff))) *
              2 ^ 1200 +
            ((0xffff8d05cfefffffffffffffffff8ef0d241ffffffffffffffff9093164a * 2 ^ 240 +
                  0xffffffffffffffff91edf0f3ffffffffffffffff9302d2fcffffffffffff) *
                2 ^ 720 +
              (0xffff93d1e0faffffffffffffffff945b6208ffffffffffffffff949ff618 * 2 ^ 480 +
                (0xffffffffffffffff949ff618ffffffffffffffff945b6208ffffffffffff * 2 ^ 240 +
                  0xffff93d1e0faffffffffffffffff9302d2fcffffffffffffffff91edf0f3)))) *
          2 ^ 2400 +
        (((0xffffffffffffffff9093164affffffffffffffff8ef0d241ffffffffffff * 2 ^ 240 +
                  0xffff8d05cfefffffffffffffffff8ad1447affffffffffffffff8851de79) *
                2 ^ 720 +
              (0xffffffffffffffff8585f36fffffffffffffffff826bab30ffffffffffff * 2 ^ 480 +
                (0xffff7f009526ffffffffffffffff7b430731ffffffffffffffff7730e84a * 2 ^ 240 +
                  0xffffffffffffffff72c71fb8ffffffffffffffff6e028c6dffffffffffff))) *
            2 ^ 1200 +
          ((0xffff68e0a4f3ffffffffffffffff635e2f24ffffffffffffffff5d7780b9 * 2 ^ 240 +
                0xffffffffffffffff5728c1e2ffffffffffffffff506d9c68ffffffffffff) *
              2 ^ 720 +
            (0xffff494205e9ffffffffffffffff41a1b7b6ffffffffffffffff39890b32 * 2 ^ 480 +
              (0xffffffffffffffff30efefccffffffffffffffff27d0342fffffffffffff * 2 ^ 240 +
                0xffff1e26f856ffffffffffffffff13f0eb8fffffffffffffffff0924be1a))))) *
      2 ^ 4800 +
    ((((0xfffffffffffffffefdb698cefffffffffffffffef1a28832ffffffffffff * 2 ^ 240 +
                  0xfffee4ec1f8ffffffffffffffffed78d7bb9fffffffffffffffec961b995) *
                2 ^ 720 +
              (0xfffffffffffffffeba363391fffffffffffffffea9feccfcffffffffffff * 2 ^ 480 +
                (0xfffe9909ae30fffffffffffffffe880b93d7fffffffffffffffe77fa5eaf * 2 ^ 240 +
                  0xfffffffffffffffe69ca7d7cfffffffffffffffe5e35d0d5ffffffffffff))) *
            2 ^ 1200 +
          ((0xfffe55a18ee9fffffffffffffffe5028a1bcfffffffffffffffe4dbee2f8 * 2 ^ 240 +
                0xfffffffffffffffe4e51c90ffffffffffffffffe51db3582ffffffffffff) *
              2 ^ 720 +
            (0xfffe5859c439fffffffffffffffe61c705f7fffffffffffffffe6e1d062c * 2 ^ 480 +
              (0xfffffffffffffffe7d43f389fffffffffffffffe8f193711ffffffffffff * 2 ^ 240 +
                0xfffea36e57c0fffffffffffffffeba2da5d7fffffffffffffffed3464374)))) *
        2 ^ 2400 +
      (((0xfffffffffffffffeee827e11ffffffffffffffff0b863ea7ffffffffffff * 2 ^ 240 +
                0xffff2a0e5489ffffffffffffffff4a818242ffffffffffffffff6d457a3f) *
              2 ^ 720 +
            (0xffffffffffffffff91de5b71ffffffffffffffffb63596d1ffffffffffff * 2 ^ 480 +
              (0xffffd6ace30affffffffffffffffefa3717cfffffffffffffffffed67f36 * 2 ^ 240 +
                0x00000000000000000486f223000000000000000003b71e96000000000000))) *
          2 ^ 1200 +
        ((0x000000c30ee2ffffffffffffffffff137928ffffffffffffffffff44a4de * 2 ^ 240 +
              0xffffffffffffffffffeb983c0000000000000000000d7982ffffffffffff) *
            2 ^ 720 +
          (0xffffffed5633fffffffffffffffffff37be300000000000000000004f04d * 2 ^ 480 +
            (0xfffffffffffffffffffc84c6fffffffffffffffffffc036e000000000000 * 2 ^ 240 +
              0x000000046de6fffffffffffffffffffcfebd00000000000000000000b139))))))

/-- Magnitude block 1 of the packed heights for low row 5,
starting at bit 9600 of the signed polynomial's absolute value. -/
private def lowRow5Part1 : ℤ :=
  (((((0x000000000000000000000000000000000000000000000000000000000000 * 2 ^ 240 +
                    0x000000000000000000000000000000000000000000000000000000000000) *
                  2 ^ 720 +
                (0x000000000000000000000000000000000000000000000000000000000000 * 2 ^ 480 +
                  (0x000000000000000000000000000000000000000000000000000000000000 * 2 ^ 240 +
                    0x000000000000000000000000000000000000000000000000000000000000))) *
              2 ^ 1200 +
            ((0x000000000000000000000000000000000000000000000000000000000000 * 2 ^ 240 +
                  0x000000000000000000000000000000000000000000000000000000000000) *
                2 ^ 720 +
              (0x000000000000000000000000000000000000000000000000000000000000 * 2 ^ 480 +
                (0x000000000000000000000000000000000000000000000000000000000000 * 2 ^ 240 +
                  0x000000000000000000000000000000000000000000000000000000000000)))) *
          2 ^ 2400 +
        (((0x000000000000000000000000000000000000000000000000000000000000 * 2 ^ 240 +
                  0x000000000000000000000000000000000000000000000000000000000000) *
                2 ^ 720 +
              (0x000000000000000000000000000000000000000000000000000000000000 * 2 ^ 480 +
                (0x000000000000000000000000000000000000000000000000000000000000 * 2 ^ 240 +
                  0x000000000000000000000000000000000000000000000000000000000000))) *
            2 ^ 1200 +
          ((0x000000000000000000000000000000000000000000000000000000000000 * 2 ^ 240 +
                0x00000000000000000000b138fffffffffffffffffffcfebd000000000000) *
              2 ^ 720 +
            (0x000000046de6fffffffffffffffffffc036dfffffffffffffffffffc84c7 * 2 ^ 480 +
              (0x00000000000000000004f04dfffffffffffffffffff37be2ffffffffffff * 2 ^ 240 +
                0xffffffed56340000000000000000000d7982ffffffffffffffffffeb983b))))) *
      2 ^ 4800 +
    ((((0xffffffffffffffffff44a4deffffffffffffffffff137929000000000000 * 2 ^ 240 +
                  0x000000c30ee3000000000000000003b71e9600000000000000000486f222) *
                2 ^ 720 +
              (0xfffffffffffffffffed67f35ffffffffffffffffefa3717cffffffffffff * 2 ^ 480 +
                (0xffffd6ace30affffffffffffffffb63596d1ffffffffffffffff91de5b71 * 2 ^ 240 +
                  0xffffffffffffffff6d457a3fffffffffffffffff4a818242ffffffffffff))) *
            2 ^ 1200 +
          ((0xffff2a0e5489ffffffffffffffff0b863ea7fffffffffffffffeee827e11 * 2 ^ 240 +
                0xfffffffffffffffed3464374fffffffffffffffeba2da5d7ffffffffffff) *
              2 ^ 720 +
            (0xfffea36e57c0fffffffffffffffe8f193711fffffffffffffffe7d43f389 * 2 ^ 480 +
              (0xfffffffffffffffe6e1d062cfffffffffffffffe61c705f7ffffffffffff * 2 ^ 240 +
                0xfffe5859c439fffffffffffffffe51db3582fffffffffffffffe4e51c90f)))) *
        2 ^ 2400 +
      (((0xfffffffffffffffe4dbee2f8fffffffffffffffe5028a1bcffffffffffff * 2 ^ 240 +
                0xfffe55a18ee9fffffffffffffffe5e35d0d5fffffffffffffffe69ca7d7c) *
              2 ^ 720 +
            (0xfffffffffffffffe77fa5eaffffffffffffffffe880b93d7ffffffffffff * 2 ^ 480 +
              (0xfffe9909ae30fffffffffffffffea9feccfcfffffffffffffffeba363391 * 2 ^ 240 +
                0xfffffffffffffffec961b995fffffffffffffffed78d7bb9ffffffffffff))) *
          2 ^ 1200 +
        ((0xfffee4ec1f8ffffffffffffffffef1a28832fffffffffffffffefdb698ce * 2 ^ 240 +
              0xffffffffffffffff0924be1affffffffffffffff13f0eb8fffffffffffff) *
            2 ^ 720 +
          (0xffff1e26f856ffffffffffffffff27d0342fffffffffffffffff30efefcc * 2 ^ 480 +
            (0xffffffffffffffff39890b32ffffffffffffffff41a1b7b6ffffffffffff * 2 ^ 240 +
              0xffff494205e9ffffffffffffffff506d9c68ffffffffffffffff5728c1e2))))))

/-- The 160 mirrored heights of low row 5 evaluated at 2^96.
Each entry combines 10 consecutive original heights. -/
private def lowRow5Packed : ℤ :=
  -(lowRow5Part0 * 2 ^ 0 + lowRow5Part1 * 2 ^ 9600)

/-- Row 5 of the low comparisons, with stride 10, energy, drop bound
and the outward integer bound on the scaled gamma correction. -/
def lowRow5 : ShortRow :=
  ⟨160, 10, lowRow5Packed, 7285579015, 25001897649254573523400, 66304602598326041414, 6,
    -103719949113072869403725⟩

-- The finite sums and symmetry check visit up to 2100 entries.
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
-- Decode signed digits and check the grouped gamma contribution in the kernel.
/-- The energy, normalized knots and gamma estimate of low row 5 follow
from checking the packed square, the height bound and the signed products. -/
theorem low_row_5_valid : lowRow5.Valid := by exact ShortRow.valid_of_check (by decide +kernel)

/-- Magnitude block 0 of the packed heights for low row 6,
starting at bit 0 of the signed polynomial's absolute value. -/
private def lowRow6Part0 : ℤ :=
  (((((0x00000000000000006c5a4d020000000000000000686ba6b8000000000000 * 2 ^ 240 +
                    0x000064bf70c70000000000000000615325b100000000000000005e2543b6) *
                  2 ^ 720 +
                (0x00000000000000005b345c3c0000000000000000587dda5d000000000000 * 2 ^ 480 +
                  (0x000055ff5f3a000000000000000053b7a992000000000000000051a61a07 * 2 ^ 240 +
                    0x00000000000000004fc94a1f00000000000000004e1f20c6000000000000))) *
              2 ^ 1200 +
            ((0x00004ca647a900000000000000004b5eea8100000000000000004a485640 * 2 ^ 240 +
                  0x000000000000000049614654000000000000000048a89284000000000000) *
                2 ^ 720 +
              (0x0000481e283c000000000000000047c28afe00000000000000004795434e * 2 ^ 480 +
                (0x00000000000000004795434e000000000000000047c28afe000000000000 * 2 ^ 240 +
                  0x0000481e283c000000000000000048a89284000000000000000049614654)))) *
          2 ^ 2400 +
        (((0x00000000000000004a48564000000000000000004b5eea81000000000000 * 2 ^ 240 +
                  0x00004ca647a900000000000000004e1f20c600000000000000004fc94a1f) *
                2 ^ 720 +
              (0x000000000000000051a61a07000000000000000053b7a992000000000000 * 2 ^ 480 +
                (0x000055ff5f3a0000000000000000587dda5d00000000000000005b345c3c * 2 ^ 240 +
                  0x00000000000000005e2543b60000000000000000615325b1000000000000))) *
            2 ^ 1200 +
          ((0x000064bf70c70000000000000000686ba6b800000000000000006c5a4d02 * 2 ^ 240 +
                0x0000000000000000708edf2e0000000000000000750bfed9000000000000) *
              2 ^ 720 +
            (0x000079d3a61900000000000000007ee8bc390000000000000000844f28cc * 2 ^ 480 +
              (0x00000000000000008a0afa030000000000000000901f3c55000000000000 * 2 ^ 240 +
                0x0000968f0be600000000000000009d5f01490000000000000000a4944ca0))))) *
      2 ^ 4800 +
    ((((0x0000000000000000ac334e4e0000000000000000b440325b000000000000 * 2 ^ 240 +
                  0x0000bcbfd5960000000000000000c5b7f2560000000000000000cf305b5c) *
                2 ^ 720 +
              (0x0000000000000000d92b90cb0000000000000000e3b0b74e000000000000 * 2 ^ 480 +
                (0x0000eec90aac0000000000000000fa73baf1000000000000000106b14697 * 2 ^ 240 +
                  0x000000000000000113a341a0000000000000000121821a8b000000000000))) *
            2 ^ 1200 +
          ((0x00013054255700000000000000013fb75ece00000000000000014eee9261 * 2 ^ 240 +
                0x00000000000000015d1042df0000000000000001693f5ad2000000000000) *
              2 ^ 720 +
            (0x000172da9d4800000000000000017996075500000000000000017d695674 * 2 ^ 480 +
              (0x00000000000000017e64af8d00000000000000017c92c0d5000000000000 * 2 ^ 240 +
                0x000177f591ba000000000000000170923df300000000000000016675bc8d)))) *
        2 ^ 2400 +
      (((0x000000000000000159b3efc200000000000000014a654c8d000000000000 * 2 ^ 240 +
                0x000138a0724d000000000000000124906b0d00000000000000010e524a67) *
              2 ^ 720 +
            (0x0000000000000000f61179830000000000000000dc124027000000000000 * 2 ^ 480 +
              (0x0000c090f8770000000000000000a36bd5fb00000000000000008433b4c0 * 2 ^ 240 +
                0x00000000000000006327c1db000000000000000042293622000000000000))) *
          2 ^ 1200 +
        ((0x000024c0295f00000000000000000e5652ba000000000000000000c93743 * 2 ^ 240 +
              0xfffffffffffffffffbbf187efffffffffffffffffca556aeffffffffffff) *
            2 ^ 720 +
          (0xffffff74a256000000000000000000d47a8b0000000000000000008d8fd4 * 2 ^ 480 +
            (0x0000000000000000000b69cf00000000000000000001c9d1000000000000 * 2 ^ 240 +
              0x00000015d86700000000000000000001b98a00000000000000000002ce40))))))

/-- Magnitude block 1 of the packed heights for low row 6,
starting at bit 9600 of the signed polynomial's absolute value. -/
private def lowRow6Part1 : ℤ :=
  (((((0x000000000000000000000000000000000000000000000000000000000000 * 2 ^ 240 +
                    0x000000000000000000000000000000000000000000000000000000000000) *
                  2 ^ 720 +
                (0x000000000000000000000000000000000000000000000000000000000000 * 2 ^ 480 +
                  (0x000000000000000000000000000000000000000000000000000000000000 * 2 ^ 240 +
                    0x000000000000000000000000000000000000000000000000000000000000))) *
              2 ^ 1200 +
            ((0x000000000000000000000000000000000000000000000000000000000000 * 2 ^ 240 +
                  0x000000000000000000000000000000000000000000000000000000000000) *
                2 ^ 720 +
              (0x000000000000000000000000000000000000000000000000000000000000 * 2 ^ 480 +
                (0x000000000000000000000000000000000000000000000000000000000000 * 2 ^ 240 +
                  0x000000000000000000000000000000000000000000000000000000000000)))) *
          2 ^ 2400 +
        (((0x000000000000000000000000000000000000000000000000000000000000 * 2 ^ 240 +
                  0x000000000000000000000000000000000000000000000000000000000000) *
                2 ^ 720 +
              (0x000000000000000000000000000000000000000000000000000000000000 * 2 ^ 480 +
                (0x000000000000000000000000000000000000000000000000000000000000 * 2 ^ 240 +
                  0x000000000000000000000000000000000000000000000000000000000000))) *
            2 ^ 1200 +
          ((0x000000000000000000000000000000000000000000000000000000000000 * 2 ^ 240 +
                0x00000000000000000002ce4000000000000000000001b98a000000000000) *
              2 ^ 720 +
            (0x00000015d86700000000000000000001c9d10000000000000000000b69cf * 2 ^ 480 +
              (0x0000000000000000008d8fd4000000000000000000d47a8affffffffffff * 2 ^ 240 +
                0xffffff74a255fffffffffffffffffca556aefffffffffffffffffbbf187f))))) *
      2 ^ 4800 +
    ((((0x000000000000000000c9374400000000000000000e5652ba000000000000 * 2 ^ 240 +
                  0x000024c0295f00000000000000004229362200000000000000006327c1db) *
                2 ^ 720 +
              (0x00000000000000008433b4c00000000000000000a36bd5fb000000000000 * 2 ^ 480 +
                (0x0000c090f8770000000000000000dc1240270000000000000000f6117983 * 2 ^ 240 +
                  0x00000000000000010e524a67000000000000000124906b0d000000000000))) *
            2 ^ 1200 +
          ((0x000138a0724d00000000000000014a654c8d000000000000000159b3efc2 * 2 ^ 240 +
                0x00000000000000016675bc8d000000000000000170923df3000000000000) *
              2 ^ 720 +
            (0x000177f591ba00000000000000017c92c0d500000000000000017e64af8d * 2 ^ 480 +
              (0x00000000000000017d695674000000000000000179960755000000000000 * 2 ^ 240 +
                0x000172da9d480000000000000001693f5ad200000000000000015d1042df)))) *
        2 ^ 2400 +
      (((0x00000000000000014eee926100000000000000013fb75ece000000000000 * 2 ^ 240 +
                0x000130542557000000000000000121821a8b000000000000000113a341a0) *
              2 ^ 720 +
            (0x000000000000000106b146970000000000000000fa73baf1000000000000 * 2 ^ 480 +
              (0x0000eec90aac0000000000000000e3b0b74e0000000000000000d92b90cb * 2 ^ 240 +
                0x0000000000000000cf305b5c0000000000000000c5b7f256000000000000))) *
          2 ^ 1200 +
        ((0x0000bcbfd5960000000000000000b440325b0000000000000000ac334e4e * 2 ^ 240 +
              0x0000000000000000a4944ca000000000000000009d5f0149000000000000) *
            2 ^ 720 +
          (0x0000968f0be60000000000000000901f3c5500000000000000008a0afa03 * 2 ^ 480 +
            (0x0000000000000000844f28cc00000000000000007ee8bc39000000000000 * 2 ^ 240 +
              0x000079d3a6190000000000000000750bfed90000000000000000708edf2e))))))

/-- The 160 mirrored heights of low row 6 evaluated at 2^96.
Each entry combines 10 consecutive original heights. -/
private def lowRow6Packed : ℤ :=
  (lowRow6Part0 * 2 ^ 0 + lowRow6Part1 * 2 ^ 9600)

/-- Row 6 of the low comparisons, with stride 10, energy, drop bound
and the outward integer bound on the scaled gamma correction. -/
def lowRow6 : ShortRow :=
  ⟨160, 10, lowRow6Packed, 6415495053, 18765025581899938818200, 52577037612667074837, 6,
    -76345299490945658338115⟩

-- The finite sums and symmetry check visit up to 2100 entries.
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
-- Decode signed digits and check the grouped gamma contribution in the kernel.
/-- The energy, normalized knots and gamma estimate of low row 6 follow
from checking the packed square, the height bound and the signed products. -/
theorem low_row_6_valid : lowRow6.Valid := by exact ShortRow.valid_of_check (by decide +kernel)

/-- Magnitude block 0 of the packed heights for low row 11,
starting at bit 0 of the signed polynomial's absolute value. -/
private def lowRow11Part0 : ℤ :=
  (((((0x0000000000000000d62500e30000000000000000ce6012aa000000000000 * 2 ^ 240 +
                    0x0000c71e7dfb0000000000000000c05a2f250000000000000000ba1170e3) *
                  2 ^ 720 +
                (0x0000000000000000b441831d0000000000000000aee55771000000000000 * 2 ^ 480 +
                  (0x0000a9f765e10000000000000000a57522ca0000000000000000a15ed738 * 2 ^ 240 +
                    0x00000000000000009db0e8ea00000000000000009a667e38000000000000))) *
              2 ^ 1200 +
            ((0x0000977dc183000000000000000094f61a0d000000000000000092d02dfd * 2 ^ 240 +
                  0x00000000000000009107e8dc00000000000000008f9a6780000000000000) *
                2 ^ 720 +
              (0x00008e88b36400000000000000008dd3aee500000000000000008d7aae85 * 2 ^ 480 +
                (0x00000000000000008d7aae8500000000000000008dd3aee5000000000000 * 2 ^ 240 +
                  0x00008e88b36400000000000000008f9a678000000000000000009107e8dc)))) *
          2 ^ 2400 +
        (((0x000000000000000092d02dfd000000000000000094f61a0d000000000000 * 2 ^ 240 +
                  0x0000977dc18300000000000000009a667e3800000000000000009db0e8ea) *
                2 ^ 720 +
              (0x0000000000000000a15ed7380000000000000000a57522ca000000000000 * 2 ^ 480 +
                (0x0000a9f765e10000000000000000aee557710000000000000000b441831d * 2 ^ 240 +
                  0x0000000000000000ba1170e30000000000000000c05a2f25000000000000))) *
            2 ^ 1200 +
          ((0x0000c71e7dfb0000000000000000ce6012aa0000000000000000d62500e3 * 2 ^ 240 +
                0x0000000000000000de74674c0000000000000000e75365fd000000000000) *
              2 ^ 720 +
            (0x0000f0c66b890000000000000000fad143960000000000000001057cd056 * 2 ^ 480 +
              (0x000000000000000110d200b800000000000000011cd7e0aa000000000000 * 2 ^ 240 +
                0x00012993fb02000000000000000136ff52b80000000000000001452042f9))))) *
      2 ^ 4800 +
    ((((0x0000000000000001541d80da0000000000000001642f7cef000000000000 * 2 ^ 240 +
                  0x0001756ee5f500000000000000018791beb0000000000000000199e3e296) *
                2 ^ 720 +
              (0x0000000000000001ab6c13600000000000000001bb2bc383000000000000 * 2 ^ 480 +
                (0x0001c85658af0000000000000001d26c86a40000000000000001d93f9adc * 2 ^ 240 +
                  0x0000000000000001dcdb63680000000000000001dd5f435c000000000000))) *
            2 ^ 1200 +
          ((0x0001dade60cf0000000000000001d555e49a0000000000000001ccbc41fd * 2 ^ 240 +
                0x0000000000000001c11466bc0000000000000001b26e19e8000000000000) *
              2 ^ 720 +
            (0x0001a0e6966a00000000000000018ca1ad1c000000000000000175bb552f * 2 ^ 480 +
              (0x00000000000000015c5865a80000000000000001409b472a000000000000 * 2 ^ 240 +
                0x000122ccf8660000000000000001035513e50000000000000000e247b735)))) *
        2 ^ 2400 +
      (((0x0000000000000000bf2a8f1a000000000000000099740cb5000000000000 * 2 ^ 240 +
                0x000071c83e7300000000000000004add3d8d000000000000000028c62b56) *
              2 ^ 720 +
            (0x00000000000000000f3b8a1d00000000000000000041b820ffffffffffff * 2 ^ 480 +
              (0xfffffb1baf20fffffffffffffffffc5d3c11ffffffffffffffffff6b70e5 * 2 ^ 240 +
                0x000000000000000000fe5159000000000000000000bd02d9000000000000))) *
          2 ^ 1200 +
        ((0x000000104ba9fffffffffffffffffff2f66d00000000000000000008c0ca * 2 ^ 240 +
              0x00000000000000000013fcdffffffffffffffffffffba2a5ffffffffffff) *
            2 ^ 720 +
          (0xfffffffc71e10000000000000000000a2ce600000000000000000000fee5 * 2 ^ 480 +
            (0xfffffffffffffffffff74b3afffffffffffffffffffec71f000000000000 * 2 ^ 240 +
              0x0000000d143bfffffffffffffffffff805be000000000000000000007b4e))))))

/-- Magnitude block 1 of the packed heights for low row 11,
starting at bit 9600 of the signed polynomial's absolute value. -/
private def lowRow11Part1 : ℤ :=
  (((((0x000000000000000000000000000000000000000000000000000000000000 * 2 ^ 240 +
                    0x000000000000000000000000000000000000000000000000000000000000) *
                  2 ^ 720 +
                (0x000000000000000000000000000000000000000000000000000000000000 * 2 ^ 480 +
                  (0x000000000000000000000000000000000000000000000000000000000000 * 2 ^ 240 +
                    0x000000000000000000000000000000000000000000000000000000000000))) *
              2 ^ 1200 +
            ((0x000000000000000000000000000000000000000000000000000000000000 * 2 ^ 240 +
                  0x000000000000000000000000000000000000000000000000000000000000) *
                2 ^ 720 +
              (0x000000000000000000000000000000000000000000000000000000000000 * 2 ^ 480 +
                (0x000000000000000000000000000000000000000000000000000000000000 * 2 ^ 240 +
                  0x000000000000000000000000000000000000000000000000000000000000)))) *
          2 ^ 2400 +
        (((0x000000000000000000000000000000000000000000000000000000000000 * 2 ^ 240 +
                  0x000000000000000000000000000000000000000000000000000000000000) *
                2 ^ 720 +
              (0x000000000000000000000000000000000000000000000000000000000000 * 2 ^ 480 +
                (0x000000000000000000000000000000000000000000000000000000000000 * 2 ^ 240 +
                  0x000000000000000000000000000000000000000000000000000000000000))) *
            2 ^ 1200 +
          ((0x000000000000000000000000000000000000000000000000000000000000 * 2 ^ 240 +
                0x000000000000000000007b4dfffffffffffffffffff805be000000000000) *
              2 ^ 720 +
            (0x0000000d143bfffffffffffffffffffec71efffffffffffffffffff74b3b * 2 ^ 480 +
              (0x00000000000000000000fee60000000000000000000a2ce5ffffffffffff * 2 ^ 240 +
                0xfffffffc71e0fffffffffffffffffffba2a600000000000000000013fce0))))) *
      2 ^ 4800 +
    ((((0x00000000000000000008c0c9fffffffffffffffffff2f66d000000000000 * 2 ^ 240 +
                  0x000000104baa000000000000000000bd02d9000000000000000000fe5158) *
                2 ^ 720 +
              (0xffffffffffffffffff6b70e4fffffffffffffffffc5d3c11ffffffffffff * 2 ^ 480 +
                (0xfffffb1baf2100000000000000000041b82100000000000000000f3b8a1d * 2 ^ 240 +
                  0x000000000000000028c62b5600000000000000004add3d8d000000000000))) *
            2 ^ 1200 +
          ((0x000071c83e73000000000000000099740cb50000000000000000bf2a8f1a * 2 ^ 240 +
                0x0000000000000000e247b7350000000000000001035513e5000000000000) *
              2 ^ 720 +
            (0x000122ccf8660000000000000001409b472a00000000000000015c5865a8 * 2 ^ 480 +
              (0x000000000000000175bb552f00000000000000018ca1ad1c000000000000 * 2 ^ 240 +
                0x0001a0e6966a0000000000000001b26e19e80000000000000001c11466bc)))) *
        2 ^ 2400 +
      (((0x0000000000000001ccbc41fd0000000000000001d555e49a000000000000 * 2 ^ 240 +
                0x0001dade60cf0000000000000001dd5f435c0000000000000001dcdb6368) *
              2 ^ 720 +
            (0x0000000000000001d93f9adc0000000000000001d26c86a4000000000000 * 2 ^ 480 +
              (0x0001c85658af0000000000000001bb2bc3830000000000000001ab6c1360 * 2 ^ 240 +
                0x000000000000000199e3e29600000000000000018791beb0000000000000))) *
          2 ^ 1200 +
        ((0x0001756ee5f50000000000000001642f7cef0000000000000001541d80da * 2 ^ 240 +
              0x0000000000000001452042f9000000000000000136ff52b8000000000000) *
            2 ^ 720 +
          (0x00012993fb0200000000000000011cd7e0aa000000000000000110d200b8 * 2 ^ 480 +
            (0x0000000000000001057cd0560000000000000000fad14396000000000000 * 2 ^ 240 +
              0x0000f0c66b890000000000000000e75365fd0000000000000000de74674c))))))

/-- The 160 mirrored heights of low row 11 evaluated at 2^96.
Each entry combines 10 consecutive original heights. -/
private def lowRow11Packed : ℤ :=
  (lowRow11Part0 * 2 ^ 0 + lowRow11Part1 * 2 ^ 9600)

/-- Row 11 of the low comparisons, with stride 10, energy, drop bound
and the outward integer bound on the scaled gamma correction. -/
def lowRow11 : ShortRow :=
  ⟨160, 10, lowRow11Packed, 8008975196, 31051491818910342526260, 78521366546322992587, 6,
    -130669955535592208419105⟩

-- The finite sums and symmetry check visit up to 2100 entries.
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
-- Decode signed digits and check the grouped gamma contribution in the kernel.
/-- The energy, normalized knots and gamma estimate of low row 11 follow
from checking the packed square, the height bound and the signed products. -/
theorem low_row_11_valid : lowRow11.Valid := by exact ShortRow.valid_of_check (by decide +kernel)

/-- Magnitude block 0 of the packed heights for low row 12,
starting at bit 0 of the signed polynomial's absolute value. -/
private def lowRow12Part0 : ℤ :=
  (((((0xffffffffffffffff463eb6dfffffffffffffffff4cfe24feffffffffffff * 2 ^ 240 +
                    0xffff5349fcb9ffffffffffffffff5925bb06ffffffffffffffff5e983727) *
                  2 ^ 720 +
                (0xffffffffffffffff63a3cc8effffffffffffffff684b5aecffffffffffff * 2 ^ 480 +
                  (0xffff6c91403bffffffffffffffff7077f79bffffffffffffffff7403aa5e * 2 ^ 240 +
                    0xffffffffffffffff77371e22ffffffffffffffff7a119477ffffffffffff))) *
              2 ^ 1200 +
            ((0xffff7c95d980ffffffffffffffff7ec620e8ffffffffffffffff80a5343b * 2 ^ 240 +
                  0xffffffffffffffff8232296cffffffffffffffff836dd64bffffffffffff) *
                2 ^ 720 +
              (0xffff84598f74ffffffffffffffff84f6a6eeffffffffffffffff85464305 * 2 ^ 480 +
                (0xffffffffffffffff85464305ffffffffffffffff84f6a6eeffffffffffff * 2 ^ 240 +
                  0xffff84598f74ffffffffffffffff836dd64bffffffffffffffff8232296c)))) *
          2 ^ 2400 +
        (((0xffffffffffffffff80a5343bffffffffffffffff7ec620e8ffffffffffff * 2 ^ 240 +
                  0xffff7c95d980ffffffffffffffff7a119477ffffffffffffffff77371e22) *
                2 ^ 720 +
              (0xffffffffffffffff7403aa5effffffffffffffff7077f79bffffffffffff * 2 ^ 480 +
                (0xffff6c91403bffffffffffffffff684b5aecffffffffffffffff63a3cc8e * 2 ^ 240 +
                  0xffffffffffffffff5e983727ffffffffffffffff5925bb06ffffffffffff))) *
            2 ^ 1200 +
          ((0xffff5349fcb9ffffffffffffffff4cfe24feffffffffffffffff463eb6df * 2 ^ 240 +
                0xffffffffffffffff3f08ea5bffffffffffffffff37577ed0ffffffffffff) *
              2 ^ 720 +
            (0xffff2f254e1dffffffffffffffff266e8e5fffffffffffffffff1d2cf196 * 2 ^ 480 +
              (0xffffffffffffffff135d3338ffffffffffffffff08f755beffffffffffff * 2 ^ 240 +
                0xfffefdf18103fffffffffffffffef24181b4fffffffffffffffee5e3b51f))))) *
      2 ^ 4800 +
    ((((0xfffffffffffffffed8dc85e9fffffffffffffffecb29eb88ffffffffffff * 2 ^ 240 +
                  0xfffebca2324cfffffffffffffffead09ffc0fffffffffffffffe9c5d14fd) *
                2 ^ 720 +
              (0xfffffffffffffffe8af3c3c8fffffffffffffffe7983c91bffffffffffff * 2 ^ 480 +
                (0xfffe690633eefffffffffffffffe5a74d55efffffffffffffffe4e82570e * 2 ^ 240 +
                  0xfffffffffffffffe4593a03afffffffffffffffe3fcf1f37ffffffffffff))) *
            2 ^ 1200 +
          ((0xfffe3d20368cfffffffffffffffe3d6c5b7ffffffffffffffffe40b7728f * 2 ^ 240 +
                0xfffffffffffffffe4705525cfffffffffffffffe5053df0fffffffffffff) *
              2 ^ 720 +
            (0xfffe5c8f76fffffffffffffffffe6ba93b25fffffffffffffffe7d6a5d9a * 2 ^ 480 +
              (0xfffffffffffffffe91c2dae6fffffffffffffffea8a2e8ffffffffffffff * 2 ^ 240 +
                0xfffec1e497eafffffffffffffffedd6c34eafffffffffffffffefabe9a5a)))) *
        2 ^ 2400 +
      (((0xffffffffffffffff19a2be9effffffffffffffff3a437bb8ffffffffffff * 2 ^ 240 +
                0xffff5d2dd7f3ffffffffffffffff82642f05ffffffffffffffffa83a19b5) *
              2 ^ 720 +
            (0xffffffffffffffffcb52d4dfffffffffffffffffe7ba300cffffffffffff * 2 ^ 480 +
              (0xfffffa98480300000000000000000397d9570000000000000000049e64a4 * 2 ^ 240 +
                0x000000000000000001c70cc9ffffffffffffffffff6f987effffffffffff))) *
          2 ^ 1200 +
        ((0xffffff123879ffffffffffffffffffb3bb9e0000000000000000000cbddf * 2 ^ 240 +
              0xfffffffffffffffffffc7c96ffffffffffffffffffed42caffffffffffff) *
            2 ^ 720 +
          (0xfffffffdcb6300000000000000000002652ffffffffffffffffffffc8918 * 2 ^ 480 +
            (0xfffffffffffffffffffbddc7000000000000000000074b5dffffffffffff * 2 ^ 240 +
              0xfffffffc08d5fffffffffffffffffffcde2a000000000000000000030c38))))))

/-- Magnitude block 1 of the packed heights for low row 12,
starting at bit 9600 of the signed polynomial's absolute value. -/
private def lowRow12Part1 : ℤ :=
  (((((0x000000000000000000000000000000000000000000000000000000000000 * 2 ^ 240 +
                    0x000000000000000000000000000000000000000000000000000000000000) *
                  2 ^ 720 +
                (0x000000000000000000000000000000000000000000000000000000000000 * 2 ^ 480 +
                  (0x000000000000000000000000000000000000000000000000000000000000 * 2 ^ 240 +
                    0x000000000000000000000000000000000000000000000000000000000000))) *
              2 ^ 1200 +
            ((0x000000000000000000000000000000000000000000000000000000000000 * 2 ^ 240 +
                  0x000000000000000000000000000000000000000000000000000000000000) *
                2 ^ 720 +
              (0x000000000000000000000000000000000000000000000000000000000000 * 2 ^ 480 +
                (0x000000000000000000000000000000000000000000000000000000000000 * 2 ^ 240 +
                  0x000000000000000000000000000000000000000000000000000000000000)))) *
          2 ^ 2400 +
        (((0x000000000000000000000000000000000000000000000000000000000000 * 2 ^ 240 +
                  0x000000000000000000000000000000000000000000000000000000000000) *
                2 ^ 720 +
              (0x000000000000000000000000000000000000000000000000000000000000 * 2 ^ 480 +
                (0x000000000000000000000000000000000000000000000000000000000000 * 2 ^ 240 +
                  0x000000000000000000000000000000000000000000000000000000000000))) *
            2 ^ 1200 +
          ((0x000000000000000000000000000000000000000000000000000000000000 * 2 ^ 240 +
                0x000000000000000000030c37fffffffffffffffffffcde29ffffffffffff) *
              2 ^ 720 +
            (0xfffffffc08d6000000000000000000074b5dfffffffffffffffffffbddc6 * 2 ^ 480 +
              (0xfffffffffffffffffffc891900000000000000000002652fffffffffffff * 2 ^ 240 +
                0xfffffffdcb62ffffffffffffffffffed42cafffffffffffffffffffc7c97))))) *
      2 ^ 4800 +
    ((((0x0000000000000000000cbddfffffffffffffffffffb3bb9dffffffffffff * 2 ^ 240 +
                  0xffffff123879ffffffffffffffffff6f987f000000000000000001c70cca) *
                2 ^ 720 +
              (0x0000000000000000049e64a400000000000000000397d956ffffffffffff * 2 ^ 480 +
                (0xfffffa984802ffffffffffffffffe7ba300cffffffffffffffffcb52d4df * 2 ^ 240 +
                  0xffffffffffffffffa83a19b5ffffffffffffffff82642f05ffffffffffff))) *
            2 ^ 1200 +
          ((0xffff5d2dd7f3ffffffffffffffff3a437bb8ffffffffffffffff19a2be9e * 2 ^ 240 +
                0xfffffffffffffffefabe9a5afffffffffffffffedd6c34eaffffffffffff) *
              2 ^ 720 +
            (0xfffec1e497eafffffffffffffffea8a2e8fffffffffffffffffe91c2dae6 * 2 ^ 480 +
              (0xfffffffffffffffe7d6a5d9afffffffffffffffe6ba93b25ffffffffffff * 2 ^ 240 +
                0xfffe5c8f76fffffffffffffffffe5053df0ffffffffffffffffe4705525c)))) *
        2 ^ 2400 +
      (((0xfffffffffffffffe40b7728ffffffffffffffffe3d6c5b7fffffffffffff * 2 ^ 240 +
                0xfffe3d20368cfffffffffffffffe3fcf1f37fffffffffffffffe4593a03a) *
              2 ^ 720 +
            (0xfffffffffffffffe4e82570efffffffffffffffe5a74d55effffffffffff * 2 ^ 480 +
              (0xfffe690633eefffffffffffffffe7983c91bfffffffffffffffe8af3c3c8 * 2 ^ 240 +
                0xfffffffffffffffe9c5d14fdfffffffffffffffead09ffc0ffffffffffff))) *
          2 ^ 1200 +
        ((0xfffebca2324cfffffffffffffffecb29eb88fffffffffffffffed8dc85e9 * 2 ^ 240 +
              0xfffffffffffffffee5e3b51ffffffffffffffffef24181b4ffffffffffff) *
            2 ^ 720 +
          (0xfffefdf18103ffffffffffffffff08f755beffffffffffffffff135d3338 * 2 ^ 480 +
            (0xffffffffffffffff1d2cf196ffffffffffffffff266e8e5fffffffffffff * 2 ^ 240 +
              0xffff2f254e1dffffffffffffffff37577ed0ffffffffffffffff3f08ea5b))))))

/-- The 160 mirrored heights of low row 12 evaluated at 2^96.
Each entry combines 10 consecutive original heights. -/
private def lowRow12Packed : ℤ :=
  -(lowRow12Part0 * 2 ^ 0 + lowRow12Part1 * 2 ^ 9600)

/-- Row 12 of the low comparisons, with stride 10, energy, drop bound
and the outward integer bound on the scaled gamma correction. -/
def lowRow12 : ShortRow :=
  ⟨160, 10, lowRow12Packed, 7564413299, 27329364474057065720840, 70787037260545310945, 6,
    -114217036195895304094807⟩

-- The finite sums and symmetry check visit up to 2100 entries.
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
-- Decode signed digits and check the grouped gamma contribution in the kernel.
/-- The energy, normalized knots and gamma estimate of low row 12 follow
from checking the packed square, the height bound and the signed products. -/
theorem low_row_12_valid : lowRow12.Valid := by exact ShortRow.valid_of_check (by decide +kernel)

/-- Magnitude block 0 of the packed heights for low row 14,
starting at bit 0 of the signed polynomial's absolute value. -/
private def lowRow14Part0 : ℤ :=
  (((((0xffffffffffffffff779fea47ffffffffffffffff7c934697ffffffffffff * 2 ^ 240 +
                    0xffff8132ab57ffffffffffffffff8581566cffffffffffffffff898178e9) *
                  2 ^ 720 +
                (0xffffffffffffffff8d355acaffffffffffffffff909fab6fffffffffffff * 2 ^ 480 +
                  (0xffff93c32386ffffffffffffffff96a18191ffffffffffffffff993c0634 * 2 ^ 240 +
                    0xffffffffffffffff9b947e57ffffffffffffffff9dacf8d7ffffffffffff))) *
              2 ^ 1200 +
            ((0xffff9f86dc52ffffffffffffffffa122d998ffffffffffffffffa281ab2c * 2 ^ 240 +
                  0xffffffffffffffffa3a4ad60ffffffffffffffffa48d0111ffffffffffff) *
                2 ^ 720 +
              (0xffffa53ae3c6ffffffffffffffffa5ae4a11ffffffffffffffffa5e79d36 * 2 ^ 480 +
                (0xffffffffffffffffa5e79d36ffffffffffffffffa5ae4a11ffffffffffff * 2 ^ 240 +
                  0xffffa53ae3c6ffffffffffffffffa48d0111ffffffffffffffffa3a4ad60)))) *
          2 ^ 2400 +
        (((0xffffffffffffffffa281ab2cffffffffffffffffa122d998ffffffffffff * 2 ^ 240 +
                  0xffff9f86dc52ffffffffffffffff9dacf8d7ffffffffffffffff9b947e57) *
                2 ^ 720 +
              (0xffffffffffffffff993c0634ffffffffffffffff96a18191ffffffffffff * 2 ^ 480 +
                (0xffff93c32386ffffffffffffffff909fab6fffffffffffffffff8d355aca * 2 ^ 240 +
                  0xffffffffffffffff898178e9ffffffffffffffff8581566cffffffffffff))) *
            2 ^ 1200 +
          ((0xffff8132ab57ffffffffffffffff7c934697ffffffffffffffff779fea47 * 2 ^ 240 +
                0xffffffffffffffff7254fe78ffffffffffffffff6caf07dfffffffffffff) *
              2 ^ 720 +
            (0xffff66aafbf0ffffffffffffffff6045359dffffffffffffffff597918d6 * 2 ^ 480 +
              (0xffffffffffffffff5241df8bffffffffffffffff4a9b7a42ffffffffffff * 2 ^ 240 +
                0xffff4280d196ffffffffffffffff39ee3a91ffffffffffffffff30dc231a))))) *
      2 ^ 4800 +
    ((((0xffffffffffffffff2745902cffffffffffffffff1d25d8b2ffffffffffff * 2 ^ 240 +
                  0xffff127335ffffffffffffffffff0725cce4fffffffffffffffefb405280) *
                2 ^ 720 +
              (0xfffffffffffffffeeec3d9d3fffffffffffffffee1954b85ffffffffffff * 2 ^ 480 +
                (0xfffed37ec000fffffffffffffffec464bedbfffffffffffffffeb484062c * 2 ^ 240 +
                  0xfffffffffffffffea4801d61fffffffffffffffe953e9031ffffffffffff))) *
            2 ^ 1200 +
          ((0xfffe87ab0472fffffffffffffffe7c80b2d4fffffffffffffffe742cc5ad * 2 ^ 240 +
                0xfffffffffffffffe6ecf9be2fffffffffffffffe6c5e250affffffffffff) *
              2 ^ 720 +
            (0xfffe6cc71263fffffffffffffffe7003f082fffffffffffffffe7615fe4a * 2 ^ 480 +
              (0xfffffffffffffffe7efbe42afffffffffffffffe8aa25d6dffffffffffff * 2 ^ 240 +
                0xfffe98f322d1fffffffffffffffea9d1275cfffffffffffffffebd1aefb8)))) *
        2 ^ 2400 +
      (((0xfffffffffffffffed2b8b754fffffffffffffffeea89bea9ffffffffffff * 2 ^ 240 +
                0xffff0454db6fffffffffffffffff1fc2d044ffffffffffffffff3caf6578) *
              2 ^ 720 +
            (0xffffffffffffffff5b62a81cffffffffffffffff7c510a66ffffffffffff * 2 ^ 480 +
              (0xffff9ee83ac0ffffffffffffffffc0c166c4ffffffffffffffffde3f2754 * 2 ^ 240 +
                0xfffffffffffffffff408cb7b000000000000000000834c9d000000000000))) *
          2 ^ 1200 +
        ((0x000004755352000000000000000002fed7870000000000000000003e0e40 * 2 ^ 240 +
              0xffffffffffffffffff0fcb45ffffffffffffffffff7b3a9c000000000000) *
            2 ^ 720 +
          (0x00000006c29500000000000000000008916fffffffffffffffffffe8f39a * 2 ^ 480 +
            (0xfffffffffffffffffffb755b000000000000000000038b84ffffffffffff * 2 ^ 240 +
              0xfffffffa7bf600000000000000000000433b000000000000000000003718))))))

/-- Magnitude block 1 of the packed heights for low row 14,
starting at bit 9600 of the signed polynomial's absolute value. -/
private def lowRow14Part1 : ℤ :=
  (((((0x000000000000000000000000000000000000000000000000000000000000 * 2 ^ 240 +
                    0x000000000000000000000000000000000000000000000000000000000000) *
                  2 ^ 720 +
                (0x000000000000000000000000000000000000000000000000000000000000 * 2 ^ 480 +
                  (0x000000000000000000000000000000000000000000000000000000000000 * 2 ^ 240 +
                    0x000000000000000000000000000000000000000000000000000000000000))) *
              2 ^ 1200 +
            ((0x000000000000000000000000000000000000000000000000000000000000 * 2 ^ 240 +
                  0x000000000000000000000000000000000000000000000000000000000000) *
                2 ^ 720 +
              (0x000000000000000000000000000000000000000000000000000000000000 * 2 ^ 480 +
                (0x000000000000000000000000000000000000000000000000000000000000 * 2 ^ 240 +
                  0x000000000000000000000000000000000000000000000000000000000000)))) *
          2 ^ 2400 +
        (((0x000000000000000000000000000000000000000000000000000000000000 * 2 ^ 240 +
                  0x000000000000000000000000000000000000000000000000000000000000) *
                2 ^ 720 +
              (0x000000000000000000000000000000000000000000000000000000000000 * 2 ^ 480 +
                (0x000000000000000000000000000000000000000000000000000000000000 * 2 ^ 240 +
                  0x000000000000000000000000000000000000000000000000000000000000))) *
            2 ^ 1200 +
          ((0x000000000000000000000000000000000000000000000000000000000000 * 2 ^ 240 +
                0x00000000000000000000371800000000000000000000433affffffffffff) *
              2 ^ 720 +
            (0xfffffffa7bf6000000000000000000038b84fffffffffffffffffffb755a * 2 ^ 480 +
              (0xffffffffffffffffffe8f39b000000000000000000089170000000000000 * 2 ^ 240 +
                0x00000006c294ffffffffffffffffff7b3a9bffffffffffffffffff0fcb46))))) *
      2 ^ 4800 +
    ((((0x0000000000000000003e0e41000000000000000002fed787000000000000 * 2 ^ 240 +
                  0x000004755352000000000000000000834c9cfffffffffffffffff408cb7a) *
                2 ^ 720 +
              (0xffffffffffffffffde3f2754ffffffffffffffffc0c166c4ffffffffffff * 2 ^ 480 +
                (0xffff9ee83ac0ffffffffffffffff7c510a66ffffffffffffffff5b62a81c * 2 ^ 240 +
                  0xffffffffffffffff3caf6578ffffffffffffffff1fc2d044ffffffffffff))) *
            2 ^ 1200 +
          ((0xffff0454db6ffffffffffffffffeea89bea9fffffffffffffffed2b8b754 * 2 ^ 240 +
                0xfffffffffffffffebd1aefb8fffffffffffffffea9d1275cffffffffffff) *
              2 ^ 720 +
            (0xfffe98f322d1fffffffffffffffe8aa25d6dfffffffffffffffe7efbe42a * 2 ^ 480 +
              (0xfffffffffffffffe7615fe4afffffffffffffffe7003f082ffffffffffff * 2 ^ 240 +
                0xfffe6cc71263fffffffffffffffe6c5e250afffffffffffffffe6ecf9be2)))) *
        2 ^ 2400 +
      (((0xfffffffffffffffe742cc5adfffffffffffffffe7c80b2d4ffffffffffff * 2 ^ 240 +
                0xfffe87ab0472fffffffffffffffe953e9031fffffffffffffffea4801d61) *
              2 ^ 720 +
            (0xfffffffffffffffeb484062cfffffffffffffffec464bedbffffffffffff * 2 ^ 480 +
              (0xfffed37ec000fffffffffffffffee1954b85fffffffffffffffeeec3d9d3 * 2 ^ 240 +
                0xfffffffffffffffefb405280ffffffffffffffff0725cce4ffffffffffff))) *
          2 ^ 1200 +
        ((0xffff127335ffffffffffffffffff1d25d8b2ffffffffffffffff2745902c * 2 ^ 240 +
              0xffffffffffffffff30dc231affffffffffffffff39ee3a91ffffffffffff) *
            2 ^ 720 +
          (0xffff4280d196ffffffffffffffff4a9b7a42ffffffffffffffff5241df8b * 2 ^ 480 +
            (0xffffffffffffffff597918d6ffffffffffffffff6045359dffffffffffff * 2 ^ 240 +
              0xffff66aafbf0ffffffffffffffff6caf07dfffffffffffffffff7254fe78))))))

/-- The 160 mirrored heights of low row 14 evaluated at 2^96.
Each entry combines 10 consecutive original heights. -/
private def lowRow14Packed : ℤ :=
  -(lowRow14Part0 * 2 ^ 0 + lowRow14Part1 * 2 ^ 9600)

/-- Row 14 of the low comparisons, with stride 10, energy, drop bound
and the outward integer bound on the scaled gamma correction. -/
def lowRow14 : ShortRow :=
  ⟨160, 10, lowRow14Packed, 6771825397, 21325213462033190846880, 57855291320136767693, 6,
    -87801853437205571908022⟩

-- The finite sums and symmetry check visit up to 2100 entries.
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
-- Decode signed digits and check the grouped gamma contribution in the kernel.
/-- The energy, normalized knots and gamma estimate of low row 14 follow
from checking the packed square, the height bound and the signed products. -/
theorem low_row_14_valid : lowRow14.Valid := by exact ShortRow.valid_of_check (by decide +kernel)

/-- Magnitude block 0 of the packed heights for low row 19,
starting at bit 0 of the signed polynomial's absolute value. -/
private def lowRow19Part0 : ℤ :=
  (((((0x0000000000000001038349ac0000000000000000fa1842b0000000000000 * 2 ^ 240 +
                    0x0000f14de3290000000000000000e91c59340000000000000000e17f015d) *
                  2 ^ 720 +
                (0x0000000000000000da733c500000000000000000d3f3e9af000000000000 * 2 ^ 480 +
                  (0x0000cdfb28370000000000000000c884dcc50000000000000000c390cb4b * 2 ^ 240 +
                    0x0000000000000000bf1a847c0000000000000000bb1d9e6a000000000000))) *
              2 ^ 1200 +
            ((0x0000b79753590000000000000000b48751450000000000000000b1ebfe14 * 2 ^ 240 +
                  0x0000000000000000afc261510000000000000000ae081455000000000000) *
                2 ^ 720 +
              (0x0000acbcdaa90000000000000000abe1611d0000000000000000ab74b51d * 2 ^ 480 +
                (0x0000000000000000ab74b51d0000000000000000abe1611d000000000000 * 2 ^ 240 +
                  0x0000acbcdaa90000000000000000ae0814550000000000000000afc26151)))) *
          2 ^ 2400 +
        (((0x0000000000000000b1ebfe140000000000000000b4875145000000000000 * 2 ^ 240 +
                  0x0000b79753590000000000000000bb1d9e6a0000000000000000bf1a847c) *
                2 ^ 720 +
              (0x0000000000000000c390cb4b0000000000000000c884dcc5000000000000 * 2 ^ 480 +
                (0x0000cdfb28370000000000000000d3f3e9af0000000000000000da733c50 * 2 ^ 240 +
                  0x0000000000000000e17f015d0000000000000000e91c5934000000000000))) *
            2 ^ 1200 +
          ((0x0000f14de3290000000000000000fa1842b00000000000000001038349ac * 2 ^ 240 +
                0x00000000000000010d98238b000000000000000118588df8000000000000) *
              2 ^ 720 +
            (0x000123beb33100000000000000012fd3117e00000000000000013cbb87ae * 2 ^ 480 +
              (0x00000000000000014aa70e9f00000000000000015999b832000000000000 * 2 ^ 240 +
                0x00016945f6e10000000000000001790a370700000000000000018813e325))))) *
      2 ^ 4800 +
    ((((0x0000000000000001959345720000000000000001a0e89743000000000000 * 2 ^ 240 +
                  0x0001a9bbf2d80000000000000001aff4c1d80000000000000001b39c468b) *
                2 ^ 720 +
              (0x0000000000000001b4bf5cb30000000000000001b362dcae000000000000 * 2 ^ 480 +
                (0x0001af8b4cf20000000000000001a9347b460000000000000001a06a457a * 2 ^ 240 +
                  0x0000000000000001952ec397000000000000000187964bdc000000000000))) *
            2 ^ 1200 +
          ((0x000177b0202d000000000000000165982f9b00000000000000015169dfa5 * 2 ^ 240 +
                0x00000000000000013b36d4e9000000000000000123131e12000000000000) *
              2 ^ 720 +
            (0x00010929c2d10000000000000000edd673710000000000000000d13a8846 * 2 ^ 480 +
              (0x0000000000000000b3146fc1000000000000000092e62223000000000000 * 2 ^ 240 +
                0x000070b0bcb300000000000000004e15fbfd00000000000000002e39bf04)))) *
        2 ^ 2400 +
      (((0x000000000000000014af1d9b00000000000000000408618bffffffffffff * 2 ^ 240 +
                0xfffffc97524cfffffffffffffffffc1f698dfffffffffffffffffea4a854) *
              2 ^ 720 +
            (0x0000000000000000009e6d58000000000000000000d71520000000000000 * 2 ^ 480 +
              (0x00000038078affffffffffffffffffe1fdec000000000000000000021c72 * 2 ^ 240 +
                0x0000000000000000001b913f00000000000000000002160dffffffffffff))) *
          2 ^ 1200 +
        ((0xfffffff318bb00000000000000000006b72900000000000000000008bb34 * 2 ^ 240 +
              0xfffffffffffffffffffa5e08fffffffffffffffffff5d78e000000000000) *
            2 ^ 720 +
          (0x000000112eccfffffffffffffffffff87f88fffffffffffffffffffd4e9c * 2 ^ 480 +
            (0xffffffffffffffffffffb289000000000000000000070ac3ffffffffffff * 2 ^ 240 +
              0xfffffffe02b7fffffffffffffffffffa0a5800000000000000000003c74c))))))

/-- Magnitude block 1 of the packed heights for low row 19,
starting at bit 9600 of the signed polynomial's absolute value. -/
private def lowRow19Part1 : ℤ :=
  (((((0x000000000000000000000000000000000000000000000000000000000000 * 2 ^ 240 +
                    0x000000000000000000000000000000000000000000000000000000000000) *
                  2 ^ 720 +
                (0x000000000000000000000000000000000000000000000000000000000000 * 2 ^ 480 +
                  (0x000000000000000000000000000000000000000000000000000000000000 * 2 ^ 240 +
                    0x000000000000000000000000000000000000000000000000000000000000))) *
              2 ^ 1200 +
            ((0x000000000000000000000000000000000000000000000000000000000000 * 2 ^ 240 +
                  0x000000000000000000000000000000000000000000000000000000000000) *
                2 ^ 720 +
              (0x000000000000000000000000000000000000000000000000000000000000 * 2 ^ 480 +
                (0x000000000000000000000000000000000000000000000000000000000000 * 2 ^ 240 +
                  0x000000000000000000000000000000000000000000000000000000000000)))) *
          2 ^ 2400 +
        (((0x000000000000000000000000000000000000000000000000000000000000 * 2 ^ 240 +
                  0x000000000000000000000000000000000000000000000000000000000000) *
                2 ^ 720 +
              (0x000000000000000000000000000000000000000000000000000000000000 * 2 ^ 480 +
                (0x000000000000000000000000000000000000000000000000000000000000 * 2 ^ 240 +
                  0x000000000000000000000000000000000000000000000000000000000000))) *
            2 ^ 1200 +
          ((0x000000000000000000000000000000000000000000000000000000000000 * 2 ^ 240 +
                0x00000000000000000003c74bfffffffffffffffffffa0a57ffffffffffff) *
              2 ^ 720 +
            (0xfffffffe02b8000000000000000000070ac3ffffffffffffffffffffb288 * 2 ^ 480 +
              (0xfffffffffffffffffffd4e9cfffffffffffffffffff87f89000000000000 * 2 ^ 240 +
                0x000000112eccfffffffffffffffffff5d78dfffffffffffffffffffa5e09))))) *
      2 ^ 4800 +
    ((((0x00000000000000000008bb3500000000000000000006b728ffffffffffff * 2 ^ 240 +
                  0xfffffff318bb00000000000000000002160e0000000000000000001b913f) *
                2 ^ 720 +
              (0x000000000000000000021c71ffffffffffffffffffe1fdec000000000000 * 2 ^ 480 +
                (0x00000038078b000000000000000000d715200000000000000000009e6d57 * 2 ^ 240 +
                  0xfffffffffffffffffea4a853fffffffffffffffffc1f698dffffffffffff))) *
            2 ^ 1200 +
          ((0xfffffc97524d00000000000000000408618c000000000000000014af1d9b * 2 ^ 240 +
                0x00000000000000002e39bf0400000000000000004e15fbfd000000000000) *
              2 ^ 720 +
            (0x000070b0bcb3000000000000000092e622230000000000000000b3146fc1 * 2 ^ 480 +
              (0x0000000000000000d13a88460000000000000000edd67371000000000000 * 2 ^ 240 +
                0x00010929c2d1000000000000000123131e1200000000000000013b36d4e9)))) *
        2 ^ 2400 +
      (((0x00000000000000015169dfa5000000000000000165982f9b000000000000 * 2 ^ 240 +
                0x000177b0202d000000000000000187964bdc0000000000000001952ec397) *
              2 ^ 720 +
            (0x0000000000000001a06a457a0000000000000001a9347b46000000000000 * 2 ^ 480 +
              (0x0001af8b4cf20000000000000001b362dcae0000000000000001b4bf5cb3 * 2 ^ 240 +
                0x0000000000000001b39c468b0000000000000001aff4c1d8000000000000))) *
          2 ^ 1200 +
        ((0x0001a9bbf2d80000000000000001a0e89743000000000000000195934572 * 2 ^ 240 +
              0x00000000000000018813e3250000000000000001790a3707000000000000) *
            2 ^ 720 +
          (0x00016945f6e100000000000000015999b83200000000000000014aa70e9f * 2 ^ 480 +
            (0x00000000000000013cbb87ae00000000000000012fd3117e000000000000 * 2 ^ 240 +
              0x000123beb331000000000000000118588df800000000000000010d98238b))))))

/-- The 160 mirrored heights of low row 19 evaluated at 2^96.
Each entry combines 10 consecutive original heights. -/
private def lowRow19Packed : ℤ :=
  (lowRow19Part0 * 2 ^ 0 + lowRow19Part1 * 2 ^ 9600)

/-- Row 19 of the low comparisons, with stride 10, energy, drop bound
and the outward integer bound on the scaled gamma correction. -/
def lowRow19 : ShortRow :=
  ⟨160, 10, lowRow19Packed, 7327407283, 27344057647085148599700, 62544082865398231999, 6,
    -117773216320942441427132⟩

-- The finite sums and symmetry check visit up to 2100 entries.
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
-- Decode signed digits and check the grouped gamma contribution in the kernel.
/-- The energy, normalized knots and gamma estimate of low row 19 follow
from checking the packed square, the height bound and the signed products. -/
theorem low_row_19_valid : lowRow19.Valid := by exact ShortRow.valid_of_check (by decide +kernel)

end PseudoPrime.PrimeTestBounds.MillerRabin
