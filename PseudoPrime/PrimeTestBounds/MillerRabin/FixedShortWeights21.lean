/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortSummary
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortPowers
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortMask
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortEnumeration
import all PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal.JointPackedMask
import all PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal.ThetaPackedBasis4096

/-! # Certified endpoint weights for the direct prime-power sum -/

public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Nonzero terms of the shared mesh integer, starting at term 0. -/
private def meshWeights21Part0 : ℤ :=
  (((((0x63a016e2b8bb1373 * 2 ^ 11904 + 0x20cd8ca5bd00b18d20000000129aa49f91de42567 * 2 ^ 11712) +
          (0x1b4407712c9ddaa5200000001ad0f347481fc6b40 * 2 ^ 11520 +
            0x200be77c7a0cb3b280000000184cf3fdbbc7169ca * 2 ^ 11328)) +
        ((0x1ce2b8477d3fb5d4200000001cb3bf410babd446d * 2 ^ 11136 +
            0x1b9a55063a056f87a0000000153880132114f5e45 * 2 ^ 10944) +
          (0x1657cfd2808382c02000000015bd45f1fce3a6915 * 2 ^ 10752 +
            0x157300b92870b528600000001a8bc9ce01045d045 * 2 ^ 10560))) +
      (((0x18e6f40311e6c2914000000010dbd31f87fb973fa * 2 ^ 10368 +
            0x24d1a92cef6c715fc00000001cfb7d81d417befbe * 2 ^ 10176) +
          (0x20b8d71a15ea0342c00000000dab33095a7d82e0f * 2 ^ 9984 +
            0x1226ee06fd4e6b41900000001bea4da3686acc694 * 2 ^ 9792)) +
        ((0x206f556f99439ae23000000019801bcd84c67bc09 * 2 ^ 9600 +
            0x1aaeeff62859fa1b00000000171455acc7366f434 * 2 ^ 9408) +
          (0x16a37f11656c93e790000000163a2dcd6ddb56e1d * 2 ^ 9216 +
            0x1aaf1d43464272cbc000000014995a4968cf625c8 * 2 ^ 9024)))) +
    ((((0x16e9aa7a311c8310400000001792b0f28d004ed64 * 2 ^ 8832 +
            0x124e7d34e528acb14000000015e68fa7188baca65 * 2 ^ 8640) +
          (0x22166fd2d10436fb30000000136c53b93374e2196 * 2 ^ 8448 +
            0x19267f45695a9c4f9000000013771c6fde45f811d * 2 ^ 8256)) +
        ((0xe4388dbb435ed45a00000000cffd5af616c92133 * 2 ^ 8064 +
            0xcff465bc80db7995000000012ea19e72d60c772f * 2 ^ 7872) +
          (0x19e5cf702191cfe20000000017f070a88c9830dcf * 2 ^ 7680 +
            0x106cb0b16983b6dc60000000146bec21a9d959bf6 * 2 ^ 7488))) +
      (((0x156a5e6664877774a000000012ebc3b54e2799f02 * 2 ^ 7296 +
            0x13da04e6028dbd47700000000fb35daeb98e788e2 * 2 ^ 7104) +
          (0x14d47f02c521b176f000000017dafd4321e21fb09 * 2 ^ 6912 +
            0x1c04aebb6e9a2dcd000000000f58438de8ee85850 * 2 ^ 6720)) +
        ((0x1f384d7fe7d6ca7c9000000019a3d0f273429d2a1 * 2 ^ 6528 +
            0x115d9e60d2794cce8000000015baa0d3412b001cf * 2 ^ 6336) +
          (0x1d4dd05304c3666f5000000023433353cd1bac88f * 2 ^ 6144 +
            0x1aa50a42d52599b3700000001ccdde7cd581eb44e * 2 ^ 5952)))))

/-- Nonzero terms of the shared mesh integer, starting at term 32. -/
private def meshWeights21Part1 : ℤ :=
  ((((0x2017932d1d683fbf900000001e6c6131d641e8470 * 2 ^ 5760 +
          (0x139e7bcebcd08fedc000000020294e6996a1cb479 * 2 ^ 5568 +
            0x14c908eeb5504329900000001892b5f03531edc1c * 2 ^ 5376)) +
        ((0x2007a8e037270370700000001bfa0aece85c8a9cf * 2 ^ 5184 +
            0x1a689d39e21864e0b000000019990058ab7f172ed * 2 ^ 4992) +
          (0x1453943e452d0445b0000000184eafbfdd7546fed * 2 ^ 4800 +
            0x1ac5e87e2f078b4f0000000018ab7f9b3dbaf558a * 2 ^ 4608))) +
      (((0xdc5e1b271625535000000000f24cf563eee33cf5 * 2 ^ 4416 +
            0x16e0d86b3b4227b4e0000000165e792ea60f9ac67 * 2 ^ 4224) +
          (0x13346f965a423ee9f000000016b956fc288f27bee * 2 ^ 4032 +
            0x149cf14bae5c526f5000000008db8a2def2274f51 * 2 ^ 3840)) +
        ((0x622ef8f400789a38000000013e2139b7968ffb39 * 2 ^ 3648 +
            0x151922ff7766f7ea2000000013ddf16b9072f176d * 2 ^ 3456) +
          (0x18680f3a01a9e7199000000017091d3819741ddd1 * 2 ^ 3264 +
            0x115d0e54c7fdc8c2d000000018ea2161820864ada * 2 ^ 3072)))) +
    ((((0x131c395cdd108a95800000001a9c6f48efe35a1a3 * 2 ^ 2880 +
            0x1b09e5829d14b7f93000000010429663ea9b3db37 * 2 ^ 2688) +
          (0x147fd063b90a151d3000000019d01533d66bbd699 * 2 ^ 2496 +
            0x10d02fc46c93f1eaf000000018d8a30422d81a8a6 * 2 ^ 2304)) +
        ((0x1a771fb4431f74d4e00000001103ec1a0cdc172a5 * 2 ^ 2112 +
            0x120a0fc7342f847e20000000183e0c9ad3795f363 * 2 ^ 1920) +
          (0x22370eb601a109bf4000000019a27010cdea9b957 * 2 ^ 1728 +
            0x12909de1635be445100000001915ef9f06416505a * 2 ^ 1536))) +
      (((0x18381e59f4e2a99b3000000017fbb85c144625ca7 * 2 ^ 1344 +
            0x1980e31b9da33b7ac000000021035e3cd43bdfbe7 * 2 ^ 1152) +
          (0x16cc167b33f4bd2830000000135b294a15c0f1569 * 2 ^ 960 +
            0x18d3ca1788132a332000000012789379a153f3af8 * 2 ^ 768)) +
        ((0x718b8fa900be9ce800000000dd5e879c974a1058 * 2 ^ 576 +
            0x1679708822ec1c3c0000000016b5529cfcf7a4b99 * 2 ^ 384) +
          (0x1b5fd19f51065167a0000000134944826f4a1384e * 2 ^ 192 +
            0x123fc4581812152af00000000bd2a3b5d2cd82f77 * 2 ^ 0)))))

/-- Packed direct weights in radix 2^96, before restoring the mesh offset. -/
def meshWeights21 : ℤ :=
  (meshWeights21Part0 + meshWeights21Part1)

/-- Verify all 571 records of batch 21, including the weight sum,
the packed contributions, and the rounding allowance, by kernel reduction. -/
theorem mesh_weights_21 :
    slotSummary 12 86016 0 =
      shiftSummary 38596 (3283852624848287714300, meshWeights21, 378306727) := by
  have h : slotSummary 12 86016 38596 = (3283852624848287714300, meshWeights21, 378306727) := by
    decide +kernel
  rw [slot_summary_shift 12 86016 38596
      (by
        rw [h]; decide),
    h]

end PseudoPrime.PrimeTestBounds.MillerRabin
