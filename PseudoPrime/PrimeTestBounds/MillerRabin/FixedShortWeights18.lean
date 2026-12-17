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
private def meshWeights18Part0 : ℤ :=
  (((((0x4aaa7f6aeb983abc0000000197279f7eaf83c273 * 2 ^ 16512 +
            0xe07aff3e928c93a1000000012de1a6b40557da96 * 2 ^ 16320) +
          (0x10d9af76f28678ae200000000e1db2a5d716ff1a8 * 2 ^ 16128 +
            0xf7104a691028eed40000000134bf66fdb1fb78c8 * 2 ^ 15936)) +
        ((0x1270e90a1240c106d000000018ee5ae12766900d7 * 2 ^ 15744 +
            0x7b8f3620b0308f2a00000001b94c0915ed3a8ae1 * 2 ^ 15552) +
          (0x132f3bc72ad4d087e00000001323dc3534f5eaa92 * 2 ^ 15360 +
            0x628a29a5789b9c14000000005875225bc94a233f * 2 ^ 15168))) +
      (((0x17e8df76c0f58448d000000019c3dd095bca9bd9c * 2 ^ 14976 +
            0x1aa490f396ba71d1500000001d91319703b0d4e2a * 2 ^ 14784) +
          (0x215a8953526aba197000000015e42b4018f75654e * 2 ^ 14592 +
            0x1ceae9d7ebd9195a200000001728a939aa4813263 * 2 ^ 14400)) +
        ((0x1162f67a48c852c5f000000013e2accae2a6177df * 2 ^ 14208 +
            0x1c1574b61046fc0f100000001239608f0f12417c1 * 2 ^ 14016) +
          (0x17e5f91479c1214e300000000ee829d73d2f61ea8 * 2 ^ 13824 +
            0x1c2d4681e94df1449000000017e021aa65fffc33c * 2 ^ 13632)))) +
    ((((0xf7cd0685e63cfe1c00000001268bae431537ef31 * 2 ^ 13440 +
            0x180e6c9c0db51b66100000000f98c2e17d8339a02 * 2 ^ 13248) +
          (0x13e200e4492744aa40000000190f6749e72506986 * 2 ^ 13056 +
            0x14c57e1aed054ef9b0000000177e55c9705bbad19 * 2 ^ 12864)) +
        ((0x17809a3e25a1de9fe000000015976ad5dd54cc5ce * 2 ^ 12672 +
            0x1573b57da433e186c000000019c357bc21668e9fb * 2 ^ 12480) +
          (0xdf6f52f0b5f2dc7600000000f70f433638f30f07 * 2 ^ 12288 +
            0x122ec08e39d5764dd000000013e4d44f5fb85f6a2 * 2 ^ 12096))) +
      (((0x190b651ed2afc14380000000199f54a9459b3cdc3 * 2 ^ 11904 +
            0x15ffa726d3a6f79240000000146db38388fd0b05b * 2 ^ 11712) +
          (0x129f75765e40a916800000001e953615ebb310153 * 2 ^ 11520 +
            0x18f373623efc548210000000116a51ee9cf2e1866 * 2 ^ 11328)) +
        ((0x19d66b5d4b243252f000000017c68369f9de3d1e4 * 2 ^ 11136 +
            0xe04964c72b372885000000005f6622cba37fd72a * 2 ^ 10944) +
          (0x194c1ea1ddfe5e22a00000001286efff56d5b22dd * 2 ^ 10752 +
            0xb4ea6c16e40bc9b40000000140afe6e6e43f1334 * 2 ^ 10560)))))

/-- Nonzero terms of the shared mesh integer, starting at term 32. -/
private def meshWeights18Part1 : ℤ :=
  (((((0x116317add117ceba20000000204cdd8fc76ca17d2 * 2 ^ 10368 +
            0x180d16d45150ec35b00000001c0072cf64de79ba2 * 2 ^ 10176) +
          (0x16c6d1e52a7013f610000000155287e1ad6f94bbd * 2 ^ 9984 +
            0x1e92541aedbca9ce9000000007d373c16974fb543 * 2 ^ 9792)) +
        ((0x698e370ed65d22550000000135aac64fd1c89eab * 2 ^ 9600 +
            0x1bb340fadc8a20b8f00000000a657824c6fa6eea8 * 2 ^ 9408) +
          (0x1641455701129dab9000000019eb46df2c95f70a2 * 2 ^ 9216 +
            0x13161bd7ada197548000000022062c7d22d55ebb3 * 2 ^ 9024))) +
      (((0x1a9d61fb6fde41c780000000141f24936760e456d * 2 ^ 8832 +
            0xe06796848a95f8ba000000017735f278e970a6cd * 2 ^ 8640) +
          (0x17c212e74ed07131d000000013b978f50f85c77bb * 2 ^ 8448 +
            0x112037a8ccf705cf7000000012ad08b7e974e5585 * 2 ^ 8256)) +
        ((0x242e9397d2dedfb8f000000013edcb8af6b7e39e4 * 2 ^ 8064 +
            0xae9080c73e944582000000013eb6d7b189d9ff05 * 2 ^ 7872) +
          (0x1ad702120d7bb4e840000000130c6798200cc5d46 * 2 ^ 7680 +
            0xbfb3901eaccb711b00000001a07eafe2c1b9943a * 2 ^ 7488)))) +
    ((((0x1acc8c9359d358aaf00000000db74622183411e7f * 2 ^ 7296 +
            0x12615084cd5c3a86400000001955df82811f949b7 * 2 ^ 7104) +
          (0x165779a4411c174270000000189437a0f073d9a26 * 2 ^ 6912 +
            0x111616012a602cbbb00000001acfb5b71eff8b20b * 2 ^ 6720)) +
        ((0x1b84ee6959be2cf1500000001d48e3e4e85c6d34d * 2 ^ 6528 +
            0x1cd00050637d21fee00000001d94380b13320242d * 2 ^ 6336) +
          (0x15994305ec4d223ad00000001569663260d2add0b * 2 ^ 6144 +
            0x1734fd0178171ec9d000000011068d2f29f6d1626 * 2 ^ 5952))) +
      (((0x181adc6a0c3227ebb00000001987241c60ba84d0b * 2 ^ 5760 +
            0x196619b2546166933000000014686fa83b0e4ca67 * 2 ^ 5568) +
          (0xa5df5be68f54fa4f000000015253fe9357e3e49d * 2 ^ 5376 +
            0x1ebd4e7069e9e0dc5000000013f3315921659858b * 2 ^ 5184)) +
        ((0x1ff684a6a4ace4178000000013d53af6f9e9024be * 2 ^ 4992 +
            0x122e8cae5d4b16455000000012f4b90b400513299 * 2 ^ 4800) +
          (0xe8627614c6f9893200000000a734749e9686c312 * 2 ^ 4608 +
            0x15c2ccf90db363f5e00000001a2b63139adf1152c * 2 ^ 4416)))))

/-- Nonzero terms of the shared mesh integer, starting at term 64. -/
private def meshWeights18Part2 : ℤ :=
  ((((0x16f867b2da9f8ef4000000000c534603ec1970a2e * 2 ^ 4224 +
          0x1740e6e57fdf07e3800000001bf81d085c2a3a765 * 2 ^ 4032) +
        (0x11b143fab988cb2740000000100160e5ff297d3ea * 2 ^ 3840 +
          (0x1763a0235d49a1eb800000002020722133d611563 * 2 ^ 3648 +
            0xc352e5019940798f00000001be1243ea0e405772 * 2 ^ 3456))) +
      ((0x1991506e1f5c5daef00000001117e145d82368929 * 2 ^ 3264 +
          (0x130cafdb830422e05000000019271ad56e215fece * 2 ^ 3072 +
            0x1852131429709e0ca00000001122b717a9a46e39d * 2 ^ 2880)) +
        (0x164390b2678d5c77700000001bdb9b53a2ccc76b7 * 2 ^ 2688 +
          (0x877f43857ec7d1a900000000fe4e57b6ffc1b8bf * 2 ^ 2496 +
            0x1125a69dfe0b34d830000000204285d8224957a18 * 2 ^ 2304)))) +
    (((0x1a948dfc6b9493a9a000000011b36f1db5a74cfb6 * 2 ^ 2112 +
          (0x1fae9a3ff4ad51e120000000173e9e9a049319128 * 2 ^ 1920 +
            0x14abe2875e69797820000000183e69b2546a52432 * 2 ^ 1728)) +
        (0x103cc846f8b49c928000000019ad09e5914d9ae3a * 2 ^ 1536 +
          (0x1c50c1a8ba395f0e200000001ee8a7dcc28502dc1 * 2 ^ 1344 +
            0x1b84104e72abde4eb000000011879d6bae0f04f55 * 2 ^ 1152))) +
      ((0x1ef65a5e6537a697d00000001679a9b10e1681c4d * 2 ^ 960 +
          (0x14737dd144e6904580000000133be9c067b7463cd * 2 ^ 768 +
            0x14bf9aa89f9f13eb5000000019403945f56d513cf * 2 ^ 576)) +
        (0x16b424eaa2f5b7f6c00000000fd5ed26d4635c8f4 * 2 ^ 384 +
          (0x1006c5e53be0b2fd8000000017d221cee4e78600e * 2 ^ 192 +
            0x13b50754021aa1d86000000001469e558b20e9bbd * 2 ^ 0)))))

/-- Packed direct weights in radix 2^96, before restoring the mesh offset. -/
def meshWeights18 : ℤ :=
  (meshWeights18Part0 + (meshWeights18Part1 + meshWeights18Part2))

/-- Verify all 696 records of batch 18, including the weight sum,
the packed contributions, and the rounding allowance, by kernel reduction. -/
theorem mesh_weights_18 :
    slotSummary 12 73728 0 =
      shiftSummary 38105 (4255125547644605424708, meshWeights18, 490199338) := by
  have h : slotSummary 12 73728 38105 = (4255125547644605424708, meshWeights18, 490199338) := by
    decide +kernel
  rw [slot_summary_shift 12 73728 38105
      (by
        rw [h]; decide),
    h]

end PseudoPrime.PrimeTestBounds.MillerRabin
