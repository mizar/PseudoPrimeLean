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
private def meshWeights16Part0 : ℤ :=
  (((((0x6e38eb0a1e787de00000000df5a56ec76067b39 * 2 ^ 18432 +
            0x179f76b0c014059a500000001b6184c70f131eeb9 * 2 ^ 18240) +
          (0xe2c402a9e752981300000000dcbf7c4f8de929f3 * 2 ^ 18048 +
            0xcc4b78c2bc62934b00000001976933d81995b6ca * 2 ^ 17856)) +
        ((0x149bfb7f4a2e5d550000000016c201560666e5144 * 2 ^ 17664 +
            0x13bbe15c03d9acdc8000000010e0af02d53b8cf00 * 2 ^ 17472) +
          (0xfab8b1c5c8a1ee9b00000001ba07e0404df752b8 * 2 ^ 17280 +
            0x164d771680c45be4000000000e17df141dc04af6c * 2 ^ 17088))) +
      (((0x188d7e70f81db49f300000000ed8d7db0b838b674 * 2 ^ 16896 +
            0x128b73049fcd8423a000000016019f13382e9ea93 * 2 ^ 16704) +
          (0x17abb5e96fcd711d700000001a6631348e458c236 * 2 ^ 16512 +
            0x1a71778c666fca72b00000002131e65f7556dccdb * 2 ^ 16320)) +
        ((0xc1e331c26c32b2e200000000d8525f801db9eccd * 2 ^ 16128 +
            0x10dca438add92fcbe000000013984a973fa998076 * 2 ^ 15936) +
          (0xfd794d60b906448700000000a5f82bc69b4a94bf * 2 ^ 15744 +
            0x921856a1b2473afe00000001112d5a5d4b5329e1 * 2 ^ 15552)))) +
    ((((0x17f0ab9b1e354156b0000000164b3c7de05829ede * 2 ^ 15360 +
            0x143c9e23b083ee19400000000d9b81e9a77842539 * 2 ^ 15168) +
          (0x1076255533ed2766000000000b9be0c7072cb1114 * 2 ^ 14976 +
            0x1980a1cbf9d01dfcf000000017f5338ee21657187 * 2 ^ 14784)) +
        ((0x200608b897b5a8fe10000000117f9ac52f3e6c0f5 * 2 ^ 14592 +
            0x147882516c8a7aead0000000191548a103e854fcf * 2 ^ 14400) +
          (0x17d91db11a4071159000000013d976fae29b55251 * 2 ^ 14208 +
            0x124d2b0547e1a0cee0000000132353603c67f06d5 * 2 ^ 14016))) +
      (((0x13963f3b46bd8afb700000001a38f134555485872 * 2 ^ 13824 +
            0x131d862cece1fbadb000000018baab4f844187739 * 2 ^ 13632) +
          (0x118920fe421776bef0000000128cda52a7524afcc * 2 ^ 13440 +
            0x14a8e329da92267810000000146c6880890822396 * 2 ^ 13248)) +
        ((0x13fd5f4fa6425ba5f000000010e5ca2b352a12ad1 * 2 ^ 13056 +
            0x1090ae34214c8c0ac000000013827beea6f7d0b7d * 2 ^ 12864) +
          (0x1055a3f4399c2185b0000000123275c2c121caf3f * 2 ^ 12672 +
            0x12ca09b071fc95cad000000013179c611a0103be6 * 2 ^ 12480)))))

/-- Nonzero terms of the shared mesh integer, starting at term 32. -/
private def meshWeights16Part1 : ℤ :=
  (((((0xd5248a99c23d5a5000000001517316fd5fdf9863 * 2 ^ 12288 +
            0x15c60180d264f509500000001a19f8cefbc9abea7 * 2 ^ 12096) +
          (0x1e73dd07983586e5f00000000e6ffab7fec3b1f1c * 2 ^ 11904 +
            0xf1dcbb506b62204b000000013ed3b001a27a59a4 * 2 ^ 11712)) +
        ((0x1b70f9bdb5be283ab0000000180af8eb19ae4086b * 2 ^ 11520 +
            0x12814bb3a27161f17000000006f8c59481c2a72c7 * 2 ^ 11328) +
          (0x122e99fd15d68e15c00000002008692167ed73d20 * 2 ^ 11136 +
            0xb5225b4db8b1cc27000000019ad283df5611fb6d * 2 ^ 10944))) +
      (((0x13be437658fc0d2c600000000c10eb388e456d481 * 2 ^ 10752 +
            0x1947d7471b1e1ea5a000000019879c72ee9ffa59f * 2 ^ 10560) +
          (0xfa24b65ccf9a5b48000000013441050e66a199c9 * 2 ^ 10368 +
            0x10d57b7c49e442a37000000020473509fdf836ef2 * 2 ^ 10176)) +
        ((0x19befd66c402ab24c000000019c165217dfa31b33 * 2 ^ 9984 +
            0x1e6d9374fc168094300000001c9af83d097a98fb7 * 2 ^ 9792) +
          (0x1fc0c713f8cda0a7c0000000125b0bd7f11cb34e7 * 2 ^ 9600 +
            0x15be01072338b3bfa0000000174df7bfd902289bb * 2 ^ 9408)))) +
    ((((0xf88447f741bf7802000000010e93a15e53743138 * 2 ^ 9216 +
            0x1545616887faba2d50000000146f2874fe6b6979c * 2 ^ 9024) +
          (0xb4072fca55c40a3e00000000d25e495c8ad534da * 2 ^ 8832 +
            0x18a072ea5819e15cd000000012334035baf1a77cf * 2 ^ 8640)) +
        ((0xd3b50f6eb9578f1700000000fad69a26279618ca * 2 ^ 8448 +
            0x1b35a3d25f9c94e7c000000011c3e3f8ed1c3378a * 2 ^ 8256) +
          (0x1aa6e57235f7c719b000000027377ef8b37658110 * 2 ^ 8064 +
            0x1344b63653142556e00000000b65bf6cc249673fa * 2 ^ 7872))) +
      (((0x1affdf210f4ae2b0600000001c96da99b54ac4333 * 2 ^ 7680 +
            0x167f59b13874d1a9800000001805fb01da612c4a0 * 2 ^ 7488) +
          (0x12971edaa590bf1f7000000017aa639cc0d280644 * 2 ^ 7296 +
            0x14b46eee06abd0d2a00000001722e22f913b86db5 * 2 ^ 7104)) +
        ((0xd1edda104301c3ed000000010d02741e83f558ab * 2 ^ 6912 +
            0x151660a284cc4c1f000000001a9793b29fa8184d1 * 2 ^ 6720) +
          (0xb2db2d91561349d500000001654110513ff8c5c8 * 2 ^ 6528 +
            0x14bcdb1a9611b52420000000170ec6b9f7f1f064f * 2 ^ 6336)))))

/-- Nonzero terms of the shared mesh integer, starting at term 64. -/
private def meshWeights16Part2 : ℤ :=
  (((((0xcac429a9926cb0b600000000e88940548bfb89a5 * 2 ^ 6144 +
            0x10556c0307c5114800000000183d2a85fca8f30fe * 2 ^ 5952) +
          (0x8fd10428bddd0c3900000001c31f7a9ca3bde188 * 2 ^ 5760 +
            0x2d1507084d431a5b0000000133ca7e3d68093392 * 2 ^ 5568)) +
        ((0xc5dab12773d44a7d00000001070cf5a5ea181ee6 * 2 ^ 5376 +
            0x16f9cd604fade6b9a00000001fd63767c34d45940 * 2 ^ 5184) +
          (0x137cd15b3769a618300000001710a0da7eeb01402 * 2 ^ 4992 +
            0x17dd8b97313f8048a0000000159f2206f854d1371 * 2 ^ 4800))) +
      (((0xa56c3d34910a789300000001b98c9fd625360957 * 2 ^ 4608 +
            0x18ee491e2865c153d0000000113ab8e95ff8c07e8 * 2 ^ 4416) +
          (0x16d23dd63df6708fd0000000072e44dce4dff0355 * 2 ^ 4224 +
            0xd7e4f8578550233b00000001359fe9c26df2b62c * 2 ^ 4032)) +
        ((0x12007b1c86f5e2a5100000000a94e6051be1e5cc2 * 2 ^ 3840 +
            0x1d7758d2484ba7d520000000178f10ed3823b3ba7 * 2 ^ 3648) +
          (0xffbdd9b05ee2757800000000eeb42ffdb9cba343 * 2 ^ 3456 +
            0x12d93442bff7d03110000000102932c4d1aec2061 * 2 ^ 3264)))) +
    ((((0xf59dc75757aa7cd100000001236dc476e53c21ed * 2 ^ 3072 +
            0x13eb2fb467364d8a00000000196e0c0e89b6107fb * 2 ^ 2880) +
          (0x1892053f6ee2372e30000000173c2f013936d78e6 * 2 ^ 2688 +
            0xf6a60e0778d06060000000015412c29e059e3b76 * 2 ^ 2496)) +
        ((0x13d104f7956deac8b000000019c38aca53b03b5e9 * 2 ^ 2304 +
            0x13176d8adaaa6365b00000000c5695519a901ba9c * 2 ^ 2112) +
          (0x1dfe3f5876811e4c5000000010b38723ccea2efcd * 2 ^ 1920 +
            0x147dd8155fa6b2de20000000133d9d80e568cdeda * 2 ^ 1728))) +
      (((0x5df8680fc77c0d5200000001d3722e6571f6f465 * 2 ^ 1536 +
            0x1cc83044efaff808d0000000196f2780d9a467704 * 2 ^ 1344) +
          (0x1de2f7562722ca56500000000d3d3744ab9f8601a * 2 ^ 1152 +
            0x17c91e518f48be3c4000000018c2b03ac01ef6687 * 2 ^ 960)) +
        ((0xbe1833e9ce94441c00000001391bc5b46361fa04 * 2 ^ 768 +
            0x15e09914e3ffc5bb800000001553f8fe391c74491 * 2 ^ 576) +
          (0x143c1af532a63aced000000019f257bbeb173cb06 * 2 ^ 384 +
            0xdd97da43e1f72cf0000000013030b373ae7bc58b * 2 ^ 192)))))

/-- Nonzero terms of the shared mesh integer, starting at term 96. -/
private def meshWeights16Part3 : ℤ :=
  0x123e83613294295d3000000009fdad149ffcf4b0d * 2 ^ 0

/-- Packed direct weights in radix 2^96, before restoring the mesh offset. -/
def meshWeights16 : ℤ :=
  ((meshWeights16Part0 + meshWeights16Part1) + (meshWeights16Part2 + meshWeights16Part3))

/-- Verify all 697 records of batch 16, including the weight sum,
the packed contributions, and the rounding allowance, by kernel reduction. -/
theorem mesh_weights_16 :
    slotSummary 12 65536 0 =
      shiftSummary 37732 (4466379971720826548992, meshWeights16, 514536206) := by
  have h : slotSummary 12 65536 37732 = (4466379971720826548992, meshWeights16, 514536206) := by
    decide +kernel
  rw [slot_summary_shift 12 65536 37732
      (by
        rw [h]; decide),
    h]

end PseudoPrime.PrimeTestBounds.MillerRabin
