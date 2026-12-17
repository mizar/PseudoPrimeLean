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
private def meshWeights13Part0 : ℤ :=
  (((((0x29ad6055ff1b11a3 * 2 ^ 22656 + 0x107d240243ad050d0000000012f09f5dcdbd372e6 * 2 ^ 22464) +
          (0x18d2e4da5d32515230000000138c9fc0e5529ff8c * 2 ^ 22272 +
            0xe889dfbee04c14f700000000dfe1a2a7a3e7455a * 2 ^ 22080)) +
        ((0xcd9197caa788550a00000000b291d49ee8c4be39 * 2 ^ 21888 +
            0xa7b169feb1fa698600000001ee9b1a3af209320b * 2 ^ 21696) +
          (0x1be11479abff9bfb800000000d092d8e73e75fb00 * 2 ^ 21504 +
            0x118aa3f2674af995400000000e1a47e214ff33bee * 2 ^ 21312))) +
      (((0x138fd6cf6f7ef280600000001872f9cc2a1e60e1a * 2 ^ 21120 +
            0xf1c626f50992802300000000f5052d98d2c301a2 * 2 ^ 20928) +
          (0x169b80c45f570761700000000e73e57dee521e83d * 2 ^ 20736 +
            0x992f23701de8c80f00000000f442c9d641d3da59 * 2 ^ 20544)) +
        ((0xdd24b02f66a6d036000000011e56c7310cea34c7 * 2 ^ 20352 +
            0x171cc9c37222f09b600000001d6df739e96241628 * 2 ^ 20160) +
          (0xaa26be6762666af3000000015d27ad892491d10b * 2 ^ 19968 +
            0x1ca92fcc1865995cd000000016dacab8a742e2847 * 2 ^ 19776)))) +
    ((((0x160c365b6995fa77900000000e3d08c41077f752b * 2 ^ 19584 +
            0x518bd4da4f1a4c2a0000000187afe06c58cfcfaa * 2 ^ 19392) +
          (0x91ce760067b3e0df00000000adc45d53a0bf7c8f * 2 ^ 19200 +
            0xbf23d56aa68341d600000000f9201a926c3eda6a * 2 ^ 19008)) +
        ((0x138b581d2e8316e5d00000001101d6acc7161ba26 * 2 ^ 18816 +
            0x1470aa09462558751000000018d4677c0a5f1ef83 * 2 ^ 18624) +
          (0x128df99447f56ecd9000000007d2685e110663562 * 2 ^ 18432 +
            0x183fa8502c0f32b3a000000012fc5904ff54c8490 * 2 ^ 18240))) +
      (((0x11eed1f761bda9870000000016c4ad969c05f8de0 * 2 ^ 18048 +
            0x13bb1c88b9acc2b6400000001823829e7d6a71735 * 2 ^ 17856) +
          (0x5dea86b8949db01200000000f3189057b852ee32 * 2 ^ 17664 +
            0x14d3cdb6244fbecd8000000018fedd2b0a4e19cad * 2 ^ 17472)) +
        ((0x16d57d80380d6e47100000000891e30f1c3828d91 * 2 ^ 17280 +
            0xc277287c9afb6ffe00000000e2d3d190d69370ca * 2 ^ 17088) +
          (0x91cb8e8ad862785e00000000fdd003051c4e6a92 * 2 ^ 16896 +
            0x1228009059a0056db00000000f6ab7c4d3ba1e321 * 2 ^ 16704)))))

/-- Nonzero terms of the shared mesh integer, starting at term 32. -/
private def meshWeights13Part1 : ℤ :=
  (((((0xcd163e7cf4ff9f27000000008c18201908c3a095 * 2 ^ 16512 +
            0x1a76476bf44f82193000000015378701a40c45cf6 * 2 ^ 16320) +
          (0x8beef86d12626bf2000000006bfd91d86dae7056 * 2 ^ 16128 +
            0x101c971599e29f4130000000144f053bb05454f70 * 2 ^ 15936)) +
        ((0x2d89871d411ef53c700000001c26aaafd73692cdc * 2 ^ 15744 +
            0x1a47a6d15e4fdba8c0000000162671d668880a267 * 2 ^ 15552) +
          (0x21b5c53a64186265f00000000e427d80a5556c10b * 2 ^ 15360 +
            0x124c369e48d03f5d300000001e2b47d675e081a37 * 2 ^ 15168))) +
      (((0xb854080d35895f7d00000000d5d065be331c7bb0 * 2 ^ 14976 +
            0xf062e7b1f9118ac1000000012ac5e173a680982d * 2 ^ 14784) +
          (0xa5bf3fa10dbedfd5000000007adb4cc71136db78 * 2 ^ 14592 +
            0x10241b8577726015100000000c80538cad28a6893 * 2 ^ 14400)) +
        ((0x1adfe2dac4b17221500000001799a7a9792a5824d * 2 ^ 14208 +
            0x7fb2671aa45761d200000000c6cd5e928e5d4cf6 * 2 ^ 14016) +
          (0x88a4f5fa46c034860000000099a763599572f9c1 * 2 ^ 13824 +
            0xb0c656b93aedf6aa00000001a7d246011597d60f * 2 ^ 13632)))) +
    ((((0x15edebba5c260faf4000000018dc3aef6a8adbd8c * 2 ^ 13440 +
            0x1fd70e86ff405a58000000001603bc4bc03eff9e0 * 2 ^ 13248) +
          (0xd905866e483e80cd000000013c4dfdd338d5d2b5 * 2 ^ 13056 +
            0x1786f019e365a7ea2000000014aaf86131998ad1a * 2 ^ 12864)) +
        ((0xac672e1501b2a90800000000c7a3b248996d2243 * 2 ^ 12672 +
            0x155986262abb294e800000000d00dbd6bba81332c * 2 ^ 12480) +
          (0xe9745d0f7b5388e000000001a36d76d30b1bd232 * 2 ^ 12288 +
            0x1959c88d1211c1789000000018d3e38cd9212c71a * 2 ^ 12096))) +
      (((0x13edcbf02830b1e6f00000001074329e7c750ef1e * 2 ^ 11904 +
            0x8ed609c92a5dcc7d000000016b717b3426dd22ad * 2 ^ 11712) +
          (0x135f0cf4b865247a4000000012c000e48bf74f7f8 * 2 ^ 11520 +
            0xb2c2955a8f3fa7e900000001886bda154c271203 * 2 ^ 11328)) +
        ((0x120d7f8c5c6d1725000000001557c9346eee735a3 * 2 ^ 11136 +
            0xa4ef5a07a115aca60000000086ef3d4b9363381e * 2 ^ 10944) +
          (0x15c947741829ce96a00000000cb66361cf9840868 * 2 ^ 10752 +
            0x14202bcf6ab775d3b000000013824fad76a626fb4 * 2 ^ 10560)))))

/-- Nonzero terms of the shared mesh integer, starting at term 64. -/
private def meshWeights13Part2 : ℤ :=
  (((((0x10ef18d252af296c200000000937398031cd613fc * 2 ^ 10368 +
            0x197624a6044cbf5f40000000103c3c28b029a9ad7 * 2 ^ 10176) +
          (0xf5d6114198f29e9f00000000f43396aa3b95402a * 2 ^ 9984 +
            0xc804253fa2ef142d0000000178b969fcdc22cfa3 * 2 ^ 9792)) +
        ((0x249cd84e320cf12a40000000127f25d8fa2b9e5db * 2 ^ 9600 +
            0xce6cc738ac592fbe000000014f954cfe6406f72a * 2 ^ 9408) +
          (0xd2a3700d7c10c9ed00000001364dc54605051a56 * 2 ^ 9216 +
            0xc51c08d414c29498000000007c3d005ead45e86e * 2 ^ 9024))) +
      (((0x160985a9436dbd677000000018fa5b7e69deadbb5 * 2 ^ 8832 +
            0x2371bebf13fabe30400000001537140a9dc76b2bc * 2 ^ 8640) +
          (0x14ddccf6badce9d40000000011f787e996195e17c * 2 ^ 8448 +
            0x15462750bc8b2a249000000003b622bc16f6f1f38 * 2 ^ 8256)) +
        ((0x5f364a83168f55290000000111d9a72990323069 * 2 ^ 8064 +
            0x1210a14942918b29800000001949aa40bbe3ed22a * 2 ^ 7872) +
          (0x112336ba7a546faa0000000005a5cb0a051e16089 * 2 ^ 7680 +
            0x87a1bfe9dea603fc00000000a5fbd83216f3c4a5 * 2 ^ 7488)))) +
    ((((0x9888404159f0df13000000018104a814d877be1b * 2 ^ 7296 +
            0xf2cfc3829f219fbf0000000082d29b98002edd81 * 2 ^ 7104) +
          (0xc4604611ffe1dee30000000164ca34c76362af79 * 2 ^ 6912 +
            0x1819c2d3fcd998a41000000020d68d2c06ce47651 * 2 ^ 6720)) +
        ((0x185d42e90a492bbcd00000000b204f0eecf963b65 * 2 ^ 6528 +
            0xc700fa45fe33bf1b00000000b4074dbb4bf3cbbe * 2 ^ 6336) +
          (0xb2edc461bf070e2100000000f8a6774283a720e1 * 2 ^ 6144 +
            0x174b93f78c6a289760000000163980316d135b4e6 * 2 ^ 5952))) +
      (((0x15997198dff2bf951000000010d54133c320d3c59 * 2 ^ 5760 +
            0x14a3dda762bbe6b71000000016ce95aeec4ac2323 * 2 ^ 5568) +
          (0x108d6d4acaa1727770000000197ce22b73d8c9a62 * 2 ^ 5376 +
            0xede4e3d2da1d147400000001509b9d082198162d * 2 ^ 5184)) +
        ((0xe5e78646fa901c4f00000000a3e25c7e6ae56a6c * 2 ^ 4992 +
            0x1255fd5190a158ad000000001595a4dffb1103faa * 2 ^ 4800) +
          (0x1b42d089d62fa522800000001273e805b33fda1a5 * 2 ^ 4608 +
            0xf524bd1764223f3800000000b9fe68a264dec51f * 2 ^ 4416)))))

/-- Nonzero terms of the shared mesh integer, starting at term 96. -/
private def meshWeights13Part3 : ℤ :=
  ((((0x100e5ec81b911e2b400000002062d4ad6c5079d42 * 2 ^ 4224 +
          0x1a76e21ba15a8d5b400000001eeb000511ddf45bb * 2 ^ 4032) +
        (0x12645eebb451949d200000000edb445039b177613 * 2 ^ 3840 +
          (0x181b753e884c25285000000011ef3969fcc9a8f00 * 2 ^ 3648 +
            0x10930a0f5e7f1e87e000000009675ee88a102eff7 * 2 ^ 3456))) +
      ((0xf83017c28365ee2900000000b22ec8805693b858 * 2 ^ 3264 +
          (0x9b690086b2654cfc000000016753e2ebfeef5e95 * 2 ^ 3072 +
            0x17a3dc6091326015000000000fe106d38dea2bc12 * 2 ^ 2880)) +
        (0x1217b0d593f81f20200000001023b273421222a3e * 2 ^ 2688 +
          (0xf8a635b43f95106c000000011132256f164d22a8 * 2 ^ 2496 +
            0x90dac6068c5dfdca000000017e3e1707b000e69a * 2 ^ 2304)))) +
    (((0x10826fb9e4f1101ed00000001be7fe79e67ee138c * 2 ^ 2112 +
          (0x186fb246f3cb1bdf400000000e399c2bae8249937 * 2 ^ 1920 +
            0x140a0d4eb5309222b00000000f267e41b2188c9a6 * 2 ^ 1728)) +
        (0xf513be63439254a000000001beab0d4c85c33bd6 * 2 ^ 1536 +
          (0xf23321c593e70410000000010d9cea15edd92f42 * 2 ^ 1344 +
            0x10c1b927f37c2379e00000001579406c9dbb86c94 * 2 ^ 1152))) +
      ((0x19aa20f9bf2ef147d000000007fedcc593eb45a1a * 2 ^ 960 +
          (0x131e281d58fc2429400000001292d4f5289a41d90 * 2 ^ 768 +
            0x184b7ad18587a8dc600000000f042fb989b881c31 * 2 ^ 576)) +
        (0xe7e7c71b93a635d7000000014ba97b4e5be93d29 * 2 ^ 384 +
          (0xb83cbe0cdef24c8b00000000268b488580436e70 * 2 ^ 192 +
            0xbe4d78c86411f6e10000000000652bc064f6143e * 2 ^ 0)))))

/-- Packed direct weights in radix 2^96, before restoring the mesh offset. -/
def meshWeights13 : ℤ :=
  ((meshWeights13Part0 + meshWeights13Part1) + (meshWeights13Part2 + meshWeights13Part3))

/-- Verify all 695 records of batch 13, including the weight sum,
the packed contributions, and the rounding allowance, by kernel reduction. -/
theorem mesh_weights_13 :
    slotSummary 12 53248 0 =
      shiftSummary 37072 (4837291118556744194994, meshWeights13, 526306776) := by
  have h : slotSummary 12 53248 37072 = (4837291118556744194994, meshWeights13, 526306776) := by
    decide +kernel
  rw [slot_summary_shift 12 53248 37072
      (by
        rw [h]; decide),
    h]

end PseudoPrime.PrimeTestBounds.MillerRabin
