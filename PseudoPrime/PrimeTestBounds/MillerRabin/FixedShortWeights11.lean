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
private def meshWeights11Part0 : ℤ :=
  (((((0x43debd2a8de49811 * 2 ^ 26496 + 0x110ce09d83320ffc0000000017b68d0dbd4c0cfcd * 2 ^ 26304) +
          (0x84c5ffb80e0f505700000000f1fd44e25ce661e7 * 2 ^ 26112 +
            0x161c44d19c1ad82d10000000199660368d75b464e * 2 ^ 25920)) +
        ((0x14fb07594b287529400000000b6f3ddc4e9e2d948 * 2 ^ 25728 +
            0x134d459e2b21359320000000138c39e49b94a7573 * 2 ^ 25536) +
          (0x11f54af3686314c23000000018ec56222c9ba95a9 * 2 ^ 25344 +
            0x1ed15d8a96ac87afe0000000195a91e60d51f007a * 2 ^ 25152))) +
      (((0xb3c324e68b63cbe0000000011e3886ec1e519fdf * 2 ^ 24960 +
            0xd41254fa15110e9f00000000b66aa7fc556c162e * 2 ^ 24768) +
          (0x1ae74da10bebb159700000000bf81dfa18da2cae1 * 2 ^ 24576 +
            0xf75fe5e80e6a5c0c000000012363aed0f48bc4cc * 2 ^ 24384)) +
        ((0x880c3a3ecc830dbb00000001341915825336cc57 * 2 ^ 24192 +
            0xf3b6684879b7e63900000000ea0006fc78340309 * 2 ^ 24000) +
          (0x19d7845ae8a41c035000000012c67a3e2a066e1c9 * 2 ^ 23808 +
            0x166f00c64c3b5eede0000000138946671a87fe025 * 2 ^ 23616)))) +
    ((((0xd3629620ad4f0aad0000000198dc81e058b922f3 * 2 ^ 23424 +
            0xaf21ada1f4d2d71600000000f80434335536cf96 * 2 ^ 23232) +
          (0x1349dc98c502fbac6000000009956bc49aeeffb2f * 2 ^ 23040 +
            0x5426d29d17aa624100000000e81dafef72e983f3 * 2 ^ 22848)) +
        ((0xad024a00242ef543000000009a5de158aeb33e8d * 2 ^ 22656 +
            0xfc1b46a192ab769d000000012bbe2a39917249e7 * 2 ^ 22464) +
          (0x10ab07651a915a477000000011d5c2e7fc86de7ff * 2 ^ 22272 +
            0xe9e9dd90f690a64e00000000f714b24e88fd8d1c * 2 ^ 22080))) +
      (((0x21b798dfaa5817bb000000001264deab17c5ee317 * 2 ^ 21888 +
            0x10aa064bbc1ac54d600000000b60a0d1d84e9bf4f * 2 ^ 21696) +
          (0x719e2aa81ee7f620000000008cc45e0b4f89b29e * 2 ^ 21504 +
            0xcf8ec2fb5c2b7655000000009b77d26b0c9eb658 * 2 ^ 21312)) +
        ((0x11cd4d1127f252188000000019f4ff716a3625bde * 2 ^ 21120 +
            0x19b35ff9e9170fe3100000000facb916a6bc3f3a7 * 2 ^ 20928) +
          (0xb134cde372d5343e000000013bb385013d331b5c * 2 ^ 20736 +
            0x10916070228f1879a000000011e4c37015d170160 * 2 ^ 20544)))))

/-- Nonzero terms of the shared mesh integer, starting at term 32. -/
private def meshWeights11Part1 : ℤ :=
  (((((0x1bd3437a67109457300000000460275d62c486df4 * 2 ^ 20352 +
            0xe4172e82a88f4c4e000000009c8a178478b8957c * 2 ^ 20160) +
          (0xc360f01c501940cc00000000a6a46e09f18c0d0e * 2 ^ 19968 +
            0x12db520c3d0a9024c000000019c4674aa4685f513 * 2 ^ 19776)) +
        ((0xd5a9e1eab9bf208700000000baa7b30e80e04460 * 2 ^ 19584 +
            0x869de1834a9671f9000000009c7941100b9cb855 * 2 ^ 19392) +
          (0x1e419bf618c058ba600000001603b70e0f9a3b015 * 2 ^ 19200 +
            0xb18b2fc4c480349c000000010235a9ee2af2f5b8 * 2 ^ 19008))) +
      (((0x69d4a424917c9f270000000125d52dddf36e3ac8 * 2 ^ 18816 +
            0x15a7431e3688875ed00000001576a33a0ce3f7f96 * 2 ^ 18624) +
          (0x1ab10ca4b8939423c0000000140f97f5555ea6a72 * 2 ^ 18432 +
            0xba9f695a060c705c000000011bc04f0a6a891b4b * 2 ^ 18240)) +
        ((0x885b33d0715111fc00000000839f4b5c91c58e0a * 2 ^ 18048 +
            0x13ae0444334b1851200000000c230876f39f1eafe * 2 ^ 17856) +
          (0xd1c962b0459b0b950000000178b3464207b3cd18 * 2 ^ 17664 +
            0x1b0a23d405afe775c00000001059bfbc0a7b2a79d * 2 ^ 17472)))) +
    ((((0x9d90935219950174000000007b70256def7af6b9 * 2 ^ 17280 +
            0x15a1d3f4577e4325600000000d43db59cb89f2887 * 2 ^ 17088) +
          (0x1723ae8373d4f4f2c00000000e2d6234863ad7adb * 2 ^ 16896 +
            0x15b1cc022d6251d53000000010e063af485e1f36d * 2 ^ 16704)) +
        ((0x1491d296d473be648000000006bfc0127522856ca * 2 ^ 16512 +
            0x883ba8dcc6f86d7f00000000d0cf47715d43b087 * 2 ^ 16320) +
          (0xd823d10924ebc9da0000000130a53472daea3bf1 * 2 ^ 16128 +
            0x1344295abc9923003000000013b0df6ddd8356a8e * 2 ^ 15936))) +
      (((0x15672d4c4e2acf229000000011f85c6b007683379 * 2 ^ 15744 +
            0xf0dee0c20808b0ce000000009756fa2680ae8a63 * 2 ^ 15552) +
          (0x1df4614034c16159700000000e1c3295ae9e9a3b5 * 2 ^ 15360 +
            0x1573a5d8153264cf700000001a36010018a432e30 * 2 ^ 15168)) +
        ((0x26eabe31d31d967800000000ba66b8d9015e2458 * 2 ^ 14976 +
            0x1863fcebb6f7668b400000000fc6029be6f8d1626 * 2 ^ 14784) +
          (0x12c8e7de58f665ded00000001427c537747b63c7b * 2 ^ 14592 +
            0xa88aa3e77c53ba0e00000001986a056e8e73c2e4 * 2 ^ 14400)))))

/-- Nonzero terms of the shared mesh integer, starting at term 64. -/
private def meshWeights11Part2 : ℤ :=
  (((((0x150b5c447bcff4c520000000147e66528d1d3b329 * 2 ^ 14208 +
            0xf6c50ccb6df8e72f000000007ce7f80aeb69c5b3 * 2 ^ 14016) +
          (0x118cc1936c709e7760000000104d246d8d4e58908 * 2 ^ 13824 +
            0x1a685cdcce99ce64e000000018b835cffce943de7 * 2 ^ 13632)) +
        ((0x15cec9241544b4fb600000000cddbf7f497b56c91 * 2 ^ 13440 +
            0xe56477c00d7a958a000000016b018d2cc2931618 * 2 ^ 13248) +
          (0x1efefedc55efec95800000000792c00d33fd32dc1 * 2 ^ 13056 +
            0x124d2fd8a5ba8d3a1000000013773c08b62420d74 * 2 ^ 12864))) +
      (((0xce4dd4bda622d25e00000000d58d792f92e3b23b * 2 ^ 12672 +
            0xf5eb9e7c4745f15500000000affc8f6cf1336e4f * 2 ^ 12480) +
          (0x18b2bc2ec1b6e5b98000000014e21b338508f816e * 2 ^ 12288 +
            0x18ca6205df6eb148800000000abda74c11d3c904b * 2 ^ 12096)) +
        ((0x10abb6872a765127300000000e7ce70cbe65f04c0 * 2 ^ 11904 +
            0x85f25b2532fb2fa900000000b6ca714370c0bbe0 * 2 ^ 11712) +
          (0x135b9e98d128e5c5100000001318d3349efbad531 * 2 ^ 11520 +
            0x1dc539f9728bfbe41000000010fd6e39ed4164dc8 * 2 ^ 11328)))) +
    ((((0xa81289bb9a6fe64c00000001233028a028e3db57 * 2 ^ 11136 +
            0x1bdb57c59a979fd700000000100011ac80947be2e * 2 ^ 10944) +
          (0x9dbaf70cf1859a76000000018c58e1f4d9b77e05 * 2 ^ 10752 +
            0x1703c562b88a015e600000000cb860226f5a06c7f * 2 ^ 10560)) +
        ((0xe7613e1f84a08fdd00000000ed8be132d2983627 * 2 ^ 10368 +
            0xb0c3d3768c4e61fa00000000ca4a1c85844fc4be * 2 ^ 10176) +
          (0xcb400a17f4bad53600000001850016887600634c * 2 ^ 9984 +
            0xd4f59f138f37b9dd0000000112cac6da6bb9f7f2 * 2 ^ 9792))) +
      (((0xd36f3e3d29effd42000000016c2fc4df67433cf8 * 2 ^ 9600 +
            0x146f28a51ed42907a00000001538ed6b1dac7a01c * 2 ^ 9408) +
          (0x1c114588b7fa2cc2000000000feadd463d697a5f5 * 2 ^ 9216 +
            0x7e21ccd0564d636c00000000f9b01922777d5b52 * 2 ^ 9024)) +
        ((0xa877619de8f88c9200000000cc245dd36a328a44 * 2 ^ 8832 +
            0xb21ae50a62b88cab00000000f6317c2396ab73b6 * 2 ^ 8640) +
          (0x2eaa611cc230dd8e00000000aee0f7a38492afa5 * 2 ^ 8448 +
            0xd8333d351eb99bba00000000f396f50f51cd9ad6 * 2 ^ 8256)))))

/-- Nonzero terms of the shared mesh integer, starting at term 96. -/
private def meshWeights11Part3 : ℤ :=
  (((((0x15212a07e84d8cb2000000000ec48907d38d0c32e * 2 ^ 8064 +
            0x234fbcbb1e707bd0200000000c7a0c2c60f33b659 * 2 ^ 7872) +
          (0x93ea1f0df8da262000000000ca1c2a863410189f * 2 ^ 7680 +
            0x104ac1809cd9c0adf00000000a5a207bed9899e40 * 2 ^ 7488)) +
        ((0x14e0c37af5744b6dc0000000145dec655d9594a1c * 2 ^ 7296 +
            0x1d5245195b773258200000001162afb09178474f5 * 2 ^ 7104) +
          (0xbe11b155eb9613d600000000fe5e52dc6dcf0a07 * 2 ^ 6912 +
            0x139666eddc327bbb0000000013e954ad1e9099796 * 2 ^ 6720))) +
      (((0x17607b9501d51e0080000000120944cdb2135dce9 * 2 ^ 6528 +
            0x2fceba804837244c00000000fb384c7772ac0da1 * 2 ^ 6336) +
          (0xf4ca506e5f1273e900000001436e20110946e757 * 2 ^ 6144 +
            0xd7c0bb5912ea338f00000000fc85adaf7685adcf * 2 ^ 5952)) +
        ((0x1834287beedaf5a76000000010a754934794cde9c * 2 ^ 5760 +
            0x179d19a71c8a64a67000000014a0e367ddd29cca4 * 2 ^ 5568) +
          (0xfb5d00e96a55495c000000017d0ac5cd129a8ff0 * 2 ^ 5376 +
            0x1b27abc35b1eb9d8a00000001a08eb465368bfcfd * 2 ^ 5184)))) +
    ((((0xed2e779b35d3befd00000000d6a19be951d7ef61 * 2 ^ 4992 +
            0x15d2044b7e905d2ec0000000040f2297ecac2e6e1 * 2 ^ 4800) +
          (0x10759fbc4ab3d30a40000000142d94dde880eb8a1 * 2 ^ 4608 +
            0xbf714ae5a6ea85e6000000014803f33097121488 * 2 ^ 4416)) +
        ((0x206f149ba2121fa2600000001edaf0389a378c986 * 2 ^ 4224 +
            0x101d6ce1c952ac10500000000cd76616d88beb3e6 * 2 ^ 4032) +
          (0x868b5833069543ec00000001a6153acf2a91a473 * 2 ^ 3840 +
            0x16fac8380508e9de200000001591e0f2ff1ebc916 * 2 ^ 3648))) +
      (((0xf72346888a9ce80100000000cdab252dcc50de34 * 2 ^ 3456 +
            0xf1448e856d96337300000000aea29d18d7831901 * 2 ^ 3264) +
          (0xf4b96e3be12ce43200000000ee735080d81ddcb9 * 2 ^ 3072 +
            0xe0ad2eb1ed66b96900000001eea4b9dba927b5df * 2 ^ 2880)) +
        ((0xf650a3ba4cdd14480000000063ecbeac24d612e4 * 2 ^ 2688 +
            0xbbf6f7becd3353fb00000000f6b19ee415a222f3 * 2 ^ 2496) +
          (0x1af0fb21601e8138600000000e2a863ea29a5e6a1 * 2 ^ 2304 +
            0x11275e692d407b077000000009bd71cea000c59dc * 2 ^ 2112)))))

/-- Nonzero terms of the shared mesh integer, starting at term 128. -/
private def meshWeights11Part4 : ℤ :=
  (((0xec2c1b9eb744d8cf00000000710ef4c7fedaf5bf * 2 ^ 1920 +
        0xce5046e3150017b90000000089e537044726b6ea * 2 ^ 1728) +
      (0x1886fc41d58932bcf00000000a9c92ce43503abf4 * 2 ^ 1536 +
        (0xceb13da90514ca0900000000ea2bd976f6bbad11 * 2 ^ 1344 +
          0x1183af886166195810000000114555481c822d18b * 2 ^ 1152))) +
    ((0x1282e4a2e71051a2800000001df222c186bb668a6 * 2 ^ 960 +
        (0xaabe54b50fa0d57a000000009666f69be2830bcf * 2 ^ 768 +
          0x18040d68d5719fd9600000000a60a363a523ea908 * 2 ^ 576)) +
      (0x17da199b450af735b00000000935bda5d35933425 * 2 ^ 384 +
        (0x10a8f2e055ad39c4100000001d5e98b6e3e5a1216 * 2 ^ 192 +
          0x1997c7490a6ae5a890000000012f5d5917df7ac2b * 2 ^ 0))))

/-- Packed direct weights in radix 2^96, before restoring the mesh offset. -/
def meshWeights11 : ℤ :=
  ((meshWeights11Part0 + meshWeights11Part1) +
    (meshWeights11Part2 + (meshWeights11Part3 + meshWeights11Part4)))

/-- Verify all 723 records of batch 11, including the weight sum,
the packed contributions, and the rounding allowance, by kernel reduction. -/
theorem mesh_weights_11 :
    slotSummary 12 45056 0 =
      shiftSummary 36543 (5374398729650660649709, meshWeights11, 584745086) := by
  have h : slotSummary 12 45056 36543 = (5374398729650660649709, meshWeights11, 584745086) := by
    decide +kernel
  rw [slot_summary_shift 12 45056 36543
      (by
        rw [h]; decide),
    h]

end PseudoPrime.PrimeTestBounds.MillerRabin
