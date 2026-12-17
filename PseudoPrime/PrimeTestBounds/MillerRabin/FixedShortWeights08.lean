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
private def meshWeights08Part0 : ℤ :=
  (((((0xfbfaf4f119895f50 * 2 ^ 35712 + 0x160b28dd2d714503f000000004f05833c4c5b4e42 * 2 ^ 35520) +
          (0x6b0cbe21b2cb9bc1000000006722b3933dd161d3 * 2 ^ 35328 +
            0x13f8dc7f50c09bd2400000000f0d7305901b313cf * 2 ^ 35136)) +
        ((0x13f1f363403ef82e900000000df4f8d5b411ca747 * 2 ^ 34944 +
            0x14d2217b56a17413600000000b5e4c96e37dc3f46 * 2 ^ 34752) +
          (0xac057ed4804926740000000106a05ae68af5987c * 2 ^ 34560 +
            0xff7162c194827c9d00000000b815a650bf5d96cc * 2 ^ 34368))) +
      (((0x15eed882708cecbcf00000000ff4f1a5f9caf0781 * 2 ^ 34176 +
            0xacaa876c574ad5f70000000141444cba1e23c368 * 2 ^ 33984) +
          (0x1225aebceb28811e700000000782e42403b18c146 * 2 ^ 33792 +
            0x84a07efa702dba64000000016d99e94e3063d07e * 2 ^ 33600)) +
        ((0x16f924aba4690229200000001728084f2a67b9925 * 2 ^ 33408 +
            0x139f81c19018b3d31000000005c630ddbdfb67878 * 2 ^ 33216) +
          (0x1353194968dc5ed3a00000000dc464dc2b25a1034 * 2 ^ 33024 +
            0xdd153cb46b04f98d0000000115d4051f469f76b1 * 2 ^ 32832)))) +
    ((((0xab208f9c9efc70710000000073fb08072b970635 * 2 ^ 32640 +
            0x118f92da104beea3100000000c81e3d1cc3364e85 * 2 ^ 32448) +
          (0x85cf0ca47ce0d4d700000000f79cb103cd75c145 * 2 ^ 32256 +
            0x149cb46a0212537ed00000000df24d7538a081588 * 2 ^ 32064)) +
        ((0xd12a252c983214820000000032490e8b1677b588 * 2 ^ 31872 +
            0xd052ea95d609168500000000c8e12abaf96710c4 * 2 ^ 31680) +
          (0xdfa79608f3d6b8e5000000010d9f099139fbb14a * 2 ^ 31488 +
            0x175d5a62506d3698500000000b3e780c6172107bc * 2 ^ 31296))) +
      (((0xdad9f22c5e9601b60000000153e1f06ffd329993 * 2 ^ 31104 +
            0x15255b2087cae7e2e0000000117557cd3eb1d40a4 * 2 ^ 30912) +
          (0xf3de959e789a070d000000010d1fc8a5ec9a1a10 * 2 ^ 30720 +
            0x4a62e332d9e6fd49000000013e921ac0ad6b2913 * 2 ^ 30528)) +
        ((0xdbea0615aca00a5000000000e48f5121f110405b * 2 ^ 30336 +
            0x7324dc54cc115a650000000108ab12e2a0db74af * 2 ^ 30144) +
          (0x166acaf82c4faff4600000000c51d6c87faf4d1c1 * 2 ^ 29952 +
            0xe6d74c40dd5186c100000000eaa6e5b8f154cfeb * 2 ^ 29760)))))

/-- Nonzero terms of the shared mesh integer, starting at term 32. -/
private def meshWeights08Part1 : ℤ :=
  (((((0x8b6d6112ddf4831c00000000e13436fd3e7f2ff4 * 2 ^ 29568 +
            0x30291acee11ee0370000000058d073cc7c8af883 * 2 ^ 29376) +
          (0x8d054dbbb21fb7560000000041f7dcd5bfc51948 * 2 ^ 29184 +
            0x14907e32fea1e483d000000006046d4b3d444b2c4 * 2 ^ 28992)) +
        ((0xaf050c9add6c62e7000000010c972edf1f2a8cad * 2 ^ 28800 +
            0x14cc2e1d29759798000000001330e07ea78c8f1dd * 2 ^ 28608) +
          (0xc22e0cf3de595df30000000112509dcbc4197999 * 2 ^ 28416 +
            0x15b6811deb6c072d300000001388e0fe8124847d2 * 2 ^ 28224))) +
      (((0x19f5581fa576670f8000000016b7a9086fa2d0f03 * 2 ^ 28032 +
            0xc7803919ec46016c00000000591dbfef3b2de18c * 2 ^ 27840) +
          (0xb880f06cf4ad1542000000004e6e1b47b863d155 * 2 ^ 27648 +
            0xd21db114c719282900000000cfc4f646f1f9f661 * 2 ^ 27456)) +
        ((0x14642f466b0a8b27000000001084e21c895447b65 * 2 ^ 27264 +
            0x18069c47025d526fe000000016489066dae11c4a8 * 2 ^ 27072) +
          (0xfee245c54a64adeb00000000b2b9f9cc983edb9c * 2 ^ 26880 +
            0x4fa596a4f5b75f5900000000f444ca8868766b59 * 2 ^ 26688)))) +
    ((((0xdfe6085ebdc3d7c20000000060a10177123ce241 * 2 ^ 26496 +
            0x1490ebad26a973b45000000014df3a8dfd0249237 * 2 ^ 26304) +
          (0x694ce05298c8bace00000000b3d45369c4991402 * 2 ^ 26112 +
            0x24fdedc9545b13d60000000102bdb8c87ca3f929 * 2 ^ 25920)) +
        ((0xcedcef2c42d68ad900000000d80552a098bd273c * 2 ^ 25728 +
            0xc84eec3bec1173e100000000d03a2422ceb94dd4 * 2 ^ 25536) +
          (0x16511f879c23e72d900000000dd9683867582e3f7 * 2 ^ 25344 +
            0x1c1bc062f7fab4728000000003d7384d3c4abae9e * 2 ^ 25152))) +
      (((0x10e1db9e0128a7d4400000000e53aee6d88e8cd2f * 2 ^ 24960 +
            0x4e92b2d3f795177b00000001310ee8d3426a9d0c * 2 ^ 24768) +
          (0x18019bf46ec89d01f00000000d4a4e63293e7226a * 2 ^ 24576 +
            0x13b6bade9ce38b83e00000000b5b6bcfb5cffc096 * 2 ^ 24384)) +
        ((0x138d6be111966b144000000012873ac28159bd3cd * 2 ^ 24192 +
            0xf5c053e4fda02b3500000000efd97e06ade2156a * 2 ^ 24000) +
          (0x100f297fe9165c37e0000000163ee91bb241ca451 * 2 ^ 23808 +
            0x1392b8dabfd9c9a010000000123e3263d481d8e8a * 2 ^ 23616)))))

/-- Nonzero terms of the shared mesh integer, starting at term 64. -/
private def meshWeights08Part2 : ℤ :=
  (((((0xf686ae4490c1485500000000cd2d11e8e2db1661 * 2 ^ 23424 +
            0xb1328cc6bafd31a500000000805f117770d89ab2 * 2 ^ 23232) +
          (0xcc6280975bd746d900000001bca833f515725949 * 2 ^ 23040 +
            0xa381e42f2be123aa00000000cfcd7ade335c8a52 * 2 ^ 22848)) +
        ((0x9f5cd58fdc199240000000002e56cbc5254662b5 * 2 ^ 22656 +
            0xd144f39fa3fb833a00000000cdba8654bfabce09 * 2 ^ 22464) +
          (0x1434bc9382b88307c00000000a6e8e8e523d66bb8 * 2 ^ 22272 +
            0x7c3c25132aeb5462000000015f6e509330b565a6 * 2 ^ 22080))) +
      (((0xe494cb466e27d6fe000000014785f1a70b3b7bef * 2 ^ 21888 +
            0x1793f443ce97e075c0000000124f5be518835b783 * 2 ^ 21696) +
          (0xd5ddffe5e36bbbb3000000020a1f6a3b8a0330c4 * 2 ^ 21504 +
            0x1a75eccb520b2d490000000008e3dfec4108f8776 * 2 ^ 21312)) +
        ((0xac9ad9c5cc455b5900000001795f07d44492b035 * 2 ^ 21120 +
            0x107cb1a699dad4952000000006b1c56ab52a6d335 * 2 ^ 20928) +
          (0x94ebb04c8820f587000000014136a41cb91fbb37 * 2 ^ 20736 +
            0x172cd19f115b64c6c00000000c7deebc6a17ec231 * 2 ^ 20544)))) +
    ((((0x505ad8fa77736dd900000000f549092cc9c449ab * 2 ^ 20352 +
            0xb9ea665a066645a80000000094d025a09cdf48b5 * 2 ^ 20160) +
          (0xf0252d2d41323c680000000194746602c8918b5e * 2 ^ 19968 +
            0x140cb28f31bea095d0000000148fbe4bd2feaded6 * 2 ^ 19776)) +
        ((0x1217d7d6868bf9260000000011350900d2ffe4892 * 2 ^ 19584 +
            0x1423b0112565dab600000000139f3034dca041bfd * 2 ^ 19392) +
          (0x1279ebf4fb4afe872000000004b0987733ecedbe7 * 2 ^ 19200 +
            0xb4557486eb24f79100000000bb5137264812344b * 2 ^ 19008))) +
      (((0x6eb5b5da0d9bd13600000000c6f3ab970ee981e9 * 2 ^ 18816 +
            0xa24248843e030e77000000009320096a98069c7c * 2 ^ 18624) +
          (0x11ecffcd0d25c541800000000e9340237ce43c120 * 2 ^ 18432 +
            0x1358538851acbea8400000000d3d34926dc98a989 * 2 ^ 18240)) +
        ((0x129c3647e3a53a57200000000b4e6ff4fb707582f * 2 ^ 18048 +
            0xb44661a610f152a300000000fff36c28389f77ad * 2 ^ 17856) +
          (0x132831ddbe14a0a0c00000001168dcfbdf468f2fe * 2 ^ 17664 +
            0x1279f070b777b7f030000000088241c355ac4d304 * 2 ^ 17472)))))

/-- Nonzero terms of the shared mesh integer, starting at term 96. -/
private def meshWeights08Part3 : ℤ :=
  (((((0xb82ba93bb4347ef0000000011bc80e0f690d33b6 * 2 ^ 17280 +
            0x73f1e903271d232200000000e1be7c94f444fd91 * 2 ^ 17088) +
          (0x147850ed82016593500000000be7cc144ad677dc4 * 2 ^ 16896 +
            0x749f8a06ee62180f0000000168aeada181850236 * 2 ^ 16704)) +
        ((0x10885d63019c142ee000000015da959a4fe4f9bcc * 2 ^ 16512 +
            0x1544ad37ff93ca2f700000000fe5dce17f709a477 * 2 ^ 16320) +
          (0x14489a35ed3a25171000000015a0764ee1a99dd23 * 2 ^ 16128 +
            0x8683f787cb1ce512000000011e4bd317a688f791 * 2 ^ 15936))) +
      (((0xc28c9a87840f22e700000000c53a0b306d1ad2f5 * 2 ^ 15744 +
            0x1d26d7d86893e45a7000000004eaa86fed3d6ecba * 2 ^ 15552) +
          (0x89bc721a9d0b7655000000010ce828860ebb4e40 * 2 ^ 15360 +
            0xc86adac43382da59000000007c63f88c861efbc3 * 2 ^ 15168)) +
        ((0xbf52207729dd4d9e00000001319dc9767a739ee3 * 2 ^ 14976 +
            0x1943b4e54bc40ed7b000000006d5bb957b03c2e1b * 2 ^ 14784) +
          (0xa6983bab0ed823960000000133cee4e5a81b0966 * 2 ^ 14592 +
            0xdfacdfbc20be07900000000061e71a7ac6dfcb18 * 2 ^ 14400)))) +
    ((((0x1086a1904089cb56a00000000b2362d315cf636f0 * 2 ^ 14208 +
            0xa8241f65cf505e4800000000548c19263b9e2101 * 2 ^ 14016) +
          (0x48d4722b492c94b0000000004d3c21d78e90194d * 2 ^ 13824 +
            0x507b93a6ba117538000000008982b87e906a9323 * 2 ^ 13632)) +
        ((0x12a22ccac7dcc1ee0000000198efd4a681f6dacc * 2 ^ 13440 +
            0x183a7f18ad21146ea000000011fb103073630e6a3 * 2 ^ 13248) +
          (0x111b61c4fa9b1277600000000b16a69d4e9240639 * 2 ^ 13056 +
            0x16f6e492d7d3bd7d200000000d0cff32c2ededa52 * 2 ^ 12864))) +
      (((0x969d0f7f222ed67300000000d1ac47b68e8d51d3 * 2 ^ 12672 +
            0x6db78ae7149572ce000000000f78bcca430f8773 * 2 ^ 12480) +
          (0x16a9587f5a7bf0913000000013fbd1091c28bf0b3 * 2 ^ 12288 +
            0xb0c3cfc0afd8ad5c000000017f5c3a7b603a52f2 * 2 ^ 12096)) +
        ((0x5f20081744fd5c7a0000000153ae92bb5b95fba7 * 2 ^ 11904 +
            0xe2a585cb486c789700000000c5544b3fbadf897f * 2 ^ 11712) +
          (0x2fa50a2966b4200b000000011826bcb0906be811 * 2 ^ 11520 +
            0x6b579026bd87248100000001339c2f93b16a5b87 * 2 ^ 11328)))))

/-- Nonzero terms of the shared mesh integer, starting at term 128. -/
private def meshWeights08Part4 : ℤ :=
  (((((0x1116952ab5d984e3c00000000479def931a6694a5 * 2 ^ 11136 +
            0x9414b165ffd2bf87000000008ab501e15dd7024d * 2 ^ 10944) +
          (0x15cdaf437439be84d00000001db6cadb5fecc6e32 * 2 ^ 10752 +
            0xe2a8f966906d32f3000000002f649900bda162bf * 2 ^ 10560)) +
        ((0xad6a61a0d7cad6da00000000d1a71ba4c4ef6d5d * 2 ^ 10368 +
            0xd46ea3bb8e710d12000000010a75ffab0ef8c4cc * 2 ^ 10176) +
          (0x148ed53c975ddd6a400000000f1139e856f2fe46b * 2 ^ 9984 +
            0x1213c7a5b364cacba00000000f4c69a0d366d7b12 * 2 ^ 9792))) +
      (((0xb0ad92f2792c052a00000000caf706f20e83a555 * 2 ^ 9600 +
            0x8c163a13ab3617f000000000a3bd375195782dae * 2 ^ 9408) +
          (0x9ef304a147144b0b00000000b348bb78ec32e719 * 2 ^ 9216 +
            0x114ebf6c41e4bab900000000125f004e9b483f8ff * 2 ^ 9024)) +
        ((0x1bbb1819a70c7036300000000bdb7153b8fbc361f * 2 ^ 8832 +
            0x17b290d90eb3095c1000000001ea894e407fd687c * 2 ^ 8640) +
          (0xac51a108077510f2000000008d26456826cd7264 * 2 ^ 8448 +
            0x7db88c60a5205fbe0000000072a26b9f9873b4a0 * 2 ^ 8256)))) +
    ((((0x88c2725e5da439c0000000006ef4c632fc5bd54c * 2 ^ 8064 +
            0xcb3117009b53d3050000000072884b5995e4ce4d * 2 ^ 7872) +
          (0x10d949cd24e71f81c000000017cda395b50d28f42 * 2 ^ 7680 +
            0x24beb4dfce3ec68100000000c70bfd38e5beab05 * 2 ^ 7488)) +
        ((0xe1ead82ec7f50abc000000008796ee00828b0f94 * 2 ^ 7296 +
            0x1061b26dd7141f4f800000000a1e9ee15455a9ea1 * 2 ^ 7104) +
          (0x1112b5db2849df60400000000a7faa2d110fd2df1 * 2 ^ 6912 +
            0x5015bf85694b13b900000000d49ba4cc2914eba8 * 2 ^ 6720))) +
      (((0x12a12e683dfa5596e00000001404730530ebdcf23 * 2 ^ 6528 +
            0x1c028c6144f3779c300000000697ae9b1be632811 * 2 ^ 6336) +
          (0xf23171d74bd7516900000000b927f92341961548 * 2 ^ 6144 +
            0xcdcf75addcb979e100000000d8eeb928fa679bf7 * 2 ^ 5952)) +
        ((0x112703d2e69fc2a8100000001376cf9e37c31a03e * 2 ^ 5760 +
            0x1932a1263b8c38f3d00000001385d752b8d349f0d * 2 ^ 5568) +
          (0xcd717ad456a52a5900000000b64d0449aaac5337 * 2 ^ 5376 +
            0x6acfb8b0a08e8c2e000000005c1186b7bc343744 * 2 ^ 5184)))))

/-- Nonzero terms of the shared mesh integer, starting at term 160. -/
private def meshWeights08Part5 : ℤ :=
  ((((0x9c27d409711cd32500000000eee2dde91de2b72f * 2 ^ 4992 +
          (0x11a8e0aa8c947ed33000000014510f7f7d803eca4 * 2 ^ 4800 +
            0xf9fad072f25a3340000000012d3a7adb34414a30 * 2 ^ 4608)) +
        (0xfafab5f0cbc6c5a900000001862c5ba64fbb4d59 * 2 ^ 4416 +
          (0x9465124268f9cba6000000011865e09e25082208 * 2 ^ 4224 +
            0x1ba5592cd13aa09db0000000140aebf1a336d1159 * 2 ^ 4032))) +
      ((0x8558e5de43ae0576000000009176ea37a57dfb58 * 2 ^ 3840 +
          (0x11795b761ad4418c10000000038f75ec905be6d35 * 2 ^ 3648 +
            0x8814eaba8f4bf54e000000010d588cd6c3809fcf * 2 ^ 3456)) +
        ((0xcebfbab3cf9d09ca00000000c9b4e9c98760496d * 2 ^ 3264 +
            0x1aa35c91925b2862b00000001038c141121162ce2 * 2 ^ 3072) +
          (0x10fe3b6909fd1dc59000000013e85b682dc9b1993 * 2 ^ 2880 +
            0x131fce0502c167ae2000000008951cb269993d930 * 2 ^ 2688)))) +
    (((0x8bbaa0a2bd5f8807000000012fc9a601bc6611a4 * 2 ^ 2496 +
          (0x150416a539dc8a9e000000000b78fce5a5b09b967 * 2 ^ 2304 +
            0x87e3a1fcca02705f000000009b1af14b95a32ad2 * 2 ^ 2112)) +
        ((0x11e7aba6574fd405200000001668bff76ab1e05ad * 2 ^ 1920 +
            0x10eef53bfccacaed600000000600a2fda83c3d63e * 2 ^ 1728) +
          (0x126659fdaa8050f5c000000012b071e1d00e9be6e * 2 ^ 1536 +
            0xb65779fb3ff6a83f00000000b8b4554cf7d5e327 * 2 ^ 1344))) +
      ((0xf05dae490fd5a0ee000000004e8af4f7302416e9 * 2 ^ 1152 +
          (0x13bcf4f765ba871780000000122c8dc724aba0340 * 2 ^ 960 +
            0x10f56745d94eb141f00000000d7c92ad5e9d0e3ec * 2 ^ 768)) +
        ((0x42ddd13e903380b200000000bd36cefb5afc51b6 * 2 ^ 576 +
            0xc970e8a628835c6600000000c0b6de2662078f56 * 2 ^ 384) +
          (0x119ad69b41bbb895500000000e953f9757824cb58 * 2 ^ 192 +
            0xaa07dabb8150543d0000000013a9ad5d18ccc59f * 2 ^ 0)))))

/-- Packed direct weights in radix 2^96, before restoring the mesh offset. -/
def meshWeights08 : ℤ :=
  ((meshWeights08Part0 + (meshWeights08Part1 + meshWeights08Part2)) +
    (meshWeights08Part3 + (meshWeights08Part4 + meshWeights08Part5)))

/-- Verify all 734 records of batch 8, including the weight sum,
the packed contributions, and the rounding allowance, by kernel reduction. -/
theorem mesh_weights_08 :
    slotSummary 12 32768 0 =
      shiftSummary 35537 (6169289958922742657242, meshWeights08, 671230713) := by
  have h : slotSummary 12 32768 35537 = (6169289958922742657242, meshWeights08, 671230713) := by
    decide +kernel
  rw [slot_summary_shift 12 32768 35537
      (by
        rw [h]; decide),
    h]

end PseudoPrime.PrimeTestBounds.MillerRabin
