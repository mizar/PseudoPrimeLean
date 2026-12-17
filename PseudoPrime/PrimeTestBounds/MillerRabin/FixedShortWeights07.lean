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
private def meshWeights07Part0 : ℤ :=
  (((((0x54ba44134cb62375 * 2 ^ 40320 + 0x1318f75526bcecc7e00000000ec8daefaac5ab0f0 * 2 ^ 40128) +
          (0x84ea2124c8d261f800000001540ea17831dc2196 * 2 ^ 39936 +
            0xa030fd3ac2ea0542000000009e6f1d4d2bfbfe02 * 2 ^ 39744)) +
        ((0xa2e7cc2e318cc21500000001426109ba9dfceaa8 * 2 ^ 39552 +
            0x15851d3d7a0705d1800000001070a4c11187179bb * 2 ^ 39360) +
          (0x20a65783798c661f00000000c123450b912c1163 * 2 ^ 39168 +
            0x704157c56aba1f7e000000003666ed09a16de004 * 2 ^ 38976))) +
      (((0x87527ae8af6db04c0000000046b8f88057299466 * 2 ^ 38784 +
            0xaaefe3da5b76ea7d00000001648558da05e533d0 * 2 ^ 38592) +
          (0x7101e57875dacd6f000000004e26e95391f4040a * 2 ^ 38400 +
            0x13948e637313aead9000000011036e65ed2dd48b5 * 2 ^ 38208)) +
        ((0xf85edae1d6dece86000000011a21f1d5fef27a3c * 2 ^ 38016 +
            0xca41b0322b1d3a65000000002cae6b840a86faec * 2 ^ 37824) +
          (0x1147a26336758b9600000000107f7db4d381f0e78 * 2 ^ 37632 +
            0xbaf7a2f95eaea2910000000124cb5d7c0d4550c0 * 2 ^ 37440)))) +
    ((((0x6fcb952c9733233700000000a5ec9ac2e77f8606 * 2 ^ 37248 +
            0xa527636242c712a000000001d993ad395881e5b4 * 2 ^ 37056) +
          (0xe6a0ebd07ff13b5e000000007b537896202c6a4f * 2 ^ 36864 +
            0xb66b6a27020169560000000079e5b786ebd35536 * 2 ^ 36672)) +
        ((0x95cd94b156ff192c00000001fb1219f0fb9c9c21 * 2 ^ 36480 +
            0x16da47d24707723f900000000b739ab7db2b7ebe2 * 2 ^ 36288) +
          (0x10f5f8f72ef9c1a7600000001186130e98ba561eb * 2 ^ 36096 +
            0x111ce5c65c8b4d88000000001126fe2b4115d16d6 * 2 ^ 35904))) +
      (((0x12344e5df421e55a000000001806c8baceff02798 * 2 ^ 35712 +
            0x15c4b37b303bdea5000000000b70d726853c9912d * 2 ^ 35520) +
          (0x86c3383b37d35e04000000004e097e227efb1bdd * 2 ^ 35328 +
            0xecfb48ebd6acdefc0000000106f1368a88df94d0 * 2 ^ 35136)) +
        ((0x1537a1ad86d2e098a00000000c6b273f94bfecf57 * 2 ^ 34944 +
            0xe9fb336935e1aad100000000ac03be5aacc43aca * 2 ^ 34752) +
          (0xc8778d4953b5ba3e00000000bea80350e075787c * 2 ^ 34560 +
            0xd619ee7ffb8361380000000124d2db70af4efbae * 2 ^ 34368)))))

/-- Nonzero terms of the shared mesh integer, starting at term 32. -/
private def meshWeights07Part1 : ℤ :=
  (((((0x89baa03072ace972000000005746af8c5be3f69c * 2 ^ 34176 +
            0xb5d9c7cdb10df6a7000000011d43bacbd612da3f * 2 ^ 33984) +
          (0x15b7e4f6d2c4f728900000000e5bc32b93862cca2 * 2 ^ 33792 +
            0x162790ab38019b06a0000000158264b0788447cd9 * 2 ^ 33600)) +
        ((0xbc9785f0727ff8b600000000f9bf292ecfacba68 * 2 ^ 33408 +
            0xb85c90ad929cb93d0000000127d66bd55b1b8698 * 2 ^ 33216) +
          (0x11652c7dcb7040184000000004af3aa044e3ec868 * 2 ^ 33024 +
            0x8659534c8f5eb3aa00000000bd8b2bee1ce773e7 * 2 ^ 32832))) +
      (((0x1540b28f0cddc4ee600000000c535571702106d63 * 2 ^ 32640 +
            0x148db6b585040680800000000ddcfd0f6068dacb3 * 2 ^ 32448) +
          (0x75c73b4b05f0907e00000000a5bf2b7ce965f86a * 2 ^ 32256 +
            0xb3d0c0c9be5738b60000000116a491b390eb3f49 * 2 ^ 32064)) +
        ((0x922008c28ceb4a2c000000004b58fe60421aedc5 * 2 ^ 31872 +
            0xa827f774ab844b6a00000000a0a9df9dbd675f49 * 2 ^ 31680) +
          (0xf741a3ef8db0f6af000000010e2448cd49237d73 * 2 ^ 31488 +
            0x9fb15e64d7ef1372000000017a42d5915a40d636 * 2 ^ 31296)))) +
    ((((0x112be5f22de757a700000000148073ff9c5ec272a * 2 ^ 31104 +
            0xa26e79e4e2d3169b000000001b585890c737677e * 2 ^ 30912) +
          (0x6b48f7010d37033600000000f3ee94e9c4555af0 * 2 ^ 30720 +
            0x84e9daddf2e2004800000000c7177a0e1cebdf8d * 2 ^ 30528)) +
        ((0x10762d42af400eb3d000000004d922d2e28c589df * 2 ^ 30336 +
            0xd7125a94c986378c00000000c2152d4a08df4a12 * 2 ^ 30144) +
          (0x138c1701d2a0ff2000000000bc448abeb078fb04 * 2 ^ 29952 +
            0xf9afe4b802febfa200000000e7686422751ad95e * 2 ^ 29760))) +
      (((0x10f82091ca094955900000000252d9e315222e83e * 2 ^ 29568 +
            0x10485b5dc64868d3700000000d7d886f9bef50f3e * 2 ^ 29376) +
          (0x988d8e7bcdeb0b9400000000c2d69e3344cf9a7d * 2 ^ 29184 +
            0x153fda368f9f6cd560000000057440d2e2a28d9df * 2 ^ 28992)) +
        ((0x9de0b9b9f805ab0500000000a8dcc962f66557ca * 2 ^ 28800 +
            0xe6e229532ff6977c0000000086b80f455d5cc51a * 2 ^ 28608) +
          (0xf1e5b2a03610e558000000012eb13411cfb1c420 * 2 ^ 28416 +
            0xb7de4ea1afdb075b000000006e31e15c5afdceaa * 2 ^ 28224)))))

/-- Nonzero terms of the shared mesh integer, starting at term 64. -/
private def meshWeights07Part2 : ℤ :=
  (((((0x54041f3c6f1922c2000000007959bd6af6812a00 * 2 ^ 28032 +
            0xfc5c9295f390d0370000000095a9e9c9b8f3d651 * 2 ^ 27840) +
          (0x392336b773e95851000000015df5288d6ee286e2 * 2 ^ 27648 +
            0xf6d143dae40bf85a00000000e131c96644ba449a * 2 ^ 27456)) +
        ((0x162a09e427094460e00000000f254dac93e53d024 * 2 ^ 27264 +
            0x9cd23b741dc40f230000000116dc39462c4c2d6c * 2 ^ 27072) +
          (0x11dbfda81925340d10000000195ca0eb63258c8fc * 2 ^ 26880 +
            0xf7cb13e9919302b2000000014d9a8b0e9611301d * 2 ^ 26688))) +
      (((0xb4cce73287bdb5de0000000167424906ce7dc03a * 2 ^ 26496 +
            0x1b00e9d54bd8bb31200000000ec5eeff4909ab503 * 2 ^ 26304) +
          (0x8529d57ed0d7f3350000000118aaf0dc7e9bf557 * 2 ^ 26112 +
            0xc05b41631725214a000000010a67866b94e42cd8 * 2 ^ 25920)) +
        ((0x113b44124be306c0f00000000dac675a1012cf73a * 2 ^ 25728 +
            0xe53a41d48552b4f1000000011c7e56715b08ddbe * 2 ^ 25536) +
          (0x13b5ced6a46b9a356000000012044e6192a2c0cfb * 2 ^ 25344 +
            0x1428d2aca153a228600000001229cbddd14e0ceb5 * 2 ^ 25152)))) +
    ((((0x14786549d0a1b9f8100000000e3a142ef3ce398a6 * 2 ^ 24960 +
            0xdb5c85f8169714270000000042e8eeb9810253c4 * 2 ^ 24768) +
          (0xbee38629801111c60000000042d289fd9a199161 * 2 ^ 24576 +
            0x1104d6af19949d7e2000000008c2bee4a0f440c9c * 2 ^ 24384)) +
        ((0x3a9dc5c6c389203400000000a87ea0990ab8768c * 2 ^ 24192 +
            0xe46a409bc176322f00000001020f49eb4ca4c18d * 2 ^ 24000) +
          (0xe6ddcf96242cecd8000000010a892855f6295f5b * 2 ^ 23808 +
            0x6de4cb601e7c4f870000000099962857fb975ae4 * 2 ^ 23616))) +
      (((0x3a475d5a01175fae00000001ed8269961c1cfad4 * 2 ^ 23424 +
            0xb5846e1b209a8a7200000000899dcd0a2b69ff38 * 2 ^ 23232) +
          (0x14af93db6728ab6ba00000000cf6ff986114ed3e3 * 2 ^ 23040 +
            0x803d240e2f27bf75000000012e73ee60a02f1077 * 2 ^ 22848)) +
        ((0x7a10efda2b36822e00000000c2d48c7a1dd97359 * 2 ^ 22656 +
            0x9ec0869d2b5fee9600000000a63bdb9782df344a * 2 ^ 22464) +
          (0xcbd80aa3a8effa3200000000efe9d0b4eb62b575 * 2 ^ 22272 +
            0xdf5abd57019a6d82000000006b6ce3dad721eda9 * 2 ^ 22080)))))

/-- Nonzero terms of the shared mesh integer, starting at term 96. -/
private def meshWeights07Part3 : ℤ :=
  (((((0xf3d2b5d7b101340e000000007f2dccf5a5463942 * 2 ^ 21888 +
            0xefaadf8af919097a000000013abc485c4659c29a * 2 ^ 21696) +
          (0xd73e2b6243c632e3000000013951ac80a48a062f * 2 ^ 21504 +
            0x8447f7415cf469ad00000000cc8b5eb4453e8775 * 2 ^ 21312)) +
        ((0xd762f58c2b86a60300000000a010601071c4085c * 2 ^ 21120 +
            0x11f9be1cb6f4bed18000000018b87331971c9563f * 2 ^ 20928) +
          (0x89b77d2b62edcd61000000003da34a99486e5e24 * 2 ^ 20736 +
            0xd9aea7e638243fd200000000841bb5da57e8434f * 2 ^ 20544))) +
      (((0x4f4738d0cd192a5400000000958dc97f1d5ee9e7 * 2 ^ 20352 +
            0xbc8361aa57d56b6c000000010d3d62d53f48d0aa * 2 ^ 20160) +
          (0x16f37b06fa3f00374000000005e2b3e0560fe2159 * 2 ^ 19968 +
            0x240f3ed2b2cf4731000000004fda9bfd57c09f11 * 2 ^ 19776)) +
        ((0x1108ee002874dce5c00000001717431ea532f6697 * 2 ^ 19584 +
            0xc294be7335ce874900000000449eb128fc821b34 * 2 ^ 19392) +
          (0x1965087d8a95ba1f2000000012e0c47aae0675fce * 2 ^ 19200 +
            0x772dae236c138eaf00000000a9dbdf1efd3d3d40 * 2 ^ 19008)))) +
    ((((0xea6558e973c56ed9000000014200b6f48c8a6789 * 2 ^ 18816 +
            0x84c81cfbce8d180800000001142b021c88836b18 * 2 ^ 18624) +
          (0x18c3432a08326e0f50000000125775754483ee1ab * 2 ^ 18432 +
            0xc4799ff6baa9320400000000cff8a0e297f5b73c * 2 ^ 18240)) +
        ((0x83a907cb2af541b50000000037446d35a51346ac * 2 ^ 18048 +
            0xfc7d9d50e468e70600000000a1447ab67e009f80 * 2 ^ 17856) +
          (0xbd0368d7cb283e5d00000000d00ee78f5ecd400a * 2 ^ 17664 +
            0x2a3f2168f2d2fc64000000005d35883ba4ff5cc6 * 2 ^ 17472))) +
      (((0xd01ab018de086cbc00000000920191b09397de10 * 2 ^ 17280 +
            0x11ebb89e92ec5c01f00000000a176cc780787518b * 2 ^ 17088) +
          (0x139fef01117a36d1c00000001351865fe3ff8bc9e * 2 ^ 16896 +
            0x17d590cfbffa8978300000001239d8fb55d1d98e2 * 2 ^ 16704)) +
        ((0xf04a3d5a88f44e450000000074f9c4b6b1da4946 * 2 ^ 16512 +
            0x12646dd915b403342000000013f2d4a4dba87003f * 2 ^ 16320) +
          (0x8f26e6ede74d503d000000011ba4b59e18d79665 * 2 ^ 16128 +
            0x155ca742187ca96e3000000014229fed79708eb95 * 2 ^ 15936)))))

/-- Nonzero terms of the shared mesh integer, starting at term 128. -/
private def meshWeights07Part4 : ℤ :=
  (((((0x697b2a6359d68f93000000005c93adae584a3111 * 2 ^ 15744 +
            0x1180dbc73b99d0956000000009f466193e858da8c * 2 ^ 15552) +
          (0xec736b001bb5ae2e00000000fd905fa41aa805d0 * 2 ^ 15360 +
            0x1719f936bb56c1560000000001bde6bac0b40ae96 * 2 ^ 15168)) +
        ((0x104f59f11f04438c1000000007ca52b8fe28ad3e8 * 2 ^ 14976 +
            0xc3915cba81e0feaa000000008d092b4e2e2b415f * 2 ^ 14784) +
          (0xcdc89b13926514cc0000000029ab4f88c4ac8570 * 2 ^ 14592 +
            0x39b56cbdcf04918300000000d0eeef1ea0b8561e * 2 ^ 14400))) +
      (((0x1125771ee285d438a00000000c3a129d74f51f695 * 2 ^ 14208 +
            0x9862f137987a1f220000000064bc8aa69b685a7b * 2 ^ 14016) +
          (0x6e1cbba7b1ed7d2e000000011627d2cfa1a19289 * 2 ^ 13824 +
            0xe6b0adcd4b71004e00000000cbd51e02bfdd9805 * 2 ^ 13632)) +
        ((0x2bd03eedb6ada9b700000000585dc30f74e03ce0 * 2 ^ 13440 +
            0x1125ad521c06eb7bc000000011dbf5f2b1df20ba3 * 2 ^ 13248) +
          (0x1b08e813e2ee107fb0000000153607c111e625fb8 * 2 ^ 13056 +
            0xb705ec7623c47e8b00000000832a721017cf266e * 2 ^ 12864)))) +
    ((((0x19f25f20846da02500000000b6b92b0d1e9325b4 * 2 ^ 12672 +
            0x828625ee3cd81c83000000010b0004ba4b569d0c * 2 ^ 12480) +
          (0x16e0df4b4bfd93a5e00000000dd139b48d8833f88 * 2 ^ 12288 +
            0x112dfa18587a121ee00000000af5ef681c1bf3c05 * 2 ^ 12096)) +
        ((0xb76139bc89201ffa00000000ed7cd7157336c6af * 2 ^ 11904 +
            0x17cc86e3963c8677d000000014aa33a73eee0063d * 2 ^ 11712) +
          (0x18976a66d015d2adb00000000b251201ae5b35833 * 2 ^ 11520 +
            0x287329a2266a6570000000029f5978633ee4270 * 2 ^ 11328))) +
      (((0xd99cb484ec69bef400000000dd0159bb30f30412 * 2 ^ 11136 +
            0xfd0f69a8cc537f72000000000bd05304bdef1e32 * 2 ^ 10944) +
          (0xe42c17cbc378c6d700000000c3dd0d39fbcd86dd * 2 ^ 10752 +
            0x9c7301acb0f712af00000000995fd2436d7ad730 * 2 ^ 10560)) +
        ((0xccc8edb9d04f7b140000000074dde5de857afec9 * 2 ^ 10368 +
            0x12f0e5ccca1130a8a00000000cdbf96d501b2161b * 2 ^ 10176) +
          (0x664cfea4e1d976bb00000000d8098da27547c7b3 * 2 ^ 9984 +
            0xe4b7ed820dbc9e4f00000000fb9caa5bd919ec88 * 2 ^ 9792)))))

/-- Nonzero terms of the shared mesh integer, starting at term 160. -/
private def meshWeights07Part5 : ℤ :=
  (((((0x6b642b6aa50affb700000000f6fc38086a0a5a93 * 2 ^ 9600 +
            0x1312b3d2e61a9d6200000000cacd3705af35f7f1 * 2 ^ 9408) +
          (0x10bfd1566b575951f0000000138a2315aa0a0fa20 * 2 ^ 9216 +
            0xb366529e3afe6dfe00000001ad128b659b28ad59 * 2 ^ 9024)) +
        ((0x14a0223d817a8c67e0000000015fd29d1e5399be6 * 2 ^ 8832 +
            0xe83ee196a2fd5610000000010f26a3c00b16da13 * 2 ^ 8640) +
          (0xcade4e2e6c7481d8000000009725f04bc485e99a * 2 ^ 8448 +
            0xcdfdd8d095c5e6ba00000000b743d682479b3111 * 2 ^ 8256))) +
      (((0xb2db8f1b500f322200000000469a6bf6beacd582 * 2 ^ 8064 +
            0x762019d1c5b5fade00000000b5e0d1e2ed717e23 * 2 ^ 7872) +
          (0x4a4fe5296e462b670000000063e5dbb60b617341 * 2 ^ 7680 +
            0x596519d71fa0c1d000000000ee99399196b887d5 * 2 ^ 7488)) +
        ((0xf576e013dd7dd7b700000000a52bdfbdb5b9e7d1 * 2 ^ 7296 +
            0x1383c7135cbed1bb000000000da89b73685868a4d * 2 ^ 7104) +
          (0xf5441f0353d0b1f800000000976836c06f59bd58 * 2 ^ 6912 +
            0x181a74822131aaaa600000000dd6600763917beeb * 2 ^ 6720)))) +
    ((((0x12013823c12f32e89000000014508ec77f8cbf0d3 * 2 ^ 6528 +
            0x30a6bbf89aee348e00000000b833ed34ad7a8665 * 2 ^ 6336) +
          (0x11bdf22533b3520fd0000000078529c623c8fe3a3 * 2 ^ 6144 +
            0x853f821b6fca283300000000d676f4e48032a480 * 2 ^ 5952)) +
        ((0x9d1dd4f1cd65aa6d00000001349594a12df071c7 * 2 ^ 5760 +
            0x188c85c5925723e2100000000b128129091be52de * 2 ^ 5568) +
          (0x1411e67d1133e03fe000000013ff4865567a8eb9c * 2 ^ 5376 +
            0x1201343781c05b2940000000160e084551550eb56 * 2 ^ 5184))) +
      (((0xcec22c50756d2bb70000000006a4c1b7b07f9914 * 2 ^ 4992 +
            0x11b107a9c02de19d00000000d9b16879983efa9a * 2 ^ 4800) +
          (0x97adaa652e44f7540000000124601b2d2ef58c4f * 2 ^ 4608 +
            0x14e56294dd15e3c63000000013b177991bf6df649 * 2 ^ 4416)) +
        ((0x9bd77dad820ab21900000000d41586fe5a51a288 * 2 ^ 4224 +
            0xff67ebe34957bb8100000000b85d7f97aa885590 * 2 ^ 4032) +
          (0x1515f1f063a9f3fa800000000e03b89a5ebde5885 * 2 ^ 3840 +
            0x13a75f396f885fe4100000001378b5577881fb283 * 2 ^ 3648)))))

/-- Nonzero terms of the shared mesh integer, starting at term 192. -/
private def meshWeights07Part6 : ℤ :=
  ((((0x9dbf958c3f12c61d00000001904e8e4d3698487b * 2 ^ 3456 +
          0x11c3f1250d3ed838d00000000d81a083bd4c80b91 * 2 ^ 3264) +
        (0xf9472e1a7c105d0600000000b3de2bca3eed28b5 * 2 ^ 3072 +
          0xbca47cffec624f2000000001edaef6d325d29687 * 2 ^ 2880)) +
      ((0x109e2fcefe8b7b1ff000000000b37b91f7d94b6b9 * 2 ^ 2688 + 0x5f315e26b9744d7c * 2 ^ 2496) +
        (0x1e7b2b36164bdc4b000000006904f4f62058f8f9 * 2 ^ 2304 +
          (0xd767058df644969600000001123ad4dee0b166da * 2 ^ 2112 +
            0xcf0f36070a01ec5900000000e850970ec34c73ac * 2 ^ 1920)))) +
    (((0xc7c813ed5e728bf10000000144db2a7713b7ca58 * 2 ^ 1728 +
          0xade17936d5e05d800000000099f94e00a4491188 * 2 ^ 1536) +
        (0x6c44d3ebf7efd4c100000000c5d344549498d016 * 2 ^ 1344 +
          (0xc801f180d685c16c000000010087717663afff75 * 2 ^ 1152 +
            0xad5f4133a2a20ffa000000012068b1115034e4e3 * 2 ^ 960))) +
      ((0x48d747ebbaacea480000000057a4f394288da3f5 * 2 ^ 768 +
          0x8b7b954768daf135000000008394fd8fea49e161 * 2 ^ 576) +
        (0x152754e8dfd9fbf5500000000ffa0937542b75e71 * 2 ^ 384 +
          (0x129062522aa04d19d0000000132b24363df84be33 * 2 ^ 192 +
            0x13a270dd4421c045000000000e995a2fa08ce0bf5 * 2 ^ 0)))))

/-- Packed direct weights in radix 2^96, before restoring the mesh offset. -/
def meshWeights07 : ℤ :=
  ((meshWeights07Part0 + (meshWeights07Part1 + meshWeights07Part2)) +
    ((meshWeights07Part3 + meshWeights07Part4) + (meshWeights07Part5 + meshWeights07Part6)))

/-- Verify all 728 records of batch 7, including the weight sum,
the packed contributions, and the rounding allowance, by kernel reduction. -/
theorem mesh_weights_07 :
    slotSummary 12 28672 0 =
      shiftSummary 35118 (6437293288659742303924, meshWeights07, 664277709) := by
  have h : slotSummary 12 28672 35118 = (6437293288659742303924, meshWeights07, 664277709) := by
    decide +kernel
  rw [slot_summary_shift 12 28672 35118
      (by
        rw [h]; decide),
    h]

end PseudoPrime.PrimeTestBounds.MillerRabin
