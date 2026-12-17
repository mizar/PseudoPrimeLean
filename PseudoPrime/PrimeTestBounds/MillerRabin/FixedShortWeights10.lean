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
private def meshWeights10Part0 : ℤ :=
  (((((0x4e88a6c8e13f306 * 2 ^ 28992 + 0x11a509c65b7da24460000000084da4d8c03af4b98 * 2 ^ 28800) +
          (0x6526e6c7d4c84cfd000000010d467f71ea406a0e * 2 ^ 28608 +
            0x1240fa0fb85fc260800000000a189c57dbeadb314 * 2 ^ 28416)) +
        ((0x113555d431e790ac70000000148d1442e694d4fcb * 2 ^ 28224 +
            0x8c9925bb46be87a2000000015eb37c24965ceb86 * 2 ^ 28032) +
          (0x11d9fdd4b39b0a59200000000d45aeb4715bb1bd9 * 2 ^ 27840 +
            0x5688c4ac3233dc2a00000000a87734a4a782afa1 * 2 ^ 27648))) +
      (((0x1330f3eb58f006b8500000000f6478b6e840800ce * 2 ^ 27456 +
            0x13cf1d1b0ec7df85100000001205445a8f441d576 * 2 ^ 27264) +
          (0x97069e3a4623541b00000000577d04a80d1d7c71 * 2 ^ 27072 +
            0x1bd01f0253d25fae700000000eba8ef6199fc312b * 2 ^ 26880)) +
        ((0x117b83653c6dd03e100000000af62978a8a531be1 * 2 ^ 26688 +
            0xfbd49ef84462944a000000017a737640f277df38 * 2 ^ 26496) +
          (0x152670135c80abbb7000000004309137742e42bab * 2 ^ 26304 +
            0x8c7b77c3a61fb0bc000000011f1f53ef179011fc * 2 ^ 26112)))) +
    ((((0x10e9ca7c9106c9ee7000000012eab618a796b2f02 * 2 ^ 25920 +
            0x1ce28bf163955d0e400000000f31068646f6fe2ba * 2 ^ 25728) +
          (0xb7526c465f628b1200000000e10a1ce06cc9527d * 2 ^ 25536 +
            0x14c36087c6e494aaf00000001291e4cf54a61baed * 2 ^ 25344)) +
        ((0x1ebb25e0e6f2da02a0000000192b09567a638883f * 2 ^ 25152 +
            0x12ef119652520d26100000000d7d222667c33dd7f * 2 ^ 24960) +
          (0x18a50f36006cd425f00000000d4f2a36bf33b2b67 * 2 ^ 24768 +
            0xddfad915392b7077000000016ad60a4c14e67cf5 * 2 ^ 24576))) +
      (((0x1270a03cc9312570f000000014ca2d783306da66f * 2 ^ 24384 +
            0x6e8e80a1f9ad0fc9000000000dd6101ffd18de99 * 2 ^ 24192) +
          (0x11b5a0d32b3772c7700000001b749b83f1fd9fc51 * 2 ^ 24000 +
            0xf9554d3dc7c4e8e300000001ae820b3d1177014b * 2 ^ 23808)) +
        ((0x10fd84b34b94b822300000000e1247bbcc7784da9 * 2 ^ 23616 +
            0x1beb8cad74b3556b700000000ecbc8c9175682c85 * 2 ^ 23424) +
          (0xee8aeeb2b9baf3310000000126257a60707b315c * 2 ^ 23232 +
            0x151647abefb6681a5000000016e84bf297cb5db02 * 2 ^ 23040)))))

/-- Nonzero terms of the shared mesh integer, starting at term 32. -/
private def meshWeights10Part1 : ℤ :=
  (((((0x6bb1c908b80c519900000000c913fb587061ef1b * 2 ^ 22848 +
            0xe65899ec6c18789e0000000107847aceb77e37cc * 2 ^ 22656) +
          (0x112d4dbd20e35d971000000017578ee6c4393dcd8 * 2 ^ 22464 +
            0x6fd06a4a8af15e6e000000008c645e3e54924005 * 2 ^ 22272)) +
        ((0x1500ca87dd70ed4b000000001758ee4cade38655f * 2 ^ 22080 +
            0x1883f831a5eaac7970000000106b08767d42a5528 * 2 ^ 21888) +
          (0x186b70c1ff209c2fc000000010425afe78d595026 * 2 ^ 21696 +
            0xa34c32c170a3c5ec00000000b032c87cdadaef0c * 2 ^ 21504))) +
      (((0x1003efdec77fbc9260000000154af773e3e20b878 * 2 ^ 21312 +
            0x117c450ee22c0974500000001d213dd6de0990dea * 2 ^ 21120) +
          (0x204fce9b04cc61aa700000000950fae8d0a86467e * 2 ^ 20928 +
            0x11727daade6ec386e000000005f7aa4503400f9e5 * 2 ^ 20736)) +
        ((0xdc0f76cd1f42e68a00000001d3368d4e8527553b * 2 ^ 20544 +
            0x7dba3bd929d54c9e000000011ec8ed581b3626c1 * 2 ^ 20352) +
          (0x51ab0eeb53a588c90000000078568e72e63b8f39 * 2 ^ 20160 +
            0xe9b88af4cfd0308700000000f5a4bc98a4d23451 * 2 ^ 19968)))) +
    ((((0xed542ef403f894c500000000ad3b48c7b54d257e * 2 ^ 19776 +
            0xe0fb0750d4c0ad6f0000000085646fd714de303e * 2 ^ 19584) +
          (0x88f453f114d0efb0000000013251060b177aabef * 2 ^ 19392 +
            0xac368f89b47e377d00000000b819e29ca3cb7878 * 2 ^ 19200)) +
        ((0x127931a9555e67e8700000000b1034cfb59b4a142 * 2 ^ 19008 +
            0x7fc9faa710845b000000000059878752a73789b8 * 2 ^ 18816) +
          (0xa2bc682953357383000000008bb9124f1c727baf * 2 ^ 18624 +
            0xd0eabb98767b26cf000000005925fd9ef9b99ab9 * 2 ^ 18432))) +
      (((0x1181c7ca1cccd7ba5000000017183960449646625 * 2 ^ 18240 +
            0x150f1ca6e19a24c9500000000ec11ae03bb27bf31 * 2 ^ 18048) +
          (0xdc39e5b28a24eb35000000014d61b72590824b87 * 2 ^ 17856 +
            0xc5368f0af3ebda0e0000000092c3ca211218f7cd * 2 ^ 17664)) +
        ((0x14d3ace0be5a96a6a0000000092a46e2adcc58754 * 2 ^ 17472 +
            0x13335a0a3bdad89bb0000000128a1fac4d98200fc * 2 ^ 17280) +
          (0x1a60fc022b6cdb11e00000000faae9e57853c09ee * 2 ^ 17088 +
            0x1d1cb7572673d667800000000f34a8f83dde56742 * 2 ^ 16896)))))

/-- Nonzero terms of the shared mesh integer, starting at term 64. -/
private def meshWeights10Part2 : ℤ :=
  (((((0x12183b69c12458e9700000001dc58997cf9bec3a1 * 2 ^ 16704 +
            0x181b8df5ff92b9d060000000123d5d1d42d4afc56 * 2 ^ 16512) +
          (0xc343b3616818ff4500000000e53f1f387d283a19 * 2 ^ 16320 +
            0x142f064d7105e110000000000abf2dcb307ef514a * 2 ^ 16128)) +
        ((0x81d95dff2ae60cc600000000e723d4a1367f5ed8 * 2 ^ 15936 +
            0x147d8cf57c78db6a40000000130460c74366ec411 * 2 ^ 15744) +
          (0x132c22d0bed8e220e00000000f4afb542f6b26e73 * 2 ^ 15552 +
            0xd9c831cfeb4fa2da00000000eba6c4db1f6f290c * 2 ^ 15360))) +
      (((0x1018134e0fd09a94b000000015f9702b1be18c357 * 2 ^ 15168 +
            0xcfcbc3ad19ed451300000000b9397e28aa585a2f * 2 ^ 14976) +
          (0x10a6b013685f7401b00000000e743b6e47c945463 * 2 ^ 14784 +
            0xf6ff0ce4bf048f8200000001263c157134295338 * 2 ^ 14592)) +
        ((0x1660345a3c97b6a5c000000000bd676ddaeec0e42 * 2 ^ 14400 +
            0xebfc04eb6fd25ba50000000172b7c049ab47fd5c * 2 ^ 14208) +
          (0x7d98fa9faf58e189000000008dda11f358c04c96 * 2 ^ 14016 +
            0x1236444eb6f9a2a6000000000f6f11b4d9d135d3d * 2 ^ 13824)))) +
    ((((0x10abfe906b59cf66800000000e6072656473f9120 * 2 ^ 13632 +
            0x1860af0cc81d88f000000000ce82986e95954541 * 2 ^ 13440) +
          (0xb22ec1ce4d25c81f0000000134a0a9d744bdc04b * 2 ^ 13248 +
            0xe4d3223f0eb387e900000000f4b5d187693f4227 * 2 ^ 13056)) +
        ((0x10ca69f8bf93dfc4300000001461cc80a65fbee2f * 2 ^ 12864 +
            0xd86b67893ffa7e1800000000ee846486b80380c2 * 2 ^ 12672) +
          (0x14c472677e0dfa26900000001bf7dbf651aef422d * 2 ^ 12480 +
            0xd9e4b547a9c7d4520000000161effc314aa9ae59 * 2 ^ 12288))) +
      (((0x157791977c7c150ba000000019d545348824babb6 * 2 ^ 12096 +
            0x962cbee0626f3605000000015d72cded75c0f144 * 2 ^ 11904) +
          (0x128b283ddc2b42ae300000001269da2953146e2cd * 2 ^ 11712 +
            0x161357b43b5bee69200000000cdf3728355d87747 * 2 ^ 11520)) +
        ((0x8b8ce7800b47816000000000db25caa33cc32684 * 2 ^ 11328 +
            0x1479250341973abf8000000006277a7c905474dc4 * 2 ^ 11136) +
          (0x2a6293341f89269600000000ddf57d2af82b45b6 * 2 ^ 10944 +
            0xe6073d319b5139e0000000004a18572da788a4e4 * 2 ^ 10752)))))

/-- Nonzero terms of the shared mesh integer, starting at term 96. -/
private def meshWeights10Part3 : ℤ :=
  (((((0x1b38fe53f946fa05c0000000181ab951d2f91bdb3 * 2 ^ 10560 +
            0xb217c5aa87ce96c1000000005ecfe4db78dab3f0 * 2 ^ 10368) +
          (0xa276a59977a756a300000001349eb9c4ab5d3f20 * 2 ^ 10176 +
            0xd3cdbc28877ac9180000000137a3bd701a202fd8 * 2 ^ 9984)) +
        ((0x165c24d7846f7b1ed000000017d5c054ce56c0d2d * 2 ^ 9792 +
            0xe5938c9577b8c025000000009cfb11da85ad6841 * 2 ^ 9600) +
          (0x149be4ea69b46dec00000000095fc7b76c12684ae * 2 ^ 9408 +
            0xd2dc4f853c464dd800000001aea133f47c895b24 * 2 ^ 9216))) +
      (((0xedb35526e45b6b310000000070002946d6f1e01f * 2 ^ 9024 +
            0x14656971e9cdb17bb00000000c39b87c9013fab96 * 2 ^ 8832) +
          (0x111b26dc5041f3fd3000000005fa46ed5be4585f1 * 2 ^ 8640 +
            0xed0fd5018c19ffff000000018c5cb57f9896382f * 2 ^ 8448)) +
        ((0x163d05df770dcff6900000000748fda9a9309a6b5 * 2 ^ 8256 +
            0xc81894385983f90b00000000f8064e84beb664b4 * 2 ^ 8064) +
          (0x1b1ebe36dce55651c00000000f7b161360d563398 * 2 ^ 7872 +
            0xff04849a85392ba700000001122b84c768d8a39a * 2 ^ 7680)))) +
    ((((0xfb55b2481e3f7a650000000156ca118f8f8fd614 * 2 ^ 7488 +
            0x7adb7d78488eb9e700000000ba955f879889a604 * 2 ^ 7296) +
          (0x5728ca451bb9c340000000014ea943c37b4653b6 * 2 ^ 7104 +
            0x7d77c17c9b25f1a5000000012506b8308441f078 * 2 ^ 6912)) +
        ((0xa46de75dcb9d5a9e00000000ea2fc1f5ba0607eb * 2 ^ 6720 +
            0x129c0bf43cc0b27f200000001668767e006ff64a2 * 2 ^ 6528) +
          (0xe91c5611bfca88cf0000000145997b16d2466b28 * 2 ^ 6336 +
            0x8ea77a6468fd99ae0000000055955e2171cb1535 * 2 ^ 6144))) +
      (((0x83d65fbb8e860f9f00000000eb5537e0f907da5e * 2 ^ 5952 +
            0x17b341e6baa9982e000000000efa7f71ffb73bed1 * 2 ^ 5760) +
          (0x18f5a68da3ccb7996000000018c21b9d80c4df65a * 2 ^ 5568 +
            0x133a53c7ae6b459da0000000123032bc6e03a1d42 * 2 ^ 5376)) +
        ((0xa9248c58cc54246800000000ea3036379481fc5e * 2 ^ 5184 +
            0x167f24b255c8c81b30000000044a8549e768e8d66 * 2 ^ 4992) +
          (0xdf215d4dc79c3a460000000193d45f7de7d1f9fb * 2 ^ 4800 +
            0x14a4fd14549fd7e300000000101a11e466b415921 * 2 ^ 4608)))))

/-- Nonzero terms of the shared mesh integer, starting at term 128. -/
private def meshWeights10Part4 : ℤ :=
  ((((0x11a927fd41bcfe738000000012bb1d2924713ee5f * 2 ^ 4416 +
          (0x58ed92983c4e8739000000016241369786c2481d * 2 ^ 4224 +
            0xd89de57b55f91aee00000000c0574c0adf29b04e * 2 ^ 4032)) +
        (0xe603e92d386dc6de000000007b9b730eac62ef58 * 2 ^ 3840 +
          (0xf226f06e6e6e01ea00000001226e5ed1015c6006 * 2 ^ 3648 +
            0xdb11713d9496f749000000010b4610423533574b * 2 ^ 3456))) +
      ((0xc522509a66e4f8b1000000007e1239b1aee013e1 * 2 ^ 3264 +
          (0x11524a924ce3f64440000000096d855d6d8fa5fac * 2 ^ 3072 +
            0xd57c419b820b5e5300000000ef6d0a9a5f6d7870 * 2 ^ 2880)) +
        (0x816a48231d770846000000011d4ad1bc3c954a21 * 2 ^ 2688 +
          (0x13f46747c7e6eaa890000000136a5e5f38639a37e * 2 ^ 2496 +
            0x12b1484f1e30a9f6800000000c74d67dddd32683d * 2 ^ 2304)))) +
    (((0x32decb9c252bf560000000009d9f90c689deaa2f * 2 ^ 2112 +
          (0x11bdd2b428496374500000001a2686a87ba9c57fe * 2 ^ 1920 +
            0x19349bd0ed1ea7eb50000000149a3d9f1b23ba558 * 2 ^ 1728)) +
        (0x9637aa1e9e5d6bad00000000ca41b1dfd817e575 * 2 ^ 1536 +
          (0xa7b03948c8f7fb0400000000c9370acca05691b3 * 2 ^ 1344 +
            0x14f973a7dc863f53100000001eed2b2f7861926a6 * 2 ^ 1152))) +
      ((0x1360f22f200109443000000006d03008957d4d0ba * 2 ^ 960 +
          (0x323dc011580b8b9600000000862530f75de63028 * 2 ^ 768 +
            0x124d3051aa9dd633d0000000179583ced7cbd0801 * 2 ^ 576)) +
        (0xeb9d834c364769bf00000000bf190bb452d803f4 * 2 ^ 384 +
          (0x126271dcff961dbca000000008f791f8a2a0905b3 * 2 ^ 192 +
            0x753e97633f199006000000001ad57c966becd7d2 * 2 ^ 0)))))

/-- Packed direct weights in radix 2^96, before restoring the mesh offset. -/
def meshWeights10 : ℤ :=
  ((meshWeights10Part0 + meshWeights10Part1) +
    (meshWeights10Part2 + (meshWeights10Part3 + meshWeights10Part4)))

/-- Verify all 707 records of batch 10, including the weight sum,
the packed contributions, and the rounding allowance, by kernel reduction. -/
theorem mesh_weights_10 :
    slotSummary 12 40960 0 =
      shiftSummary 36242 (5452478863040960985275, meshWeights10, 593240322) := by
  have h : slotSummary 12 40960 36242 = (5452478863040960985275, meshWeights10, 593240322) := by
    decide +kernel
  rw [slot_summary_shift 12 40960 36242
      (by
        rw [h]; decide),
    h]

end PseudoPrime.PrimeTestBounds.MillerRabin
