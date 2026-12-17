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
private def meshWeights09Part0 : ℤ :=
  (((((0x79ceac0b8321a65e000000015db8b9d03c8339d9 * 2 ^ 31872 +
            0x607c6540c6432d8d00000000b03aeccc51ba0621 * 2 ^ 31680) +
          (0x100892a3aea25aea5000000017048c635801a1ad9 * 2 ^ 31488 +
            0x141db29376c980b2b000000010d4f14838d5bc82d * 2 ^ 31296)) +
        ((0x114dc1dffc5f1790a0000000038ba2156bbe91560 * 2 ^ 31104 +
            0xa199f7249be26dc600000000d8c850eb0029b2b1 * 2 ^ 30912) +
          (0x180f4ba47a1d764a800000000e65f4eb9afe823fd * 2 ^ 30720 +
            0x187c5dfe59254f8d000000000f5214269681dd482 * 2 ^ 30528))) +
      (((0x127411ac29ebccf0000000001ba46831317f340b8 * 2 ^ 30336 +
            0x100a85d55d6c6aa44000000004d3b4c4c9bf63fcf * 2 ^ 30144) +
          (0x8e13c97de21a100e00000000f23f3e74a6243bea * 2 ^ 29952 +
            0x15e41f0bba25d97a70000000062ecca3c7934befa * 2 ^ 29760)) +
        ((0xcc89a5e7a80cf3b400000000dd54ab22932cd687 * 2 ^ 29568 +
            0x105288c1c7bc3cc3800000001e4713747895d4581 * 2 ^ 29376) +
          (0x144af9ae7a8725cdb00000001449d9a0d7fce12ce * 2 ^ 29184 +
            0x1448fa5cf6ab3283d00000000783532af557439f8 * 2 ^ 28992)))) +
    ((((0x1232a4362957d0e400000000e3643ff27b6e9394 * 2 ^ 28800 +
            0x14bfe534a21b0527a00000001d28da1ea61352a15 * 2 ^ 28608) +
          (0xd6d75654195ec1bf000000015387e031ea149b49 * 2 ^ 28416 +
            0x18beade73eb6cff230000000121c4e7b411127adf * 2 ^ 28224)) +
        ((0xe916877ae96a550800000000db20fcc4019a1143 * 2 ^ 28032 +
            0xf3bc2efde3019302000000008e41388ef1178194 * 2 ^ 27840) +
          (0x8bd9e5b1646a31620000000131ea5696ae08bf72 * 2 ^ 27648 +
            0xe90883ca4d61ad660000000129d334933423f215 * 2 ^ 27456))) +
      (((0x1525dba766e0c738700000001321f02530a9ea1ec * 2 ^ 27264 +
            0x154806dca7d18fcd900000000b80c59cea70a3035 * 2 ^ 27072) +
          (0x50e799579115ad8300000001eb96dbbc2d4dd8bf * 2 ^ 26880 +
            0x1560ea485028a973500000000b8a6625e48d6baa6 * 2 ^ 26688)) +
        ((0x269fa314c499692700000000dbdd03b21c1b9b4c * 2 ^ 26496 +
            0xa109e33fc8afdfb500000000e0a4e90f36562c02 * 2 ^ 26304) +
          (0xc410794a91d28a4d00000001a49b35b16758da64 * 2 ^ 26112 +
            0xbacbae721cb3dd01000000012316740ac00888a3 * 2 ^ 25920)))))

/-- Nonzero terms of the shared mesh integer, starting at term 32. -/
private def meshWeights09Part1 : ℤ :=
  (((((0xf1a35306ad475c0500000000502a290a006c2b11 * 2 ^ 25728 +
            0xf0da4dde679d0819000000014bf3587b2a1e3323 * 2 ^ 25536) +
          (0x1281a55cb3b864c5000000000b0dfbc1fe569ab07 * 2 ^ 25344 +
            0xacc5e77abf44bd3200000001153ae59ca17dfd97 * 2 ^ 25152)) +
        ((0x118b32cac3659eb5a000000019cde29d9288cfb60 * 2 ^ 24960 +
            0x1f574e43ba2370976000000010fb279c6380cbba3 * 2 ^ 24768) +
          (0x80e9da404ea69e5100000000ced4a61987a8a20b * 2 ^ 24576 +
            0x1c44bf59854b63f2300000000f45573d9d779a822 * 2 ^ 24384))) +
      (((0x516654aaf33ee4e800000000e7a8676ecce6e89c * 2 ^ 24192 +
            0x138f26b417668865600000001520c76fab48a0f55 * 2 ^ 24000) +
          (0x14fdaf409c219ef14000000013e252e0e68da4f64 * 2 ^ 23808 +
            0x8c07ce353615c3540000000149069af3a2bd3af4 * 2 ^ 23616)) +
        ((0x20e38c9294a51d03d00000000e05daa1c613258e3 * 2 ^ 23424 +
            0x17e0ed9c05de8d3df00000000cbe770ac2e16cf29 * 2 ^ 23232) +
          (0x9b6f17f43ba27d1200000000b291676bd9280d24 * 2 ^ 23040 +
            0xbf82a278e656759800000000f10f94c9973a0a4c * 2 ^ 22848)))) +
    ((((0x109f1b2e5dae527c800000000e507ca8619f78f21 * 2 ^ 22656 +
            0x7c5256f447481a0e00000000883ad69c959a8fd9 * 2 ^ 22464) +
          (0xefc77483292a1cd6000000010a2f150c10b62b59 * 2 ^ 22272 +
            0xf88b751751a20b4100000000c87f9f05b06c4be4 * 2 ^ 22080)) +
        ((0x12d4e88dde9248352000000014a2c8cbc6f7d9674 * 2 ^ 21888 +
            0x157e10a291b1db30400000000fe7be3015ce80dcc * 2 ^ 21696) +
          (0x16d97dedb7b14f62400000001588e549acf4360da * 2 ^ 21504 +
            0x98ed610bf3ca30cf00000000853c105769288755 * 2 ^ 21312))) +
      (((0xc98ecd4af93bca0d00000000b81ec9608c03efd9 * 2 ^ 21120 +
            0x9f933f76fa091614000000014ecb157422868a20 * 2 ^ 20928) +
          (0x1191efe6dc1f7979800000000cde89e26233f3283 * 2 ^ 20736 +
            0xa3d84d92dde05252000000012f77c0c43472609a * 2 ^ 20544)) +
        ((0x139c079dff684c07c0000000199fd64ee7c5c0a65 * 2 ^ 20352 +
            0x1d706bf4c062c66c400000000adaaa735c722cc99 * 2 ^ 20160) +
          (0xee5b35edd9b2e650000000002ffe8a4389c725b4 * 2 ^ 19968 +
            0x2c38888058a1ad2500000001de4aefbf6ccf6f9b * 2 ^ 19776)))))

/-- Nonzero terms of the shared mesh integer, starting at term 64. -/
private def meshWeights09Part2 : ℤ :=
  (((((0xcc9be1e7c75d573c00000000dda956504c1eb3d3 * 2 ^ 19584 +
            0x1cde09b8f9197837f000000011887cdd519e4b833 * 2 ^ 19392) +
          (0xfd3f0fc1687706fe000000012b80ca8895089829 * 2 ^ 19200 +
            0x5726ad3034a0de3f000000009f1346ebc4dd648e * 2 ^ 19008)) +
        ((0x5caffb3ee32a9f6400000000be56925b1bf2edcd * 2 ^ 18816 +
            0x1466c423704f7c2d100000001775f018c6221dff4 * 2 ^ 18624) +
          (0xf6cdd01f6d55e1cb00000001286f73bf9bc7ef92 * 2 ^ 18432 +
            0x118b7258e4ba5da9100000000f559bcf39d7545b7 * 2 ^ 18240))) +
      (((0x1224f61811588b04300000000dc1deec5ab015a8b * 2 ^ 18048 +
            0xbaaff2c6969e25a10000000128924a05b5d5a1eb * 2 ^ 17856) +
          (0xe2dbcdb89832dc2a00000001d5b377b8636c126a * 2 ^ 17664 +
            0xb838e08e60ee352b00000000c96adf32a1c2a147 * 2 ^ 17472)) +
        ((0x7285ce4dbfa7e53000000000ec9ecc94bbd9627d * 2 ^ 17280 +
            0x8dd4b3b7415d8ab10000000066ad315c7c18ced2 * 2 ^ 17088) +
          (0xe77133371dc46786000000005cafcc7418f70acb * 2 ^ 16896 +
            0xdbc3e096ce9928e6000000014d6799969456154b * 2 ^ 16704)))) +
    ((((0x11ba52f5d1fb76ee600000000f2e544a56da632f3 * 2 ^ 16512 +
            0xbf227b538838589300000001a965f2d0a46923d5 * 2 ^ 16320) +
          (0x1489adf709cda8e16000000002a46095288417524 * 2 ^ 16128 +
            0xd55273925703260f000000014b45a47d8c5146f6 * 2 ^ 15936)) +
        ((0x52505ecb9b5d86730000000102e2f8d0fda040b5 * 2 ^ 15744 +
            0xa8dc6da4d389807800000000c90b60da9ba85440 * 2 ^ 15552) +
          (0x17be33f953384b683000000011fcb2f7d344aa2b5 * 2 ^ 15360 +
            0xe9198ab460b7b7d3000000015ae7326935ac85aa * 2 ^ 15168))) +
      (((0x111a4ba10044ee86d000000007fdc1adc16168702 * 2 ^ 14976 +
            0x10626f51322dabfba0000000068e3af81b6a04c9a * 2 ^ 14784) +
          (0x445e84acdb3bf458000000009f84d96bd8fd8088 * 2 ^ 14592 +
            0xad1351a53df4c07e0000000163b7be454bba3df8 * 2 ^ 14400)) +
        ((0xe3d1579aa5ead08500000000acea5ae5f4962f5c * 2 ^ 14208 +
            0x11177a8d912fcc4aa000000009dcd810e6b3a6274 * 2 ^ 14016) +
          (0x167c2ac128424a591000000018e48e225c5741cc5 * 2 ^ 13824 +
            0x1115de90e650bbe3f0000000091242093109542c8 * 2 ^ 13632)))))

/-- Nonzero terms of the shared mesh integer, starting at term 96. -/
private def meshWeights09Part3 : ℤ :=
  (((((0x7ae9ab522b84d1d800000000a51075af6ab53081 * 2 ^ 13440 +
            0x11a7b8f12881b163b00000000feb6ac6810062d4b * 2 ^ 13248) +
          (0xefef9519c050304e00000001051d2dafdac57a4e * 2 ^ 13056 +
            0xb6c0e0c25542133b000000008a0affeb885ff589 * 2 ^ 12864)) +
        ((0xc468c5ef6e50e82900000000bbb71ea3fc6bea19 * 2 ^ 12672 +
            0xebdad805d89b1c4a0000000074b5b448d52418f9 * 2 ^ 12480) +
          (0x1238a8da514facdba00000000ec348fbe65a5a079 * 2 ^ 12288 +
            0x10f3482f4b88d939c000000019da544a85ba67ff4 * 2 ^ 12096))) +
      (((0x1850ee1bb125f0d0d00000000fdaa1ba31dee4232 * 2 ^ 11904 +
            0xe37f586234782d3100000000f999b49f3b60d232 * 2 ^ 11712) +
          (0xfb3f211b37da321c00000001433184fe69733b0f * 2 ^ 11520 +
            0x1ebcfb6a513e99a2e000000012e4890f15b611016 * 2 ^ 11328)) +
        ((0x1424e2972afd70ad2000000018ada2e60fc426ad7 * 2 ^ 11136 +
            0x9ea051b5d090d67100000000dde62be4bebe25f8 * 2 ^ 10944) +
          (0xa92eba1b25a2731600000000c8cf3720cfb87f7e * 2 ^ 10752 +
            0x1593cdcb01840c348000000012bdf35a85229c3d9 * 2 ^ 10560)))) +
    ((((0xac5e7629fac71c5e00000000c235d340da6a2b98 * 2 ^ 10368 +
            0x1e778e59194efb4310000000195a44ba92df0b745 * 2 ^ 10176) +
          (0xa0d707acde7aecf200000000cf5a4f981eb2d1b9 * 2 ^ 9984 +
            0xfdf1774962050ca100000000fdebc1f0847cfbd2 * 2 ^ 9792)) +
        ((0x49f49fabb19ef39900000000e3f8a37f5f22a729 * 2 ^ 9600 +
            0xb90d14f27eb2f31f00000000df271a5b56cfd5ee * 2 ^ 9408) +
          (0x14939e9c57e3fbbc100000000d04741eb473a6343 * 2 ^ 9216 +
            0x8817c90946c1e9eb000000012c7d275c1d0789bf * 2 ^ 9024))) +
      (((0xb7a834c60751261800000000e1032bb53adfee5f * 2 ^ 8832 +
            0xf92951635475b62100000000a926aa81f7d9c1a4 * 2 ^ 8640) +
          (0x1862ccddcce63bb52000000009e84f90bc2979886 * 2 ^ 8448 +
            0x107ffcc3190eff4d9000000011dc463d4dec94bb7 * 2 ^ 8256)) +
        ((0xa8d40967db42065b00000000910af7daf5705715 * 2 ^ 8064 +
            0xc544eadcdc2405580000000130e247604bb081cb * 2 ^ 7872) +
          (0xc9f49ff35c1dcf9d00000000ba63979545729cbe * 2 ^ 7680 +
            0xf55270e32b7470ac000000008cbfd8b4e1232f29 * 2 ^ 7488)))))

/-- Nonzero terms of the shared mesh integer, starting at term 128. -/
private def meshWeights09Part4 : ℤ :=
  (((((0x13c582ae965cd860c0000000118ab3b3a7b558679 * 2 ^ 7296 +
            0x13e548ef62513ff5800000001334da0760b24a106 * 2 ^ 7104) +
          (0x8143945ed8918e0c00000000f57c49a3442d7c63 * 2 ^ 6912 +
            0xb9d4e2770a67b5480000000135bf1838528458b8 * 2 ^ 6720)) +
        ((0xa7beb0993fd3644e000000008fc142c0d8909e28 * 2 ^ 6528 +
            0x8e987a5800660bce00000000d92b168a22e0fca2 * 2 ^ 6336) +
          (0x1996e2bd98f8123f200000000f717a761d95a1a46 * 2 ^ 6144 +
            0xd3ad6660afbf06bd00000000112a3a9de4bb3ef0 * 2 ^ 5952))) +
      (((0x14d161df96f39b11300000000ddf7c2925749ea0f * 2 ^ 5760 +
            0xd69c319707cc1a58000000016ce6fd767fe072a8 * 2 ^ 5568) +
          (0x6b118f5348495c5a00000000901b38c50f6bf62e * 2 ^ 5376 +
            0x8e708636d08ccb6d000000021174a0a1ce2449e7 * 2 ^ 5184)) +
        ((0x121e77cb8e8812bde00000000bd2ec2f7ab76da8c * 2 ^ 4992 +
            0xe8644309bd682ecb00000000533975a0466ff2a1 * 2 ^ 4800) +
          (0x9f98f0938cb7a6e300000000a41efa3f0463804d * 2 ^ 4608 +
            0xacc412dd362674bf00000000b5d887e28e2d6eb0 * 2 ^ 4416)))) +
    ((((0x19bd19148b643825300000000a60b3a26099893dc * 2 ^ 4224 +
            0xd5e313d80620b3bd00000001657917d29aeb32da * 2 ^ 4032) +
          (0x158b4931423e3a8cb00000000d7173ad3273ad8cc * 2 ^ 3840 +
            0x1028850478af426c5000000016592e1af807a46e3 * 2 ^ 3648)) +
        ((0x84c674396465cfd3000000014159745668e4d3d8 * 2 ^ 3456 +
            0x17c82a59c0b7c5e04000000018e1fec0ba9ea65d1 * 2 ^ 3264) +
          (0xaf24c90bb46a38f200000000605007303cebd2b5 * 2 ^ 3072 +
            0x371e0f6a3f4f4ad200000000b6ea5bd95b67cde2 * 2 ^ 2880))) +
      (((0x184b9767229741b380000000132b6bcadde2ccda0 * 2 ^ 2688 +
            0x100452b624f8ddd8b000000014209bbc3b3b8aaf4 * 2 ^ 2496) +
          (0xb80bc4aac3ee066000000000d4f5383171da1092 * 2 ^ 2304 +
            0xc61d7e86f39367ee00000000f5293bb8e7c26c5b * 2 ^ 2112)) +
        ((0x1a944c3feeb4ec80500000000e7737be8a535559b * 2 ^ 1920 +
            0x166bcc4ac69211d2600000000cca03c7af9f3f182 * 2 ^ 1728) +
          (0x6f263fd1a4107dd100000000763c5e976ae213fd * 2 ^ 1536 +
            0xae717ba240167cb100000000667562708c869b5a * 2 ^ 1344)))))

/-- Nonzero terms of the shared mesh integer, starting at term 160. -/
private def meshWeights09Part5 : ℤ :=
  ((0x16a493c399d0f509900000000d9c381e579646736 * 2 ^ 1152 +
      (0x34e166d8c40996b000000008c230300514245f9 * 2 ^ 960 +
        0x149da54fe8d17748200000000e1e5db743c780cd5 * 2 ^ 768)) +
    ((0x17d6c20f757e0a28c000000016030f5a5c9ef9982 * 2 ^ 576 +
        0x11bf8b1a9469bb71b00000000e686609c6d11eed6 * 2 ^ 384) +
      (0x8c12998439d6d5d90000000133d8b65536401b7c * 2 ^ 192 +
        0x111de568b715821ed00000000b1807dd06cbdd0b8 * 2 ^ 0)))

/-- Packed direct weights in radix 2^96, before restoring the mesh offset. -/
def meshWeights09 : ℤ :=
  ((meshWeights09Part0 + (meshWeights09Part1 + meshWeights09Part2)) +
    (meshWeights09Part3 + (meshWeights09Part4 + meshWeights09Part5)))

/-- Verify all 734 records of batch 9, including the weight sum,
the packed contributions, and the rounding allowance, by kernel reduction. -/
theorem mesh_weights_09 :
    slotSummary 12 36864 0 =
      shiftSummary 35909 (5896176742453073224348, meshWeights09, 641515490) := by
  have h : slotSummary 12 36864 35909 = (5896176742453073224348, meshWeights09, 641515490) := by
    decide +kernel
  rw [slot_summary_shift 12 36864 35909
      (by
        rw [h]; decide),
    h]

end PseudoPrime.PrimeTestBounds.MillerRabin
