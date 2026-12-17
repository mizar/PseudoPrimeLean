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
private def meshWeights12Part0 : ℤ :=
  (((((0xf2f82e8ae160f30500000000f77ac0f20cad7256 * 2 ^ 24192 +
            0xc2d90785d96dbbf00000000c295cfc09643e892 * 2 ^ 24000) +
          (0x1570b1829fe4c9d06000000009f4117cac4bf34e5 * 2 ^ 23808 +
            0x1378507aa029dea8500000000e832f85132d60e15 * 2 ^ 23616)) +
        ((0x13a815075e7b12a6100000000c58829c99ce1ed83 * 2 ^ 23424 +
            0xc0218d1b304f301d00000001560c94e27c133d27 * 2 ^ 23232) +
          (0x1bd560d8bf7b3044e00000000ebfd50a207b3099f * 2 ^ 23040 +
            0x9816fbd27c993edf00000001570b45a9d50a0a43 * 2 ^ 22848))) +
      (((0x13910c194252510bc00000000fe59b12c0bf44676 * 2 ^ 22656 +
            0x1bfafc0d0176ec33a00000000b6382f93567432f8 * 2 ^ 22464) +
          (0xf7c1c6099a10a1eb00000001758da1df31cff0cf * 2 ^ 22272 +
            0x1a8e3f172912fefcd00000001632283f2e8169f94 * 2 ^ 22080)) +
        ((0x1c225005c2895d7da00000001a39d157c675bab83 * 2 ^ 21888 +
            0xc07acd037b118f0900000000420ffdc21c523a0f * 2 ^ 21696) +
          (0x15a7274f93119b44a000000009d2f6ae5a0d16915 * 2 ^ 21504 +
            0x9bdfb8a595dad3470000000199c78430c8ae984d * 2 ^ 21312)))) +
    ((((0x145987f2bef9cbc2c00000001954a79bf61364f7e * 2 ^ 21120 +
            0x13fb87ca26c0af31000000001ea346eff0a94d936 * 2 ^ 20928) +
          (0x18f8c27df12f8dae800000000def982a21668fa97 * 2 ^ 20736 +
            0x19a535135bac600c600000000f3bdad928f1a68d3 * 2 ^ 20544)) +
        ((0xce3a58d9f09f5c4d000000015db511286a8eaa6d * 2 ^ 20352 +
            0x3d68f3ec18ed6e4500000000d7965a17f18da204 * 2 ^ 20160) +
          (0x126272afe9a64a45500000001954335d0d5a00e3b * 2 ^ 19968 +
            0x10185929958237d4b000000013933168000e6fbb0 * 2 ^ 19776))) +
      (((0xfb995cf9a73413470000000084382897827ef966 * 2 ^ 19584 +
            0x67d28192e6e9a69f00000000f86bba4fe6e88ede * 2 ^ 19392) +
          (0x11500f7d825e72a2c00000000d73cf6142dfeeb64 * 2 ^ 19200 +
            0x16fefaf90af27290200000000d87018051e978368 * 2 ^ 19008)) +
        ((0x143568af7450f28a70000000083b3fa31a9f92a0f * 2 ^ 18816 +
            0x180ee43235b4cf59e00000001e554dcbe249f1504 * 2 ^ 18624) +
          (0xc663b70ae90a8c2600000000c04754b88214f829 * 2 ^ 18432 +
            0x1099d3a800cda6e1900000001e5a7e93dd0e0c79b * 2 ^ 18240)))))

/-- Nonzero terms of the shared mesh integer, starting at term 32. -/
private def meshWeights12Part1 : ℤ :=
  (((((0x1aa2abb6b293f178000000000e4be5f7b406c0fe1 * 2 ^ 18048 +
            0xeef0571edc711e5200000001a0c143b5919a779f * 2 ^ 17856) +
          (0x1188f08c624f9fc9b00000000b91b87bdede046fe * 2 ^ 17664 +
            0xd72ebf71181921ff00000000a6f0d68cab86a3f3 * 2 ^ 17472)) +
        ((0x906f07efd8db1d6800000000a441b1f1b44e3dbf * 2 ^ 17280 +
            0x140f99d9e1b397c4f00000000e8c5e73d22ba51bd * 2 ^ 17088) +
          (0x152934187a3c869d800000000ffa37b4fbd2ee066 * 2 ^ 16896 +
            0xed1907306b1c08ee000000013195c4a84b5c7a5e * 2 ^ 16704))) +
      (((0xff12c16b3fa87d12000000016e1ab6630d06fe5c * 2 ^ 16512 +
            0x143008dda69d7c6eb00000001cd2571f9cff05c5f * 2 ^ 16320) +
          (0x1d44a51c0d87aca43000000012c0cf950aa99bd54 * 2 ^ 16128 +
            0xbe8912c05f95e06000000000f704691877f78240 * 2 ^ 15936)) +
        ((0x16ee8356368189dca000000013d580768088db1d9 * 2 ^ 15744 +
            0x10377551ccee5306a000000010f12e5ce7ddd078e * 2 ^ 15552) +
          (0x52d09f888fd700f1000000015fe75140f8a66bf4 * 2 ^ 15360 +
            0xd937f135c70550bb00000001261206981cb82dbc * 2 ^ 15168)))) +
    ((((0x16ec80aae5d7effc2000000008aade48db3bcc4e5 * 2 ^ 14976 +
            0x16798b906b3e5d37b00000000b80b3ff7a08304c2 * 2 ^ 14784) +
          (0x1661220939cf4fe73000000012c81431aa1b91607 * 2 ^ 14592 +
            0x158de7cb5397a9dbe00000000e929969ac0003ace * 2 ^ 14400)) +
        ((0x12eeb2a73320e38be00000001eb585a72dd9225d9 * 2 ^ 14208 +
            0x2161c1d6888d9d4bc00000000a9fe5c711e4050cd * 2 ^ 14016) +
          (0x1135221553c013e9700000000929c78c1c187d8a0 * 2 ^ 13824 +
            0x13b5bd6ea2b68ae40000000013178609eaf539c56 * 2 ^ 13632))) +
      (((0xa9c7f8f3d03baf030000000039d71493a5ba3c35 * 2 ^ 13440 +
            0xde865bf6e3706343000000015d02a8cda3489d28 * 2 ^ 13248) +
          (0x12201af719506e8d300000000dd0ffd763cc264b5 * 2 ^ 13056 +
            0x1a799c011dc60dd38000000017eb6c5cc3b1a55b4 * 2 ^ 12864)) +
        ((0x93b8a7353c5e601200000000b35338f52e3bf355 * 2 ^ 12672 +
            0xf04ff39cf57fee51000000013b7abed36a47b3da * 2 ^ 12480) +
          (0x17b98c6f60064178b00000000cf6330df46d57982 * 2 ^ 12288 +
            0xe1e06821588dff5f0000000100bef75bf1412d22 * 2 ^ 12096)))))

/-- Nonzero terms of the shared mesh integer, starting at term 64. -/
private def meshWeights12Part2 : ℤ :=
  (((((0x34c6942722ffb4ce00000000e18fd839bab3effa * 2 ^ 11904 +
            0xa457d6574735c2b100000000c70c0f3573947974 * 2 ^ 11712) +
          (0x92342d1ebe5a4a09000000018ef92e81c3165eac * 2 ^ 11520 +
            0x18bc96c4248a2f4d2000000008cbf5c9969b50d75 * 2 ^ 11328)) +
        ((0xdf1c398f1ab3f72000000000c8ca089c7941f8b5 * 2 ^ 11136 +
            0x10002c04ad9706d7200000000ef92c267f0d0b25e * 2 ^ 10944) +
          (0x1391be1f8d8cf61a300000000db1b7a0edfcf27aa * 2 ^ 10752 +
            0xf421123988404eba000000010ec3e64ff9f93efc * 2 ^ 10560))) +
      (((0x72082e41bae7efe50000000040a54f5f44a74d40 * 2 ^ 10368 +
            0x1746741bdc2f18f180000000156e7e0c0031a5e6a * 2 ^ 10176) +
          (0xd4baab26451796f700000001073cfd48574461d2 * 2 ^ 9984 +
            0x1b305eeb71b5a07ce000000013ef167aef43787fe * 2 ^ 9792)) +
        ((0x11c501fa76b0438d5000000010401168f1ef18f3e * 2 ^ 9600 +
            0x106b83a859e194ee700000000cd7e75e99963f423 * 2 ^ 9408) +
          (0xcf2566bb9e2b4f0500000001068015b2da2a6434 * 2 ^ 9216 +
            0x12bacdc6c10ac9e0800000000fa728e3732627e2d * 2 ^ 9024)))) +
    ((((0x19c661c38498bec1400000001beddd1be9974d24c * 2 ^ 8832 +
            0xe3d11c0f112c335600000000eab6159eae4d24b2 * 2 ^ 8640) +
          (0x168a79815ca5d85000000000195cbd9d895de6056 * 2 ^ 8448 +
            0x150946d4b4fad6f3500000001a233fec7b2cde7db * 2 ^ 8256)) +
        ((0x13cafb8f229c9ca880000000113012788c363f242 * 2 ^ 8064 +
            0x1064189e6c76b9386000000015634cfbdeeffd58e * 2 ^ 7872) +
          (0x1321bd28c2ff6ff4200000000ec20b14edb414562 * 2 ^ 7680 +
            0xf1bdc1f52836f73c000000013f299f843b4642ad * 2 ^ 7488))) +
      (((0x1698716b98e59c67400000000fd5547cd161bf365 * 2 ^ 7296 +
            0xf426d1c574c7887c0000000104e820668d55b7d4 * 2 ^ 7104) +
          (0x12bb478a26e17b9cd00000000e5002402a9745d90 * 2 ^ 6912 +
            0x1aa4ca9c46e30ddaa00000001937e817610e4377a * 2 ^ 6720)) +
        ((0x128b79594c32e63e600000000ce394fe6be6fe177 * 2 ^ 6528 +
            0x11dc2474688fcf3e7000000013d6c33efc56e6a72 * 2 ^ 6336) +
          (0x1767fb31cc0836e1e00000000ae4e7138a5ec8a95 * 2 ^ 6144 +
            0x1cfb4f29db65ccb610000000046f1d1d922e263c2 * 2 ^ 5952)))))

/-- Nonzero terms of the shared mesh integer, starting at term 96. -/
private def meshWeights12Part3 : ℤ :=
  ((((0x159f598ba1b1ed6fd00000001673f2303161ea93d * 2 ^ 5760 +
          (0x153965e1cb434c1f200000001babbd8dcedb87ec8 * 2 ^ 5568 +
            0x12b8cb2c8e0d34cca00000000c02bcce4ba9a698e * 2 ^ 5376)) +
        ((0x10ab627b5b0e3d90100000001204ddec6c52b092b * 2 ^ 5184 +
            0xcffbfc00bac4f76b000000019fd4fc96738f3697 * 2 ^ 4992) +
          (0x8e1b5f331bca48f50000000059ee0a6c93d4e7f9 * 2 ^ 4800 +
            0x10e728b6b162b7962000000016951779aa5b6b93d * 2 ^ 4608))) +
      (((0xbdf4806085cd8d9b000000010c93f7e2a8da57d7 * 2 ^ 4416 +
            0xdafde9cb80d16901000000010f834be0f5ed85ca * 2 ^ 4224) +
          (0x9fd8c315f92f9c9000000001159162d87c3eb238 * 2 ^ 4032 +
            0x80691b3f31e295100000000133cd7ccdd5dac106 * 2 ^ 3840)) +
        ((0x1d5f7cc222b98172300000001446e0f5e0d187ca5 * 2 ^ 3648 +
            0xfc73e52062932faa00000000b1c40ffcedd29f5b * 2 ^ 3456) +
          (0x182a78f40e69e07cf0000000175c73c4b3cc29f60 * 2 ^ 3264 +
            0xf5129d2a4ac0588400000000f71f6960e38cf352 * 2 ^ 3072)))) +
    ((((0x13746b3c70d830b83000000007a6b435b6a293e4e * 2 ^ 2880 +
            0x130d9485b9938d3d700000001373fe32d10189317 * 2 ^ 2688) +
          (0xe615044a7589e7c700000000cbad97ef1268a2bd * 2 ^ 2496 +
            0x7e4d3c69413b227f0000000126410a34597da3ef * 2 ^ 2304)) +
        ((0xba4722efa37241da0000000132e05359db86851f * 2 ^ 2112 +
            0x9bd9eeb06d49762500000000f0f834afc8f97f11 * 2 ^ 1920) +
          (0x1143ef9b404fc4ff400000001211d9126f6ac071c * 2 ^ 1728 +
            0x1ae690c487d839303000000012a1da662e55da4f4 * 2 ^ 1536))) +
      (((0xebe6241e7c92f87400000000dcd595f788fe0620 * 2 ^ 1344 +
            0x1d6e82c1b779c6dd80000000115a9cd87dd57b316 * 2 ^ 1152) +
          (0xcb4d4eb1c307cc8d00000000f8cbe1de1d2a5b67 * 2 ^ 960 +
            0x14819f6c10cefb7400000000169db1b20071a03e8 * 2 ^ 768)) +
        ((0x11760c3151a9ba49200000000caca46aa3cd42490 * 2 ^ 576 +
            0x7cdf5bfd3c7e1de100000000d243ebd925bf116a * 2 ^ 384) +
          (0x186321e67bb69cd19000000015f98357e95cec915 * 2 ^ 192 +
            0x9f4d5b595e83c79b0000000039b5d44d2302f542 * 2 ^ 0)))))

/-- Packed direct weights in radix 2^96, before restoring the mesh offset. -/
def meshWeights12 : ℤ :=
  ((meshWeights12Part0 + meshWeights12Part1) + (meshWeights12Part2 + meshWeights12Part3))

/-- Verify all 702 records of batch 12, including the weight sum,
the packed contributions, and the rounding allowance, by kernel reduction. -/
theorem mesh_weights_12 :
    slotSummary 12 49152 0 =
      shiftSummary 36819 (5042439918770327933354, meshWeights12, 548627346) := by
  have h : slotSummary 12 49152 36819 = (5042439918770327933354, meshWeights12, 548627346) := by
    decide +kernel
  rw [slot_summary_shift 12 49152 36819
      (by
        rw [h]; decide),
    h]

end PseudoPrime.PrimeTestBounds.MillerRabin
