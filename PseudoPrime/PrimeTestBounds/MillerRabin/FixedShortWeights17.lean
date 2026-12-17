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
private def meshWeights17Part0 : ℤ :=
  (((((0x2dacf9857c70200e * 2 ^ 17472 + 0x13f72fa0f87231c650000000183d064eb15e0d1c5 * 2 ^ 17280) +
          (0x106cbdb24ae02f7f100000000d70d3dd3e95c825c * 2 ^ 17088 +
            0x1213d8d48e7a5acdb000000018afe3ee3eb5ec6f8 * 2 ^ 16896)) +
        ((0x1b94084a3a15e910300000000fe1cf0deb5ce7869 * 2 ^ 16704 +
            0x10b5f8820c649139a00000000e8229c3a1d42f55b * 2 ^ 16512) +
          (0xc085c867ebe336d4000000009f01597eb6d11a50 * 2 ^ 16320 +
            0x11dcd0b3403e0d651000000012eecc9ca41a68b04 * 2 ^ 16128))) +
      (((0x20502003314904bbd000000015a68cd095058b762 * 2 ^ 15936 +
            0x167e816d34650a1110000000155374e905171f121 * 2 ^ 15744) +
          (0x13b06490023ee0ce30000000181dfb7304e11de9d * 2 ^ 15552 +
            0x1069f8168aa6329d7000000014587f7895ff663fa * 2 ^ 15360)) +
        ((0x1820ff2684e517c420000000151c1c9099fe32f96 * 2 ^ 15168 +
            0x1c8cd168d3c31e40b000000014d47059809c81c83 * 2 ^ 14976) +
          (0x1bcb17e64a32a72da000000012f1f4c1b71e68836 * 2 ^ 14784 +
            0x12009cd5eaff5586a000000015ac594d3ef6f5777 * 2 ^ 14592)))) +
    ((((0x10dfed673c3e766a5000000017e7912f546b139e7 * 2 ^ 14400 +
            0x153cde7fcb6e673eb00000001182510bb49587737 * 2 ^ 14208) +
          (0x17999d16673bd94d10000000166dc44b3b746df4b * 2 ^ 14016 +
            0x1099272f3f64577250000000100b0999946967444 * 2 ^ 13824)) +
        ((0x17e9b5237edb49856000000011e0a102932842e62 * 2 ^ 13632 +
            0xfb767516b5bba22c00000001a4cbc1d23e4c8a43 * 2 ^ 13440) +
          (0xafeca41af7875ad4000000011d7600b0b8f2d7c1 * 2 ^ 13248 +
            0x19373a2930ef806ab000000014b7e2d19fd133da8 * 2 ^ 13056))) +
      (((0x1b1b79be8696ba3e500000000f10fc34432fe5b9a * 2 ^ 12864 +
            0x18818a927ab7c35a6000000011148d2cee4bfba7d * 2 ^ 12672) +
          (0xdcde86b8e03a70460000000192c8dd62e0f129c3 * 2 ^ 12480 +
            0x1dc5b28fe88b8a9c600000001b2a080ecafc39d64 * 2 ^ 12288)) +
        ((0x156944e2fa42c6e2400000000fed3e331a5f59199 * 2 ^ 12096 +
            0xdf3501148568051a000000016f87664ab5797e63 * 2 ^ 11904) +
          (0x18e47ebf1cccc2a910000000186de25733e022280 * 2 ^ 11712 +
            0x167ac95836407b0dc0000000130205f78c4b9d065 * 2 ^ 11520)))))

/-- Nonzero terms of the shared mesh integer, starting at term 32. -/
private def meshWeights17Part1 : ℤ :=
  (((((0x137a346141517012200000001c8ae6843ba062539 * 2 ^ 11328 +
            0x1dc6e8febdd2013f300000001c6f41246986e34bc * 2 ^ 11136) +
          (0x14a623340ff5034f200000000b1baf6755177a510 * 2 ^ 10944 +
            0x12e1e89e0e586068a0000000131b3b7bf4f41fa9a * 2 ^ 10752)) +
        ((0x13966fb3df1022ac500000000a84ededce194068b * 2 ^ 10560 +
            0x1248a0c0f61961b620000000107a57af0ae15023a * 2 ^ 10368) +
          (0x1994584177d062ab2000000015ee7c32a7ec408c6 * 2 ^ 10176 +
            0x1336115e426a8cfef000000015f8412f9f491219f * 2 ^ 9984))) +
      (((0x1105d1ab2327d0dcf000000010485195f21d28de9 * 2 ^ 9792 +
            0x1ca07141ef3e67783000000014984bcdcc7eea8bf * 2 ^ 9600) +
          (0x1154dbd529c12d73300000000e06e8918924102df * 2 ^ 9408 +
            0x1d05a37b43f8ddf9200000000f8228b3e538d0222 * 2 ^ 9216)) +
        ((0x1393a70092b7ba238000000016a3bcd8f0240c387 * 2 ^ 9024 +
            0x146aee8c8c3ec0cab000000010016b112daf8bcb2 * 2 ^ 8832) +
          (0x180507f5fd7471bb00000000188b3bc3cd994d049 * 2 ^ 8640 +
            0xdc43cfb6974840ce00000001b6da127b2f880584 * 2 ^ 8448)))) +
    ((((0x908e6eafff33a84f00000000ee956c2c9b93bd2b * 2 ^ 8256 +
            0x123d2397d013aac38000000013ff78a77eb3e40c2 * 2 ^ 8064) +
          (0xfbf56126da9d905b00000000c81d91e8159cc42c * 2 ^ 7872 +
            0x1110c38c915e4355b00000001fe116e43ee06244c * 2 ^ 7680)) +
        ((0xbe0347715392f23c00000001513630bb36f72b33 * 2 ^ 7488 +
            0x170540ed64d3134b700000001334a747c6dfe1805 * 2 ^ 7296) +
          (0x14b6b33fad574330400000001aa56231e6627a224 * 2 ^ 7104 +
            0x2426c2a0b6bb515a50000000134930002b0751ecd * 2 ^ 6912))) +
      (((0x116851905db2ba05300000000b591d093678b3ed4 * 2 ^ 6720 +
            0xd34d79bcd91d837700000001d2bd2d1fb55a7d31 * 2 ^ 6528) +
          (0x10557c45e96f331d300000000b710ab38d774e00c * 2 ^ 6336 +
            0x143ff7b60f2a2fab7000000011e5502f8fe4bc6b9 * 2 ^ 6144)) +
        ((0x885bc352e2757fb400000000cbeaf2e9381009c4 * 2 ^ 5952 +
            0x1b3029417253a15bf00000001035731ee3b538cc7 * 2 ^ 5760) +
          (0x1739a0475f1cd434c00000000faef3caecc906231 * 2 ^ 5568 +
            0x17a630f6032248fb300000000fd311deff4a8484f * 2 ^ 5376)))))

/-- Nonzero terms of the shared mesh integer, starting at term 64. -/
private def meshWeights17Part2 : ℤ :=
  ((((0x11156e91dfc2a352a000000009f2a211301079a3b * 2 ^ 5184 +
          (0x1d626d9ce280a0199000000021d5e508e48f57ca6 * 2 ^ 4992 +
            0xda18db8202c767a200000000bea7800572e6fde5 * 2 ^ 4800)) +
        ((0x14ec7d896355c8d2d00000001313ceddb838525b5 * 2 ^ 4608 +
            0xcd3b9381a5cbb79a00000000a9fe3a702370c7c2 * 2 ^ 4416) +
          (0x101930bcf05402f3a00000001ad28b59000bfcb9f * 2 ^ 4224 +
            0x197d6bcf41a9434ad00000001183d49541784e8b9 * 2 ^ 4032))) +
      ((0x179c5baf086249edd000000016a0340afecfcabb7 * 2 ^ 3840 +
          (0x123a5156f9f986bb9000000019fbd54f901f82bf4 * 2 ^ 3648 +
            0xca5e1a6dda1c2ea5000000017bdb2ce510cb3604 * 2 ^ 3456)) +
        ((0x16a864c49b4342048000000015054abc6390d1056 * 2 ^ 3264 +
            0x19f171e9d43e65a40000000022098e0c3dc1f6209 * 2 ^ 3072) +
          (0x1ef49e58e0f4f5d2100000000c344abad3059afc3 * 2 ^ 2880 +
            0x1332e811cac4fde7e000000016a86d77814cecdf4 * 2 ^ 2688)))) +
    (((0xf97e99aadb7f0c17000000011795b78d943f3c29 * 2 ^ 2496 +
          (0xf7d5b5c88f2696610000000151c8b051fbaefe8f * 2 ^ 2304 +
            0x1bf3fae2df902d5a600000001a771082bd478aade * 2 ^ 2112)) +
        ((0x1634eb000531c7b9f000000010bd82622adf8323a * 2 ^ 1920 +
            0x1573db8599964f4d0000000012a1d9d28df4b060a * 2 ^ 1728) +
          (0xc432d0b4c6f5b98100000000caafe9e96d0bcc60 * 2 ^ 1536 +
            0x128bfeceaa84f4642000000019c837e5e717f3f89 * 2 ^ 1344))) +
      ((0x1b3ab78f5453b85c70000000137d8fb73ace87f02 * 2 ^ 1152 +
          (0x18a8fdac3b22209a70000000160416edc37ec79eb * 2 ^ 960 +
            0x1a151fae618d7d3e400000001d0e6e5a983fb2f67 * 2 ^ 768)) +
        ((0x12f9c63a5467a05b6000000013d1a3eb5ffd64ec3 * 2 ^ 576 +
            0xf39d448a82e9a4d700000001cd9477cc2b8f39fd * 2 ^ 384) +
          (0x1729e8781cd1f94e5000000015de1380768e83fd7 * 2 ^ 192 +
            0x1271153436aba7682000000007e9c406f15310293 * 2 ^ 0)))))

/-- Packed direct weights in radix 2^96, before restoring the mesh offset. -/
def meshWeights17 : ℤ :=
  (meshWeights17Part0 + (meshWeights17Part1 + meshWeights17Part2))

/-- Verify all 679 records of batch 17, including the weight sum,
the packed contributions, and the rounding allowance, by kernel reduction. -/
theorem mesh_weights_17 :
    slotSummary 12 69632 0 =
      shiftSummary 37924 (4247016981768398180543, meshWeights17, 489265165) := by
  have h : slotSummary 12 69632 37924 = (4247016981768398180543, meshWeights17, 489265165) := by
    decide +kernel
  rw [slot_summary_shift 12 69632 37924
      (by
        rw [h]; decide),
    h]

end PseudoPrime.PrimeTestBounds.MillerRabin
