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
private def meshWeights15Part0 : ℤ :=
  (((((0x408d9aaab4832111 * 2 ^ 19776 + 0x133fa48d7e7e77d48000000009950b5f6e4443d82 * 2 ^ 19584) +
          (0x1271910cef2b8cf2500000001cd8bf00b0052e98b * 2 ^ 19392 +
            0x128d95386b3a75889000000011e1af87dafb79e9e * 2 ^ 19200)) +
        ((0xf26a662a3462a50000000001c5b3bd189b2ed513 * 2 ^ 19008 +
            0x19980a34ca19399610000000106a9396ea28535c8 * 2 ^ 18816) +
          (0x14a9e8a89451c83ce000000011191fb94308c5b84 * 2 ^ 18624 +
            0xc6921c8b656ca5330000000159824202a9c8f9cc * 2 ^ 18432))) +
      (((0x19071168ea51da02c000000018f5c0291c27d917a * 2 ^ 18240 +
            0xc8564d996c44a2e100000000fc9762edb32caa95 * 2 ^ 18048) +
          (0x1a26d5121fe9c834b00000001102c843c883fc7ba * 2 ^ 17856 +
            0x1520ea36ce0fa256e00000000a3fd2f5d9830d04d * 2 ^ 17664)) +
        ((0x1208e36c9834e929500000001206f2478c3edf2a4 * 2 ^ 17472 +
            0x124a0c9cd438c18e5000000011f52b2dea6e01bac * 2 ^ 17280) +
          (0x188b202a7f94e804b00000000a2f0a353cd481464 * 2 ^ 17088 +
            0x3da7547c0f2059ca0000000117c2cd4ad9d60c24 * 2 ^ 16896)))) +
    ((((0x194b4d06a3efc4bf10000000104ab82ffce8d20e0 * 2 ^ 16704 +
            0x6438bc4781737001000000013f474fc3349180a0 * 2 ^ 16512) +
          (0x212b64bb173655926000000017f1ee877d91c1961 * 2 ^ 16320 +
            0xd321cdeb051b8657000000016cb9244bce8cd7a4 * 2 ^ 16128)) +
        ((0x171d0e8ac6d2f7f310000000168d5c7b75cc602dd * 2 ^ 15936 +
            0x168275fb02c5e5b2400000001bd3ba16c85c24272 * 2 ^ 15744) +
          (0x10dc2b94b98b6e6e300000001237897c667b3727b * 2 ^ 15552 +
            0x1868c8653869a39e7000000015ed00f6ecd141ab9 * 2 ^ 15360))) +
      (((0xd405895b51d752ae00000000f8457a4c8b783582 * 2 ^ 15168 +
            0x18e72772585d183c60000000184d1c739d04d8adb * 2 ^ 14976) +
          (0xd102c13c1377bbc00000000152ae1c0998895f95 * 2 ^ 14784 +
            0x14d80a11621e35a7500000000e98c7f5e83d71c8c * 2 ^ 14592)) +
        ((0x9f5181d4bb6d07c300000000bc6daa66f0789979 * 2 ^ 14400 +
            0x188ae764503efb0ec0000000124b95422b8761fd0 * 2 ^ 14208) +
          (0x7782d4f6500398a1000000015b6141ca1a9876ac * 2 ^ 14016 +
            0x17b1f30744f43caa900000001380edd49ce7b16b5 * 2 ^ 13824)))))

/-- Nonzero terms of the shared mesh integer, starting at term 32. -/
private def meshWeights15Part1 : ℤ :=
  (((((0x2102c22de7f94759a00000001884ebd17d54aacf3 * 2 ^ 13632 +
            0x189ae6d7bcad190540000000100710a4b854397ef * 2 ^ 13440) +
          (0xf67dbf5ebd77b299000000010aca3e84c0acaf58 * 2 ^ 13248 +
            0x18882f8a9ba403fe90000000119117b7c1a2f1216 * 2 ^ 13056)) +
        ((0x192b1cc61f0f70101000000008939188928bf882f * 2 ^ 12864 +
            0x19dd895da7cd25d28000000010e7f505007db59e9 * 2 ^ 12672) +
          (0x128e8955743cf305a00000002234c27232e268823 * 2 ^ 12480 +
            0x1d75d4e6079a2622a00000000d395e90dfdde5075 * 2 ^ 12288))) +
      (((0x14865e64db22501b800000001a295668a5ac18e37 * 2 ^ 12096 +
            0x80d9873d5cf183c90000000134d5ae1fab0295b2 * 2 ^ 11904) +
          (0xb810b6ad1108ee8800000001d549b845a6f20269 * 2 ^ 11712 +
            0x121645cf2c9ad4ec2000000010dd54422ae72ac22 * 2 ^ 11520)) +
        ((0x11ff3c8c5e4216df4000000014a5373a2815bb098 * 2 ^ 11328 +
            0x1ea1e683ea2043b94000000016e3c43599c786f24 * 2 ^ 11136) +
          (0x17d704574b2c63b2d00000001a945983ea24a2890 * 2 ^ 10944 +
            0x15371013412e9d6130000000116913e41b77aa3d7 * 2 ^ 10752)))) +
    ((((0x16a51ee72498ced52000000015db37f7b38ce6edc * 2 ^ 10560 +
            0x139ba36de869e56f7000000012bee944f71fb8b80 * 2 ^ 10368) +
          (0x86ccfa3b6e1fd40500000001007ff4e7ee844b2f * 2 ^ 10176 +
            0xde7904531d6d7ec500000000e88c236efd2b1f87 * 2 ^ 9984)) +
        ((0xd2ce7d7b8e87cd5000000001a00d16c7eb7e1b95 * 2 ^ 9792 +
            0x173d1d0eea9148b4400000000c9ddfce618b77dfe * 2 ^ 9600) +
          (0x16d7375bd5484481800000002188433b45aa8669e * 2 ^ 9408 +
            0x202fb706062897efb0000000162996302fd316b73 * 2 ^ 9216))) +
      (((0x1ccfa4c67b6035a2000000000f43d22ac01a3d2a2 * 2 ^ 9024 +
            0x113d850fc63c5380100000000f80fe0d422ccd72e * 2 ^ 8832) +
          (0xdae9d53f166da12900000000e33deebb0f43574d * 2 ^ 8640 +
            0xfa1bf4b33551d2c200000001723cecb2a7954d96 * 2 ^ 8448)) +
        ((0x1e01c9a34ff7b439800000001602c04e32a7e8577 * 2 ^ 8256 +
            0xf0725653547a3a2d000000011e70b3731ed4a8bc * 2 ^ 8064) +
          (0xf4eb7fb4f5f4c4a500000000ddcd283d174ac082 * 2 ^ 7872 +
            0x12e26c910f6c4f9bb000000008ea8c8d9452ffb30 * 2 ^ 7680)))))

/-- Nonzero terms of the shared mesh integer, starting at term 64. -/
private def meshWeights15Part2 : ℤ :=
  (((((0x13bfb301186541ee500000000b67b2195babc320b * 2 ^ 7488 +
            0xacc1e0f6ac0ea4cc0000000154a13a1a08e3a5c2 * 2 ^ 7296) +
          (0x7cae15be9ea068fa00000001c4b84c4ef3386e80 * 2 ^ 7104 +
            0x195acd4a93b90b86300000000d0e1197809057e59 * 2 ^ 6912)) +
        ((0x12cbaddbdbc2d428300000000ffe504c522fec6a0 * 2 ^ 6720 +
            0xf07a5faee7116b3b0000000138598d70586f6c22 * 2 ^ 6528) +
          (0x1f37155e374f08c5a000000013086d8c0f33b876a * 2 ^ 6336 +
            0x8b4cfba18e627d0d000000010a9c57600a802fc4 * 2 ^ 6144))) +
      (((0x1a21ab87f89a407b900000000a48d46a9e2540592 * 2 ^ 5952 +
            0x1ba8b95e4a9cc99ff000000012496cb6568f8645d * 2 ^ 5760) +
          (0xdd146852f4d0d54300000001319f831a6fec2104 * 2 ^ 5568 +
            0xf2672f0f931e44e800000001df41e45b3428e553 * 2 ^ 5376)) +
        ((0x1757fdf83f5fd53a400000000faab9f6bb59c3e8d * 2 ^ 5184 +
            0x1c5d9b96c93f18c4c00000001035240db6a6f0617 * 2 ^ 4992) +
          (0x64e7adab9118db4a000000015c26fe29b5c9f3fe * 2 ^ 4800 +
            0x114e3be541c64c74e00000001a1235badd11b580a * 2 ^ 4608)))) +
    ((((0x1b31e11427e21184c00000001b9b8d9772dba007a * 2 ^ 4416 +
            0x15a77761133f4bb65000000008a2cd9951b4eeaa8 * 2 ^ 4224) +
          (0x11e97d8109a5cc54600000000f42e6f9797be6cc4 * 2 ^ 4032 +
            0x105f170d84bc113b00000000150f8b7f5078decfb * 2 ^ 3840)) +
        ((0x13f6bc752963e0b6500000001144f281792f1aa73 * 2 ^ 3648 +
            0x1560427bdd6446c3d000000010b7615f298682fbb * 2 ^ 3456) +
          (0x1b81290487eb4f70d00000000deece4cd37e15d3d * 2 ^ 3264 +
            0x16440a9754f0b82fc00000001b1433923d6249233 * 2 ^ 3072))) +
      (((0xc20aeda22af5447600000000f7f941c2bd4727cb * 2 ^ 2880 +
            0x190f4233385e9d87e000000008984cc2b636a4e44 * 2 ^ 2688) +
          (0x130c3207b4341244c000000007ea9b352b121d888 * 2 ^ 2496 +
            0x10b7d90042ca1a0b5000000020e79a341e7155dd7 * 2 ^ 2304)) +
        ((0x195dfdca5bc351465000000017ca2c75887fd026d * 2 ^ 2112 +
            0x16969f376e9b66c0b00000000b6106d296e73c0e3 * 2 ^ 1920) +
          (0xabe3152d4f62c1c3000000014f86e5264557a1c9 * 2 ^ 1728 +
            0x11235ad40ce189300000000016db93023fa21b78e * 2 ^ 1536)))))

/-- Nonzero terms of the shared mesh integer, starting at term 96. -/
private def meshWeights15Part3 : ℤ :=
  (((0x158f64d45389fe01d0000000051cd2160580f77c4 * 2 ^ 1344 +
        0x1aca8765ae18b0d750000000195442be7ccc9a834 * 2 ^ 1152) +
      (0x15f3a6048356b54a00000000102d5a6514f14e29c * 2 ^ 960 +
        0x14d8afcd7abd8e1a6000000017d96020a00bf70f0 * 2 ^ 768)) +
    ((0x18fa81cae73f63bd300000000e341099f2c9a1ef2 * 2 ^ 576 +
        0x4ea854925a6f147f0000000118846603481476a3 * 2 ^ 384) +
      (0x19744b3ca5cf4116b000000013937954d29101078 * 2 ^ 192 +
        0x9e6bb401540a1e69000000001274418b931cdce8 * 2 ^ 0)))

/-- Packed direct weights in radix 2^96, before restoring the mesh offset. -/
def meshWeights15 : ℤ :=
  ((meshWeights15Part0 + meshWeights15Part1) + (meshWeights15Part2 + meshWeights15Part3))

/-- Verify all 693 records of batch 15, including the weight sum,
the packed contributions, and the rounding allowance, by kernel reduction. -/
theorem mesh_weights_15 :
    slotSummary 12 61440 0 =
      shiftSummary 37526 (4556571496067582036237, meshWeights15, 499174657) := by
  have h : slotSummary 12 61440 37526 = (4556571496067582036237, meshWeights15, 499174657) := by
    decide +kernel
  rw [slot_summary_shift 12 61440 37526
      (by
        rw [h]; decide),
    h]

end PseudoPrime.PrimeTestBounds.MillerRabin
