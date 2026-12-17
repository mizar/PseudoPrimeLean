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
private def meshWeights20Part0 : ℤ :=
  (((((0xaf1364a26dee7e9600000001bf90d9cc1b82fc57 * 2 ^ 14784 +
            0x7a9af12372f45f2e00000001cb45dc5d3b469373 * 2 ^ 14592) +
          (0x13924189d33fe6f5c000000012440f0b3ac861a99 * 2 ^ 14400 +
            0x1898a94d18c432c8400000001eed996d0b24bb652 * 2 ^ 14208)) +
        ((0x2096cd3b165f6a6a0000000018cf289da9e664c1f * 2 ^ 14016 +
            0xef9e2202c8e664d800000001c168d9c93fb4d002 * 2 ^ 13824) +
          (0x152b8f443a81b5aba00000001c007717a3bbdc586 * 2 ^ 13632 +
            0x17aaa1c0c35b89a9b000000019fdcc7c4b5a0d383 * 2 ^ 13440))) +
      (((0x1dc23e3751b7a7d1e000000011abba96f2f5c96ca * 2 ^ 13248 +
            0x14a4730c07f5d048400000001535bc49c0f433a79 * 2 ^ 13056) +
          (0xde42c847c8a8b0ea000000018d7888268cc3c3e0 * 2 ^ 12864 +
            0x19ac71eb243e83db300000001b4268768df7db4fe * 2 ^ 12672)) +
        ((0x162ac6b178ecbb6e000000001d3861778f72d56ee * 2 ^ 12480 +
            0x1b7bd084453ac94ba000000012fbcf852df329bd1 * 2 ^ 12288) +
          (0x18b8b2634dbc845a100000001bcaf660d68ef2bf3 * 2 ^ 12096 +
            0x137be91f55643a1ca00000000b709469c6f94ede3 * 2 ^ 11904)))) +
    ((((0x12e64ccab5bc5376d0000000172cb2dee7176a711 * 2 ^ 11712 +
            0xfce32a45b4fe3dca000000015dcd5495dc7efa02 * 2 ^ 11520) +
          (0x1227e94aa2fc15f4000000001f6e99cbf35379b7d * 2 ^ 11328 +
            0xdc4e5d1fb2584a46000000011c6f81a6d1257f00 * 2 ^ 11136)) +
        ((0x19a0bfea0646861d900000001d0619aafdf44c874 * 2 ^ 10944 +
            0x1f05ea539140e53860000000172e26fa3ce242143 * 2 ^ 10752) +
          (0x1490a0bd902fc4e010000000169c73205dec878fe * 2 ^ 10560 +
            0x130a3beaa85aada5700000001795481fa03649243 * 2 ^ 10368))) +
      (((0x111d923d52b794a05000000015d3638c046747c4b * 2 ^ 10176 +
            0x24e7441404c37a42a000000014b5ff405713cd7a6 * 2 ^ 9984) +
          (0x218f96cbcf5b7271a00000001ae96bbb1a70887e3 * 2 ^ 9792 +
            0x1177cf92479601828000000016cccb9e6faabbe3f * 2 ^ 9600)) +
        ((0x15b9d59b4d94b6e1900000001519a1d0c8ef0e749 * 2 ^ 9408 +
            0x1f978c41299cd4c860000000135e4ea3752ea1b9e * 2 ^ 9216) +
          (0x1a0bff637ee2c7b1f0000000190f59fcd27a57528 * 2 ^ 9024 +
            0x12fc1e40dcd5e2b0e00000002121d58161f58f536 * 2 ^ 8832)))))

/-- Nonzero terms of the shared mesh integer, starting at term 32. -/
private def meshWeights20Part1 : ℤ :=
  (((((0x15fa8f1ce9d7cdbff000000011c80d5417eb1f273 * 2 ^ 8640 +
            0x187101ccfa486d9b10000000100657fd8d12bb43a * 2 ^ 8448) +
          (0x11cb2b57dccad5b1300000001e9ba2b477b950d26 * 2 ^ 8256 +
            0x156674a7eb7270980000000018e8f6302fcbadeb8 * 2 ^ 8064)) +
        ((0x14e9a8d12de89e50e000000011c21c75cdf3974b9 * 2 ^ 7872 +
            0x1c27be5b5a7e8eabb0000000166dea0317c39f267 * 2 ^ 7680) +
          (0x12811e7e69feced3700000001521ea16b03366741 * 2 ^ 7488 +
            0x17dbcebe826fb6c2000000000864dcfa0588b4044 * 2 ^ 7296))) +
      (((0x16d62e43d07d997c9000000017e8e6012bc0ad8c1 * 2 ^ 7104 +
            0x11cba69ea790bf32e000000014836ec67ff9f3ea7 * 2 ^ 6912) +
          (0x118987c5e871e4d2b000000017f3cb08b4a3032db * 2 ^ 6720 +
            0x18fbe9f1ad0d4407d00000000b67d8d4e0e23d254 * 2 ^ 6528)) +
        ((0x1099aa1f06ec8140000000001825fc4c9b4aae5d8 * 2 ^ 6336 +
            0x16e2465afc53b52af00000000e6ada242a35c7abc * 2 ^ 6144) +
          (0x102936cf2a20d7e6d0000000169675d76b53ec1b0 * 2 ^ 5952 +
            0x18169b0ec5ec5c70900000000d4de3cdc613e87be * 2 ^ 5760)))) +
    ((((0x135976837e5a94ff900000001b73de7a638146b3d * 2 ^ 5568 +
            0xcc16204fe9f27dcc000000017d17a9eceeae9d31 * 2 ^ 5376) +
          (0xf04870c79b91e6340000000162b52ac936279364 * 2 ^ 5184 +
            0x1b33ba97ec47f606f00000000b8ad7aff3cd7d412 * 2 ^ 4992)) +
        ((0xf6588994e869705900000001fa5b02669c7b3fd0 * 2 ^ 4800 +
            0x17438a02e57eb275e0000000148a02d4ca50dec40 * 2 ^ 4608) +
          (0x144e81435289c9aa3000000012f25d23445295a15 * 2 ^ 4416 +
            0x18cd92a265afdb430000000016e99e58a3946cbfa * 2 ^ 4224))) +
      (((0x226aa2c6e70aee331000000021f6e0a6636e8e9bf * 2 ^ 4032 +
            0x19cf791afea1256080000000112d218b486ac0bb5 * 2 ^ 3840) +
          (0x1b067a3ad1b19bbce00000001e0d6d1665a437b95 * 2 ^ 3648 +
            0x108364e9fd5451949000000012659a4affd505acc * 2 ^ 3456)) +
        ((0x1c22d10c0bcbaab9a0000000254a67283a528ed38 * 2 ^ 3264 +
            0x15b8a42e0a0163e840000000064cee4155d27bbcc * 2 ^ 3072) +
          (0xeb1c957ee66cca0100000001a070880b76910bf4 * 2 ^ 2880 +
            0x1689ecdc0f866035b000000019d2c0cfd478b14ae * 2 ^ 2688)))))

/-- Nonzero terms of the shared mesh integer, starting at term 64. -/
private def meshWeights20Part2 : ℤ :=
  (((0x14915476c63363a2d0000000148aaa58496052c85 * 2 ^ 2496 +
        (0x1395c7923bb2c7ac500000000a7f9debff90431a9 * 2 ^ 2304 +
          0x163ea885e277efbcb00000000f4a2bbdf22f1c569 * 2 ^ 2112)) +
      ((0x12a6c4803199ec56a000000014a1492671a5755d6 * 2 ^ 1920 +
          0x155bcbaab670289a600000000f03c9f7b79d7a5e2 * 2 ^ 1728) +
        (0x19052bff60ac5e1180000000196ef27c2f9017ed8 * 2 ^ 1536 +
          0x10d175a79936c6ed300000001d557cde7aa1ff6d5 * 2 ^ 1344))) +
    ((0x1d47d42568e6ede8a000000018f43112b6bb7b9c9 * 2 ^ 1152 +
        (0x12f68f03c910542d900000001922cc9c2ba7dd5db * 2 ^ 960 +
          0x1b9a11cb0c98a7b5300000000d40762b7ceabf270 * 2 ^ 768)) +
      ((0x1472cf79a9294f7bc0000000100b714a55cc9cff2 * 2 ^ 576 +
          0xe9d330e8a0bd34b800000001c32bbaec73a8e08a * 2 ^ 384) +
        (0x12d3b24e78dec096100000000d94ac57e36060e8c * 2 ^ 192 +
          0xb90bbfae15f3a5e6000000003974b11c929c4531 * 2 ^ 0))))

/-- Packed direct weights in radix 2^96, before restoring the mesh offset. -/
def meshWeights20 : ℤ :=
  (meshWeights20Part0 + (meshWeights20Part1 + meshWeights20Part2))

/-- Verify all 670 records of batch 20, including the weight sum,
the packed contributions, and the rounding allowance, by kernel reduction. -/
theorem mesh_weights_20 :
    slotSummary 12 81920 0 =
      shiftSummary 38441 (3923713693182262458487, meshWeights20, 452020029) := by
  have h : slotSummary 12 81920 38441 = (3923713693182262458487, meshWeights20, 452020029) := by
    decide +kernel
  rw [slot_summary_shift 12 81920 38441
      (by
        rw [h]; decide),
    h]

end PseudoPrime.PrimeTestBounds.MillerRabin
