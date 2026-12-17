/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortRow
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortGammaLower
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortGammaUpper

/-! # Signed height and gamma certificates for the FixedShort grids -/

public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Magnitude block 0 of the packed heights for mid row 38,
starting at bit 0 of the signed polynomial's absolute value. -/
private def midRow38Part0 : ℤ :=
  (((((0x0000000000000002bae037960000000000000002cc6c82cc000000000000 * 2 ^ 240 +
                    0x0002de67c3700000000000000002f0d565a8000000000000000303bb0341) *
                  2 ^ 720 +
                (0x0000000000000003171f752100000000000000032b09161a000000000000 * 2 ^ 480 +
                  (0x00033f7b86460000000000000003547679e6000000000000000369f6324d * 2 ^ 240 +
                    0x00000000000000037ff549b9000000000000000396705f87000000000000))) *
              2 ^ 1200 +
            ((0x0003ad6ac3840000000000000003c4f040620000000000000003dd150df0 * 2 ^ 240 +
                  0x0000000000000003f5f446f000000000000000040fab54f3000000000000) *
                2 ^ 720 +
              (0x00042a506fa5000000000000000445e923f400000000000000046265e904 * 2 ^ 480 +
                (0x00000000000000047f9f2cf600000000000000049d528f33000000000000 * 2 ^ 240 +
                  0x0004bb23b3fa0000000000000004d8a34ab80000000000000004f55893fe)))) *
          2 ^ 2400 +
        (((0x000000000000000510cb0f5200000000000000052a89f1ef000000000000 * 2 ^ 240 +
                  0x0005422ec83000000000000000055761f0c0000000000000000569df6451) *
                2 ^ 720 +
              (0x00000000000000057978664f00000000000000058611ac16000000000000 * 2 ^ 480 +
                (0x00058f9f8fb30000000000000005962103240000000000000005999a88aa * 2 ^ 240 +
                  0x00000000000000059a132b3300000000000000059796c212000000000000))) *
            2 ^ 1200 +
          ((0x0005922914cb000000000000000589dafc2800000000000000057ec4ce51 * 2 ^ 240 +
                0x000000000000000570dde8b10000000000000005602156f9000000000000) *
              2 ^ 720 +
            (0x00054c928c700000000000000005363e26f600000000000000051d40341c * 2 ^ 480 +
              (0x0000000000000005019b27700000000000000004e35427bb000000000000 * 2 ^ 240 +
                0x0004c27f7c9300000000000000049f2d7caa00000000000000047966ed2f))))) *
      2 ^ 4800 +
    ((((0x00000000000000045135fdad000000000000000426b16f0d000000000000 * 2 ^ 240 +
                  0x0003f9fc909c0000000000000003cb475d0000000000000000039ac785e8) *
                2 ^ 720 +
              (0x000000000000000368a9e6730000000000000003350614d6000000000000 * 2 ^ 480 +
                (0x0002ffdc259e0000000000000002c8dcefac00000000000000028fb2596f * 2 ^ 240 +
                  0x0000000000000002543fa4b100000000000000021690f91a000000000000))) *
            2 ^ 1200 +
          ((0x0001d6ec248f000000000000000195f62fe5000000000000000154bbdbb0 * 2 ^ 240 +
                0x000000000000000114ade3450000000000000000d787fe01000000000000) *
              2 ^ 720 +
            (0x00009f1b2acd00000000000000006d08842c0000000000000000429d38a9 * 2 ^ 480 +
              (0x000000000000000020d41eee000000000000000008287243ffffffffffff * 2 ^ 240 +
                0xfffff85d4bebfffffffffffffffff07330f4ffffffffffffffffeec6271c)))) *
        2 ^ 2400 +
      (((0xfffffffffffffffff15acc9dfffffffffffffffff633866cffffffffffff * 2 ^ 240 +
                0xfffffb873737fffffffffffffffffff02877000000000000000002a7a5f4) *
              2 ^ 720 +
            (0x00000000000000000396ae2500000000000000000323b17e000000000000 * 2 ^ 480 +
              (0x000001f41f1b000000000000000000ae83a3ffffffffffffffffffd1e1e3 * 2 ^ 240 +
                0xffffffffffffffffff8818ebffffffffffffffffffb0b11b000000000000))) *
          2 ^ 1200 +
        ((0x00000008cf4c0000000000000000004bf05200000000000000000059bb7f * 2 ^ 240 +
              0x0000000000000000003f921900000000000000000013ff1cffffffffffff) *
            2 ^ 720 +
          (0xffffffed3ddcffffffffffffffffffe17784fffffffffffffffffff171dc * 2 ^ 480 +
            (0x0000000000000000000bb85a00000000000000000019a26f000000000000 * 2 ^ 240 +
              0x0000000c2bd6ffffffffffffffffffebb63f00000000000000000006e6fe))))))

/-- Magnitude block 1 of the packed heights for mid row 38,
starting at bit 9600 of the signed polynomial's absolute value. -/
private def midRow38Part1 : ℤ :=
  (((((0x00000000000000005af086ac00000000000000005b8d2a3f000000000000 * 2 ^ 240 +
                    0x00005c387d0200000000000000005cf28c0e00000000000000005dbb7e07) *
                  2 ^ 720 +
                (0x00000000000000005e93688f00000000000000005f7a5eaa000000000000 * 2 ^ 480 +
                  (0x00006070ae6600000000000000006176780e0000000000000000628bdc70 * 2 ^ 240 +
                    0x000000000000000063b10748000000000000000064e61ce8000000000000))) *
              2 ^ 1200 +
            ((0x0000662b505500000000000000006780de20000000000000000068e6fd54 * 2 ^ 240 +
                  0x00000000000000006a5de3f100000000000000006be5c838000000000000) *
                2 ^ 720 +
              (0x00006d7efc5800000000000000006f29b800000000000000000070e6445f * 2 ^ 480 +
                (0x000000000000000072b4ddce00000000000000007495c70e000000000000 * 2 ^ 240 +
                  0x000076894e420000000000000000788fd6fa00000000000000007aa9a797)))) *
          2 ^ 2400 +
        (((0x00000000000000007cd71a4c00000000000000007f188393000000000000 * 2 ^ 240 +
                  0x0000816e4eaf000000000000000083d8d4a400000000000000008658725e) *
                2 ^ 720 +
              (0x000000000000000088ed823700000000000000008b9872a0000000000000 * 2 ^ 480 +
                (0x00008e59b94500000000000000009131cb06000000000000000094212608 * 2 ^ 240 +
                  0x00000000000000009728303c00000000000000009a476767000000000000))) *
            2 ^ 1200 +
          ((0x00009d7f4d850000000000000000a0d0737f0000000000000000a43b4baa * 2 ^ 240 +
                0x0000000000000000a7c0682f0000000000000000ab604ada000000000000) *
              2 ^ 720 +
            (0x0000af1ba4ba0000000000000000b2f303270000000000000000b6e71563 * 2 ^ 480 +
              (0x0000000000000000baf86c890000000000000000bf27a14b000000000000 * 2 ^ 240 +
                0x0000c37571410000000000000000c7e280ee0000000000000000cc6f8a64))))) *
      2 ^ 4800 +
    ((((0x0000000000000000d11d4b280000000000000000d5ec7a4d000000000000 * 2 ^ 240 +
                  0x0000daddea770000000000000000dff268230000000000000000e52ac3d4) *
                2 ^ 720 +
              (0x0000000000000000ea87c9fa0000000000000000f00a4310000000000000 * 2 ^ 480 +
                (0x0000f5b32d4f0000000000000000fb8363c20000000000000001017bd4ad * 2 ^ 240 +
                  0x0000000000000001079d823900000000000000010de951a0000000000000))) *
            2 ^ 1200 +
          ((0x000114605b6500000000000000011b03ac3f000000000000000121d43ffc * 2 ^ 240 +
                0x000000000000000128d3363f00000000000000013001962b000000000000) *
              2 ^ 720 +
            (0x00013760979800000000000000013ef17521000000000000000146b55fe2 * 2 ^ 480 +
              (0x00000000000000014ead95ff000000000000000156db5326000000000000 * 2 ^ 240 +
                0x00015f3fefe6000000000000000167dcc5aa000000000000000170b32f17)))) *
        2 ^ 2400 +
      (((0x000000000000000179c4932b000000000000000183125ffe000000000000 * 2 ^ 240 +
                0x00018c9e0f2e0000000000000001966949460000000000000001a0758ad9) *
              2 ^ 720 +
            (0x0000000000000001aac477990000000000000001b557b185000000000000 * 2 ^ 480 +
              (0x0001c030d2b90000000000000001cb51b8190000000000000001d6bc139e * 2 ^ 240 +
                0x0000000000000001e271c3880000000000000001ee749318000000000000))) *
          2 ^ 1200 +
        ((0x0001fac68e8e00000000000000020769a6a20000000000000002145fe635 * 2 ^ 240 +
              0x000000000000000221ab4d7900000000000000022f4e0382000000000000) *
            2 ^ 720 +
          (0x00023d4a2f2f00000000000000024ba2179600000000000000025a5ce2b7 * 2 ^ 480 +
            (0x000000000000000269773e03000000000000000278eee0fa000000000000 * 2 ^ 240 +
              0x000288cacb320000000000000002991023940000000000000002a9c19a64))))))

/-- Magnitude block 2 of the packed heights for mid row 38,
starting at bit 19200 of the signed polynomial's absolute value. -/
private def midRow38Part2 : ℤ :=
  (((((0x0000000000000001a0758ad9000000000000000196694946000000000000 * 2 ^ 240 +
                    0x00018c9e0f2e000000000000000183125ffe000000000000000179c4932b) *
                  2 ^ 720 +
                (0x000000000000000170b32f17000000000000000167dcc5aa000000000000 * 2 ^ 480 +
                  (0x00015f3fefe6000000000000000156db532600000000000000014ead95ff * 2 ^ 240 +
                    0x000000000000000146b55fe200000000000000013ef17521000000000000))) *
              2 ^ 1200 +
            ((0x00013760979800000000000000013001962b000000000000000128d3363f * 2 ^ 240 +
                  0x000000000000000121d43ffc00000000000000011b03ac3f000000000000) *
                2 ^ 720 +
              (0x000114605b6500000000000000010de951a00000000000000001079d8239 * 2 ^ 480 +
                (0x0000000000000001017bd4ad0000000000000000fb8363c2000000000000 * 2 ^ 240 +
                  0x0000f5b32d4f0000000000000000f00a43100000000000000000ea87c9fa)))) *
          2 ^ 2400 +
        (((0x0000000000000000e52ac3d40000000000000000dff26823000000000000 * 2 ^ 240 +
                  0x0000daddea770000000000000000d5ec7a4d0000000000000000d11d4b28) *
                2 ^ 720 +
              (0x0000000000000000cc6f8a640000000000000000c7e280ee000000000000 * 2 ^ 480 +
                (0x0000c37571410000000000000000bf27a14b0000000000000000baf86c89 * 2 ^ 240 +
                  0x0000000000000000b6e715630000000000000000b2f30327000000000000))) *
            2 ^ 1200 +
          ((0x0000af1ba4ba0000000000000000ab604ada0000000000000000a7c0682f * 2 ^ 240 +
                0x0000000000000000a43b4baa0000000000000000a0d0737f000000000000) *
              2 ^ 720 +
            (0x00009d7f4d8500000000000000009a47676700000000000000009728303c * 2 ^ 480 +
              (0x00000000000000009421260800000000000000009131cb06000000000000 * 2 ^ 240 +
                0x00008e59b94500000000000000008b9872a0000000000000000088ed8237))))) *
      2 ^ 4800 +
    ((((0x00000000000000008658725e000000000000000083d8d4a4000000000000 * 2 ^ 240 +
                  0x0000816e4eaf00000000000000007f18839300000000000000007cd71a4c) *
                2 ^ 720 +
              (0x00000000000000007aa9a7970000000000000000788fd6fa000000000000 * 2 ^ 480 +
                (0x000076894e4200000000000000007495c70e000000000000000072b4ddce * 2 ^ 240 +
                  0x000000000000000070e6445f00000000000000006f29b800000000000000))) *
            2 ^ 1200 +
          ((0x00006d7efc5800000000000000006be5c83800000000000000006a5de3f1 * 2 ^ 240 +
                0x000000000000000068e6fd5400000000000000006780de20000000000000) *
              2 ^ 720 +
            (0x0000662b5055000000000000000064e61ce8000000000000000063b10748 * 2 ^ 480 +
              (0x0000000000000000628bdc7000000000000000006176780e000000000000 * 2 ^ 240 +
                0x00006070ae6600000000000000005f7a5eaa00000000000000005e93688f)))) *
        2 ^ 2400 +
      (((0x00000000000000005dbb7e0700000000000000005cf28c0e000000000000 * 2 ^ 240 +
                0x00005c387d0200000000000000005b8d2a3f00000000000000005af086ac) *
              2 ^ 720 +
            (0x00000000000000005a62645e000000000000000059e2bea1000000000000 * 2 ^ 480 +
              (0x000059717e1c0000000000000000590e9218000000000000000058b9f01b * 2 ^ 240 +
                0x0000000000000000587373110000000000000000583b1393000000000000))) *
          2 ^ 1200 +
        ((0x00005810d2c2000000000000000057f4a531000000000000000057e694df * 2 ^ 240 +
              0x000000000000000057e694df000000000000000057f4a531000000000000) *
            2 ^ 720 +
          (0x00005810d2c20000000000000000583b1393000000000000000058737311 * 2 ^ 480 +
            (0x000000000000000058b9f01b0000000000000000590e9218000000000000 * 2 ^ 240 +
              0x000059717e1c000000000000000059e2bea100000000000000005a62645e))))))

/-- Magnitude block 3 of the packed heights for mid row 38,
starting at bit 28800 of the signed polynomial's absolute value. -/
private def midRow38Part3 : ℤ :=
  (((((0x000000000000000002a7a5f3fffffffffffffffffff02876ffffffffffff * 2 ^ 240 +
                    0xfffffb873737fffffffffffffffff633866cfffffffffffffffff15acc9d) *
                  2 ^ 720 +
                (0xffffffffffffffffeec6271cfffffffffffffffff07330f4ffffffffffff * 2 ^ 480 +
                  (0xfffff85d4bec000000000000000008287244000000000000000020d41eee * 2 ^ 240 +
                    0x0000000000000000429d38a900000000000000006d08842c000000000000))) *
              2 ^ 1200 +
            ((0x00009f1b2acd0000000000000000d787fe01000000000000000114ade345 * 2 ^ 240 +
                  0x000000000000000154bbdbb0000000000000000195f62fe5000000000000) *
                2 ^ 720 +
              (0x0001d6ec248f00000000000000021690f91a0000000000000002543fa4b1 * 2 ^ 480 +
                (0x00000000000000028fb2596f0000000000000002c8dcefac000000000000 * 2 ^ 240 +
                  0x0002ffdc259e0000000000000003350614d6000000000000000368a9e673)))) *
          2 ^ 2400 +
        (((0x00000000000000039ac785e80000000000000003cb475d00000000000000 * 2 ^ 240 +
                  0x0003f9fc909c000000000000000426b16f0d00000000000000045135fdad) *
                2 ^ 720 +
              (0x00000000000000047966ed2f00000000000000049f2d7caa000000000000 * 2 ^ 480 +
                (0x0004c27f7c930000000000000004e35427bb0000000000000005019b2770 * 2 ^ 240 +
                  0x00000000000000051d40341c0000000000000005363e26f6000000000000))) *
            2 ^ 1200 +
          ((0x00054c928c700000000000000005602156f9000000000000000570dde8b1 * 2 ^ 240 +
                0x00000000000000057ec4ce51000000000000000589dafc28000000000000) *
              2 ^ 720 +
            (0x0005922914cb00000000000000059796c21200000000000000059a132b33 * 2 ^ 480 +
              (0x0000000000000005999a88aa000000000000000596210324000000000000 * 2 ^ 240 +
                0x00058f9f8fb300000000000000058611ac1600000000000000057978664f))))) *
      2 ^ 4800 +
    ((((0x000000000000000569df645100000000000000055761f0c0000000000000 * 2 ^ 240 +
                  0x0005422ec83000000000000000052a89f1ef000000000000000510cb0f52) *
                2 ^ 720 +
              (0x0000000000000004f55893fe0000000000000004d8a34ab8000000000000 * 2 ^ 480 +
                (0x0004bb23b3fa00000000000000049d528f3300000000000000047f9f2cf6 * 2 ^ 240 +
                  0x00000000000000046265e904000000000000000445e923f4000000000000))) *
            2 ^ 1200 +
          ((0x00042a506fa500000000000000040fab54f30000000000000003f5f446f0 * 2 ^ 240 +
                0x0000000000000003dd150df00000000000000003c4f04062000000000000) *
              2 ^ 720 +
            (0x0003ad6ac384000000000000000396705f8700000000000000037ff549b9 * 2 ^ 480 +
              (0x000000000000000369f6324d0000000000000003547679e6000000000000 * 2 ^ 240 +
                0x00033f7b864600000000000000032b09161a0000000000000003171f7521)))) *
        2 ^ 2400 +
      (((0x000000000000000303bb03410000000000000002f0d565a8000000000000 * 2 ^ 240 +
                0x0002de67c3700000000000000002cc6c82cc0000000000000002bae03796) *
              2 ^ 720 +
            (0x0000000000000002a9c19a64000000000000000299102394000000000000 * 2 ^ 480 +
              (0x000288cacb32000000000000000278eee0fa000000000000000269773e03 * 2 ^ 240 +
                0x00000000000000025a5ce2b700000000000000024ba21796000000000000))) *
          2 ^ 1200 +
        ((0x00023d4a2f2f00000000000000022f4e0382000000000000000221ab4d79 * 2 ^ 240 +
              0x0000000000000002145fe63500000000000000020769a6a2000000000000) *
            2 ^ 720 +
          (0x0001fac68e8e0000000000000001ee7493180000000000000001e271c388 * 2 ^ 480 +
            (0x0000000000000001d6bc139e0000000000000001cb51b819000000000000 * 2 ^ 240 +
              0x0001c030d2b90000000000000001b557b1850000000000000001aac47799))))))

/-- Magnitude block 4 of the packed heights for mid row 38,
starting at bit 38400 of the signed polynomial's absolute value. -/
private def midRow38Part4 : ℤ :=
  (((((0x000000000000000000000000000000000000000000000000000000000000 * 2 ^ 240 +
                    0x000000000000000000000000000000000000000000000000000000000000) *
                  2 ^ 720 +
                (0x000000000000000000000000000000000000000000000000000000000000 * 2 ^ 480 +
                  (0x000000000000000000000000000000000000000000000000000000000000 * 2 ^ 240 +
                    0x000000000000000000000000000000000000000000000000000000000000))) *
              2 ^ 1200 +
            ((0x000000000000000000000000000000000000000000000000000000000000 * 2 ^ 240 +
                  0x000000000000000000000000000000000000000000000000000000000000) *
                2 ^ 720 +
              (0x000000000000000000000000000000000000000000000000000000000000 * 2 ^ 480 +
                (0x000000000000000000000000000000000000000000000000000000000000 * 2 ^ 240 +
                  0x000000000000000000000000000000000000000000000000000000000000)))) *
          2 ^ 2400 +
        (((0x000000000000000000000000000000000000000000000000000000000000 * 2 ^ 240 +
                  0x000000000000000000000000000000000000000000000000000000000000) *
                2 ^ 720 +
              (0x000000000000000000000000000000000000000000000000000000000000 * 2 ^ 480 +
                (0x000000000000000000000000000000000000000000000000000000000000 * 2 ^ 240 +
                  0x000000000000000000000000000000000000000000000000000000000000))) *
            2 ^ 1200 +
          ((0x000000000000000000000000000000000000000000000000000000000000 * 2 ^ 240 +
                0x000000000000000000000000000000000000000000000000000000000000) *
              2 ^ 720 +
            (0x000000000000000000000000000000000000000000000000000000000000 * 2 ^ 480 +
              (0x000000000000000000000000000000000000000000000000000000000000 * 2 ^ 240 +
                0x000000000000000000000000000000000000000000000000000000000000))))) *
      2 ^ 4800 +
    ((((0x000000000000000000000000000000000000000000000000000000000000 * 2 ^ 240 +
                  0x000000000000000000000000000000000000000000000000000000000000) *
                2 ^ 720 +
              (0x000000000000000000000000000000000000000000000000000000000000 * 2 ^ 480 +
                (0x000000000000000000000000000000000000000000000000000000000000 * 2 ^ 240 +
                  0x000000000000000000000000000000000000000000000000000000000000))) *
            2 ^ 1200 +
          ((0x000000000000000000000000000000000000000000000000000000000000 * 2 ^ 240 +
                0x000000000000000000000000000000000000000000000000000000000000) *
              2 ^ 720 +
            (0x000000000000000000000000000000000000000000000000000000000000 * 2 ^ 480 +
              (0x000000000000000000000000000000000000000000000000000000000000 * 2 ^ 240 +
                0x000000000000000000000000000000000000000000000000000000000000)))) *
        2 ^ 2400 +
      (((0x000000000000000000000000000000000000000000000000000000000000 * 2 ^ 240 +
                0x000000000000000000000000000000000000000000000000000000000000) *
              2 ^ 720 +
            (0x00000000000000000006e6fdffffffffffffffffffebb63f000000000000 * 2 ^ 480 +
              (0x0000000c2bd700000000000000000019a26f0000000000000000000bb859 * 2 ^ 240 +
                0xfffffffffffffffffff171dbffffffffffffffffffe17784ffffffffffff))) *
          2 ^ 1200 +
        ((0xffffffed3ddd00000000000000000013ff1d0000000000000000003f9219 * 2 ^ 240 +
              0x00000000000000000059bb7f0000000000000000004bf052000000000000) *
            2 ^ 720 +
          (0x00000008cf4bffffffffffffffffffb0b11affffffffffffffffff8818eb * 2 ^ 480 +
            (0xffffffffffffffffffd1e1e4000000000000000000ae83a4000000000000 * 2 ^ 240 +
              0x000001f41f1b00000000000000000323b17e00000000000000000396ae25))))))

/-- The 420 mirrored heights of mid row 38 evaluated at 2^96.
Each entry combines 5 consecutive original heights. -/
private def midRow38Packed : ℤ :=
  (midRow38Part0 * 2 ^ 0 + midRow38Part1 * 2 ^ 9600 + midRow38Part2 * 2 ^ 19200 +
    midRow38Part3 * 2 ^ 28800 +
    midRow38Part4 * 2 ^ 38400)

/-- Row 38 of the mid comparisons, with stride 5, energy, drop bound
and the outward integer bound on the scaled gamma correction. -/
def midRow38 : ShortRow :=
  ⟨420, 5, midRow38Packed, 24059783987, 249979191858548038266640, 763176639469508514046, 1,
    -974406356313538466057949⟩

-- The finite sums and symmetry check visit up to 2100 entries.
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
-- Decode signed digits and check the grouped gamma contribution in the kernel.
/-- The energy, normalized knots and gamma estimate of mid row 38 follow
from checking the packed square, the height bound and the signed products. -/
theorem mid_row_38_valid : midRow38.Valid := by exact ShortRow.valid_of_check (by decide +kernel)

/-- Magnitude block 0 of the packed heights for mid row 39,
starting at bit 0 of the signed polynomial's absolute value. -/
private def midRow39Part0 : ℤ :=
  (((((0xfffffffffffffffe0b3cc5f2fffffffffffffffdfc4eab37ffffffffffff * 2 ^ 240 +
                    0xfffdece9c83efffffffffffffffddd0a847dfffffffffffffffdccad32bf) *
                  2 ^ 720 +
                (0xfffffffffffffffdbbce1c0ffffffffffffffffdaa694f4fffffffffffff * 2 ^ 480 +
                  (0xfffd987ad61efffffffffffffffd85fe8f61fffffffffffffffd72f0212f * 2 ^ 240 +
                    0xfffffffffffffffd5f4b3f4ffffffffffffffffd4b0b66f6ffffffffffff))) *
              2 ^ 1200 +
            ((0xfffd362be036fffffffffffffffd20a6469bfffffffffffffffd0a72eaa9 * 2 ^ 240 +
                  0xfffffffffffffffcf393a2ccfffffffffffffffcdc02b052ffffffffffff) *
                2 ^ 720 +
              (0xfffcc3ba40cdfffffffffffffffcaab629b3fffffffffffffffc90f1ef08 * 2 ^ 480 +
                (0xfffffffffffffffc7666b7b4fffffffffffffffc5b09cd6effffffffffff * 2 ^ 240 +
                  0xfffc3ece36ecfffffffffffffffc21a9b890fffffffffffffffc03994caf)))) *
          2 ^ 2400 +
        (((0xfffffffffffffffbe4a27591fffffffffffffffbc4ce9acfffffffffffff * 2 ^ 240 +
                  0xfffba421c2c3fffffffffffffffb8290528afffffffffffffffb5ff8a69e) *
                2 ^ 720 +
              (0xfffffffffffffffb3c257e3cfffffffffffffffb16dc395cffffffffffff * 2 ^ 480 +
                (0xfffaeff4b1e9fffffffffffffffac770d6b3fffffffffffffffa9d8e4305 * 2 ^ 240 +
                  0xfffffffffffffffa72cd611bfffffffffffffffa47ec30f9ffffffffffff))) *
            2 ^ 1200 +
          ((0xfffa1dd3a7f9fffffffffffffff9f57ddac9fffffffffffffff9cfdd7c85 * 2 ^ 240 +
                0xfffffffffffffff9adce77fdfffffffffffffff990051c3fffffffffffff) *
              2 ^ 720 +
            (0xfff977041715fffffffffffffff9631b3eb4fffffffffffffff9546fe064 * 2 ^ 480 +
              (0xfffffffffffffff94b0b41a5fffffffffffffff946e6bfa9ffffffffffff * 2 ^ 240 +
                0xfff947ea4164fffffffffffffff94df81138fffffffffffffff9590444c1))))) *
      2 ^ 4800 +
    ((((0xfffffffffffffff96909ce34fffffffffffffff97df13812ffffffffffff * 2 ^ 240 +
                  0xfff997b3e933fffffffffffffff9b645a81bfffffffffffffff9d98cd2de) *
                2 ^ 720 +
              (0xfffffffffffffffa01627181fffffffffffffffa2daca9a9ffffffffffff * 2 ^ 480 +
                (0xfffa5e5b6445fffffffffffffffa936055dcfffffffffffffffacca05390 * 2 ^ 240 +
                  0xfffffffffffffffb09eb0b5cfffffffffffffffb4af1ffa6ffffffffffff))) *
            2 ^ 1200 +
          ((0xfffb8f500724fffffffffffffffbd6a02d6dfffffffffffffffc209e4aca * 2 ^ 240 +
                0xfffffffffffffffc6d4a1399fffffffffffffffcbd237197ffffffffffff) *
              2 ^ 720 +
            (0xfffd10c6b730fffffffffffffffd685a357bfffffffffffffffdc3712251 * 2 ^ 480 +
              (0xfffffffffffffffe20ebb5c6fffffffffffffffe7ea03cfeffffffffffff * 2 ^ 240 +
                0xfffed968b554ffffffffffffffff2d93b6dfffffffffffffffff779e6f49)))) *
        2 ^ 2400 +
      (((0xffffffffffffffffb495cf11ffffffffffffffffe2775f48000000000000 * 2 ^ 240 +
                0x000000ae7ca00000000000000000107529ea0000000000000000149c6cdf) *
              2 ^ 720 +
            (0x000000000000000010fecfe0000000000000000009c58c58000000000000 * 2 ^ 480 +
              (0x0000028c859dfffffffffffffffffda59947fffffffffffffffffbd403e3 * 2 ^ 240 +
                0xfffffffffffffffffc6ea93efffffffffffffffffe1f5174ffffffffffff))) *
          2 ^ 1200 +
        ((0xffffffac477a00000000000000000071613300000000000000000066c74e * 2 ^ 240 +
              0xfffffffffffffffffff8f072ffffffffffffffffffa6b0b5ffffffffffff) *
            2 ^ 720 +
          (0xffffffa0e539ffffffffffffffffffd50b520000000000000000000b4540 * 2 ^ 480 +
            (0x0000000000000000001ebdcf0000000000000000000d1c3effffffffffff * 2 ^ 240 +
              0xffffffece05bffffffffffffffffffeea08e00000000000000000003cc01))))))

/-- Magnitude block 1 of the packed heights for mid row 39,
starting at bit 9600 of the signed polynomial's absolute value. -/
private def midRow39Part1 : ℤ :=
  (((((0xffffffffffffffff7c0eb7faffffffffffffffff7e7a0ae8ffffffffffff * 2 ^ 240 +
                    0xffff80c78c11ffffffffffffffff82f7c078ffffffffffffffff850b2231) *
                  2 ^ 720 +
                (0xffffffffffffffff870223ecffffffffffffffff88dd50c3ffffffffffff * 2 ^ 480 +
                  (0xffff8a9d15dcffffffffffffffff8c41bef8ffffffffffffffff8dcbaebd * 2 ^ 240 +
                    0xffffffffffffffff8f3b604cffffffffffffffff90911ea0ffffffffffff))) *
              2 ^ 1200 +
            ((0xffff91cd2536ffffffffffffffff92efc8b6ffffffffffffffff93f93d00 * 2 ^ 240 +
                  0xffffffffffffffff94e9daf8ffffffffffffffff95c1d76bffffffffffff) *
                2 ^ 720 +
              (0xffff96814b01ffffffffffffffff97286891ffffffffffffffff97b7692c * 2 ^ 480 +
                (0xffffffffffffffff982e64d0ffffffffffffffff988d7600ffffffffffff * 2 ^ 240 +
                  0xffff98d4a4f7ffffffffffffffff9904148cffffffffffffffff991bca20)))) *
          2 ^ 2400 +
        (((0xffffffffffffffff991bca20ffffffffffffffff9904148cffffffffffff * 2 ^ 240 +
                  0xffff98d4a4f7ffffffffffffffff988d7600ffffffffffffffff982e64d0) *
                2 ^ 720 +
              (0xffffffffffffffff97b7692cffffffffffffffff97286891ffffffffffff * 2 ^ 480 +
                (0xffff96814b01ffffffffffffffff95c1d76bffffffffffffffff94e9daf8 * 2 ^ 240 +
                  0xffffffffffffffff93f93d00ffffffffffffffff92efc8b6ffffffffffff))) *
            2 ^ 1200 +
          ((0xffff91cd2536ffffffffffffffff90911ea0ffffffffffffffff8f3b604c * 2 ^ 240 +
                0xffffffffffffffff8dcbaebdffffffffffffffff8c41bef8ffffffffffff) *
              2 ^ 720 +
            (0xffff8a9d15dcffffffffffffffff88dd50c3ffffffffffffffff870223ec * 2 ^ 480 +
              (0xffffffffffffffff850b2231ffffffffffffffff82f7c078ffffffffffff * 2 ^ 240 +
                0xffff80c78c11ffffffffffffffff7e7a0ae8ffffffffffffffff7c0eb7fa))))) *
      2 ^ 4800 +
    ((((0xffffffffffffffff7984f793ffffffffffffffff76dc3b45ffffffffffff * 2 ^ 240 +
                  0xffff7413eb8bffffffffffffffff712b5469ffffffffffffffff6e21d92b) *
                2 ^ 720 +
              (0xffffffffffffffff6af6c282ffffffffffffffff67a94e81ffffffffffff * 2 ^ 480 +
                (0xffff6438d022ffffffffffffffff60a46669ffffffffffffffff5ceb3654 * 2 ^ 240 +
                  0xffffffffffffffff590c765fffffffffffffffff55075171ffffffffffff))) *
            2 ^ 1200 +
          ((0xffff50dabffcffffffffffffffff4c85c910ffffffffffffffff480776ba * 2 ^ 240 +
                0xffffffffffffffff435ec6cbffffffffffffffff3e8aac3fffffffffffff) *
              2 ^ 720 +
            (0xffff3989f2a9ffffffffffffffff345b6febffffffffffffffff2efe0e75 * 2 ^ 480 +
              (0xffffffffffffffff29708ad4ffffffffffffffff23b195efffffffffffff * 2 ^ 240 +
                0xffff1dbfd79cffffffffffffffff1799f110ffffffffffffffff113e8c5b)))) *
        2 ^ 2400 +
      (((0xffffffffffffffff0aac1b64ffffffffffffffff03e1262dffffffffffff * 2 ^ 240 +
                0xfffefcdc183efffffffffffffffef59b5512fffffffffffffffeee1d2f5c) *
              2 ^ 720 +
            (0xfffffffffffffffee65ff218fffffffffffffffede61c5a4ffffffffffff * 2 ^ 480 +
              (0xfffed620ea6ffffffffffffffffecd9b6da5fffffffffffffffec4cf473b * 2 ^ 240 +
                0xfffffffffffffffebbba832dfffffffffffffffeb25b1cd3ffffffffffff))) *
          2 ^ 1200 +
        ((0xfffea8aed013fffffffffffffffe9eb354dbfffffffffffffffe94667869 * 2 ^ 240 +
              0xfffffffffffffffe89c5d93ffffffffffffffffe7ecf0882ffffffffffff) *
            2 ^ 720 +
          (0xfffe737f6dbdfffffffffffffffe67d470fbfffffffffffffffe5bcb6631 * 2 ^ 480 +
            (0xfffffffffffffffe4f6196d0fffffffffffffffe429419e5ffffffffffff * 2 ^ 240 +
              0xfffe355fed0bfffffffffffffffe27c20d34fffffffffffffffe19b76e94))))))

/-- Magnitude block 2 of the packed heights for mid row 39,
starting at bit 19200 of the signed polynomial's absolute value. -/
private def midRow39Part2 : ℤ :=
  (((((0xfffffffffffffff9590444c1fffffffffffffff94df81138ffffffffffff * 2 ^ 240 +
                    0xfff947ea4164fffffffffffffff946e6bfa9fffffffffffffff94b0b41a5) *
                  2 ^ 720 +
                (0xfffffffffffffff9546fe064fffffffffffffff9631b3eb4ffffffffffff * 2 ^ 480 +
                  (0xfff977041715fffffffffffffff990051c3ffffffffffffffff9adce77fd * 2 ^ 240 +
                    0xfffffffffffffff9cfdd7c85fffffffffffffff9f57ddac9ffffffffffff))) *
              2 ^ 1200 +
            ((0xfffa1dd3a7f9fffffffffffffffa47ec30f9fffffffffffffffa72cd611b * 2 ^ 240 +
                  0xfffffffffffffffa9d8e4305fffffffffffffffac770d6b3ffffffffffff) *
                2 ^ 720 +
              (0xfffaeff4b1e9fffffffffffffffb16dc395cfffffffffffffffb3c257e3c * 2 ^ 480 +
                (0xfffffffffffffffb5ff8a69efffffffffffffffb8290528affffffffffff * 2 ^ 240 +
                  0xfffba421c2c3fffffffffffffffbc4ce9acffffffffffffffffbe4a27591)))) *
          2 ^ 2400 +
        (((0xfffffffffffffffc03994caffffffffffffffffc21a9b890ffffffffffff * 2 ^ 240 +
                  0xfffc3ece36ecfffffffffffffffc5b09cd6efffffffffffffffc7666b7b4) *
                2 ^ 720 +
              (0xfffffffffffffffc90f1ef08fffffffffffffffcaab629b3ffffffffffff * 2 ^ 480 +
                (0xfffcc3ba40cdfffffffffffffffcdc02b052fffffffffffffffcf393a2cc * 2 ^ 240 +
                  0xfffffffffffffffd0a72eaa9fffffffffffffffd20a6469bffffffffffff))) *
            2 ^ 1200 +
          ((0xfffd362be036fffffffffffffffd4b0b66f6fffffffffffffffd5f4b3f4f * 2 ^ 240 +
                0xfffffffffffffffd72f0212ffffffffffffffffd85fe8f61ffffffffffff) *
              2 ^ 720 +
            (0xfffd987ad61efffffffffffffffdaa694f4ffffffffffffffffdbbce1c0f * 2 ^ 480 +
              (0xfffffffffffffffdccad32bffffffffffffffffddd0a847dffffffffffff * 2 ^ 240 +
                0xfffdece9c83efffffffffffffffdfc4eab37fffffffffffffffe0b3cc5f2))))) *
      2 ^ 4800 +
    ((((0xfffffffffffffffe19b76e94fffffffffffffffe27c20d34ffffffffffff * 2 ^ 240 +
                  0xfffe355fed0bfffffffffffffffe429419e5fffffffffffffffe4f6196d0) *
                2 ^ 720 +
              (0xfffffffffffffffe5bcb6631fffffffffffffffe67d470fbffffffffffff * 2 ^ 480 +
                (0xfffe737f6dbdfffffffffffffffe7ecf0882fffffffffffffffe89c5d93f * 2 ^ 240 +
                  0xfffffffffffffffe94667869fffffffffffffffe9eb354dbffffffffffff))) *
            2 ^ 1200 +
          ((0xfffea8aed013fffffffffffffffeb25b1cd3fffffffffffffffebbba832d * 2 ^ 240 +
                0xfffffffffffffffec4cf473bfffffffffffffffecd9b6da5ffffffffffff) *
              2 ^ 720 +
            (0xfffed620ea6ffffffffffffffffede61c5a4fffffffffffffffee65ff218 * 2 ^ 480 +
              (0xfffffffffffffffeee1d2f5cfffffffffffffffef59b5512ffffffffffff * 2 ^ 240 +
                0xfffefcdc183effffffffffffffff03e1262dffffffffffffffff0aac1b64)))) *
        2 ^ 2400 +
      (((0xffffffffffffffff113e8c5bffffffffffffffff1799f110ffffffffffff * 2 ^ 240 +
                0xffff1dbfd79cffffffffffffffff23b195efffffffffffffffff29708ad4) *
              2 ^ 720 +
            (0xffffffffffffffff2efe0e75ffffffffffffffff345b6febffffffffffff * 2 ^ 480 +
              (0xffff3989f2a9ffffffffffffffff3e8aac3fffffffffffffffff435ec6cb * 2 ^ 240 +
                0xffffffffffffffff480776baffffffffffffffff4c85c910ffffffffffff))) *
          2 ^ 1200 +
        ((0xffff50dabffcffffffffffffffff55075171ffffffffffffffff590c765f * 2 ^ 240 +
              0xffffffffffffffff5ceb3654ffffffffffffffff60a46669ffffffffffff) *
            2 ^ 720 +
          (0xffff6438d022ffffffffffffffff67a94e81ffffffffffffffff6af6c282 * 2 ^ 480 +
            (0xffffffffffffffff6e21d92bffffffffffffffff712b5469ffffffffffff * 2 ^ 240 +
              0xffff7413eb8bffffffffffffffff76dc3b45ffffffffffffffff7984f793))))))

/-- Magnitude block 3 of the packed heights for mid row 39,
starting at bit 28800 of the signed polynomial's absolute value. -/
private def midRow39Part3 : ℤ :=
  (((((0x000000000000000000000000000000000000000000000000000000000000 * 2 ^ 240 +
                    0x000000000000000000000000000000000000000000000000000000000000) *
                  2 ^ 720 +
                (0x000000000000000000000000000000000000000000000000000000000000 * 2 ^ 480 +
                  (0x000000000000000000000000000000000000000000000000000000000000 * 2 ^ 240 +
                    0x000000000000000000000000000000000000000000000000000000000000))) *
              2 ^ 1200 +
            ((0x000000000000000000000000000000000000000000000000000000000000 * 2 ^ 240 +
                  0x000000000000000000000000000000000000000000000000000000000000) *
                2 ^ 720 +
              (0x000000000000000000000000000000000000000000000000000000000000 * 2 ^ 480 +
                (0x000000000000000000000000000000000000000000000000000000000000 * 2 ^ 240 +
                  0x000000000000000000000000000000000000000000000000000000000000)))) *
          2 ^ 2400 +
        (((0x000000000000000000000000000000000000000000000000000000000000 * 2 ^ 240 +
                  0x000000000000000000000000000000000000000000000000000000000000) *
                2 ^ 720 +
              (0x000000000000000000000000000000000000000000000000000000000000 * 2 ^ 480 +
                (0x000000000000000000000000000000000000000000000000000000000000 * 2 ^ 240 +
                  0x000000000000000000000000000000000000000000000000000000000000))) *
            2 ^ 1200 +
          ((0x000000000000000000000000000000000000000000000000000000000000 * 2 ^ 240 +
                0x000000000000000000000000000000000000000000000000000000000000) *
              2 ^ 720 +
            (0x000000000000000000000000000000000000000000000000000000000000 * 2 ^ 480 +
              (0x000000000000000000000000000000000000000000000000000000000000 * 2 ^ 240 +
                0x000000000000000000000000000000000000000000000000000000000000))))) *
      2 ^ 4800 +
    ((((0x00000000000000000003cc00ffffffffffffffffffeea08dffffffffffff * 2 ^ 240 +
                  0xffffffece05c0000000000000000000d1c3f0000000000000000001ebdcf) *
                2 ^ 720 +
              (0x0000000000000000000b453fffffffffffffffffffd50b51ffffffffffff * 2 ^ 480 +
                (0xffffffa0e539ffffffffffffffffffa6b0b5fffffffffffffffffff8f073 * 2 ^ 240 +
                  0x00000000000000000066c74f000000000000000000716132ffffffffffff))) *
            2 ^ 1200 +
          ((0xffffffac4779fffffffffffffffffe1f5174fffffffffffffffffc6ea93e * 2 ^ 240 +
                0xfffffffffffffffffbd403e3fffffffffffffffffda59948000000000000) *
              2 ^ 720 +
            (0x0000028c859e000000000000000009c58c58000000000000000010fecfe0 * 2 ^ 480 +
              (0x0000000000000000149c6cdf0000000000000000107529ea000000000000 * 2 ^ 240 +
                0x000000ae7c9fffffffffffffffffe2775f47ffffffffffffffffb495cf11)))) *
        2 ^ 2400 +
      (((0xffffffffffffffff779e6f49ffffffffffffffff2d93b6dfffffffffffff * 2 ^ 240 +
                0xfffed968b554fffffffffffffffe7ea03cfefffffffffffffffe20ebb5c6) *
              2 ^ 720 +
            (0xfffffffffffffffdc3712251fffffffffffffffd685a357bffffffffffff * 2 ^ 480 +
              (0xfffd10c6b730fffffffffffffffcbd237197fffffffffffffffc6d4a1399 * 2 ^ 240 +
                0xfffffffffffffffc209e4acafffffffffffffffbd6a02d6dffffffffffff))) *
          2 ^ 1200 +
        ((0xfffb8f500724fffffffffffffffb4af1ffa6fffffffffffffffb09eb0b5c * 2 ^ 240 +
              0xfffffffffffffffacca05390fffffffffffffffa936055dcffffffffffff) *
            2 ^ 720 +
          (0xfffa5e5b6445fffffffffffffffa2daca9a9fffffffffffffffa01627181 * 2 ^ 480 +
            (0xfffffffffffffff9d98cd2defffffffffffffff9b645a81bffffffffffff * 2 ^ 240 +
              0xfff997b3e933fffffffffffffff97df13812fffffffffffffff96909ce34))))))

/-- The 350 mirrored heights of mid row 39 evaluated at 2^96.
Each entry combines 6 consecutive original heights. -/
private def midRow39Packed : ℤ :=
  -(midRow39Part0 * 2 ^ 0 + midRow39Part1 * 2 ^ 9600 + midRow39Part2 * 2 ^ 19200 +
      midRow39Part3 * 2 ^ 28800)

/-- Row 39 of the mid comparisons, with stride 6, energy, drop bound
and the outward integer bound on the scaled gamma correction. -/
def midRow39 : ShortRow :=
  ⟨350, 6, midRow39Packed, 28875243606, 359956283117025537706920, 1099770344635024394631, 1,
    -1402438797966318312969583⟩

-- The finite sums and symmetry check visit up to 2100 entries.
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
-- Decode signed digits and check the grouped gamma contribution in the kernel.
/-- The energy, normalized knots and gamma estimate of mid row 39 follow
from checking the packed square, the height bound and the signed products. -/
theorem mid_row_39_valid : midRow39.Valid := by exact ShortRow.valid_of_check (by decide +kernel)

/-- Magnitude block 0 of the packed heights for mid row 40,
starting at bit 0 of the signed polynomial's absolute value. -/
private def midRow40Part0 : ℤ :=
  (((((0xfffffffffffffffe178264aefffffffffffffffe08f219c7ffffffffffff * 2 ^ 240 +
                    0xfffdf9edd414fffffffffffffffdea722019fffffffffffffffdda7b6868) *
                  2 ^ 720 +
                (0xfffffffffffffffdca0605dffffffffffffffffdb90e4f0effffffffffff * 2 ^ 480 +
                  (0xfffda79063a1fffffffffffffffd95882af7fffffffffffffffd82f16862 * 2 ^ 240 +
                    0xfffffffffffffffd6fc7cb63fffffffffffffffd5c06e561ffffffffffff))) *
              2 ^ 1200 +
            ((0xfffd47aa33b9fffffffffffffffd32ad15c4fffffffffffffffd1d0abf95 * 2 ^ 240 +
                  0xfffffffffffffffd06beefbffffffffffffffffcefc1f11bffffffffffff) *
                2 ^ 720 +
              (0xfffcd80ea346fffffffffffffffcbfa10e9ffffffffffffffffca6765697 * 2 ^ 480 +
                (0xfffffffffffffffc8c8a76ddfffffffffffffffc71d6cac3ffffffffffff * 2 ^ 240 +
                  0xfffc565219aefffffffffffffffc39f13b1afffffffffffffffc1ca93d91)))) *
          2 ^ 2400 +
        (((0xfffffffffffffffbfe73cfa2fffffffffffffffbdf5443e1ffffffffffff * 2 ^ 240 +
                  0xfffbbf547676fffffffffffffffb9e7905dafffffffffffffffb7cb6abda) *
                2 ^ 720 +
              (0xfffffffffffffffb59eca2b5fffffffffffffffb35e66ceaffffffffffff * 2 ^ 480 +
                (0xfffb1067cbe3fffffffffffffffae947a8d0fffffffffffffffac08ca3de * 2 ^ 240 +
                  0xfffffffffffffffa967b1836fffffffffffffffa6b9a9216ffffffffffff))) *
            2 ^ 1200 +
          ((0xfffa40b1baeafffffffffffffffa16b3dbc2fffffffffffffff9eea22e90 * 2 ^ 240 +
                0xfffffffffffffff9c973e80bfffffffffffffff9a8046025ffffffffffff) *
              2 ^ 720 +
            (0xfff98b02e49bfffffffffffffff972e7fcaffffffffffffffff95ff663f4 * 2 ^ 480 +
              (0xfffffffffffffff952468ee1fffffffffffffff949d684ecffffffffffff * 2 ^ 240 +
                0xfff94693f400fffffffffffffff94864909afffffffffffffff94f36b2f5))))) *
      2 ^ 4800 +
    ((((0xfffffffffffffff95b02e303fffffffffffffff96bc26998ffffffffffff * 2 ^ 240 +
                  0xfff98177e4c8fffffffffffffff99c17bfaafffffffffffffff9bb8b8cd6) *
                2 ^ 720 +
              (0xfffffffffffffff9dfb24a90fffffffffffffffa08685c34ffffffffffff * 2 ^ 480 +
                (0xfffa35930df5fffffffffffffffa670c8208fffffffffffffffa9cc2352a * 2 ^ 240 +
                  0xfffffffffffffffad6a017ccfffffffffffffffb1482bd05ffffffffffff))) *
            2 ^ 1200 +
          ((0xfffb562120d0fffffffffffffffb9b14104afffffffffffffffbe2f968dd * 2 ^ 240 +
                0xfffffffffffffffc2d9740dcfffffffffffffffc7aebeeedffffffffffff) *
              2 ^ 720 +
            (0xfffccb5acfb2fffffffffffffffd1f7fcd49fffffffffffffffd778ab35c * 2 ^ 480 +
              (0xfffffffffffffffdd313344bfffffffffffffffe30d030e6ffffffffffff * 2 ^ 240 +
                0xfffe8e6d6a2dfffffffffffffffee89d4fd8ffffffffffffffff3b8c1192)))) *
        2 ^ 2400 +
      (((0xffffffffffffffff83ac9216ffffffffffffffffbe2dc347ffffffffffff * 2 ^ 240 +
                0xffffe948c985000000000000000004b73b4a0000000000000000120d552c) *
              2 ^ 720 +
            (0x0000000000000000146b8c5100000000000000000fc51e85000000000000 * 2 ^ 480 +
              (0x00000830fc5c0000000000000000012e4955fffffffffffffffffce6dcd1 * 2 ^ 240 +
                0xfffffffffffffffffbb7ac7efffffffffffffffffcb3af8effffffffffff))) *
          2 ^ 1200 +
        ((0xfffffe84ee2e000000000000000000019a21000000000000000000864201 * 2 ^ 240 +
              0x00000000000000000038ab20ffffffffffffffffffc0a3e8ffffffffffff) *
            2 ^ 720 +
          (0xffffff93b897ffffffffffffffffffb69596fffffffffffffffffff499a1 * 2 ^ 480 +
            (0x0000000000000000001c65e700000000000000000016a4a7ffffffffffff * 2 ^ 240 +
              0xfffffff46f0affffffffffffffffffe961e80000000000000000000102f9))))))

/-- Magnitude block 1 of the packed heights for mid row 40,
starting at bit 9600 of the signed polynomial's absolute value. -/
private def midRow40Part1 : ℤ :=
  (((((0xffffffffffffffff7f4ab3caffffffffffffffff81a6be26ffffffffffff * 2 ^ 240 +
                    0xffff83e5bc71ffffffffffffffff86083b83ffffffffffffffff880eae91) *
                  2 ^ 720 +
                (0xffffffffffffffff89f97f19ffffffffffffffff8bc9127bffffffffffff * 2 ^ 480 +
                  (0xffff8d7dc8bcffffffffffffffff8f180b5affffffffffffffff90984529 * 2 ^ 240 +
                    0xffffffffffffffff91fee9f9ffffffffffffffff934c5716ffffffffffff))) *
              2 ^ 1200 +
            ((0xffff9480c175ffffffffffffffff959c51b3ffffffffffffffff969f4b9f * 2 ^ 240 +
                  0xffffffffffffffff9789eedeffffffffffffffff985c7a9dffffffffffff) *
                2 ^ 720 +
              (0xffff991730b2ffffffffffffffff99ba460dffffffffffffffff9a45dd85 * 2 ^ 480 +
                (0xffffffffffffffff9aba093dffffffffffffffff9b16ca8affffffffffff * 2 ^ 240 +
                  0xffff9b5c2c88ffffffffffffffff9b8a53ebffffffffffffffff9ba16301)))) *
          2 ^ 2400 +
        (((0xffffffffffffffff9ba16301ffffffffffffffff9b8a53ebffffffffffff * 2 ^ 240 +
                  0xffff9b5c2c88ffffffffffffffff9b16ca8affffffffffffffff9aba093d) *
                2 ^ 720 +
              (0xffffffffffffffff9a45dd85ffffffffffffffff99ba460dffffffffffff * 2 ^ 480 +
                (0xffff991730b2ffffffffffffffff985c7a9dffffffffffffffff9789eede * 2 ^ 240 +
                  0xffffffffffffffff969f4b9fffffffffffffffff959c51b3ffffffffffff))) *
            2 ^ 1200 +
          ((0xffff9480c175ffffffffffffffff934c5716ffffffffffffffff91fee9f9 * 2 ^ 240 +
                0xffffffffffffffff90984529ffffffffffffffff8f180b5affffffffffff) *
              2 ^ 720 +
            (0xffff8d7dc8bcffffffffffffffff8bc9127bffffffffffffffff89f97f19 * 2 ^ 480 +
              (0xffffffffffffffff880eae91ffffffffffffffff86083b83ffffffffffff * 2 ^ 240 +
                0xffff83e5bc71ffffffffffffffff81a6be26ffffffffffffffff7f4ab3ca))))) *
      2 ^ 4800 +
    ((((0xffffffffffffffff7cd0f789ffffffffffffffff7a38e500ffffffffffff * 2 ^ 240 +
                  0xffff7781ec97ffffffffffffffff74ab8085ffffffffffffffff71b5019d) *
                2 ^ 720 +
              (0xffffffffffffffff6e9dcdf8ffffffffffffffff6b653409ffffffffffff * 2 ^ 480 +
                (0xffff680a5bb9ffffffffffffffff648c6c2dffffffffffffffff60ea8f3c * 2 ^ 240 +
                  0xffffffffffffffff5d23fcceffffffffffffffff5937ee90ffffffffffff))) *
            2 ^ 1200 +
          ((0xffff55258df2ffffffffffffffff50ebdb26ffffffffffffffff4c89d3c0 * 2 ^ 240 +
                0xffffffffffffffff47fe7359ffffffffffffffff4348965dffffffffffff) *
              2 ^ 720 +
            (0xffff3e672370ffffffffffffffff39590d71ffffffffffffffff341d49f1 * 2 ^ 480 +
              (0xffffffffffffffff2eb2a5f7ffffffffffffffff2917d606ffffffffffff * 2 ^ 240 +
                0xffff234b7a2cffffffffffffffff1d4c2dceffffffffffffffff17189119)))) *
        2 ^ 2400 +
      (((0xffffffffffffffff10af4372ffffffffffffffff0a0ed515ffffffffffff * 2 ^ 240 +
                0xffff0335d17cfffffffffffffffefc22a8f2fffffffffffffffef4d3a529) *
              2 ^ 720 +
            (0xfffffffffffffffeed46f972fffffffffffffffee57aee89ffffffffffff * 2 ^ 480 +
              (0xfffedd6dbe11fffffffffffffffed51d96e5fffffffffffffffecc88a165 * 2 ^ 240 +
                0xfffffffffffffffec3aceb96fffffffffffffffeba8864dcffffffffffff))) *
          2 ^ 1200 +
        ((0xfffeb118d9cafffffffffffffffea75c0785fffffffffffffffe9d4fb065 * 2 ^ 240 +
              0xfffffffffffffffe92f1a0b6fffffffffffffffe883f87adffffffffffff) *
            2 ^ 720 +
          (0xfffe7d36e996fffffffffffffffe71d539e4fffffffffffffffe6617d135 * 2 ^ 480 +
            (0xfffffffffffffffe59fbe8e6fffffffffffffffe4d7ea84cffffffffffff * 2 ^ 240 +
              0xfffe409d3712fffffffffffffffe3354b5abfffffffffffffffe25a22664))))))

/-- Magnitude block 2 of the packed heights for mid row 40,
starting at bit 19200 of the signed polynomial's absolute value. -/
private def midRow40Part2 : ℤ :=
  (((((0xfffffffffffffff94f36b2f5fffffffffffffff94864909affffffffffff * 2 ^ 240 +
                    0xfff94693f400fffffffffffffff949d684ecfffffffffffffff952468ee1) *
                  2 ^ 720 +
                (0xfffffffffffffff95ff663f4fffffffffffffff972e7fcafffffffffffff * 2 ^ 480 +
                  (0xfff98b02e49bfffffffffffffff9a8046025fffffffffffffff9c973e80b * 2 ^ 240 +
                    0xfffffffffffffff9eea22e90fffffffffffffffa16b3dbc2ffffffffffff))) *
              2 ^ 1200 +
            ((0xfffa40b1baeafffffffffffffffa6b9a9216fffffffffffffffa967b1836 * 2 ^ 240 +
                  0xfffffffffffffffac08ca3defffffffffffffffae947a8d0ffffffffffff) *
                2 ^ 720 +
              (0xfffb1067cbe3fffffffffffffffb35e66ceafffffffffffffffb59eca2b5 * 2 ^ 480 +
                (0xfffffffffffffffb7cb6abdafffffffffffffffb9e7905daffffffffffff * 2 ^ 240 +
                  0xfffbbf547676fffffffffffffffbdf5443e1fffffffffffffffbfe73cfa2)))) *
          2 ^ 2400 +
        (((0xfffffffffffffffc1ca93d91fffffffffffffffc39f13b1affffffffffff * 2 ^ 240 +
                  0xfffc565219aefffffffffffffffc71d6cac3fffffffffffffffc8c8a76dd) *
                2 ^ 720 +
              (0xfffffffffffffffca6765697fffffffffffffffcbfa10e9fffffffffffff * 2 ^ 480 +
                (0xfffcd80ea346fffffffffffffffcefc1f11bfffffffffffffffd06beefbf * 2 ^ 240 +
                  0xfffffffffffffffd1d0abf95fffffffffffffffd32ad15c4ffffffffffff))) *
            2 ^ 1200 +
          ((0xfffd47aa33b9fffffffffffffffd5c06e561fffffffffffffffd6fc7cb63 * 2 ^ 240 +
                0xfffffffffffffffd82f16862fffffffffffffffd95882af7ffffffffffff) *
              2 ^ 720 +
            (0xfffda79063a1fffffffffffffffdb90e4f0efffffffffffffffdca0605df * 2 ^ 480 +
              (0xfffffffffffffffdda7b6868fffffffffffffffdea722019ffffffffffff * 2 ^ 240 +
                0xfffdf9edd414fffffffffffffffe08f219c7fffffffffffffffe178264ae))))) *
      2 ^ 4800 +
    ((((0xfffffffffffffffe25a22664fffffffffffffffe3354b5abffffffffffff * 2 ^ 240 +
                  0xfffe409d3712fffffffffffffffe4d7ea84cfffffffffffffffe59fbe8e6) *
                2 ^ 720 +
              (0xfffffffffffffffe6617d135fffffffffffffffe71d539e4ffffffffffff * 2 ^ 480 +
                (0xfffe7d36e996fffffffffffffffe883f87adfffffffffffffffe92f1a0b6 * 2 ^ 240 +
                  0xfffffffffffffffe9d4fb065fffffffffffffffea75c0785ffffffffffff))) *
            2 ^ 1200 +
          ((0xfffeb118d9cafffffffffffffffeba8864dcfffffffffffffffec3aceb96 * 2 ^ 240 +
                0xfffffffffffffffecc88a165fffffffffffffffed51d96e5ffffffffffff) *
              2 ^ 720 +
            (0xfffedd6dbe11fffffffffffffffee57aee89fffffffffffffffeed46f972 * 2 ^ 480 +
              (0xfffffffffffffffef4d3a529fffffffffffffffefc22a8f2ffffffffffff * 2 ^ 240 +
                0xffff0335d17cffffffffffffffff0a0ed515ffffffffffffffff10af4372)))) *
        2 ^ 2400 +
      (((0xffffffffffffffff17189119ffffffffffffffff1d4c2dceffffffffffff * 2 ^ 240 +
                0xffff234b7a2cffffffffffffffff2917d606ffffffffffffffff2eb2a5f7) *
              2 ^ 720 +
            (0xffffffffffffffff341d49f1ffffffffffffffff39590d71ffffffffffff * 2 ^ 480 +
              (0xffff3e672370ffffffffffffffff4348965dffffffffffffffff47fe7359 * 2 ^ 240 +
                0xffffffffffffffff4c89d3c0ffffffffffffffff50ebdb26ffffffffffff))) *
          2 ^ 1200 +
        ((0xffff55258df2ffffffffffffffff5937ee90ffffffffffffffff5d23fcce * 2 ^ 240 +
              0xffffffffffffffff60ea8f3cffffffffffffffff648c6c2dffffffffffff) *
            2 ^ 720 +
          (0xffff680a5bb9ffffffffffffffff6b653409ffffffffffffffff6e9dcdf8 * 2 ^ 480 +
            (0xffffffffffffffff71b5019dffffffffffffffff74ab8085ffffffffffff * 2 ^ 240 +
              0xffff7781ec97ffffffffffffffff7a38e500ffffffffffffffff7cd0f789))))))

/-- Magnitude block 3 of the packed heights for mid row 40,
starting at bit 28800 of the signed polynomial's absolute value. -/
private def midRow40Part3 : ℤ :=
  (((((0x000000000000000000000000000000000000000000000000000000000000 * 2 ^ 240 +
                    0x000000000000000000000000000000000000000000000000000000000000) *
                  2 ^ 720 +
                (0x000000000000000000000000000000000000000000000000000000000000 * 2 ^ 480 +
                  (0x000000000000000000000000000000000000000000000000000000000000 * 2 ^ 240 +
                    0x000000000000000000000000000000000000000000000000000000000000))) *
              2 ^ 1200 +
            ((0x000000000000000000000000000000000000000000000000000000000000 * 2 ^ 240 +
                  0x000000000000000000000000000000000000000000000000000000000000) *
                2 ^ 720 +
              (0x000000000000000000000000000000000000000000000000000000000000 * 2 ^ 480 +
                (0x000000000000000000000000000000000000000000000000000000000000 * 2 ^ 240 +
                  0x000000000000000000000000000000000000000000000000000000000000)))) *
          2 ^ 2400 +
        (((0x000000000000000000000000000000000000000000000000000000000000 * 2 ^ 240 +
                  0x000000000000000000000000000000000000000000000000000000000000) *
                2 ^ 720 +
              (0x000000000000000000000000000000000000000000000000000000000000 * 2 ^ 480 +
                (0x000000000000000000000000000000000000000000000000000000000000 * 2 ^ 240 +
                  0x000000000000000000000000000000000000000000000000000000000000))) *
            2 ^ 1200 +
          ((0x000000000000000000000000000000000000000000000000000000000000 * 2 ^ 240 +
                0x000000000000000000000000000000000000000000000000000000000000) *
              2 ^ 720 +
            (0x000000000000000000000000000000000000000000000000000000000000 * 2 ^ 480 +
              (0x000000000000000000000000000000000000000000000000000000000000 * 2 ^ 240 +
                0x000000000000000000000000000000000000000000000000000000000000))))) *
      2 ^ 4800 +
    ((((0x0000000000000000000102f8ffffffffffffffffffe961e7ffffffffffff * 2 ^ 240 +
                  0xfffffff46f0b00000000000000000016a4a80000000000000000001c65e6) *
                2 ^ 720 +
              (0xfffffffffffffffffff499a0ffffffffffffffffffb69596ffffffffffff * 2 ^ 480 +
                (0xffffff93b897ffffffffffffffffffc0a3e900000000000000000038ab21 * 2 ^ 240 +
                  0x000000000000000000864201000000000000000000019a20ffffffffffff))) *
            2 ^ 1200 +
          ((0xfffffe84ee2dfffffffffffffffffcb3af8efffffffffffffffffbb7ac7e * 2 ^ 240 +
                0xfffffffffffffffffce6dcd20000000000000000012e4956000000000000) *
              2 ^ 720 +
            (0x00000830fc5c00000000000000000fc51e850000000000000000146b8c51 * 2 ^ 480 +
              (0x0000000000000000120d552c000000000000000004b73b49ffffffffffff * 2 ^ 240 +
                0xffffe948c984ffffffffffffffffbe2dc347ffffffffffffffff83ac9216)))) *
        2 ^ 2400 +
      (((0xffffffffffffffff3b8c1192fffffffffffffffee89d4fd8ffffffffffff * 2 ^ 240 +
                0xfffe8e6d6a2dfffffffffffffffe30d030e6fffffffffffffffdd313344b) *
              2 ^ 720 +
            (0xfffffffffffffffd778ab35cfffffffffffffffd1f7fcd49ffffffffffff * 2 ^ 480 +
              (0xfffccb5acfb2fffffffffffffffc7aebeeedfffffffffffffffc2d9740dc * 2 ^ 240 +
                0xfffffffffffffffbe2f968ddfffffffffffffffb9b14104affffffffffff))) *
          2 ^ 1200 +
        ((0xfffb562120d0fffffffffffffffb1482bd05fffffffffffffffad6a017cc * 2 ^ 240 +
              0xfffffffffffffffa9cc2352afffffffffffffffa670c8208ffffffffffff) *
            2 ^ 720 +
          (0xfffa35930df5fffffffffffffffa08685c34fffffffffffffff9dfb24a90 * 2 ^ 480 +
            (0xfffffffffffffff9bb8b8cd6fffffffffffffff99c17bfaaffffffffffff * 2 ^ 240 +
              0xfff98177e4c8fffffffffffffff96bc26998fffffffffffffff95b02e303))))))

/-- The 350 mirrored heights of mid row 40 evaluated at 2^96.
Each entry combines 6 consecutive original heights. -/
private def midRow40Packed : ℤ :=
  -(midRow40Part0 * 2 ^ 0 + midRow40Part1 * 2 ^ 9600 + midRow40Part2 * 2 ^ 19200 +
      midRow40Part3 * 2 ^ 28800)

/-- Row 40 of the mid comparisons, with stride 6, energy, drop bound
and the outward integer bound on the scaled gamma correction. -/
def midRow40 : ShortRow :=
  ⟨350, 6, midRow40Packed, 28880669695, 359956235881575487059408, 1100451612053107960542, 1,
    -1401823175422636475540752⟩

-- The finite sums and symmetry check visit up to 2100 entries.
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
-- Decode signed digits and check the grouped gamma contribution in the kernel.
/-- The energy, normalized knots and gamma estimate of mid row 40 follow
from checking the packed square, the height bound and the signed products. -/
theorem mid_row_40_valid : midRow40.Valid := by exact ShortRow.valid_of_check (by decide +kernel)

/-- Magnitude block 0 of the packed heights for mid row 41,
starting at bit 0 of the signed polynomial's absolute value. -/
private def midRow41Part0 : ℤ :=
  (((((0x0000000000000001dc7406d40000000000000001eaa8673d000000000000 * 2 ^ 240 +
                    0x0001f94dea8300000000000000020867f266000000000000000217fa00a4) *
                  2 ^ 720 +
                (0x0000000000000002280790ad000000000000000238943deb000000000000 * 2 ^ 480 +
                  (0x000249a3d12200000000000000025b3a454500000000000000026d5bb911 * 2 ^ 240 +
                    0x0000000000000002800c699700000000000000029350bbfc000000000000))) *
              2 ^ 1200 +
            ((0x0002a72d0a090000000000000002bba5c0470000000000000002d0bf8ff5 * 2 ^ 240 +
                  0x0000000000000002e67f5ee70000000000000002fce9cfc4000000000000) *
                2 ^ 720 +
              (0x00031404444200000000000000032bdba1cf0000000000000003446caf3e * 2 ^ 480 +
                (0x00000000000000035db7f812000000000000000377c3045a000000000000 * 2 ^ 240 +
                  0x00039296feea0000000000000003ae3f665b0000000000000003cac8143f)))) *
          2 ^ 2400 +
        (((0x0000000000000003e83a84c600000000000000040699cd95000000000000 * 2 ^ 240 +
                  0x000425e06bae00000000000000044604dc38000000000000000467048236) *
                2 ^ 720 +
              (0x000000000000000488eec4e40000000000000004abe98bad000000000000 * 2 ^ 480 +
                (0x0004d02c83740000000000000004f5f2d1be00000000000000051d5efdeb * 2 ^ 240 +
                  0x000000000000000546606fcf000000000000000570a64a50000000000000))) *
            2 ^ 1200 +
          ((0x00059b9abde60000000000000005c66c53380000000000000005f02689b8 * 2 ^ 240 +
                0x000000000000000617cca16b00000000000000063c6cae39000000000000) *
              2 ^ 720 +
            (0x00065d328e8b00000000000000067979b53d000000000000000690d2e837 * 2 ^ 480 +
              (0x0000000000000006a2ff1fb70000000000000006afe36d2e000000000000 * 2 ^ 240 +
                0x0006b77f3db20000000000000006b9eaf07d0000000000000006b742e596))))) *
      2 ^ 4800 +
    ((((0x0000000000000006af983ef90000000000000006a2f5462b000000000000 * 2 ^ 240 +
                  0x00069160a5a100000000000000067add265400000000000000065f5f8f64) *
                2 ^ 720 +
              (0x00000000000000063f14597100000000000000061a24530c000000000000 * 2 ^ 480 +
                (0x0005f0b02fbf0000000000000005c2cc450b000000000000000590933146 * 2 ^ 240 +
                  0x00000000000000055a2e184600000000000000051f9b83b2000000000000))) *
            2 ^ 1200 +
          ((0x0004e103717400000000000000049ebb26d9000000000000000459343e9e * 2 ^ 240 +
                0x000000000000000410d1bf540000000000000003c5bfcaf2000000000000) *
              2 ^ 720 +
            (0x000377e14634000000000000000326dfbabf0000000000000002d1f95651 * 2 ^ 480 +
              (0x00000000000000027903f70900000000000000021cd4c9d9000000000000 * 2 ^ 240 +
                0x0001bedf19a00000000000000001619c42c4000000000000000108741fa9)))) *
        2 ^ 2400 +
      (((0x0000000000000000b739258100000000000000007168fc91000000000000 * 2 ^ 240 +
                0x0000399244ad000000000000000011289d9afffffffffffffffff82c4aa9) *
              2 ^ 720 +
            (0xffffffffffffffffecd217f3ffffffffffffffffebd59cadffffffffffff * 2 ^ 480 +
              (0xfffff139f396fffffffffffffffff8fa95b6ffffffffffffffffffad8b41 * 2 ^ 240 +
                0x0000000000000000037634db00000000000000000441fb37000000000000))) *
          2 ^ 1200 +
        ((0x0000031602b30000000000000000014b6f44fffffffffffffffffff53821 * 2 ^ 240 +
              0xffffffffffffffffff976ca2ffffffffffffffffffe19b66000000000000) *
            2 ^ 720 +
          (0x0000003ab50200000000000000000057043d00000000000000000038e781 * 2 ^ 480 +
            (0x0000000000000000000b6335ffffffffffffffffffefdb16ffffffffffff * 2 ^ 240 +
              0xfffffff4a7f70000000000000000000772b7000000000000000000103171))))))

/-- Magnitude block 1 of the packed heights for mid row 41,
starting at bit 9600 of the signed polynomial's absolute value. -/
private def midRow41Part1 : ℤ :=
  (((((0x00000000000000007d89769700000000000000007b3c539f000000000000 * 2 ^ 240 +
                    0x0000790b88a2000000000000000076f68492000000000000000074fcd261) *
                  2 ^ 720 +
                (0x0000000000000000731e087700000000000000007159e38d000000000000 * 2 ^ 480 +
                  (0x00006faffc0300000000000000006e1fddc100000000000000006ca918d3 * 2 ^ 240 +
                    0x00000000000000006b4b45d900000000000000006a06164d000000000000))) *
              2 ^ 1200 +
            ((0x000068d94751000000000000000067c4a681000000000000000066c8042c * 2 ^ 240 +
                  0x000000000000000065e336a800000000000000006515ea25000000000000) *
                2 ^ 720 +
              (0x0000645fd12a000000000000000063c0b329000000000000000063388898 * 2 ^ 480 +
                (0x000000000000000062c738930000000000000000626cc0bd000000000000 * 2 ^ 240 +
                  0x00006229130e000000000000000061fc15bd000000000000000061e5a090)))) *
          2 ^ 2400 +
        (((0x000000000000000061e5a090000000000000000061fc15bd000000000000 * 2 ^ 240 +
                  0x00006229130e0000000000000000626cc0bd000000000000000062c73893) *
                2 ^ 720 +
              (0x000000000000000063388898000000000000000063c0b329000000000000 * 2 ^ 480 +
                (0x0000645fd12a00000000000000006515ea25000000000000000065e336a8 * 2 ^ 240 +
                  0x000000000000000066c8042c000000000000000067c4a681000000000000))) *
            2 ^ 1200 +
          ((0x000068d9475100000000000000006a06164d00000000000000006b4b45d9 * 2 ^ 240 +
                0x00000000000000006ca918d300000000000000006e1fddc1000000000000) *
              2 ^ 720 +
            (0x00006faffc0300000000000000007159e38d0000000000000000731e0877 * 2 ^ 480 +
              (0x000000000000000074fcd261000000000000000076f68492000000000000 * 2 ^ 240 +
                0x0000790b88a200000000000000007b3c539f00000000000000007d897697))))) *
      2 ^ 4800 +
    ((((0x00000000000000007ff393ec0000000000000000827b42f6000000000000 * 2 ^ 240 +
                  0x0000852120c4000000000000000087e5afab00000000000000008ac98340) *
                2 ^ 720 +
              (0x00000000000000008dcd2d01000000000000000090f16cab000000000000 * 2 ^ 480 +
                (0x000094371c390000000000000000979f041b00000000000000009b29f09d * 2 ^ 240 +
                  0x00000000000000009ed8b2e80000000000000000a2ac100b000000000000))) *
            2 ^ 1200 +
          ((0x0000a6a4c7ec0000000000000000aac3c7ad0000000000000000af0a15ac * 2 ^ 240 +
                0x0000000000000000b378c9ed0000000000000000b810fb30000000000000) *
              2 ^ 720 +
            (0x0000bcd3a97a0000000000000000c1c1d7fe0000000000000000c6dc9562 * 2 ^ 480 +
              (0x0000000000000000cc25131f0000000000000000d19c8599000000000000 * 2 ^ 240 +
                0x0000d7443ec40000000000000000dd1db0f70000000000000000e32a376c)))) *
        2 ^ 2400 +
      (((0x0000000000000000e96b1c190000000000000000efe1bf73000000000000 * 2 ^ 240 +
                0x0000f68f882b0000000000000000fd7611aa00000000000000010496f00c) *
              2 ^ 720 +
            (0x00000000000000010bf3f5450000000000000001138ecf39000000000000 * 2 ^ 480 +
              (0x00011b6941c700000000000000012384ff9700000000000000012be3cd91 * 2 ^ 240 +
                0x00000000000000013487966100000000000000013d726e3d000000000000))) *
          2 ^ 1200 +
        ((0x000146a6776400000000000000015025d5db000000000000000159f2c48b * 2 ^ 240 +
              0x0000000000000001640f741100000000000000016e7e25a1000000000000) *
            2 ^ 720 +
          (0x00017941251e0000000000000001845af78400000000000000018fce44a3 * 2 ^ 480 +
            (0x00000000000000019b9dd0b20000000000000001a7cc512a000000000000 * 2 ^ 240 +
              0x0001b45c7e960000000000000001c151350a0000000000000001cead5ff0))))))

/-- Magnitude block 2 of the packed heights for mid row 41,
starting at bit 19200 of the signed polynomial's absolute value. -/
private def midRow41Part2 : ℤ :=
  (((((0x0000000000000006b742e5960000000000000006b9eaf07d000000000000 * 2 ^ 240 +
                    0x0006b77f3db20000000000000006afe36d2e0000000000000006a2ff1fb7) *
                  2 ^ 720 +
                (0x000000000000000690d2e83700000000000000067979b53d000000000000 * 2 ^ 480 +
                  (0x00065d328e8b00000000000000063c6cae39000000000000000617cca16b * 2 ^ 240 +
                    0x0000000000000005f02689b80000000000000005c66c5338000000000000))) *
              2 ^ 1200 +
            ((0x00059b9abde6000000000000000570a64a50000000000000000546606fcf * 2 ^ 240 +
                  0x00000000000000051d5efdeb0000000000000004f5f2d1be000000000000) *
                2 ^ 720 +
              (0x0004d02c83740000000000000004abe98bad000000000000000488eec4e4 * 2 ^ 480 +
                (0x00000000000000046704823600000000000000044604dc38000000000000 * 2 ^ 240 +
                  0x000425e06bae00000000000000040699cd950000000000000003e83a84c6)))) *
          2 ^ 2400 +
        (((0x0000000000000003cac8143f0000000000000003ae3f665b000000000000 * 2 ^ 240 +
                  0x00039296feea000000000000000377c3045a00000000000000035db7f812) *
                2 ^ 720 +
              (0x0000000000000003446caf3e00000000000000032bdba1cf000000000000 * 2 ^ 480 +
                (0x0003140444420000000000000002fce9cfc40000000000000002e67f5ee7 * 2 ^ 240 +
                  0x0000000000000002d0bf8ff50000000000000002bba5c047000000000000))) *
            2 ^ 1200 +
          ((0x0002a72d0a0900000000000000029350bbfc0000000000000002800c6997 * 2 ^ 240 +
                0x00000000000000026d5bb91100000000000000025b3a4545000000000000) *
              2 ^ 720 +
            (0x000249a3d122000000000000000238943deb0000000000000002280790ad * 2 ^ 480 +
              (0x000000000000000217fa00a400000000000000020867f266000000000000 * 2 ^ 240 +
                0x0001f94dea830000000000000001eaa8673d0000000000000001dc7406d4))))) *
      2 ^ 4800 +
    ((((0x0000000000000001cead5ff00000000000000001c151350a000000000000 * 2 ^ 240 +
                  0x0001b45c7e960000000000000001a7cc512a00000000000000019b9dd0b2) *
                2 ^ 720 +
              (0x00000000000000018fce44a30000000000000001845af784000000000000 * 2 ^ 480 +
                (0x00017941251e00000000000000016e7e25a10000000000000001640f7411 * 2 ^ 240 +
                  0x000000000000000159f2c48b00000000000000015025d5db000000000000))) *
            2 ^ 1200 +
          ((0x000146a6776400000000000000013d726e3d000000000000000134879661 * 2 ^ 240 +
                0x00000000000000012be3cd9100000000000000012384ff97000000000000) *
              2 ^ 720 +
            (0x00011b6941c70000000000000001138ecf3900000000000000010bf3f545 * 2 ^ 480 +
              (0x00000000000000010496f00c0000000000000000fd7611aa000000000000 * 2 ^ 240 +
                0x0000f68f882b0000000000000000efe1bf730000000000000000e96b1c19)))) *
        2 ^ 2400 +
      (((0x0000000000000000e32a376c0000000000000000dd1db0f7000000000000 * 2 ^ 240 +
                0x0000d7443ec40000000000000000d19c85990000000000000000cc25131f) *
              2 ^ 720 +
            (0x0000000000000000c6dc95620000000000000000c1c1d7fe000000000000 * 2 ^ 480 +
              (0x0000bcd3a97a0000000000000000b810fb300000000000000000b378c9ed * 2 ^ 240 +
                0x0000000000000000af0a15ac0000000000000000aac3c7ad000000000000))) *
          2 ^ 1200 +
        ((0x0000a6a4c7ec0000000000000000a2ac100b00000000000000009ed8b2e8 * 2 ^ 240 +
              0x00000000000000009b29f09d0000000000000000979f041b000000000000) *
            2 ^ 720 +
          (0x000094371c39000000000000000090f16cab00000000000000008dcd2d01 * 2 ^ 480 +
            (0x00000000000000008ac98340000000000000000087e5afab000000000000 * 2 ^ 240 +
              0x0000852120c40000000000000000827b42f600000000000000007ff393ec))))))

/-- Magnitude block 3 of the packed heights for mid row 41,
starting at bit 28800 of the signed polynomial's absolute value. -/
private def midRow41Part3 : ℤ :=
  (((((0x000000000000000000000000000000000000000000000000000000000000 * 2 ^ 240 +
                    0x000000000000000000000000000000000000000000000000000000000000) *
                  2 ^ 720 +
                (0x000000000000000000000000000000000000000000000000000000000000 * 2 ^ 480 +
                  (0x000000000000000000000000000000000000000000000000000000000000 * 2 ^ 240 +
                    0x000000000000000000000000000000000000000000000000000000000000))) *
              2 ^ 1200 +
            ((0x000000000000000000000000000000000000000000000000000000000000 * 2 ^ 240 +
                  0x000000000000000000000000000000000000000000000000000000000000) *
                2 ^ 720 +
              (0x000000000000000000000000000000000000000000000000000000000000 * 2 ^ 480 +
                (0x000000000000000000000000000000000000000000000000000000000000 * 2 ^ 240 +
                  0x000000000000000000000000000000000000000000000000000000000000)))) *
          2 ^ 2400 +
        (((0x000000000000000000000000000000000000000000000000000000000000 * 2 ^ 240 +
                  0x000000000000000000000000000000000000000000000000000000000000) *
                2 ^ 720 +
              (0x000000000000000000000000000000000000000000000000000000000000 * 2 ^ 480 +
                (0x000000000000000000000000000000000000000000000000000000000000 * 2 ^ 240 +
                  0x000000000000000000000000000000000000000000000000000000000000))) *
            2 ^ 1200 +
          ((0x000000000000000000000000000000000000000000000000000000000000 * 2 ^ 240 +
                0x000000000000000000000000000000000000000000000000000000000000) *
              2 ^ 720 +
            (0x000000000000000000000000000000000000000000000000000000000000 * 2 ^ 480 +
              (0x000000000000000000000000000000000000000000000000000000000000 * 2 ^ 240 +
                0x000000000000000000000000000000000000000000000000000000000000))))) *
      2 ^ 4800 +
    ((((0x0000000000000000001031710000000000000000000772b6ffffffffffff * 2 ^ 240 +
                  0xfffffff4a7f6ffffffffffffffffffefdb170000000000000000000b6336) *
                2 ^ 720 +
              (0x00000000000000000038e78100000000000000000057043d000000000000 * 2 ^ 480 +
                (0x0000003ab501ffffffffffffffffffe19b65ffffffffffffffffff976ca2 * 2 ^ 240 +
                  0xfffffffffffffffffff538220000000000000000014b6f45000000000000))) *
            2 ^ 1200 +
          ((0x0000031602b300000000000000000441fb370000000000000000037634da * 2 ^ 240 +
                0xffffffffffffffffffad8b40fffffffffffffffff8fa95b6ffffffffffff) *
              2 ^ 720 +
            (0xfffff139f396ffffffffffffffffebd59cadffffffffffffffffecd217f3 * 2 ^ 480 +
              (0xfffffffffffffffff82c4aaa000000000000000011289d9b000000000000 * 2 ^ 240 +
                0x0000399244ad00000000000000007168fc910000000000000000b7392581)))) *
        2 ^ 2400 +
      (((0x000000000000000108741fa90000000000000001619c42c4000000000000 * 2 ^ 240 +
                0x0001bedf19a000000000000000021cd4c9d900000000000000027903f709) *
              2 ^ 720 +
            (0x0000000000000002d1f95651000000000000000326dfbabf000000000000 * 2 ^ 480 +
              (0x000377e146340000000000000003c5bfcaf2000000000000000410d1bf54 * 2 ^ 240 +
                0x000000000000000459343e9e00000000000000049ebb26d9000000000000))) *
          2 ^ 1200 +
        ((0x0004e103717400000000000000051f9b83b200000000000000055a2e1846 * 2 ^ 240 +
              0x0000000000000005909331460000000000000005c2cc450b000000000000) *
            2 ^ 720 +
          (0x0005f0b02fbf00000000000000061a24530c00000000000000063f145971 * 2 ^ 480 +
            (0x00000000000000065f5f8f6400000000000000067add2654000000000000 * 2 ^ 240 +
              0x00069160a5a10000000000000006a2f5462b0000000000000006af983ef9))))))

/-- The 350 mirrored heights of mid row 41 evaluated at 2^96.
Each entry combines 6 consecutive original heights. -/
private def midRow41Packed : ℤ :=
  (midRow41Part0 * 2 ^ 0 + midRow41Part1 * 2 ^ 9600 + midRow41Part2 * 2 ^ 19200 +
    midRow41Part3 * 2 ^ 28800)

/-- Row 41 of the mid comparisons, with stride 6, energy, drop bound
and the outward integer bound on the scaled gamma correction. -/
def midRow41 : ShortRow :=
  ⟨350, 6, midRow41Packed, 28888985725, 359956203693753222582468, 1101148951768885419979, 1,
    -1401213361623329352972069⟩

-- The finite sums and symmetry check visit up to 2100 entries.
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
-- Decode signed digits and check the grouped gamma contribution in the kernel.
/-- The energy, normalized knots and gamma estimate of mid row 41 follow
from checking the packed square, the height bound and the signed products. -/
theorem mid_row_41_valid : midRow41.Valid := by exact ShortRow.valid_of_check (by decide +kernel)

/-- Magnitude block 0 of the packed heights for mid row 48,
starting at bit 0 of the signed polynomial's absolute value. -/
private def midRow48Part0 : ℤ :=
  (((((0x00000000000000008e3da62500000000000000009053c1e6000000000000 * 2 ^ 240 +
                    0x000092c6561d00000000000000009596f77e000000000000000098c732fc) *
                  2 ^ 720 +
                (0x00000000000000009c5930f00000000000000000a04f4f03000000000000 * 2 ^ 480 +
                  (0x0000a4ac2d870000000000000000a97265780000000000000000aea4fbb7 * 2 ^ 240 +
                    0x0000000000000000b447590e0000000000000000ba5d4628000000000000))) *
              2 ^ 1200 +
            ((0x0000c0ea7a9f0000000000000000c7f31bee0000000000000000cf7ba483 * 2 ^ 240 +
                  0x0000000000000000d789180d0000000000000000e0209b24000000000000) *
                2 ^ 720 +
              (0x0000e94786790000000000000000f303abe50000000000000000fd5b631b * 2 ^ 480 +
                (0x000000000000000108556f77000000000000000113f8ab2b000000000000 * 2 ^ 240 +
                  0x0001204c789900000000000000012d58c5c200000000000000013b26134e)))) *
          2 ^ 2400 +
        (((0x000000000000000149bd2d8c00000000000000015927507f000000000000 * 2 ^ 240 +
                  0x0001696e3e9300000000000000017a9ca3b200000000000000018cbd79d6) *
                2 ^ 720 +
              (0x00000000000000019fdc45350000000000000001b40527af000000000000 * 2 ^ 480 +
                (0x0001c94524260000000000000001dfa9ed390000000000000001f741d640 * 2 ^ 240 +
                  0x0000000000000002101bcf2f00000000000000022a47beac000000000000))) *
            2 ^ 1200 +
          ((0x000245d68f6b000000000000000262d9f053000000000000000281644f78 * 2 ^ 240 +
                0x0000000000000002a18922dc0000000000000002c35d2385000000000000) *
              2 ^ 720 +
            (0x0002e6f6028100000000000000030c6a92e9000000000000000333d290ce * 2 ^ 480 +
              (0x00000000000000035d474c4a000000000000000388e36ccc000000000000 * 2 ^ 240 +
                0x0003b6c2ed320000000000000003e702f831000000000000000419c26cdb))))) *
      2 ^ 4800 +
    ((((0x00000000000000044f21d80f000000000000000487438fcc000000000000 * 2 ^ 240 +
                  0x0004c24b5ef60000000000000005005ef76a000000000000000541a61511) *
                2 ^ 720 +
              (0x0000000000000005864ab2280000000000000005ce78bc6d000000000000 * 2 ^ 480 +
                (0x00061a4ebd0000000000000000066a163e350000000000000006be0816e5 * 2 ^ 240 +
                  0x000000000000000716329b0f0000000000000007727d49ae000000000000))) *
            2 ^ 1200 +
          ((0x0007d35aa5b800000000000000083a3c9e5e0000000000000008a877b9af * 2 ^ 240 +
                0x00000000000000091d4e050c000000000000000994ba9c12000000000000) *
              2 ^ 720 +
            (0x000a0811c4d3000000000000000a6fbac7e5000000000000000ac5153a3e * 2 ^ 480 +
              (0x000000000000000b03d8d739000000000000000b2a4f8903000000000000 * 2 ^ 240 +
                0x000b3889a0fb000000000000000b2f15c628000000000000000b0e53d655)))) *
        2 ^ 2400 +
      (((0x000000000000000ad67816fa000000000000000a87de0a90000000000000 * 2 ^ 240 +
                0x000a23254e120000000000000009a9343b0700000000000000091b1e522a) *
              2 ^ 720 +
            (0x000000000000000879ae5dca0000000000000007c6699944000000000000 * 2 ^ 480 +
              (0x00070359198b000000000000000632f020bb000000000000000554cf568b * 2 ^ 240 +
                0x0000000000000004663cb0c800000000000000036741c915000000000000))) *
          2 ^ 1200 +
        ((0x00026266a42a00000000000000016f26da820000000000000000a8d542a8 * 2 ^ 240 +
              0x000000000000000024a48893ffffffffffffffffe681bd80ffffffffffff) *
            2 ^ 720 +
          (0xffffdff56649fffffffffffffffff3447113000000000000000003c4a55c * 2 ^ 480 +
            (0x00000000000000000644ea7e0000000000000000019691cfffffffffffff * 2 ^ 240 +
              0xffffffbe9904000000000000000000352a2800000000000000000096fcb5))))))

/-- Magnitude block 1 of the packed heights for mid row 48,
starting at bit 9600 of the signed polynomial's absolute value. -/
private def midRow48Part1 : ℤ :=
  (((((0x0000000000000000a8d542a800000000000000016f26da82000000000000 * 2 ^ 240 +
                    0x00026266a42a00000000000000036741c9150000000000000004663cb0c8) *
                  2 ^ 720 +
                (0x000000000000000554cf568b000000000000000632f020bb000000000000 * 2 ^ 480 +
                  (0x00070359198b0000000000000007c6699944000000000000000879ae5dca * 2 ^ 240 +
                    0x00000000000000091b1e522a0000000000000009a9343b07000000000000))) *
              2 ^ 1200 +
            ((0x000a23254e12000000000000000a87de0a90000000000000000ad67816fa * 2 ^ 240 +
                  0x000000000000000b0e53d655000000000000000b2f15c628000000000000) *
                2 ^ 720 +
              (0x000b3889a0fb000000000000000b2a4f8903000000000000000b03d8d739 * 2 ^ 480 +
                (0x000000000000000ac5153a3e000000000000000a6fbac7e5000000000000 * 2 ^ 240 +
                  0x000a0811c4d3000000000000000994ba9c1200000000000000091d4e050c)))) *
          2 ^ 2400 +
        (((0x0000000000000008a877b9af00000000000000083a3c9e5e000000000000 * 2 ^ 240 +
                  0x0007d35aa5b80000000000000007727d49ae000000000000000716329b0f) *
                2 ^ 720 +
              (0x0000000000000006be0816e500000000000000066a163e35000000000000 * 2 ^ 480 +
                (0x00061a4ebd000000000000000005ce78bc6d0000000000000005864ab228 * 2 ^ 240 +
                  0x000000000000000541a615110000000000000005005ef76a000000000000))) *
            2 ^ 1200 +
          ((0x0004c24b5ef6000000000000000487438fcc00000000000000044f21d80f * 2 ^ 240 +
                0x000000000000000419c26cdb0000000000000003e702f831000000000000) *
              2 ^ 720 +
            (0x0003b6c2ed32000000000000000388e36ccc00000000000000035d474c4a * 2 ^ 480 +
              (0x000000000000000333d290ce00000000000000030c6a92e9000000000000 * 2 ^ 240 +
                0x0002e6f602810000000000000002c35d23850000000000000002a18922dc))))) *
      2 ^ 4800 +
    ((((0x000000000000000281644f78000000000000000262d9f053000000000000 * 2 ^ 240 +
                  0x000245d68f6b00000000000000022a47beac0000000000000002101bcf2f) *
                2 ^ 720 +
              (0x0000000000000001f741d6400000000000000001dfa9ed39000000000000 * 2 ^ 480 +
                (0x0001c94524260000000000000001b40527af00000000000000019fdc4535 * 2 ^ 240 +
                  0x00000000000000018cbd79d600000000000000017a9ca3b2000000000000))) *
            2 ^ 1200 +
          ((0x0001696e3e9300000000000000015927507f000000000000000149bd2d8c * 2 ^ 240 +
                0x00000000000000013b26134e00000000000000012d58c5c2000000000000) *
              2 ^ 720 +
            (0x0001204c7899000000000000000113f8ab2b000000000000000108556f77 * 2 ^ 480 +
              (0x0000000000000000fd5b631b0000000000000000f303abe5000000000000 * 2 ^ 240 +
                0x0000e94786790000000000000000e0209b240000000000000000d789180d)))) *
        2 ^ 2400 +
      (((0x0000000000000000cf7ba4830000000000000000c7f31bee000000000000 * 2 ^ 240 +
                0x0000c0ea7a9f0000000000000000ba5d46280000000000000000b447590e) *
              2 ^ 720 +
            (0x0000000000000000aea4fbb70000000000000000a9726578000000000000 * 2 ^ 480 +
              (0x0000a4ac2d870000000000000000a04f4f0300000000000000009c5930f0 * 2 ^ 240 +
                0x000000000000000098c732fc00000000000000009596f77e000000000000))) *
          2 ^ 1200 +
        ((0x000092c6561d00000000000000009053c1e600000000000000008e3da625 * 2 ^ 240 +
              0x00000000000000008c829eda00000000000000008b216298000000000000) *
            2 ^ 720 +
          (0x00008a1932920000000000000000896985ec00000000000000008911e12e * 2 ^ 480 +
            (0x00000000000000008911e12e0000000000000000896985ec000000000000 * 2 ^ 240 +
              0x00008a19329200000000000000008b21629800000000000000008c829eda))))))

/-- Magnitude block 2 of the packed heights for mid row 48,
starting at bit 19200 of the signed polynomial's absolute value. -/
private def midRow48Part2 : ℤ :=
  (((((0x000000000000000000000000000000000000000000000000000000000000 * 2 ^ 240 +
                    0x000000000000000000000000000000000000000000000000000000000000) *
                  2 ^ 720 +
                (0x000000000000000000000000000000000000000000000000000000000000 * 2 ^ 480 +
                  (0x000000000000000000000000000000000000000000000000000000000000 * 2 ^ 240 +
                    0x000000000000000000000000000000000000000000000000000000000000))) *
              2 ^ 1200 +
            ((0x000000000000000000000000000000000000000000000000000000000000 * 2 ^ 240 +
                  0x000000000000000000000000000000000000000000000000000000000000) *
                2 ^ 720 +
              (0x000000000000000000000000000000000000000000000000000000000000 * 2 ^ 480 +
                (0x000000000000000000000000000000000000000000000000000000000000 * 2 ^ 240 +
                  0x000000000000000000000000000000000000000000000000000000000000)))) *
          2 ^ 2400 +
        (((0x000000000000000000000000000000000000000000000000000000000000 * 2 ^ 240 +
                  0x000000000000000000000000000000000000000000000000000000000000) *
                2 ^ 720 +
              (0x000000000000000000000000000000000000000000000000000000000000 * 2 ^ 480 +
                (0x000000000000000000000000000000000000000000000000000000000000 * 2 ^ 240 +
                  0x000000000000000000000000000000000000000000000000000000000000))) *
            2 ^ 1200 +
          ((0x000000000000000000000000000000000000000000000000000000000000 * 2 ^ 240 +
                0x000000000000000000000000000000000000000000000000000000000000) *
              2 ^ 720 +
            (0x000000000000000000000000000000000000000000000000000000000000 * 2 ^ 480 +
              (0x000000000000000000000000000000000000000000000000000000000000 * 2 ^ 240 +
                0x000000000000000000000000000000000000000000000000000000000000))))) *
      2 ^ 4800 +
    ((((0x000000000000000000000000000000000000000000000000000000000000 * 2 ^ 240 +
                  0x000000000000000000000000000000000000000000000000000000000000) *
                2 ^ 720 +
              (0x000000000000000000000000000000000000000000000000000000000000 * 2 ^ 480 +
                (0x000000000000000000000000000000000000000000000000000000000000 * 2 ^ 240 +
                  0x000000000000000000000000000000000000000000000000000000000000))) *
            2 ^ 1200 +
          ((0x000000000000000000000000000000000000000000000000000000000000 * 2 ^ 240 +
                0x000000000000000000000000000000000000000000000000000000000000) *
              2 ^ 720 +
            (0x000000000000000000000000000000000000000000000000000000000000 * 2 ^ 480 +
              (0x000000000000000000000000000000000000000000000000000000000000 * 2 ^ 240 +
                0x000000000000000000000000000000000000000000000000000000000000)))) *
        2 ^ 2400 +
      (((0x000000000000000000000000000000000000000000000000000000000000 * 2 ^ 240 +
                0x000000000000000000000000000000000000000000000000000000000000) *
              2 ^ 720 +
            (0x000000000000000000000000000000000000000000000000000000000000 * 2 ^ 480 +
              (0x000000000000000000000000000000000000000000000000000000000000 * 2 ^ 240 +
                0x000000000000000000000000000000000000000000000000000000000000))) *
          2 ^ 1200 +
        ((0x000000000000000000000000000000000000000000000000000000000000 * 2 ^ 240 +
              0x00000000000000000096fcb5000000000000000000352a27ffffffffffff) *
            2 ^ 720 +
          (0xffffffbe99040000000000000000019691d000000000000000000644ea7e * 2 ^ 480 +
            (0x000000000000000003c4a55bfffffffffffffffff3447112ffffffffffff * 2 ^ 240 +
              0xffffdff56649ffffffffffffffffe681bd81000000000000000024a48894))))))

/-- The 210 mirrored heights of mid row 48 evaluated at 2^96.
Each entry combines 10 consecutive original heights. -/
private def midRow48Packed : ℤ :=
  (midRow48Part0 * 2 ^ 0 + midRow48Part1 * 2 ^ 9600 + midRow48Part2 * 2 ^ 19200)

/-- Row 48 of the mid comparisons, with stride 10, energy, drop bound
and the outward integer bound on the scaled gamma correction. -/
def midRow48 : ShortRow :=
  ⟨210, 10, midRow48Packed, 48193183995, 999654264832111895783760, 3068088575271875118082, 1,
    -3880382904748767814864983⟩

-- The finite sums and symmetry check visit up to 2100 entries.
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
-- Decode signed digits and check the grouped gamma contribution in the kernel.
/-- The energy, normalized knots and gamma estimate of mid row 48 follow
from checking the packed square, the height bound and the signed products. -/
theorem mid_row_48_valid : midRow48.Valid := by exact ShortRow.valid_of_check (by decide +kernel)

/-- Magnitude block 0 of the packed heights for mid row 49,
starting at bit 0 of the signed polynomial's absolute value. -/
private def midRow49Part0 : ℤ :=
  (((((0x00000000000000018650cf24000000000000000191f3c34d000000000000 * 2 ^ 240 +
                    0x00019df371930000000000000001aa5288f20000000000000001b713e8d0) *
                  2 ^ 720 +
                (0x0000000000000001c43a82520000000000000001d1c938e8000000000000 * 2 ^ 480 +
                  (0x0001dfc3343e0000000000000001ee2bb0c50000000000000001fd06023e * 2 ^ 240 +
                    0x00000000000000020c55b6c200000000000000021c1e52e4000000000000))) *
              2 ^ 1200 +
            ((0x00022c6360b700000000000000023d289fd200000000000000024e71de27 * 2 ^ 240 +
                  0x0000000000000002604312c9000000000000000272a076df000000000000) *
                2 ^ 720 +
              (0x0002858e44fa00000000000000029910dadc0000000000000002ad2cc342 * 2 ^ 480 +
                (0x0000000000000002c1e68afe0000000000000002d742f3ea000000000000 * 2 ^ 240 +
                  0x0002ed46d604000000000000000303f7450300000000000000031b59b084)))) *
          2 ^ 2400 +
        (((0x0000000000000003337364b600000000000000034c49fddc000000000000 * 2 ^ 240 +
                  0x000365e3237900000000000000038044b93600000000000000039b74acd4) *
                2 ^ 720 +
              (0x0000000000000003b76d513f0000000000000003d4461465000000000000 * 2 ^ 480 +
                (0x0003f20de71a000000000000000410c0d7660000000000000004305b5635 * 2 ^ 240 +
                  0x000000000000000450d82ba4000000000000000472373489000000000000))) *
            2 ^ 1200 +
          ((0x00049489c42b0000000000000004b7f7ed280000000000000004dcbb19b1 * 2 ^ 240 +
                0x0000000000000005030aece400000000000000052b0058b4000000000000) *
              2 ^ 720 +
            (0x0005547ebd2400000000000000057f2466fc0000000000000005aa47dd23 * 2 ^ 480 +
              (0x0000000000000005d50ba5250000000000000005fe72779c000000000000 * 2 ^ 240 +
                0x000625763657000000000000000649262b83000000000000000668bae843))))) *
      2 ^ 4800 +
    ((((0x0000000000000006839952980000000000000006995f4322000000000000 * 2 ^ 240 +
                  0x0006a9e07a9a0000000000000006b516ef5e0000000000000006bb11dcb7) *
                2 ^ 720 +
              (0x0000000000000006bbe6cca00000000000000006b7a7e4f7000000000000 * 2 ^ 480 +
                (0x0006ae5fbebf0000000000000006a012b71300000000000000068cc78524 * 2 ^ 240 +
                  0x00000000000000067489d01100000000000000065768fe8a000000000000))) *
            2 ^ 1200 +
          ((0x0006357a363d00000000000000060ed8419e0000000000000005e3a2e588 * 2 ^ 240 +
                0x0000000000000005b3fb3cef0000000000000005802b9ff0000000000000) *
              2 ^ 720 +
            (0x00054813f26200000000000000050bdcc15d0000000000000004cbd24e52 * 2 ^ 480 +
              (0x00000000000000048844882d000000000000000441842eb4000000000000 * 2 ^ 240 +
                0x0003f7afb6b70000000000000003ab36b6f000000000000000035bd9480f)))) *
        2 ^ 2400 +
      (((0x0000000000000003091bb4aa0000000000000002b293e36f000000000000 * 2 ^ 240 +
                0x0002583ffd4f0000000000000001fae846e500000000000000019c6ed032) *
              2 ^ 720 +
            (0x00000000000000013fcfcaf70000000000000000e8f6d445000000000000 * 2 ^ 480 +
              (0x00009b64b1fd00000000000000005a0c814a000000000000000027b29858 * 2 ^ 240 +
                0x0000000000000000052d3ff1fffffffffffffffff1a412d6ffffffffffff))) *
          2 ^ 1200 +
        ((0xffffeb02fd82ffffffffffffffffed891f88fffffffffffffffff49949e8 * 2 ^ 240 +
              0xfffffffffffffffffc633487000000000000000001ea6ef9000000000000) *
            2 ^ 720 +
          (0x0000040110d500000000000000000393d9c6000000000000000001dcdb65 * 2 ^ 480 +
            (0x00000000000000000046cbfdffffffffffffffffffcc241cffffffffffff * 2 ^ 240 +
              0xffffffbc02f0ffffffffffffffffffebe375000000000000000000f99c92))))))

/-- Magnitude block 1 of the packed heights for mid row 49,
starting at bit 9600 of the signed polynomial's absolute value. -/
private def midRow49Part1 : ℤ :=
  (((((0x000000000000000066d74de8000000000000000064f4a5bc000000000000 * 2 ^ 240 +
                    0x000063293a9d00000000000000006174910700000000000000005fd6535b) *
                  2 ^ 720 +
                (0x00000000000000005e4e1e5400000000000000005cdbb86c000000000000 * 2 ^ 480 +
                  (0x00005b7ed1e400000000000000005a3702f700000000000000005903f1e7 * 2 ^ 240 +
                    0x000000000000000057e56405000000000000000056db051f000000000000))) *
              2 ^ 1200 +
            ((0x000055e493490000000000000000550202a60000000000000000543308b2 * 2 ^ 240 +
                  0x0000000000000000537790f4000000000000000052cf5bb2000000000000) *
                2 ^ 720 +
              (0x0000523a2ca2000000000000000051b7d7ee000000000000000051484f78 * 2 ^ 480 +
                (0x000000000000000050eb7b50000000000000000050a16a09000000000000 * 2 ^ 240 +
                  0x00005069f417000000000000000050450ee600000000000000005032a6b9)))) *
          2 ^ 2400 +
        (((0x00000000000000005032a6b9000000000000000050450ee6000000000000 * 2 ^ 240 +
                  0x00005069f417000000000000000050a16a09000000000000000050eb7b50) *
                2 ^ 720 +
              (0x000000000000000051484f78000000000000000051b7d7ee000000000000 * 2 ^ 480 +
                (0x0000523a2ca2000000000000000052cf5bb20000000000000000537790f4 * 2 ^ 240 +
                  0x0000000000000000543308b20000000000000000550202a6000000000000))) *
            2 ^ 1200 +
          ((0x000055e49349000000000000000056db051f000000000000000057e56405 * 2 ^ 240 +
                0x00000000000000005903f1e700000000000000005a3702f7000000000000) *
              2 ^ 720 +
            (0x00005b7ed1e400000000000000005cdbb86c00000000000000005e4e1e54 * 2 ^ 480 +
              (0x00000000000000005fd6535b000000000000000061749107000000000000 * 2 ^ 240 +
                0x000063293a9d000000000000000064f4a5bc000000000000000066d74de8))))) *
      2 ^ 4800 +
    ((((0x000000000000000068d1acac00000000000000006ae44359000000000000 * 2 ^ 240 +
                  0x00006d0f9a4b00000000000000006f53ff0f000000000000000071b20c25) *
                2 ^ 720 +
              (0x0000000000000000742a40b4000000000000000076bd1b59000000000000 * 2 ^ 480 +
                (0x0000796b5ef000000000000000007c35a7a900000000000000007f1c9cd3 * 2 ^ 240 +
                  0x00000000000000008220e53d000000000000000085433281000000000000))) *
            2 ^ 1200 +
          ((0x0000888417d900000000000000008be4636d00000000000000008f64e09a * 2 ^ 240 +
                0x00000000000000009306705e000000000000000096ca0345000000000000) *
              2 ^ 720 +
            (0x00009ab053c800000000000000009eba4b810000000000000000a2e8cfb6 * 2 ^ 480 +
              (0x0000000000000000a73cc5340000000000000000abb73b2b000000000000 * 2 ^ 240 +
                0x0000b05948b20000000000000000b523fd850000000000000000ba1889e2)))) *
        2 ^ 2400 +
      (((0x0000000000000000bf37fa1b0000000000000000c4837a8e000000000000 * 2 ^ 240 +
                0x0000c9fc27500000000000000000cfa355bd0000000000000000d57a4bc3) *
              2 ^ 720 +
            (0x0000000000000000db8294230000000000000000e1bd6c4a000000000000 * 2 ^ 480 +
              (0x0000e82c63840000000000000000eed0da160000000000000000f5ac3c65 * 2 ^ 240 +
                0x0000000000000000fcc02b770000000000000001040e582f000000000000))) *
          2 ^ 1200 +
        ((0x00010b9871ed0000000000000001136038ce00000000000000011b6794a0 * 2 ^ 240 +
              0x000000000000000123b03a0500000000000000012c3c1313000000000000) *
            2 ^ 720 +
          (0x0001350cfffc00000000000000013e2517c000000000000000014786788c * 2 ^ 480 +
            (0x0000000000000001513360d600000000000000015b2e1786000000000000 * 2 ^ 240 +
              0x00016578d1e100000000000000017015da7100000000000000017b07b06a))))))

/-- Magnitude block 2 of the packed heights for mid row 49,
starting at bit 19200 of the signed polynomial's absolute value. -/
private def midRow49Part2 : ℤ :=
  (((((0x000000000000000668bae843000000000000000649262b83000000000000 * 2 ^ 240 +
                    0x0006257636570000000000000005fe72779c0000000000000005d50ba525) *
                  2 ^ 720 +
                (0x0000000000000005aa47dd2300000000000000057f2466fc000000000000 * 2 ^ 480 +
                  (0x0005547ebd2400000000000000052b0058b40000000000000005030aece4 * 2 ^ 240 +
                    0x0000000000000004dcbb19b10000000000000004b7f7ed28000000000000))) *
              2 ^ 1200 +
            ((0x00049489c42b000000000000000472373489000000000000000450d82ba4 * 2 ^ 240 +
                  0x0000000000000004305b5635000000000000000410c0d766000000000000) *
                2 ^ 720 +
              (0x0003f20de71a0000000000000003d44614650000000000000003b76d513f * 2 ^ 480 +
                (0x00000000000000039b74acd400000000000000038044b936000000000000 * 2 ^ 240 +
                  0x000365e3237900000000000000034c49fddc0000000000000003337364b6)))) *
          2 ^ 2400 +
        (((0x00000000000000031b59b084000000000000000303f74503000000000000 * 2 ^ 240 +
                  0x0002ed46d6040000000000000002d742f3ea0000000000000002c1e68afe) *
                2 ^ 720 +
              (0x0000000000000002ad2cc34200000000000000029910dadc000000000000 * 2 ^ 480 +
                (0x0002858e44fa000000000000000272a076df0000000000000002604312c9 * 2 ^ 240 +
                  0x00000000000000024e71de2700000000000000023d289fd2000000000000))) *
            2 ^ 1200 +
          ((0x00022c6360b700000000000000021c1e52e400000000000000020c55b6c2 * 2 ^ 240 +
                0x0000000000000001fd06023e0000000000000001ee2bb0c5000000000000) *
              2 ^ 720 +
            (0x0001dfc3343e0000000000000001d1c938e80000000000000001c43a8252 * 2 ^ 480 +
              (0x0000000000000001b713e8d00000000000000001aa5288f2000000000000 * 2 ^ 240 +
                0x00019df37193000000000000000191f3c34d00000000000000018650cf24))))) *
      2 ^ 4800 +
    ((((0x00000000000000017b07b06a00000000000000017015da71000000000000 * 2 ^ 240 +
                  0x00016578d1e100000000000000015b2e17860000000000000001513360d6) *
                2 ^ 720 +
              (0x00000000000000014786788c00000000000000013e2517c0000000000000 * 2 ^ 480 +
                (0x0001350cfffc00000000000000012c3c1313000000000000000123b03a05 * 2 ^ 240 +
                  0x00000000000000011b6794a00000000000000001136038ce000000000000))) *
            2 ^ 1200 +
          ((0x00010b9871ed0000000000000001040e582f0000000000000000fcc02b77 * 2 ^ 240 +
                0x0000000000000000f5ac3c650000000000000000eed0da16000000000000) *
              2 ^ 720 +
            (0x0000e82c63840000000000000000e1bd6c4a0000000000000000db829423 * 2 ^ 480 +
              (0x0000000000000000d57a4bc30000000000000000cfa355bd000000000000 * 2 ^ 240 +
                0x0000c9fc27500000000000000000c4837a8e0000000000000000bf37fa1b)))) *
        2 ^ 2400 +
      (((0x0000000000000000ba1889e20000000000000000b523fd85000000000000 * 2 ^ 240 +
                0x0000b05948b20000000000000000abb73b2b0000000000000000a73cc534) *
              2 ^ 720 +
            (0x0000000000000000a2e8cfb600000000000000009eba4b81000000000000 * 2 ^ 480 +
              (0x00009ab053c8000000000000000096ca034500000000000000009306705e * 2 ^ 240 +
                0x00000000000000008f64e09a00000000000000008be4636d000000000000))) *
          2 ^ 1200 +
        ((0x0000888417d900000000000000008543328100000000000000008220e53d * 2 ^ 240 +
              0x00000000000000007f1c9cd300000000000000007c35a7a9000000000000) *
            2 ^ 720 +
          (0x0000796b5ef0000000000000000076bd1b590000000000000000742a40b4 * 2 ^ 480 +
            (0x000000000000000071b20c2500000000000000006f53ff0f000000000000 * 2 ^ 240 +
              0x00006d0f9a4b00000000000000006ae44359000000000000000068d1acac))))))

/-- Magnitude block 3 of the packed heights for mid row 49,
starting at bit 28800 of the signed polynomial's absolute value. -/
private def midRow49Part3 : ℤ :=
  (((((0x000000000000000000000000000000000000000000000000000000000000 * 2 ^ 240 +
                    0x000000000000000000000000000000000000000000000000000000000000) *
                  2 ^ 720 +
                (0x000000000000000000000000000000000000000000000000000000000000 * 2 ^ 480 +
                  (0x000000000000000000000000000000000000000000000000000000000000 * 2 ^ 240 +
                    0x000000000000000000000000000000000000000000000000000000000000))) *
              2 ^ 1200 +
            ((0x000000000000000000000000000000000000000000000000000000000000 * 2 ^ 240 +
                  0x000000000000000000000000000000000000000000000000000000000000) *
                2 ^ 720 +
              (0x000000000000000000000000000000000000000000000000000000000000 * 2 ^ 480 +
                (0x000000000000000000000000000000000000000000000000000000000000 * 2 ^ 240 +
                  0x000000000000000000000000000000000000000000000000000000000000)))) *
          2 ^ 2400 +
        (((0x000000000000000000000000000000000000000000000000000000000000 * 2 ^ 240 +
                  0x000000000000000000000000000000000000000000000000000000000000) *
                2 ^ 720 +
              (0x000000000000000000000000000000000000000000000000000000000000 * 2 ^ 480 +
                (0x000000000000000000000000000000000000000000000000000000000000 * 2 ^ 240 +
                  0x000000000000000000000000000000000000000000000000000000000000))) *
            2 ^ 1200 +
          ((0x000000000000000000000000000000000000000000000000000000000000 * 2 ^ 240 +
                0x000000000000000000000000000000000000000000000000000000000000) *
              2 ^ 720 +
            (0x000000000000000000000000000000000000000000000000000000000000 * 2 ^ 480 +
              (0x000000000000000000000000000000000000000000000000000000000000 * 2 ^ 240 +
                0x000000000000000000000000000000000000000000000000000000000000))))) *
      2 ^ 4800 +
    ((((0x000000000000000000f99c91ffffffffffffffffffebe374ffffffffffff * 2 ^ 240 +
                  0xffffffbc02f0ffffffffffffffffffcc241d00000000000000000046cbfe) *
                2 ^ 720 +
              (0x000000000000000001dcdb6500000000000000000393d9c6000000000000 * 2 ^ 480 +
                (0x0000040110d5000000000000000001ea6ef8fffffffffffffffffc633486 * 2 ^ 240 +
                  0xfffffffffffffffff49949e8ffffffffffffffffed891f88ffffffffffff))) *
            2 ^ 1200 +
          ((0xffffeb02fd82fffffffffffffffff1a412d70000000000000000052d3ff2 * 2 ^ 240 +
                0x000000000000000027b2985800000000000000005a0c814a000000000000) *
              2 ^ 720 +
            (0x00009b64b1fd0000000000000000e8f6d44500000000000000013fcfcaf7 * 2 ^ 480 +
              (0x00000000000000019c6ed0320000000000000001fae846e5000000000000 * 2 ^ 240 +
                0x0002583ffd4f0000000000000002b293e36f0000000000000003091bb4aa)))) *
        2 ^ 2400 +
      (((0x00000000000000035bd9480f0000000000000003ab36b6f0000000000000 * 2 ^ 240 +
                0x0003f7afb6b7000000000000000441842eb400000000000000048844882d) *
              2 ^ 720 +
            (0x0000000000000004cbd24e5200000000000000050bdcc15d000000000000 * 2 ^ 480 +
              (0x00054813f2620000000000000005802b9ff00000000000000005b3fb3cef * 2 ^ 240 +
                0x0000000000000005e3a2e58800000000000000060ed8419e000000000000))) *
          2 ^ 1200 +
        ((0x0006357a363d00000000000000065768fe8a00000000000000067489d011 * 2 ^ 240 +
              0x00000000000000068cc785240000000000000006a012b713000000000000) *
            2 ^ 720 +
          (0x0006ae5fbebf0000000000000006b7a7e4f70000000000000006bbe6cca0 * 2 ^ 480 +
            (0x0000000000000006bb11dcb70000000000000006b516ef5e000000000000 * 2 ^ 240 +
              0x0006a9e07a9a0000000000000006995f4322000000000000000683995298))))))

/-- The 350 mirrored heights of mid row 49 evaluated at 2^96.
Each entry combines 6 consecutive original heights. -/
private def midRow49Packed : ℤ :=
  (midRow49Part0 * 2 ^ 0 + midRow49Part1 * 2 ^ 9600 + midRow49Part2 * 2 ^ 19200 +
    midRow49Part3 * 2 ^ 28800)

/-- Row 49 of the mid comparisons, with stride 6, energy, drop bound
and the outward integer bound on the scaled gamma correction. -/
def midRow49 : ShortRow :=
  ⟨350, 6, midRow49Packed, 28922268832, 359955942260082396462888, 1105793962844232158910, 1,
    -1397015265148618446967308⟩

-- The finite sums and symmetry check visit up to 2100 entries.
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
-- Decode signed digits and check the grouped gamma contribution in the kernel.
/-- The energy, normalized knots and gamma estimate of mid row 49 follow
from checking the packed square, the height bound and the signed products. -/
theorem mid_row_49_valid : midRow49.Valid := by exact ShortRow.valid_of_check (by decide +kernel)

/-- Magnitude block 0 of the packed heights for mid row 50,
starting at bit 0 of the signed polynomial's absolute value. -/
private def midRow50Part0 : ℤ :=
  (((((0x00000000000000017cb34cdf0000000000000001880cdc1d000000000000 * 2 ^ 240 +
                    0x000193c0e33900000000000000019fd1ed0c0000000000000001ac42d724) *
                  2 ^ 720 +
                (0x0000000000000001b916964f0000000000000001c64fd537000000000000 * 2 ^ 480 +
                  (0x0001d3f1a5c60000000000000001e1ff39e60000000000000001f07bd596 * 2 ^ 240 +
                    0x0000000000000001ff6afafb00000000000000020ed015a5000000000000))) *
              2 ^ 1200 +
            ((0x00021eae994c00000000000000022f0a10e500000000000000023fe6438a * 2 ^ 240 +
                  0x000000000000000251471d6c00000000000000026330ad11000000000000) *
                2 ^ 720 +
              (0x000275a7139a000000000000000288aea2e500000000000000029c4bbb1f * 2 ^ 480 +
                (0x0000000000000002b082d5d70000000000000002c558937d000000000000 * 2 ^ 240 +
                  0x0002dad19d8c0000000000000002f0f2e64d000000000000000307c1cc29)))) *
          2 ^ 2400 +
        (((0x00000000000000031f43850a0000000000000003377d8ca8000000000000 * 2 ^ 240 +
                  0x0003507547b900000000000000036a3080ea000000000000000384b4f646) *
                2 ^ 720 +
              (0x0000000000000003a008fa2f0000000000000003bc302f23000000000000 * 2 ^ 480 +
                (0x0003d920e9c30000000000000003f70db9ab000000000000000415efc557 * 2 ^ 240 +
                  0x000000000000000435b8371e0000000000000004565f53cc000000000000))) *
            2 ^ 1200 +
          ((0x000477e7748000000000000000049a65baca0000000000000004be05763d * 2 ^ 240 +
                0x0000000000000004e301c25800000000000000050992278f000000000000) *
              2 ^ 720 +
            (0x000531c90de700000000000000055b8043330000000000000005864b8b9f * 2 ^ 480 +
              (0x0000000000000005b17751f30000000000000005dc1c19ce000000000000 * 2 ^ 240 +
                0x00060534c27500000000000000062bc0872c00000000000000064edac89e))))) *
      2 ^ 4800 +
    ((((0x00000000000000066dba5143000000000000000687ca0452000000000000 * 2 ^ 240 +
                  0x00069cb2da8d0000000000000006ac516b230000000000000006b6a6dcda) *
                2 ^ 720 +
              (0x0000000000000006bbc5fa510000000000000006bbc4a84c000000000000 * 2 ^ 480 +
                (0x0006b6b2cbaa0000000000000006ac965c8600000000000000069d743aa9 * 2 ^ 240 +
                  0x000000000000000689553894000000000000000670442085000000000000))) *
            2 ^ 1200 +
          ((0x0006525188c300000000000000062f9453ca0000000000000006082a604b * 2 ^ 240 +
                0x0000000000000005dc3125100000000000000005abc829c0000000000000) *
              2 ^ 720 +
            (0x000577254ad100000000000000053e87556d000000000000000501a1a4c7 * 2 ^ 480 +
              (0x0000000000000004c0dd50e300000000000000047ca808d9000000000000 * 2 ^ 240 +
                0x0004355d3df30000000000000003eb15fc7600000000000000039dea2a10)))) *
        2 ^ 2400 +
      (((0x00000000000000034e0f9c950000000000000002fad55714000000000000 * 2 ^ 240 +
                0x0002a3bab330000000000000000248d7a1050000000000000001eb1f801d) *
              2 ^ 720 +
            (0x00000000000000018ca7340a000000000000000130931343000000000000 * 2 ^ 480 +
              (0x0000dad7dfd300000000000000008f68fd090000000000000000508a7ba1 * 2 ^ 240 +
                0x00000000000000002078c49f0000000000000000009d71cfffffffffffff))) *
          2 ^ 1200 +
        ((0xffffefb89e5affffffffffffffffeb1d0b22ffffffffffffffffeec64d0b * 2 ^ 240 +
              0xfffffffffffffffff6191853fffffffffffffffffd8343c9000000000000) *
            2 ^ 720 +
          (0x0000026b37a50000000000000000041e421c0000000000000000037fe07d * 2 ^ 480 +
            (0x000000000000000001ba29bf000000000000000000043eb1ffffffffffff * 2 ^ 240 +
              0xffffff203c79ffffffffffffffffff71d92f000000000000000001996eeb))))))

/-- Magnitude block 1 of the packed heights for mid row 50,
starting at bit 9600 of the signed polynomial's absolute value. -/
private def midRow50Part1 : ℤ :=
  (((((0x0000000000000000644eb51300000000000000006278022a000000000000 * 2 ^ 240 +
                    0x000060b7f11800000000000000005f0e031300000000000000005d79ec2b) *
                  2 ^ 720 +
                (0x00000000000000005bfb56e700000000000000005a9216fb000000000000 * 2 ^ 480 +
                  (0x0000593dced4000000000000000057fe15c4000000000000000056d297c6 * 2 ^ 240 +
                    0x000000000000000055bb1b00000000000000000054b74acd000000000000))) *
              2 ^ 1200 +
            ((0x000053c6e5f1000000000000000052e9e7ce0000000000000000521ff8a1 * 2 ^ 240 +
                  0x000000000000000051692938000000000000000050c52843000000000000) *
                2 ^ 720 +
              (0x00005033acb700000000000000004fb4875f00000000000000004f47b1ac * 2 ^ 480 +
                (0x00000000000000004eed1e7a00000000000000004ea4e16e000000000000 * 2 ^ 240 +
                  0x00004e6ed3ec00000000000000004e4ae36700000000000000004e38e46e)))) *
          2 ^ 2400 +
        (((0x00000000000000004e38e46e00000000000000004e4ae367000000000000 * 2 ^ 240 +
                  0x00004e6ed3ec00000000000000004ea4e16e00000000000000004eed1e7a) *
                2 ^ 720 +
              (0x00000000000000004f47b1ac00000000000000004fb4875f000000000000 * 2 ^ 480 +
                (0x00005033acb7000000000000000050c52843000000000000000051692938 * 2 ^ 240 +
                  0x0000000000000000521ff8a1000000000000000052e9e7ce000000000000))) *
            2 ^ 1200 +
          ((0x000053c6e5f1000000000000000054b74acd000000000000000055bb1b00 * 2 ^ 240 +
                0x000000000000000056d297c6000000000000000057fe15c4000000000000) *
              2 ^ 720 +
            (0x0000593dced400000000000000005a9216fb00000000000000005bfb56e7 * 2 ^ 480 +
              (0x00000000000000005d79ec2b00000000000000005f0e0313000000000000 * 2 ^ 240 +
                0x000060b7f11800000000000000006278022a0000000000000000644eb513))))) *
      2 ^ 4800 +
    ((((0x0000000000000000663c9326000000000000000068422533000000000000 * 2 ^ 240 +
                  0x00006a5fd55800000000000000006c95ecf000000000000000006ee50ffe) *
                2 ^ 720 +
              (0x0000000000000000714daeb0000000000000000073d049dc000000000000 * 2 ^ 480 +
                (0x0000766da858000000000000000079264a6c00000000000000007bfaf2b1 * 2 ^ 240 +
                  0x00000000000000007eec3cd5000000000000000081fad99d000000000000))) *
            2 ^ 1200 +
          ((0x00008527377e000000000000000088722b1d00000000000000008bdc8db2 * 2 ^ 240 +
                0x00000000000000008f672d54000000000000000093130903000000000000) *
              2 ^ 720 +
            (0x000096e0d21000000000000000009ad1548a00000000000000009ee570ef * 2 ^ 480 +
              (0x0000000000000000a31e1b2b0000000000000000a77c5446000000000000 * 2 ^ 240 +
                0x0000ac0123400000000000000000b0ad98c60000000000000000b582e971)))) *
        2 ^ 2400 +
      (((0x0000000000000000ba820f180000000000000000bfac397f000000000000 * 2 ^ 240 +
                0x0000c50269a60000000000000000ca85e44e0000000000000000d037f32f) *
              2 ^ 720 +
            (0x0000000000000000d61a347b0000000000000000dc2dcb7a000000000000 * 2 ^ 480 +
              (0x0000e2743aeb0000000000000000e8eecbaf0000000000000000ef9ef0c3 * 2 ^ 240 +
                0x0000000000000000f68639e80000000000000000fda64e9d000000000000))) *
          2 ^ 1200 +
        ((0x00010500ddcd00000000000000010c9788a20000000000000001146c4784 * 2 ^ 240 +
              0x00000000000000011c80b987000000000000000124d6b4fa000000000000) *
            2 ^ 720 +
          (0x00012d700b680000000000000001364ebdba00000000000000013f74e36c * 2 ^ 480 +
            (0x000000000000000148e4cbcc000000000000000152a09dcc000000000000 * 2 ^ 240 +
              0x00015caa77f9000000000000000167049579000000000000000171b16281))))))

/-- Magnitude block 2 of the packed heights for mid row 50,
starting at bit 19200 of the signed polynomial's absolute value. -/
private def midRow50Part2 : ℤ :=
  (((((0x00000000000000064edac89e00000000000000062bc0872c000000000000 * 2 ^ 240 +
                    0x00060534c2750000000000000005dc1c19ce0000000000000005b17751f3) *
                  2 ^ 720 +
                (0x0000000000000005864b8b9f00000000000000055b804333000000000000 * 2 ^ 480 +
                  (0x000531c90de700000000000000050992278f0000000000000004e301c258 * 2 ^ 240 +
                    0x0000000000000004be05763d00000000000000049a65baca000000000000))) *
              2 ^ 1200 +
            ((0x000477e774800000000000000004565f53cc000000000000000435b8371e * 2 ^ 240 +
                  0x000000000000000415efc5570000000000000003f70db9ab000000000000) *
                2 ^ 720 +
              (0x0003d920e9c30000000000000003bc302f230000000000000003a008fa2f * 2 ^ 480 +
                (0x000000000000000384b4f64600000000000000036a3080ea000000000000 * 2 ^ 240 +
                  0x0003507547b90000000000000003377d8ca800000000000000031f43850a)))) *
          2 ^ 2400 +
        (((0x000000000000000307c1cc290000000000000002f0f2e64d000000000000 * 2 ^ 240 +
                  0x0002dad19d8c0000000000000002c558937d0000000000000002b082d5d7) *
                2 ^ 720 +
              (0x00000000000000029c4bbb1f000000000000000288aea2e5000000000000 * 2 ^ 480 +
                (0x000275a7139a00000000000000026330ad11000000000000000251471d6c * 2 ^ 240 +
                  0x00000000000000023fe6438a00000000000000022f0a10e5000000000000))) *
            2 ^ 1200 +
          ((0x00021eae994c00000000000000020ed015a50000000000000001ff6afafb * 2 ^ 240 +
                0x0000000000000001f07bd5960000000000000001e1ff39e6000000000000) *
              2 ^ 720 +
            (0x0001d3f1a5c60000000000000001c64fd5370000000000000001b916964f * 2 ^ 480 +
              (0x0000000000000001ac42d72400000000000000019fd1ed0c000000000000 * 2 ^ 240 +
                0x000193c0e3390000000000000001880cdc1d00000000000000017cb34cdf))))) *
      2 ^ 4800 +
    ((((0x000000000000000171b16281000000000000000167049579000000000000 * 2 ^ 240 +
                  0x00015caa77f9000000000000000152a09dcc000000000000000148e4cbcc) *
                2 ^ 720 +
              (0x00000000000000013f74e36c0000000000000001364ebdba000000000000 * 2 ^ 480 +
                (0x00012d700b68000000000000000124d6b4fa00000000000000011c80b987 * 2 ^ 240 +
                  0x0000000000000001146c478400000000000000010c9788a2000000000000))) *
            2 ^ 1200 +
          ((0x00010500ddcd0000000000000000fda64e9d0000000000000000f68639e8 * 2 ^ 240 +
                0x0000000000000000ef9ef0c30000000000000000e8eecbaf000000000000) *
              2 ^ 720 +
            (0x0000e2743aeb0000000000000000dc2dcb7a0000000000000000d61a347b * 2 ^ 480 +
              (0x0000000000000000d037f32f0000000000000000ca85e44e000000000000 * 2 ^ 240 +
                0x0000c50269a60000000000000000bfac397f0000000000000000ba820f18)))) *
        2 ^ 2400 +
      (((0x0000000000000000b582e9710000000000000000b0ad98c6000000000000 * 2 ^ 240 +
                0x0000ac0123400000000000000000a77c54460000000000000000a31e1b2b) *
              2 ^ 720 +
            (0x00000000000000009ee570ef00000000000000009ad1548a000000000000 * 2 ^ 480 +
              (0x000096e0d21000000000000000009313090300000000000000008f672d54 * 2 ^ 240 +
                0x00000000000000008bdc8db2000000000000000088722b1d000000000000))) *
          2 ^ 1200 +
        ((0x00008527377e000000000000000081fad99d00000000000000007eec3cd5 * 2 ^ 240 +
              0x00000000000000007bfaf2b1000000000000000079264a6c000000000000) *
            2 ^ 720 +
          (0x0000766da858000000000000000073d049dc0000000000000000714daeb0 * 2 ^ 480 +
            (0x00000000000000006ee50ffe00000000000000006c95ecf0000000000000 * 2 ^ 240 +
              0x00006a5fd5580000000000000000684225330000000000000000663c9326))))))

/-- Magnitude block 3 of the packed heights for mid row 50,
starting at bit 28800 of the signed polynomial's absolute value. -/
private def midRow50Part3 : ℤ :=
  (((((0x000000000000000000000000000000000000000000000000000000000000 * 2 ^ 240 +
                    0x000000000000000000000000000000000000000000000000000000000000) *
                  2 ^ 720 +
                (0x000000000000000000000000000000000000000000000000000000000000 * 2 ^ 480 +
                  (0x000000000000000000000000000000000000000000000000000000000000 * 2 ^ 240 +
                    0x000000000000000000000000000000000000000000000000000000000000))) *
              2 ^ 1200 +
            ((0x000000000000000000000000000000000000000000000000000000000000 * 2 ^ 240 +
                  0x000000000000000000000000000000000000000000000000000000000000) *
                2 ^ 720 +
              (0x000000000000000000000000000000000000000000000000000000000000 * 2 ^ 480 +
                (0x000000000000000000000000000000000000000000000000000000000000 * 2 ^ 240 +
                  0x000000000000000000000000000000000000000000000000000000000000)))) *
          2 ^ 2400 +
        (((0x000000000000000000000000000000000000000000000000000000000000 * 2 ^ 240 +
                  0x000000000000000000000000000000000000000000000000000000000000) *
                2 ^ 720 +
              (0x000000000000000000000000000000000000000000000000000000000000 * 2 ^ 480 +
                (0x000000000000000000000000000000000000000000000000000000000000 * 2 ^ 240 +
                  0x000000000000000000000000000000000000000000000000000000000000))) *
            2 ^ 1200 +
          ((0x000000000000000000000000000000000000000000000000000000000000 * 2 ^ 240 +
                0x000000000000000000000000000000000000000000000000000000000000) *
              2 ^ 720 +
            (0x000000000000000000000000000000000000000000000000000000000000 * 2 ^ 480 +
              (0x000000000000000000000000000000000000000000000000000000000000 * 2 ^ 240 +
                0x000000000000000000000000000000000000000000000000000000000000))))) *
      2 ^ 4800 +
    ((((0x000000000000000001996eeaffffffffffffffffff71d92effffffffffff * 2 ^ 240 +
                  0xffffff203c7a000000000000000000043eb2000000000000000001ba29bf) *
                2 ^ 720 +
              (0x0000000000000000037fe07d0000000000000000041e421c000000000000 * 2 ^ 480 +
                (0x0000026b37a4fffffffffffffffffd8343c8fffffffffffffffff6191853 * 2 ^ 240 +
                  0xffffffffffffffffeec64d0bffffffffffffffffeb1d0b22ffffffffffff))) *
            2 ^ 1200 +
          ((0xffffefb89e5b0000000000000000009d71d000000000000000002078c49f * 2 ^ 240 +
                0x0000000000000000508a7ba100000000000000008f68fd09000000000000) *
              2 ^ 720 +
            (0x0000dad7dfd300000000000000013093134300000000000000018ca7340a * 2 ^ 480 +
              (0x0000000000000001eb1f801d000000000000000248d7a105000000000000 * 2 ^ 240 +
                0x0002a3bab3300000000000000002fad5571400000000000000034e0f9c95)))) *
        2 ^ 2400 +
      (((0x00000000000000039dea2a100000000000000003eb15fc76000000000000 * 2 ^ 240 +
                0x0004355d3df300000000000000047ca808d90000000000000004c0dd50e3) *
              2 ^ 720 +
            (0x000000000000000501a1a4c700000000000000053e87556d000000000000 * 2 ^ 480 +
              (0x000577254ad10000000000000005abc829c00000000000000005dc312510 * 2 ^ 240 +
                0x0000000000000006082a604b00000000000000062f9453ca000000000000))) *
          2 ^ 1200 +
        ((0x0006525188c3000000000000000670442085000000000000000689553894 * 2 ^ 240 +
              0x00000000000000069d743aa90000000000000006ac965c86000000000000) *
            2 ^ 720 +
          (0x0006b6b2cbaa0000000000000006bbc4a84c0000000000000006bbc5fa51 * 2 ^ 480 +
            (0x0000000000000006b6a6dcda0000000000000006ac516b23000000000000 * 2 ^ 240 +
              0x00069cb2da8d000000000000000687ca045200000000000000066dba5143))))))

/-- The 350 mirrored heights of mid row 50 evaluated at 2^96.
Each entry combines 6 consecutive original heights. -/
private def midRow50Packed : ℤ :=
  (midRow50Part0 * 2 ^ 0 + midRow50Part1 * 2 ^ 9600 + midRow50Part2 * 2 ^ 19200 +
    midRow50Part3 * 2 ^ 28800)

/-- Row 50 of the mid comparisons, with stride 6, energy, drop bound
and the outward integer bound on the scaled gamma correction. -/
def midRow50 : ShortRow :=
  ⟨350, 6, midRow50Packed, 28920117841, 359955912513471693358788, 1106244351057091467754, 1,
    -1396583702988056555093764⟩

-- The finite sums and symmetry check visit up to 2100 entries.
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
-- Decode signed digits and check the grouped gamma contribution in the kernel.
/-- The energy, normalized knots and gamma estimate of mid row 50 follow
from checking the packed square, the height bound and the signed products. -/
theorem mid_row_50_valid : midRow50.Valid := by exact ShortRow.valid_of_check (by decide +kernel)

/-- Magnitude block 0 of the packed heights for mid row 51,
starting at bit 0 of the signed polynomial's absolute value. -/
private def midRow51Part0 : ℤ :=
  (((((0x000000000000000083fed024000000000000000085ee5b14000000000000 * 2 ^ 240 +
                    0x00008833eb8c00000000000000008ad0c08b00000000000000008dc621f6) *
                  2 ^ 720 +
                (0x000000000000000091164576000000000000000094c32839000000000000 * 2 ^ 480 +
                  (0x000098cfd0f400000000000000009d3e14580000000000000000a210abb0 * 2 ^ 240 +
                    0x0000000000000000a74b021a0000000000000000acf0ea0a000000000000))) *
              2 ^ 1200 +
            ((0x0000b305531d0000000000000000b98c45480000000000000000c089c8fe * 2 ^ 240 +
                  0x0000000000000000c802b4260000000000000000cffbe9ac000000000000) *
                2 ^ 720 +
              (0x0000d87a3a5b0000000000000000e182a0b60000000000000000eb1b8f59 * 2 ^ 480 +
                (0x0000000000000000f54b699c000000000000000100180a5d000000000000 * 2 ^ 240 +
                  0x00010b8887e8000000000000000117a4244900000000000000012472e4ce)))) *
          2 ^ 2400 +
        (((0x000000000000000131fd20bf0000000000000001404b1f28000000000000 * 2 ^ 240 +
                  0x00014f65abb400000000000000015f57418f00000000000000017029fbfc) *
                2 ^ 720 +
              (0x000000000000000181e840050000000000000001949d4a48000000000000 * 2 ^ 480 +
                (0x0001a855721d0000000000000001bd1d3adb0000000000000001d302480e * 2 ^ 240 +
                  0x0000000000000001ea1215440000000000000002025b2df0000000000000))) *
            2 ^ 1200 +
          ((0x00021bedda60000000000000000236da723b00000000000000025331a753 * 2 ^ 240 +
                0x00000000000000027105b66d00000000000000029069e30b000000000000) *
              2 ^ 720 +
            (0x0002b1725bb90000000000000002d43477160000000000000002f8c5dac2 * 2 ^ 480 +
              (0x00000000000000031f3df6d2000000000000000347b5ed7a000000000000 * 2 ^ 240 +
                0x00037247d10f00000000000000039f0e1f2a0000000000000003ce25bd6c))))) *
      2 ^ 4800 +
    ((((0x0000000000000003ffacf809000000000000000433c3a302000000000000 * 2 ^ 240 +
                  0x00046a8b2ad10000000000000004a42623bb0000000000000004e0b9532b) *
                2 ^ 720 +
              (0x0000000000000005206c48e6000000000000000563678fe2000000000000 * 2 ^ 480 +
                (0x0005a9d594990000000000000005f3e386e9000000000000000641c0ff22 * 2 ^ 240 +
                  0x00000000000000069374344c0000000000000006e9a4d66e000000000000))) *
            2 ^ 1200 +
          ((0x0007440d6af80000000000000007a292f1870000000000000008062fd371 * 2 ^ 240 +
                0x00000000000000087086f5990000000000000008e2454bc9000000000000) *
              2 ^ 720 +
            (0x0009593d8fc30000000000000009cfc93a91000000000000000a3e61a383 * 2 ^ 480 +
              (0x000000000000000a9dcd84cf000000000000000ae85abb59000000000000 * 2 ^ 240 +
                0x000b1b1598c9000000000000000b356a5767000000000000000b37d7a95a)))) *
        2 ^ 2400 +
      (((0x000000000000000b22c43110000000000000000af66c6028000000000000 * 2 ^ 240 +
                0x000ab30fb5b8000000000000000a592cc9a60000000000000009e991b818) *
              2 ^ 720 +
            (0x0000000000000009651fbb4a0000000000000008cd221e9e000000000000 * 2 ^ 480 +
              (0x000822a57c610000000000000007668032d300000000000000069c4675a0 * 2 ^ 240 +
                0x0000000000000005c45f6eef0000000000000004deb67b8f000000000000))) *
          2 ^ 1200 +
        ((0x0003e800b1760000000000000002e3b9c6620000000000000001e33c2edb * 2 ^ 240 +
              0x0000000000000001030637ae00000000000000005c6cb055ffffffffffff) *
            2 ^ 720 +
          (0xfffffb3cfe74ffffffffffffffffde247398ffffffffffffffffea56df2e * 2 ^ 480 +
            (0xfffffffffffffffffe7f938000000000000000000689680b000000000000 * 2 ^ 240 +
              0x0000037f4fe3fffffffffffffffffece5c4f000000000000000001660f52))))))

/-- Magnitude block 1 of the packed heights for mid row 51,
starting at bit 9600 of the signed polynomial's absolute value. -/
private def midRow51Part1 : ℤ :=
  (((((0x0000000000000001e33c2edb0000000000000002e3b9c662000000000000 * 2 ^ 240 +
                    0x0003e800b1760000000000000004deb67b8f0000000000000005c45f6eef) *
                  2 ^ 720 +
                (0x00000000000000069c4675a00000000000000007668032d3000000000000 * 2 ^ 480 +
                  (0x000822a57c610000000000000008cd221e9e0000000000000009651fbb4a * 2 ^ 240 +
                    0x0000000000000009e991b818000000000000000a592cc9a6000000000000))) *
              2 ^ 1200 +
            ((0x000ab30fb5b8000000000000000af66c6028000000000000000b22c43110 * 2 ^ 240 +
                  0x000000000000000b37d7a95a000000000000000b356a5767000000000000) *
                2 ^ 720 +
              (0x000b1b1598c9000000000000000ae85abb59000000000000000a9dcd84cf * 2 ^ 480 +
                (0x000000000000000a3e61a3830000000000000009cfc93a91000000000000 * 2 ^ 240 +
                  0x0009593d8fc30000000000000008e2454bc900000000000000087086f599)))) *
          2 ^ 2400 +
        (((0x0000000000000008062fd3710000000000000007a292f187000000000000 * 2 ^ 240 +
                  0x0007440d6af80000000000000006e9a4d66e00000000000000069374344c) *
                2 ^ 720 +
              (0x000000000000000641c0ff220000000000000005f3e386e9000000000000 * 2 ^ 480 +
                (0x0005a9d59499000000000000000563678fe20000000000000005206c48e6 * 2 ^ 240 +
                  0x0000000000000004e0b9532b0000000000000004a42623bb000000000000))) *
            2 ^ 1200 +
          ((0x00046a8b2ad1000000000000000433c3a3020000000000000003ffacf809 * 2 ^ 240 +
                0x0000000000000003ce25bd6c00000000000000039f0e1f2a000000000000) *
              2 ^ 720 +
            (0x00037247d10f000000000000000347b5ed7a00000000000000031f3df6d2 * 2 ^ 480 +
              (0x0000000000000002f8c5dac20000000000000002d4347716000000000000 * 2 ^ 240 +
                0x0002b1725bb900000000000000029069e30b00000000000000027105b66d))))) *
      2 ^ 4800 +
    ((((0x00000000000000025331a753000000000000000236da723b000000000000 * 2 ^ 240 +
                  0x00021bedda600000000000000002025b2df00000000000000001ea121544) *
                2 ^ 720 +
              (0x0000000000000001d302480e0000000000000001bd1d3adb000000000000 * 2 ^ 480 +
                (0x0001a855721d0000000000000001949d4a48000000000000000181e84005 * 2 ^ 240 +
                  0x00000000000000017029fbfc00000000000000015f57418f000000000000))) *
            2 ^ 1200 +
          ((0x00014f65abb40000000000000001404b1f28000000000000000131fd20bf * 2 ^ 240 +
                0x00000000000000012472e4ce000000000000000117a42449000000000000) *
              2 ^ 720 +
            (0x00010b8887e8000000000000000100180a5d0000000000000000f54b699c * 2 ^ 480 +
              (0x0000000000000000eb1b8f590000000000000000e182a0b6000000000000 * 2 ^ 240 +
                0x0000d87a3a5b0000000000000000cffbe9ac0000000000000000c802b426)))) *
        2 ^ 2400 +
      (((0x0000000000000000c089c8fe0000000000000000b98c4548000000000000 * 2 ^ 240 +
                0x0000b305531d0000000000000000acf0ea0a0000000000000000a74b021a) *
              2 ^ 720 +
            (0x0000000000000000a210abb000000000000000009d3e1458000000000000 * 2 ^ 480 +
              (0x000098cfd0f4000000000000000094c32839000000000000000091164576 * 2 ^ 240 +
                0x00000000000000008dc621f600000000000000008ad0c08b000000000000))) *
          2 ^ 1200 +
        ((0x00008833eb8c000000000000000085ee5b14000000000000000083fed024 * 2 ^ 240 +
              0x00000000000000008263ef7f0000000000000000811bec67000000000000) *
            2 ^ 720 +
          (0x00008026a7d500000000000000007f83ba3400000000000000007f3280b6 * 2 ^ 480 +
            (0x00000000000000007f3280b600000000000000007f83ba34000000000000 * 2 ^ 240 +
              0x00008026a7d50000000000000000811bec6700000000000000008263ef7f))))))

/-- Magnitude block 2 of the packed heights for mid row 51,
starting at bit 19200 of the signed polynomial's absolute value. -/
private def midRow51Part2 : ℤ :=
  (((((0x000000000000000000000000000000000000000000000000000000000000 * 2 ^ 240 +
                    0x000000000000000000000000000000000000000000000000000000000000) *
                  2 ^ 720 +
                (0x000000000000000000000000000000000000000000000000000000000000 * 2 ^ 480 +
                  (0x000000000000000000000000000000000000000000000000000000000000 * 2 ^ 240 +
                    0x000000000000000000000000000000000000000000000000000000000000))) *
              2 ^ 1200 +
            ((0x000000000000000000000000000000000000000000000000000000000000 * 2 ^ 240 +
                  0x000000000000000000000000000000000000000000000000000000000000) *
                2 ^ 720 +
              (0x000000000000000000000000000000000000000000000000000000000000 * 2 ^ 480 +
                (0x000000000000000000000000000000000000000000000000000000000000 * 2 ^ 240 +
                  0x000000000000000000000000000000000000000000000000000000000000)))) *
          2 ^ 2400 +
        (((0x000000000000000000000000000000000000000000000000000000000000 * 2 ^ 240 +
                  0x000000000000000000000000000000000000000000000000000000000000) *
                2 ^ 720 +
              (0x000000000000000000000000000000000000000000000000000000000000 * 2 ^ 480 +
                (0x000000000000000000000000000000000000000000000000000000000000 * 2 ^ 240 +
                  0x000000000000000000000000000000000000000000000000000000000000))) *
            2 ^ 1200 +
          ((0x000000000000000000000000000000000000000000000000000000000000 * 2 ^ 240 +
                0x000000000000000000000000000000000000000000000000000000000000) *
              2 ^ 720 +
            (0x000000000000000000000000000000000000000000000000000000000000 * 2 ^ 480 +
              (0x000000000000000000000000000000000000000000000000000000000000 * 2 ^ 240 +
                0x000000000000000000000000000000000000000000000000000000000000))))) *
      2 ^ 4800 +
    ((((0x000000000000000000000000000000000000000000000000000000000000 * 2 ^ 240 +
                  0x000000000000000000000000000000000000000000000000000000000000) *
                2 ^ 720 +
              (0x000000000000000000000000000000000000000000000000000000000000 * 2 ^ 480 +
                (0x000000000000000000000000000000000000000000000000000000000000 * 2 ^ 240 +
                  0x000000000000000000000000000000000000000000000000000000000000))) *
            2 ^ 1200 +
          ((0x000000000000000000000000000000000000000000000000000000000000 * 2 ^ 240 +
                0x000000000000000000000000000000000000000000000000000000000000) *
              2 ^ 720 +
            (0x000000000000000000000000000000000000000000000000000000000000 * 2 ^ 480 +
              (0x000000000000000000000000000000000000000000000000000000000000 * 2 ^ 240 +
                0x000000000000000000000000000000000000000000000000000000000000)))) *
        2 ^ 2400 +
      (((0x000000000000000000000000000000000000000000000000000000000000 * 2 ^ 240 +
                0x000000000000000000000000000000000000000000000000000000000000) *
              2 ^ 720 +
            (0x000000000000000000000000000000000000000000000000000000000000 * 2 ^ 480 +
              (0x000000000000000000000000000000000000000000000000000000000000 * 2 ^ 240 +
                0x000000000000000000000000000000000000000000000000000000000000))) *
          2 ^ 1200 +
        ((0x000000000000000000000000000000000000000000000000000000000000 * 2 ^ 240 +
              0x000000000000000001660f51fffffffffffffffffece5c4f000000000000) *
            2 ^ 720 +
          (0x0000037f4fe400000000000000000689680afffffffffffffffffe7f937f * 2 ^ 480 +
            (0xffffffffffffffffea56df2effffffffffffffffde247398ffffffffffff * 2 ^ 240 +
              0xfffffb3cfe7500000000000000005c6cb0560000000000000001030637ae))))))

/-- The 210 mirrored heights of mid row 51 evaluated at 2^96.
Each entry combines 10 consecutive original heights. -/
private def midRow51Packed : ℤ :=
  (midRow51Part0 * 2 ^ 0 + midRow51Part1 * 2 ^ 9600 + midRow51Part2 * 2 ^ 19200)

/-- Row 51 of the mid comparisons, with stride 10, energy, drop bound
and the outward integer bound on the scaled gamma correction. -/
def midRow51 : ShortRow :=
  ⟨210, 10, midRow51Packed, 48181520730, 999653689737034306794960, 3071785011963358019864, 1,
    -3876788793564405257416260⟩

-- The finite sums and symmetry check visit up to 2100 entries.
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
-- Decode signed digits and check the grouped gamma contribution in the kernel.
/-- The energy, normalized knots and gamma estimate of mid row 51 follow
from checking the packed square, the height bound and the signed products. -/
theorem mid_row_51_valid : midRow51.Valid := by exact ShortRow.valid_of_check (by decide +kernel)

/-- Magnitude block 0 of the packed heights for mid row 52,
starting at bit 0 of the signed polynomial's absolute value. -/
private def midRow52Part0 : ℤ :=
  (((((0x000000000000000080be33fa000000000000000082a1abb8000000000000 * 2 ^ 240 +
                    0x000084d8c2100000000000000000876508cd00000000000000008a47c213) *
                  2 ^ 720 +
                (0x00000000000000008d8318bd00000000000000009118f0a2000000000000 * 2 ^ 480 +
                  (0x0000950bd00a0000000000000000995e0fce00000000000000009e126539 * 2 ^ 240 +
                    0x0000000000000000a32be0350000000000000000a8ae01b0000000000000))) *
              2 ^ 1200 +
            ((0x0000ae9bf9780000000000000000b4f9c6d20000000000000000bbcb5720 * 2 ^ 240 +
                  0x0000000000000000c31525de0000000000000000cadbf046000000000000) *
                2 ^ 720 +
              (0x0000d32480540000000000000000dbf434ff0000000000000000e550a1e2 * 2 ^ 480 +
                (0x0000000000000000ef40177b0000000000000000f9c880ae000000000000 * 2 ^ 240 +
                  0x000104f0e5ff000000000000000110c040f300000000000000011d3e420a)))) *
          2 ^ 2400 +
        (((0x00000000000000012a72de10000000000000000138669a73000000000000 * 2 ^ 240 +
                  0x000147220a38000000000000000156af2b3c00000000000000016717977f) *
                2 ^ 720 +
              (0x00000000000000017865d4aa00000000000000018aa4ff4d000000000000 * 2 ^ 480 +
                (0x00019de0d72c0000000000000001b22593160000000000000001c7804e85 * 2 ^ 240 +
                  0x0000000000000001ddfe9ded0000000000000001f5aeb9cf000000000000))) *
            2 ^ 1200 +
          ((0x00020ea02412000000000000000228e2afd7000000000000000244871c26 * 2 ^ 240 +
                0x0000000000000002619f0ba60000000000000002803d68b7000000000000) *
              2 ^ 720 +
            (0x0002a07562700000000000000002c25c246e0000000000000002e606ca04 * 2 ^ 480 +
              (0x00000000000000030b8c81e7000000000000000333052c40000000000000 * 2 ^ 240 +
                0x00035c8a5cf0000000000000000388362dc50000000000000003b624e7df))))) *
      2 ^ 4800 +
    ((((0x0000000000000003e673b93100000000000000041941dc83000000000000 * 2 ^ 240 +
                  0x00044eaf97c1000000000000000486df420f0000000000000004c1f48e28) *
                2 ^ 720 +
              (0x00000000000000050015acb40000000000000005416a3d21000000000000 * 2 ^ 480 +
                (0x0005861bfc9b0000000000000005ce56f07c00000000000000061a494a03 * 2 ^ 240 +
                  0x00000000000000066a23da5b0000000000000006bde632da000000000000))) *
            2 ^ 1200 +
          ((0x0007164ff037000000000000000772e6341c0000000000000007d3c4199e * 2 ^ 240 +
                0x00000000000000083a63da3e0000000000000008a8629ce6000000000000) *
              2 ^ 720 +
            (0x00091d487f1f000000000000000995059343000000000000000a08acfba0 * 2 ^ 480 +
              (0x000000000000000a70b09c98000000000000000ac649231a000000000000 * 2 ^ 240 +
                0x000b0515cd15000000000000000b2b89e644000000000000000b39e17397)))) *
        2 ^ 2400 +
      (((0x000000000000000b309011cf000000000000000b0fdea0b0000000000000 * 2 ^ 240 +
                0x000ad7f8c082000000000000000a893939ae000000000000000a245c0ff5) *
              2 ^ 720 +
            (0x0000000000000009aa2a9fdb00000000000000091ba36e6c000000000000 * 2 ^ 480 +
              (0x00087a3770390000000000000007c6e1f819000000000000000702c873fe * 2 ^ 240 +
                0x000000000000000631c9b260000000000000000552f64a7d000000000000))) *
          2 ^ 1200 +
        ((0x0004658f58130000000000000003676062f90000000000000002618dd681 * 2 ^ 240 +
              0x00000000000000016c77df260000000000000000a644da21000000000000) *
            2 ^ 720 +
          (0x000021fd0cc0ffffffffffffffffe4c12d7fffffffffffffffffe19b1250 * 2 ^ 480 +
            (0xfffffffffffffffff64370fe000000000000000005755801000000000000 * 2 ^ 240 +
              0x000005a7c78ffffffffffffffffffed44645000000000000000001767997))))))

/-- Magnitude block 1 of the packed heights for mid row 52,
starting at bit 9600 of the signed polynomial's absolute value. -/
private def midRow52Part1 : ℤ :=
  (((((0x0000000000000002618dd6810000000000000003676062f9000000000000 * 2 ^ 240 +
                    0x0004658f5813000000000000000552f64a7d000000000000000631c9b260) *
                  2 ^ 720 +
                (0x000000000000000702c873fe0000000000000007c6e1f819000000000000 * 2 ^ 480 +
                  (0x00087a37703900000000000000091ba36e6c0000000000000009aa2a9fdb * 2 ^ 240 +
                    0x000000000000000a245c0ff5000000000000000a893939ae000000000000))) *
              2 ^ 1200 +
            ((0x000ad7f8c082000000000000000b0fdea0b0000000000000000b309011cf * 2 ^ 240 +
                  0x000000000000000b39e17397000000000000000b2b89e644000000000000) *
                2 ^ 720 +
              (0x000b0515cd15000000000000000ac649231a000000000000000a70b09c98 * 2 ^ 480 +
                (0x000000000000000a08acfba0000000000000000995059343000000000000 * 2 ^ 240 +
                  0x00091d487f1f0000000000000008a8629ce600000000000000083a63da3e)))) *
          2 ^ 2400 +
        (((0x0000000000000007d3c4199e000000000000000772e6341c000000000000 * 2 ^ 240 +
                  0x0007164ff0370000000000000006bde632da00000000000000066a23da5b) *
                2 ^ 720 +
              (0x00000000000000061a494a030000000000000005ce56f07c000000000000 * 2 ^ 480 +
                (0x0005861bfc9b0000000000000005416a3d2100000000000000050015acb4 * 2 ^ 240 +
                  0x0000000000000004c1f48e28000000000000000486df420f000000000000))) *
            2 ^ 1200 +
          ((0x00044eaf97c100000000000000041941dc830000000000000003e673b931 * 2 ^ 240 +
                0x0000000000000003b624e7df000000000000000388362dc5000000000000) *
              2 ^ 720 +
            (0x00035c8a5cf0000000000000000333052c4000000000000000030b8c81e7 * 2 ^ 480 +
              (0x0000000000000002e606ca040000000000000002c25c246e000000000000 * 2 ^ 240 +
                0x0002a07562700000000000000002803d68b70000000000000002619f0ba6))))) *
      2 ^ 4800 +
    ((((0x000000000000000244871c26000000000000000228e2afd7000000000000 * 2 ^ 240 +
                  0x00020ea024120000000000000001f5aeb9cf0000000000000001ddfe9ded) *
                2 ^ 720 +
              (0x0000000000000001c7804e850000000000000001b2259316000000000000 * 2 ^ 480 +
                (0x00019de0d72c00000000000000018aa4ff4d00000000000000017865d4aa * 2 ^ 240 +
                  0x00000000000000016717977f000000000000000156af2b3c000000000000))) *
            2 ^ 1200 +
          ((0x000147220a38000000000000000138669a7300000000000000012a72de10 * 2 ^ 240 +
                0x00000000000000011d3e420a000000000000000110c040f3000000000000) *
              2 ^ 720 +
            (0x000104f0e5ff0000000000000000f9c880ae0000000000000000ef40177b * 2 ^ 480 +
              (0x0000000000000000e550a1e20000000000000000dbf434ff000000000000 * 2 ^ 240 +
                0x0000d32480540000000000000000cadbf0460000000000000000c31525de)))) *
        2 ^ 2400 +
      (((0x0000000000000000bbcb57200000000000000000b4f9c6d2000000000000 * 2 ^ 240 +
                0x0000ae9bf9780000000000000000a8ae01b00000000000000000a32be035) *
              2 ^ 720 +
            (0x00000000000000009e1265390000000000000000995e0fce000000000000 * 2 ^ 480 +
              (0x0000950bd00a00000000000000009118f0a200000000000000008d8318bd * 2 ^ 240 +
                0x00000000000000008a47c2130000000000000000876508cd000000000000))) *
          2 ^ 1200 +
        ((0x000084d8c210000000000000000082a1abb8000000000000000080be33fa * 2 ^ 240 +
              0x00000000000000007f2d456400000000000000007ded829c000000000000) *
            2 ^ 720 +
          (0x00007cfe681600000000000000007c5f6aa500000000000000007c100f0c * 2 ^ 480 +
            (0x00000000000000007c100f0c00000000000000007c5f6aa5000000000000 * 2 ^ 240 +
              0x00007cfe681600000000000000007ded829c00000000000000007f2d4564))))))

/-- Magnitude block 2 of the packed heights for mid row 52,
starting at bit 19200 of the signed polynomial's absolute value. -/
private def midRow52Part2 : ℤ :=
  (((((0x000000000000000000000000000000000000000000000000000000000000 * 2 ^ 240 +
                    0x000000000000000000000000000000000000000000000000000000000000) *
                  2 ^ 720 +
                (0x000000000000000000000000000000000000000000000000000000000000 * 2 ^ 480 +
                  (0x000000000000000000000000000000000000000000000000000000000000 * 2 ^ 240 +
                    0x000000000000000000000000000000000000000000000000000000000000))) *
              2 ^ 1200 +
            ((0x000000000000000000000000000000000000000000000000000000000000 * 2 ^ 240 +
                  0x000000000000000000000000000000000000000000000000000000000000) *
                2 ^ 720 +
              (0x000000000000000000000000000000000000000000000000000000000000 * 2 ^ 480 +
                (0x000000000000000000000000000000000000000000000000000000000000 * 2 ^ 240 +
                  0x000000000000000000000000000000000000000000000000000000000000)))) *
          2 ^ 2400 +
        (((0x000000000000000000000000000000000000000000000000000000000000 * 2 ^ 240 +
                  0x000000000000000000000000000000000000000000000000000000000000) *
                2 ^ 720 +
              (0x000000000000000000000000000000000000000000000000000000000000 * 2 ^ 480 +
                (0x000000000000000000000000000000000000000000000000000000000000 * 2 ^ 240 +
                  0x000000000000000000000000000000000000000000000000000000000000))) *
            2 ^ 1200 +
          ((0x000000000000000000000000000000000000000000000000000000000000 * 2 ^ 240 +
                0x000000000000000000000000000000000000000000000000000000000000) *
              2 ^ 720 +
            (0x000000000000000000000000000000000000000000000000000000000000 * 2 ^ 480 +
              (0x000000000000000000000000000000000000000000000000000000000000 * 2 ^ 240 +
                0x000000000000000000000000000000000000000000000000000000000000))))) *
      2 ^ 4800 +
    ((((0x000000000000000000000000000000000000000000000000000000000000 * 2 ^ 240 +
                  0x000000000000000000000000000000000000000000000000000000000000) *
                2 ^ 720 +
              (0x000000000000000000000000000000000000000000000000000000000000 * 2 ^ 480 +
                (0x000000000000000000000000000000000000000000000000000000000000 * 2 ^ 240 +
                  0x000000000000000000000000000000000000000000000000000000000000))) *
            2 ^ 1200 +
          ((0x000000000000000000000000000000000000000000000000000000000000 * 2 ^ 240 +
                0x000000000000000000000000000000000000000000000000000000000000) *
              2 ^ 720 +
            (0x000000000000000000000000000000000000000000000000000000000000 * 2 ^ 480 +
              (0x000000000000000000000000000000000000000000000000000000000000 * 2 ^ 240 +
                0x000000000000000000000000000000000000000000000000000000000000)))) *
        2 ^ 2400 +
      (((0x000000000000000000000000000000000000000000000000000000000000 * 2 ^ 240 +
                0x000000000000000000000000000000000000000000000000000000000000) *
              2 ^ 720 +
            (0x000000000000000000000000000000000000000000000000000000000000 * 2 ^ 480 +
              (0x000000000000000000000000000000000000000000000000000000000000 * 2 ^ 240 +
                0x000000000000000000000000000000000000000000000000000000000000))) *
          2 ^ 1200 +
        ((0x000000000000000000000000000000000000000000000000000000000000 * 2 ^ 240 +
              0x000000000000000001767996fffffffffffffffffed44645000000000000) *
            2 ^ 720 +
          (0x000005a7c790000000000000000005755800fffffffffffffffff64370fd * 2 ^ 480 +
            (0xffffffffffffffffe19b1250ffffffffffffffffe4c12d80000000000000 * 2 ^ 240 +
              0x000021fd0cc10000000000000000a644da2100000000000000016c77df26))))))

/-- The 210 mirrored heights of mid row 52 evaluated at 2^96.
Each entry combines 10 consecutive original heights. -/
private def midRow52Packed : ℤ :=
  (midRow52Part0 * 2 ^ 0 + midRow52Part1 * 2 ^ 9600 + midRow52Part2 * 2 ^ 19200)

/-- Row 52 of the mid comparisons, with stride 10, energy, drop bound
and the outward integer bound on the scaled gamma correction. -/
def midRow52 : ShortRow :=
  ⟨210, 10, midRow52Packed, 48215716759, 999653268250316280989540, 3072939061371870498110, 1,
    -3875648771230604901728563⟩

-- The finite sums and symmetry check visit up to 2100 entries.
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
-- Decode signed digits and check the grouped gamma contribution in the kernel.
/-- The energy, normalized knots and gamma estimate of mid row 52 follow
from checking the packed square, the height bound and the signed products. -/
theorem mid_row_52_valid : midRow52.Valid := by exact ShortRow.valid_of_check (by decide +kernel)

end PseudoPrime.PrimeTestBounds.MillerRabin
