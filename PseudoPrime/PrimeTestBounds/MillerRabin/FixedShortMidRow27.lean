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

/-- Magnitude block 0 of the packed heights for mid row 27,
starting at bit 0 of the signed polynomial's absolute value. -/
private def midRow27Part0 : ℤ :=
  (((((0x0000000000000003967f74af0000000000000003ad5a3025000000000000 * 2 ^ 240 +
                    0x0003c4d1af5e0000000000000003dcfc0f220000000000000003f5f00263) *
                  2 ^ 720 +
                (0x00000000000000040fc3c41500000000000000042a830213000000000000 * 2 ^ 480 +
                  (0x000446297b570000000000000004629ef1bd00000000000000047fb517a7 * 2 ^ 240 +
                    0x00000000000000049d26723e0000000000000004ba998688000000000000))) *
              2 ^ 1200 +
            ((0x0004d7aa164d0000000000000004f3ea8f7700000000000000050efb67e2 * 2 ^ 240 +
                  0x00000000000000052862040c00000000000000053faf4277000000000000) *
                2 ^ 720 +
              (0x0005547cbde4000000000000000566a0f9b1000000000000000575f66f37 * 2 ^ 480 +
                (0x0000000000000005825ce7f600000000000000058bbf5af7000000000000 * 2 ^ 240 +
                  0x00059219451a00000000000000059570ecd1000000000000000595e656a5)))) *
          2 ^ 2400 +
        (((0x0000000000000005935fadb700000000000000058ddb289f000000000000 * 2 ^ 240 +
                  0x00058569e68a00000000000000057a19721e00000000000000056c09202b) *
                2 ^ 720 +
              (0x00000000000000055b4a30d0000000000000000547e73da6000000000000 * 2 ^ 480 +
                (0x000531e831030000000000000005194d8d350000000000000004fe1ad272 * 2 ^ 240 +
                  0x0000000000000004e05096ad0000000000000004bfb35524000000000000))) *
            2 ^ 1200 +
          ((0x00049c66327b000000000000000476ca303c00000000000000044eef7591 * 2 ^ 240 +
                0x000000000000000424dadf2c0000000000000003f8bb4337000000000000) *
              2 ^ 720 +
            (0x0003cacc604300000000000000039b3128e0000000000000000369ee68dc * 2 ^ 480 +
              (0x000000000000000336f9eac80000000000000003021f03cd000000000000 * 2 ^ 240 +
                0x0002cb27a143000000000000000291ff397c000000000000000256bee02d))))) *
      2 ^ 4800 +
    ((((0x000000000000000219882e560000000000000001da95dfb6000000000000 * 2 ^ 240 +
                  0x00019a6c905300000000000000015a0058b100000000000000011aaaaaf0) *
                2 ^ 720 +
              (0x0000000000000000de045b410000000000000000a5ae3d3d000000000000 * 2 ^ 480 +
                (0x0000733f0eab0000000000000000482378170000000000000000256b5ab3 * 2 ^ 240 +
                  0x00000000000000000ba68f1dfffffffffffffffffaa74268ffffffffffff))) *
            2 ^ 1200 +
          ((0xfffff15883f5ffffffffffffffffee53994cffffffffffffffffefdcb039 * 2 ^ 240 +
                0xfffffffffffffffff41ace16fffffffffffffffff95b0491ffffffffffff) *
              2 ^ 720 +
            (0xfffffe321803000000000000000001b54df10000000000000000038c58ab * 2 ^ 480 +
              (0x000000000000000003d5636c000000000000000003022f49000000000000 * 2 ^ 240 +
                0x000001af013600000000000000000074f664ffffffffffffffffffba41d9)))) *
        2 ^ 2400 +
      (((0xffffffffffffffffff81aba9ffffffffffffffffff9c79b5ffffffffffff * 2 ^ 240 +
                0xffffffe6913d0000000000000000003ba6e10000000000000000006cd964) *
              2 ^ 720 +
            (0x000000000000000000648376000000000000000000310f7fffffffffffff * 2 ^ 480 +
              (0xfffffff2cc6dffffffffffffffffffc8258cffffffffffffffffffc8199c * 2 ^ 240 +
                0xfffffffffffffffffff3871000000000000000000026b2f6000000000000))) *
          2 ^ 1200 +
        ((0x0000003823aa00000000000000000021c965fffffffffffffffffffb80fd * 2 ^ 240 +
              0xffffffffffffffffffde74b1ffffffffffffffffffd8b174ffffffffffff) *
            2 ^ 720 +
          (0xffffffeb865f0000000000000000000bb29e0000000000000000001fc631 * 2 ^ 480 +
            (0x0000000000000000001c97fe000000000000000000082799ffffffffffff * 2 ^ 240 +
              0xffffffed32a8ffffffffffffffffffdb905e00000000000000000015ebf7))))))

/-- Magnitude block 1 of the packed heights for mid row 27,
starting at bit 9600 of the signed polynomial's absolute value. -/
private def midRow27Part1 : ℤ :=
  (((((0x0000000000000000779632ff00000000000000007864334c000000000000 * 2 ^ 240 +
                    0x000079455d3b00000000000000007a39f28e00000000000000007b420541) *
                  2 ^ 720 +
                (0x00000000000000007c5dcac300000000000000007d8d8f7c000000000000 * 2 ^ 480 +
                  (0x00007ed15c07000000000000000080296eb600000000000000008196058f * 2 ^ 240 +
                    0x000000000000000083174fc7000000000000000084ada537000000000000))) *
              2 ^ 1200 +
            ((0x000086592e550000000000000000881a23c2000000000000000089f0db08 * 2 ^ 240 +
                  0x00000000000000008bdda0bf00000000000000008de0d914000000000000) *
                2 ^ 720 +
              (0x00008ffabc850000000000000000922bad0300000000000000009473f804 * 2 ^ 480 +
                (0x000000000000000096d40bd20000000000000000994c3f4d000000000000 * 2 ^ 240 +
                  0x00009bdcf97900000000000000009e8694a90000000000000000a14995fe)))) *
          2 ^ 2400 +
        (((0x0000000000000000a42667030000000000000000a71d8bdc000000000000 * 2 ^ 240 +
                  0x0000aa2f63630000000000000000ad5c7a210000000000000000b0a546a8) *
                2 ^ 720 +
              (0x0000000000000000b40a5a050000000000000000b78c3b80000000000000 * 2 ^ 480 +
                (0x0000bb2b7d770000000000000000bee8a95d0000000000000000c2c457e0 * 2 ^ 240 +
                  0x0000000000000000c6bf43f00000000000000000cada067e000000000000))) *
            2 ^ 1200 +
          ((0x0000cf1541e00000000000000000d37188c30000000000000000d7efa5f9 * 2 ^ 240 +
                0x0000000000000000dc9048100000000000000000e1545305000000000000) *
              2 ^ 720 +
            (0x0000e63c4d6b0000000000000000eb4932880000000000000000f07baf36 * 2 ^ 480 +
              (0x0000000000000000f5d4b4e20000000000000000fb55179b000000000000 * 2 ^ 240 +
                0x000100fda14b000000000000000106cf50bb00000000000000010ccb05ea))))) *
      2 ^ 4800 +
    ((((0x000000000000000112f1b3e1000000000000000119446fde000000000000 * 2 ^ 240 +
                  0x00011fc42a5900000000000000012671f4fd00000000000000012d4ede69) *
                2 ^ 720 +
              (0x0000000000000001345becc800000000000000013b9a7556000000000000 * 2 ^ 480 +
                (0x0001430b5d7f00000000000000014aaffbcb000000000000000152897f63 * 2 ^ 240 +
                  0x00000000000000015a991f63000000000000000162e060c6000000000000))) *
            2 ^ 1200 +
          ((0x00016b605c680000000000000001741a6d3d00000000000000017d101837 * 2 ^ 240 +
                0x00000000000000018642ac1800000000000000018fb3c3dd000000000000) *
              2 ^ 720 +
            (0x00019964ca0e0000000000000001a3573c720000000000000001ad8cd8a2 * 2 ^ 480 +
              (0x0000000000000001b80729550000000000000001c2c7f356000000000000 * 2 ^ 240 +
                0x0001cdcbd4820000000000000001d91ccb610000000000000001e4be4ffc)))) *
        2 ^ 2400 +
      (((0x0000000000000001f0ab650f0000000000000001fce49c68000000000000 * 2 ^ 240 +
                0x0002096d90df000000000000000216495ce60000000000000002237a9856) *
              2 ^ 720 +
            (0x00000000000000023104dbc500000000000000023eec1f5b000000000000 * 2 ^ 480 +
              (0x00024d33970d00000000000000025bdcef5800000000000000026ae88a0a * 2 ^ 240 +
                0x00000000000000027a56296e00000000000000028a260e99000000000000))) *
          2 ^ 1200 +
        ((0x00029a58e20a0000000000000002aaf081db0000000000000002bbf137fe * 2 ^ 240 +
              0x0000000000000002cd6148ad0000000000000002df472834000000000000) *
            2 ^ 720 +
          (0x0002f1a88981000000000000000304896c9b000000000000000317eb7996 * 2 ^ 480 +
            (0x00000000000000032bcdfda10000000000000003402ebc17000000000000 * 2 ^ 240 +
              0x0003550acb4300000000000000036a604f0a000000000000000380300693))))))

/-- Magnitude block 2 of the packed heights for mid row 27,
starting at bit 19200 of the signed polynomial's absolute value. -/
private def midRow27Part2 : ℤ :=
  (((((0x0000000000000002237a9856000000000000000216495ce6000000000000 * 2 ^ 240 +
                    0x0002096d90df0000000000000001fce49c680000000000000001f0ab650f) *
                  2 ^ 720 +
                (0x0000000000000001e4be4ffc0000000000000001d91ccb61000000000000 * 2 ^ 480 +
                  (0x0001cdcbd4820000000000000001c2c7f3560000000000000001b8072955 * 2 ^ 240 +
                    0x0000000000000001ad8cd8a20000000000000001a3573c72000000000000))) *
              2 ^ 1200 +
            ((0x00019964ca0e00000000000000018fb3c3dd00000000000000018642ac18 * 2 ^ 240 +
                  0x00000000000000017d1018370000000000000001741a6d3d000000000000) *
                2 ^ 720 +
              (0x00016b605c68000000000000000162e060c600000000000000015a991f63 * 2 ^ 480 +
                (0x000000000000000152897f6300000000000000014aaffbcb000000000000 * 2 ^ 240 +
                  0x0001430b5d7f00000000000000013b9a75560000000000000001345becc8)))) *
          2 ^ 2400 +
        (((0x00000000000000012d4ede6900000000000000012671f4fd000000000000 * 2 ^ 240 +
                  0x00011fc42a59000000000000000119446fde000000000000000112f1b3e1) *
                2 ^ 720 +
              (0x00000000000000010ccb05ea000000000000000106cf50bb000000000000 * 2 ^ 480 +
                (0x000100fda14b0000000000000000fb55179b0000000000000000f5d4b4e2 * 2 ^ 240 +
                  0x0000000000000000f07baf360000000000000000eb493288000000000000))) *
            2 ^ 1200 +
          ((0x0000e63c4d6b0000000000000000e15453050000000000000000dc904810 * 2 ^ 240 +
                0x0000000000000000d7efa5f90000000000000000d37188c3000000000000) *
              2 ^ 720 +
            (0x0000cf1541e00000000000000000cada067e0000000000000000c6bf43f0 * 2 ^ 480 +
              (0x0000000000000000c2c457e00000000000000000bee8a95d000000000000 * 2 ^ 240 +
                0x0000bb2b7d770000000000000000b78c3b800000000000000000b40a5a05))))) *
      2 ^ 4800 +
    ((((0x0000000000000000b0a546a80000000000000000ad5c7a21000000000000 * 2 ^ 240 +
                  0x0000aa2f63630000000000000000a71d8bdc0000000000000000a4266703) *
                2 ^ 720 +
              (0x0000000000000000a14995fe00000000000000009e8694a9000000000000 * 2 ^ 480 +
                (0x00009bdcf9790000000000000000994c3f4d000000000000000096d40bd2 * 2 ^ 240 +
                  0x00000000000000009473f8040000000000000000922bad03000000000000))) *
            2 ^ 1200 +
          ((0x00008ffabc8500000000000000008de0d91400000000000000008bdda0bf * 2 ^ 240 +
                0x000000000000000089f0db080000000000000000881a23c2000000000000) *
              2 ^ 720 +
            (0x000086592e55000000000000000084ada537000000000000000083174fc7 * 2 ^ 480 +
              (0x00000000000000008196058f000000000000000080296eb6000000000000 * 2 ^ 240 +
                0x00007ed15c0700000000000000007d8d8f7c00000000000000007c5dcac3)))) *
        2 ^ 2400 +
      (((0x00000000000000007b42054100000000000000007a39f28e000000000000 * 2 ^ 240 +
                0x000079455d3b00000000000000007864334c0000000000000000779632ff) *
              2 ^ 720 +
            (0x000000000000000076db6e9b00000000000000007633a508000000000000 * 2 ^ 480 +
              (0x0000759eca720000000000000000751cccb8000000000000000074ad6bbc * 2 ^ 240 +
                0x00000000000000007450c5c300000000000000007406b6d8000000000000))) *
          2 ^ 1200 +
        ((0x000073cf2ef3000000000000000073aa351b00000000000000007397a987 * 2 ^ 240 +
              0x00000000000000007397a987000000000000000073aa351b000000000000) *
            2 ^ 720 +
          (0x000073cf2ef300000000000000007406b6d800000000000000007450c5c3 * 2 ^ 480 +
            (0x000000000000000074ad6bbc0000000000000000751cccb8000000000000 * 2 ^ 240 +
              0x0000759eca7200000000000000007633a508000000000000000076db6e9b))))))

/-- Magnitude block 3 of the packed heights for mid row 27,
starting at bit 28800 of the signed polynomial's absolute value. -/
private def midRow27Part3 : ℤ :=
  (((((0x0000000000000000006cd9640000000000000000003ba6e0ffffffffffff * 2 ^ 240 +
                    0xffffffe6913cffffffffffffffffff9c79b5ffffffffffffffffff81aba9) *
                  2 ^ 720 +
                (0xffffffffffffffffffba41da00000000000000000074f665000000000000 * 2 ^ 480 +
                  (0x000001af0136000000000000000003022f49000000000000000003d5636c * 2 ^ 240 +
                    0x0000000000000000038c58ab000000000000000001b54df0ffffffffffff))) *
              2 ^ 1200 +
            ((0xfffffe321802fffffffffffffffff95b0491fffffffffffffffff41ace16 * 2 ^ 240 +
                  0xffffffffffffffffefdcb039ffffffffffffffffee53994cffffffffffff) *
                2 ^ 720 +
              (0xfffff15883f5fffffffffffffffffaa7426900000000000000000ba68f1e * 2 ^ 480 +
                (0x0000000000000000256b5ab3000000000000000048237817000000000000 * 2 ^ 240 +
                  0x0000733f0eab0000000000000000a5ae3d3d0000000000000000de045b41)))) *
          2 ^ 2400 +
        (((0x00000000000000011aaaaaf000000000000000015a0058b1000000000000 * 2 ^ 240 +
                  0x00019a6c90530000000000000001da95dfb6000000000000000219882e56) *
                2 ^ 720 +
              (0x000000000000000256bee02d000000000000000291ff397c000000000000 * 2 ^ 480 +
                (0x0002cb27a1430000000000000003021f03cd000000000000000336f9eac8 * 2 ^ 240 +
                  0x000000000000000369ee68dc00000000000000039b3128e0000000000000))) *
            2 ^ 1200 +
          ((0x0003cacc60430000000000000003f8bb4337000000000000000424dadf2c * 2 ^ 240 +
                0x00000000000000044eef7591000000000000000476ca303c000000000000) *
              2 ^ 720 +
            (0x00049c66327b0000000000000004bfb355240000000000000004e05096ad * 2 ^ 480 +
              (0x0000000000000004fe1ad2720000000000000005194d8d35000000000000 * 2 ^ 240 +
                0x000531e83103000000000000000547e73da600000000000000055b4a30d0))))) *
      2 ^ 4800 +
    ((((0x00000000000000056c09202b00000000000000057a19721e000000000000 * 2 ^ 240 +
                  0x00058569e68a00000000000000058ddb289f0000000000000005935fadb7) *
                2 ^ 720 +
              (0x000000000000000595e656a500000000000000059570ecd1000000000000 * 2 ^ 480 +
                (0x00059219451a00000000000000058bbf5af70000000000000005825ce7f6 * 2 ^ 240 +
                  0x000000000000000575f66f37000000000000000566a0f9b1000000000000))) *
            2 ^ 1200 +
          ((0x0005547cbde400000000000000053faf427700000000000000052862040c * 2 ^ 240 +
                0x00000000000000050efb67e20000000000000004f3ea8f77000000000000) *
              2 ^ 720 +
            (0x0004d7aa164d0000000000000004ba99868800000000000000049d26723e * 2 ^ 480 +
              (0x00000000000000047fb517a70000000000000004629ef1bd000000000000 * 2 ^ 240 +
                0x000446297b5700000000000000042a83021300000000000000040fc3c415)))) *
        2 ^ 2400 +
      (((0x0000000000000003f5f002630000000000000003dcfc0f22000000000000 * 2 ^ 240 +
                0x0003c4d1af5e0000000000000003ad5a30250000000000000003967f74af) *
              2 ^ 720 +
            (0x00000000000000038030069300000000000000036a604f0a000000000000 * 2 ^ 480 +
              (0x0003550acb430000000000000003402ebc1700000000000000032bcdfda1 * 2 ^ 240 +
                0x000000000000000317eb7996000000000000000304896c9b000000000000))) *
          2 ^ 1200 +
        ((0x0002f1a889810000000000000002df4728340000000000000002cd6148ad * 2 ^ 240 +
              0x0000000000000002bbf137fe0000000000000002aaf081db000000000000) *
            2 ^ 720 +
          (0x00029a58e20a00000000000000028a260e9900000000000000027a56296e * 2 ^ 480 +
            (0x00000000000000026ae88a0a00000000000000025bdcef58000000000000 * 2 ^ 240 +
              0x00024d33970d00000000000000023eec1f5b00000000000000023104dbc5))))))

/-- Magnitude block 4 of the packed heights for mid row 27,
starting at bit 38400 of the signed polynomial's absolute value. -/
private def midRow27Part4 : ℤ :=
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
            (0x00000000000000000015ebf6ffffffffffffffffffdb905dffffffffffff * 2 ^ 480 +
              (0xffffffed32a900000000000000000008279a0000000000000000001c97fe * 2 ^ 240 +
                0x0000000000000000001fc6310000000000000000000bb29dffffffffffff))) *
          2 ^ 1200 +
        ((0xffffffeb865effffffffffffffffffd8b174ffffffffffffffffffde74b1 * 2 ^ 240 +
              0xfffffffffffffffffffb80fe00000000000000000021c966000000000000) *
            2 ^ 720 +
          (0x0000003823aa00000000000000000026b2f5fffffffffffffffffff3870f * 2 ^ 480 +
            (0xffffffffffffffffffc8199cffffffffffffffffffc8258cffffffffffff * 2 ^ 240 +
              0xfffffff2cc6e000000000000000000310f80000000000000000000648376))))))

/-- The 420 mirrored heights of mid row 27 evaluated at 2^96.
Each entry combines 5 consecutive original heights. -/
private def midRow27Packed : ℤ :=
  (midRow27Part0 * 2 ^ 0 + midRow27Part1 * 2 ^ 9600 + midRow27Part2 * 2 ^ 19200 +
    midRow27Part3 * 2 ^ 28800 +
    midRow27Part4 * 2 ^ 38400)

/-- Row 27 of the mid comparisons, with stride 5, energy, drop bound
and the outward integer bound on the scaled gamma correction. -/
def midRow27 : ShortRow :=
  ⟨420, 5, midRow27Packed, 23989737125, 249979468934945861647650, 755912113361067991214, 1,
    -980466013328237934287606⟩

-- The finite sums and symmetry check visit up to 2100 entries.
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
-- Decode signed digits and check the grouped gamma contribution in the kernel.
/-- The energy, normalized knots and gamma estimate of mid row 27 follow
from checking the packed square, the height bound and the signed products. -/
theorem mid_row_27_valid : midRow27.Valid := by exact ShortRow.valid_of_check (by decide +kernel)

/-- Magnitude block 0 of the packed heights for mid row 28,
starting at bit 0 of the signed polynomial's absolute value. -/
private def midRow28Part0 : ℤ :=
  (((((0xfffffffffffffffc7fd18adcfffffffffffffffc6983d354ffffffffffff * 2 ^ 240 +
                    0xfffc52a943dbfffffffffffffffc3b2f61edfffffffffffffffc22ff4293) *
                  2 ^ 720 +
                (0xfffffffffffffffc0a019021fffffffffffffffbf0233879ffffffffffff * 2 ^ 480 +
                  (0xfffbd55aa7effffffffffffffffbb9ad1b62fffffffffffffffb9d32a905 * 2 ^ 240 +
                    0xfffffffffffffffb8018f19bfffffffffffffffb62a39dfdffffffffffff))) *
              2 ^ 1200 +
            ((0xfffb4529cb50fffffffffffffffb2810cb9efffffffffffffffb0bc6f229 * 2 ^ 240 +
                  0xfffffffffffffffaf0be364cfffffffffffffffad7644843ffffffffffff) *
                2 ^ 720 +
              (0xfffac0178562fffffffffffffffaab2aca7ffffffffffffffffa9904df93 * 2 ^ 480 +
                (0xfffffffffffffffa89bb1c19fffffffffffffffa7d5cd9bcffffffffffff * 2 ^ 240 +
                  0xfffa73f84beafffffffffffffffa6d973eccfffffffffffffffa6a41bf34)))) *
          2 ^ 2400 +
        (((0xfffffffffffffffa69f62d79fffffffffffffffa6c7eb2e0ffffffffffff * 2 ^ 240 +
                  0xfffa71edf536fffffffffffffffa7a4878aefffffffffffffffa8580e6e2) *
                2 ^ 720 +
              (0xfffffffffffffffa9382cca8fffffffffffffffaa43a0b6cffffffffffff * 2 ^ 480 +
                (0xfffab7984625fffffffffffffffacd98482efffffffffffffffae63b3798 * 2 ^ 240 +
                  0xfffffffffffffffb01859cd6fffffffffffffffb1f75abefffffffffffff))) *
            2 ^ 1200 +
          ((0xfffb3ffb7217fffffffffffffffb6343ae25fffffffffffffffb8928e29b * 2 ^ 240 +
                0xfffffffffffffffbb139e766fffffffffffffffbdb3f1d74ffffffffffff) *
              2 ^ 720 +
            (0xfffc0730e489fffffffffffffffc34fb5e5cfffffffffffffffc6488f611 * 2 ^ 480 +
              (0xfffffffffffffffc95ce6f94fffffffffffffffcc8d29f53ffffffffffff * 2 ^ 240 +
                0xfffcfdb485f0fffffffffffffffd34ad1d9bfffffffffffffffd6df631a5))))) *
      2 ^ 4800 +
    ((((0xfffffffffffffffda9910874fffffffffffffffde73b4ab6ffffffffffff * 2 ^ 240 +
                  0xfffe26859723fffffffffffffffe66cdf2befffffffffffffffea72f0fb7) *
                2 ^ 720 +
              (0xfffffffffffffffee664a31dffffffffffffffff22dd47c9ffffffffffff * 2 ^ 480 +
                (0xffff5aef7c6fffffffffffffffff8d0531d0ffffffffffffffffb7bdb0a1 * 2 ^ 240 +
                  0xffffffffffffffffda222342fffffffffffffffff3ce763e000000000000))) *
            2 ^ 1200 +
          ((0x000004f731ac00000000000000000e77c858000000000000000011b34c0d * 2 ^ 240 +
                0x0000000000000000105c248400000000000000000c3bc943000000000000) *
              2 ^ 720 +
            (0x00000708087c0000000000000000022822d3fffffffffffffffffe87687e * 2 ^ 480 +
              (0xfffffffffffffffffc8778fafffffffffffffffffc103226ffffffffffff * 2 ^ 240 +
                0xfffffcbd7929fffffffffffffffffdfd9e60ffffffffffffffffff478b1a)))) *
        2 ^ 2400 +
      (((0x000000000000000000373493000000000000000000a4a3b0000000000000 * 2 ^ 240 +
                0x00000098bc2c00000000000000000041cf12ffffffffffffffffffd855bf) *
              2 ^ 720 +
            (0xffffffffffffffffff8e1828ffffffffffffffffff7e6812ffffffffffff * 2 ^ 480 +
              (0xffffffa655edffffffffffffffffffe77c1b00000000000000000020b1d9 * 2 ^ 240 +
                0x0000000000000000003de6cd00000000000000000036ad90000000000000))) *
          2 ^ 1200 +
        ((0x000000115dfaffffffffffffffffffe7f3bcffffffffffffffffffd48a29 * 2 ^ 240 +
              0xffffffffffffffffffd9e8d7fffffffffffffffffff0c021000000000000) *
            2 ^ 720 +
          (0x0000000d947c0000000000000000001b3ee0000000000000000000150054 * 2 ^ 480 +
            (0x00000000000000000004d153fffffffffffffffffff20cbaffffffffffff * 2 ^ 240 +
              0xffffffee80e200000000000000000000f50700000000000000000005e66d))))))

/-- Magnitude block 1 of the packed heights for mid row 28,
starting at bit 9600 of the signed polynomial's absolute value. -/
private def midRow28Part1 : ℤ :=
  (((((0xffffffffffffffff8b5d4d6effffffffffffffff8a945b01ffffffffffff * 2 ^ 240 +
                    0xffff89b8a86affffffffffffffff88c9f472ffffffffffffffff87c848a5) *
                  2 ^ 720 +
                (0xffffffffffffffff86b36615ffffffffffffffff858af65bffffffffffff * 2 ^ 480 +
                  (0xffff844f0f74ffffffffffffffff82ff5d72ffffffffffffffff819b92bd * 2 ^ 240 +
                    0xffffffffffffffff80239287ffffffffffffffff7e972566ffffffffffff))) *
              2 ^ 1200 +
            ((0xffff7cf612d8ffffffffffffffff7b3ff990ffffffffffffffff797495a2 * 2 ^ 240 +
                  0xffffffffffffffff7793c237ffffffffffffffff759d12ebffffffffffff) *
                2 ^ 720 +
              (0xffff7390432affffffffffffffff716ce16effffffffffffffff6f32c82a * 2 ^ 480 +
                (0xffffffffffffffff6ce183e5ffffffffffffffff6a78a7dbffffffffffff * 2 ^ 240 +
                  0xffff67f7db19ffffffffffffffff655ed263ffffffffffffffff62ad065c)))) *
          2 ^ 2400 +
        (((0xffffffffffffffff5fe20189ffffffffffffffff5cfd56b1ffffffffffff * 2 ^ 240 +
                  0xffff59feae44ffffffffffffffff56e56917ffffffffffffffff53b108fa) *
                2 ^ 720 +
              (0xffffffffffffffff50611f27ffffffffffffffff4cf5319bffffffffffff * 2 ^ 480 +
                (0xffff496c903effffffffffffffff45c6a82effffffffffffffff42030494 * 2 ^ 240 +
                  0xffffffffffffffff3e20fa15ffffffffffffffff3a1fe4ddffffffffffff))) *
            2 ^ 1200 +
          ((0xffff35ff1ebcffffffffffffffff31be192effffffffffffffff2d5c0394 * 2 ^ 240 +
                0xffffffffffffffff28d8433bffffffffffffffff2432024effffffffffff) *
              2 ^ 720 +
            (0xffff1f68bfe3ffffffffffffffff1a7b7133ffffffffffffffff15696209 * 2 ^ 480 +
              (0xffffffffffffffff1031cca1ffffffffffffffff0ad3dba7ffffffffffff * 2 ^ 240 +
                0xffff054ebf58fffffffffffffffeffa17081fffffffffffffffef9cb1f13))))) *
      2 ^ 4800 +
    ((((0xfffffffffffffffef3caf0c3fffffffffffffffeed9fbf29ffffffffffff * 2 ^ 240 +
                  0xfffee748a9c7fffffffffffffffee0c4acb4fffffffffffffffeda12be6a) *
                2 ^ 720 +
              (0xfffffffffffffffed331ce2efffffffffffffffecc2093e3ffffffffffff * 2 ^ 480 +
                (0xfffec4de4a27fffffffffffffffebd698673fffffffffffffffeb5c10dd4 * 2 ^ 240 +
                  0xfffffffffffffffeade3daa2fffffffffffffffea5d07bf8ffffffffffff))) *
            2 ^ 1200 +
          ((0xfffe9d85c839fffffffffffffffe95024982fffffffffffffffe8c44a6d2 * 2 ^ 240 +
                0xfffffffffffffffe834bb2a0fffffffffffffffe7a15c5e4ffffffffffff) *
              2 ^ 720 +
            (0xfffe70a16ac1fffffffffffffffe66ed32c5fffffffffffffffe5cf784c3 * 2 ^ 480 +
              (0xfffffffffffffffe52beca6efffffffffffffffe48415430ffffffffffff * 2 ^ 240 +
                0xfffe3d7d8b12fffffffffffffffe3271baf1fffffffffffffffe2720d935)))) *
        2 ^ 2400 +
      (((0xfffffffffffffffe1b7e672bfffffffffffffffe0f88a645ffffffffffff * 2 ^ 240 +
                0xfffe0346122bfffffffffffffffdf6b7236dfffffffffffffffde9d8948a) *
              2 ^ 720 +
            (0xfffffffffffffffddca5a6c9fffffffffffffffdcf19ad76ffffffffffff * 2 ^ 480 +
              (0xfffdc130ee47fffffffffffffffdb2e8d1f1fffffffffffffffda43f8fb9 * 2 ^ 240 +
                0xfffffffffffffffd95348ef1fffffffffffffffd85c77bacffffffffffff))) *
          2 ^ 1200 +
        ((0xfffd75f81e54fffffffffffffffd65c590e1fffffffffffffffd552ceb60 * 2 ^ 240 +
              0xfffffffffffffffd4429b71afffffffffffffffd32b65ce2ffffffffffff) *
            2 ^ 720 +
          (0xfffd20cc9350fffffffffffffffd0e66b641fffffffffffffffcfb810968 * 2 ^ 480 +
            (0xfffffffffffffffce81a5062fffffffffffffffcd4339c92ffffffffffff * 2 ^ 240 +
              0xfffcbfd02942fffffffffffffffcaaf364dcfffffffffffffffc959f1848))))))

/-- Magnitude block 2 of the packed heights for mid row 28,
starting at bit 19200 of the signed polynomial's absolute value. -/
private def midRow28Part2 : ℤ :=
  (((((0xfffffffffffffffde9d8948afffffffffffffffdf6b7236dffffffffffff * 2 ^ 240 +
                    0xfffe0346122bfffffffffffffffe0f88a645fffffffffffffffe1b7e672b) *
                  2 ^ 720 +
                (0xfffffffffffffffe2720d935fffffffffffffffe3271baf1ffffffffffff * 2 ^ 480 +
                  (0xfffe3d7d8b12fffffffffffffffe48415430fffffffffffffffe52beca6e * 2 ^ 240 +
                    0xfffffffffffffffe5cf784c3fffffffffffffffe66ed32c5ffffffffffff))) *
              2 ^ 1200 +
            ((0xfffe70a16ac1fffffffffffffffe7a15c5e4fffffffffffffffe834bb2a0 * 2 ^ 240 +
                  0xfffffffffffffffe8c44a6d2fffffffffffffffe95024982ffffffffffff) *
                2 ^ 720 +
              (0xfffe9d85c839fffffffffffffffea5d07bf8fffffffffffffffeade3daa2 * 2 ^ 480 +
                (0xfffffffffffffffeb5c10dd4fffffffffffffffebd698673ffffffffffff * 2 ^ 240 +
                  0xfffec4de4a27fffffffffffffffecc2093e3fffffffffffffffed331ce2e)))) *
          2 ^ 2400 +
        (((0xfffffffffffffffeda12be6afffffffffffffffee0c4acb4ffffffffffff * 2 ^ 240 +
                  0xfffee748a9c7fffffffffffffffeed9fbf29fffffffffffffffef3caf0c3) *
                2 ^ 720 +
              (0xfffffffffffffffef9cb1f13fffffffffffffffeffa17081ffffffffffff * 2 ^ 480 +
                (0xffff054ebf58ffffffffffffffff0ad3dba7ffffffffffffffff1031cca1 * 2 ^ 240 +
                  0xffffffffffffffff15696209ffffffffffffffff1a7b7133ffffffffffff))) *
            2 ^ 1200 +
          ((0xffff1f68bfe3ffffffffffffffff2432024effffffffffffffff28d8433b * 2 ^ 240 +
                0xffffffffffffffff2d5c0394ffffffffffffffff31be192effffffffffff) *
              2 ^ 720 +
            (0xffff35ff1ebcffffffffffffffff3a1fe4ddffffffffffffffff3e20fa15 * 2 ^ 480 +
              (0xffffffffffffffff42030494ffffffffffffffff45c6a82effffffffffff * 2 ^ 240 +
                0xffff496c903effffffffffffffff4cf5319bffffffffffffffff50611f27))))) *
      2 ^ 4800 +
    ((((0xffffffffffffffff53b108faffffffffffffffff56e56917ffffffffffff * 2 ^ 240 +
                  0xffff59feae44ffffffffffffffff5cfd56b1ffffffffffffffff5fe20189) *
                2 ^ 720 +
              (0xffffffffffffffff62ad065cffffffffffffffff655ed263ffffffffffff * 2 ^ 480 +
                (0xffff67f7db19ffffffffffffffff6a78a7dbffffffffffffffff6ce183e5 * 2 ^ 240 +
                  0xffffffffffffffff6f32c82affffffffffffffff716ce16effffffffffff))) *
            2 ^ 1200 +
          ((0xffff7390432affffffffffffffff759d12ebffffffffffffffff7793c237 * 2 ^ 240 +
                0xffffffffffffffff797495a2ffffffffffffffff7b3ff990ffffffffffff) *
              2 ^ 720 +
            (0xffff7cf612d8ffffffffffffffff7e972566ffffffffffffffff80239287 * 2 ^ 480 +
              (0xffffffffffffffff819b92bdffffffffffffffff82ff5d72ffffffffffff * 2 ^ 240 +
                0xffff844f0f74ffffffffffffffff858af65bffffffffffffffff86b36615)))) *
        2 ^ 2400 +
      (((0xffffffffffffffff87c848a5ffffffffffffffff88c9f472ffffffffffff * 2 ^ 240 +
                0xffff89b8a86affffffffffffffff8a945b01ffffffffffffffff8b5d4d6e) *
              2 ^ 720 +
            (0xffffffffffffffff8c1379a5ffffffffffffffff8cb73fc5ffffffffffff * 2 ^ 480 +
              (0xffff8d488e00ffffffffffffffff8dc7607effffffffffffffff8e3403ef * 2 ^ 240 +
                0xffffffffffffffff8e8e6ec6ffffffffffffffff8ed6b740ffffffffffff))) *
          2 ^ 1200 +
        ((0xffff8f0ce3e6ffffffffffffffff8f30f210ffffffffffffffff8f430904 * 2 ^ 240 +
              0xffffffffffffffff8f430904ffffffffffffffff8f30f210ffffffffffff) *
            2 ^ 720 +
          (0xffff8f0ce3e6ffffffffffffffff8ed6b740ffffffffffffffff8e8e6ec6 * 2 ^ 480 +
            (0xffffffffffffffff8e3403efffffffffffffffff8dc7607effffffffffff * 2 ^ 240 +
              0xffff8d488e00ffffffffffffffff8cb73fc5ffffffffffffffff8c1379a5))))))

/-- Magnitude block 3 of the packed heights for mid row 28,
starting at bit 28800 of the signed polynomial's absolute value. -/
private def midRow28Part3 : ℤ :=
  (((((0xffffffffffffffffffd855c000000000000000000041cf13000000000000 * 2 ^ 240 +
                    0x00000098bc2c000000000000000000a4a3b0000000000000000000373492) *
                  2 ^ 720 +
                (0xffffffffffffffffff478b19fffffffffffffffffdfd9e60ffffffffffff * 2 ^ 480 +
                  (0xfffffcbd7929fffffffffffffffffc103226fffffffffffffffffc8778fa * 2 ^ 240 +
                    0xfffffffffffffffffe87687f0000000000000000022822d4000000000000))) *
              2 ^ 1200 +
            ((0x00000708087c00000000000000000c3bc9430000000000000000105c2484 * 2 ^ 240 +
                  0x000000000000000011b34c0d00000000000000000e77c858000000000000) *
                2 ^ 720 +
              (0x000004f731abfffffffffffffffff3ce763dffffffffffffffffda222342 * 2 ^ 480 +
                (0xffffffffffffffffb7bdb0a1ffffffffffffffff8d0531d0ffffffffffff * 2 ^ 240 +
                  0xffff5aef7c6fffffffffffffffff22dd47c9fffffffffffffffee664a31d)))) *
          2 ^ 2400 +
        (((0xfffffffffffffffea72f0fb7fffffffffffffffe66cdf2beffffffffffff * 2 ^ 240 +
                  0xfffe26859723fffffffffffffffde73b4ab6fffffffffffffffda9910874) *
                2 ^ 720 +
              (0xfffffffffffffffd6df631a5fffffffffffffffd34ad1d9bffffffffffff * 2 ^ 480 +
                (0xfffcfdb485f0fffffffffffffffcc8d29f53fffffffffffffffc95ce6f94 * 2 ^ 240 +
                  0xfffffffffffffffc6488f611fffffffffffffffc34fb5e5cffffffffffff))) *
            2 ^ 1200 +
          ((0xfffc0730e489fffffffffffffffbdb3f1d74fffffffffffffffbb139e766 * 2 ^ 240 +
                0xfffffffffffffffb8928e29bfffffffffffffffb6343ae25ffffffffffff) *
              2 ^ 720 +
            (0xfffb3ffb7217fffffffffffffffb1f75abeffffffffffffffffb01859cd6 * 2 ^ 480 +
              (0xfffffffffffffffae63b3798fffffffffffffffacd98482effffffffffff * 2 ^ 240 +
                0xfffab7984625fffffffffffffffaa43a0b6cfffffffffffffffa9382cca8))))) *
      2 ^ 4800 +
    ((((0xfffffffffffffffa8580e6e2fffffffffffffffa7a4878aeffffffffffff * 2 ^ 240 +
                  0xfffa71edf536fffffffffffffffa6c7eb2e0fffffffffffffffa69f62d79) *
                2 ^ 720 +
              (0xfffffffffffffffa6a41bf34fffffffffffffffa6d973eccffffffffffff * 2 ^ 480 +
                (0xfffa73f84beafffffffffffffffa7d5cd9bcfffffffffffffffa89bb1c19 * 2 ^ 240 +
                  0xfffffffffffffffa9904df93fffffffffffffffaab2aca7fffffffffffff))) *
            2 ^ 1200 +
          ((0xfffac0178562fffffffffffffffad7644843fffffffffffffffaf0be364c * 2 ^ 240 +
                0xfffffffffffffffb0bc6f229fffffffffffffffb2810cb9effffffffffff) *
              2 ^ 720 +
            (0xfffb4529cb50fffffffffffffffb62a39dfdfffffffffffffffb8018f19b * 2 ^ 480 +
              (0xfffffffffffffffb9d32a905fffffffffffffffbb9ad1b62ffffffffffff * 2 ^ 240 +
                0xfffbd55aa7effffffffffffffffbf0233879fffffffffffffffc0a019021)))) *
        2 ^ 2400 +
      (((0xfffffffffffffffc22ff4293fffffffffffffffc3b2f61edffffffffffff * 2 ^ 240 +
                0xfffc52a943dbfffffffffffffffc6983d354fffffffffffffffc7fd18adc) *
              2 ^ 720 +
            (0xfffffffffffffffc959f1848fffffffffffffffcaaf364dcffffffffffff * 2 ^ 480 +
              (0xfffcbfd02942fffffffffffffffcd4339c92fffffffffffffffce81a5062 * 2 ^ 240 +
                0xfffffffffffffffcfb810968fffffffffffffffd0e66b641ffffffffffff))) *
          2 ^ 1200 +
        ((0xfffd20cc9350fffffffffffffffd32b65ce2fffffffffffffffd4429b71a * 2 ^ 240 +
              0xfffffffffffffffd552ceb60fffffffffffffffd65c590e1ffffffffffff) *
            2 ^ 720 +
          (0xfffd75f81e54fffffffffffffffd85c77bacfffffffffffffffd95348ef1 * 2 ^ 480 +
            (0xfffffffffffffffda43f8fb9fffffffffffffffdb2e8d1f1ffffffffffff * 2 ^ 240 +
              0xfffdc130ee47fffffffffffffffdcf19ad76fffffffffffffffddca5a6c9))))))

/-- Magnitude block 4 of the packed heights for mid row 28,
starting at bit 38400 of the signed polynomial's absolute value. -/
private def midRow28Part4 : ℤ :=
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
            (0x00000000000000000005e66d00000000000000000000f506ffffffffffff * 2 ^ 480 +
              (0xffffffee80e1fffffffffffffffffff20cbb00000000000000000004d154 * 2 ^ 240 +
                0x0000000000000000001500540000000000000000001b3ee0000000000000))) *
          2 ^ 1200 +
        ((0x0000000d947bfffffffffffffffffff0c020ffffffffffffffffffd9e8d7 * 2 ^ 240 +
              0xffffffffffffffffffd48a29ffffffffffffffffffe7f3bd000000000000) *
            2 ^ 720 +
          (0x000000115dfb00000000000000000036ad900000000000000000003de6cd * 2 ^ 480 +
            (0x00000000000000000020b1d8ffffffffffffffffffe77c1affffffffffff * 2 ^ 240 +
              0xffffffa655edffffffffffffffffff7e6812ffffffffffffffffff8e1828))))))

/-- The 420 mirrored heights of mid row 28 evaluated at 2^96.
Each entry combines 5 consecutive original heights. -/
private def midRow28Packed : ℤ :=
  -(midRow28Part0 * 2 ^ 0 + midRow28Part1 * 2 ^ 9600 + midRow28Part2 * 2 ^ 19200 +
      midRow28Part3 * 2 ^ 28800 +
      midRow28Part4 * 2 ^ 38400)

/-- Row 28 of the mid comparisons, with stride 5, energy, drop bound
and the outward integer bound on the scaled gamma correction. -/
def midRow28 : ShortRow :=
  ⟨420, 5, midRow28Packed, 23992062598, 249979454772835109388460, 756639655889654393821, 1,
    -979850581624851988468505⟩

-- The finite sums and symmetry check visit up to 2100 entries.
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
-- Decode signed digits and check the grouped gamma contribution in the kernel.
/-- The energy, normalized knots and gamma estimate of mid row 28 follow
from checking the packed square, the height bound and the signed products. -/
theorem mid_row_28_valid : midRow28.Valid := by exact ShortRow.valid_of_check (by decide +kernel)

/-- Magnitude block 0 of the packed heights for mid row 29,
starting at bit 0 of the signed polynomial's absolute value. -/
private def midRow29Part0 : ℤ :=
  (((((0xfffffffffffffffc95b2644cfffffffffffffffc7fe4c5d5ffffffffffff * 2 ^ 240 +
                    0xfffc69975e7bfffffffffffffffc52bcf2e9fffffffffffffffc3b427ed2) *
                  2 ^ 720 +
                (0xfffffffffffffffc23110d58fffffffffffffffc0a114bacffffffffffff * 2 ^ 480 +
                  (0xfffbf03098edfffffffffffffffbd5658598fffffffffffffffbb9b4fd76 * 2 ^ 240 +
                    0xfffffffffffffffb9d36a5ecfffffffffffffffb8017a246ffffffffffff))) *
              2 ^ 1200 +
            ((0xfffb629bd5fbfffffffffffffffb451aa742fffffffffffffffb27f8cec7 * 2 ^ 240 +
                  0xfffffffffffffffb0ba43a0dfffffffffffffffaf08ef31affffffffffff) *
                2 ^ 720 +
              (0xfffad7286c01fffffffffffffffabfd4e767fffffffffffffffaaae1b94c * 2 ^ 480 +
                (0xfffffffffffffffa989085cafffffffffffffffa89360ce9ffffffffffff * 2 ^ 240 +
                  0xfffa7cd85b40fffffffffffffffa737ace76fffffffffffffffa6d223b35)))) *
          2 ^ 2400 +
        (((0xfffffffffffffffa69cdd53bfffffffffffffffa697e4349ffffffffffff * 2 ^ 240 +
                  0xfffa6c26ea9dfffffffffffffffa7197ad93fffffffffffffffa79e06830) *
                2 ^ 720 +
              (0xfffffffffffffffa850287cafffffffffffffffa92f25f5affffffffffff * 2 ^ 480 +
                (0xfffaa3a155aefffffffffffffffab7055594fffffffffffffffacd1342e0 * 2 ^ 240 +
                  0xfffffffffffffffae5c6365bfffffffffffffffb0121ecb0ffffffffffff))) *
            2 ^ 1200 +
          ((0xfffb1f25c4cafffffffffffffffb3fc75530fffffffffffffffb630008de * 2 ^ 240 +
                0xfffffffffffffffb88d80953fffffffffffffffbb106e79effffffffffff) *
              2 ^ 720 +
            (0xfffbdb305db0fffffffffffffffc0730faaefffffffffffffffc34fc9d3a * 2 ^ 480 +
              (0xfffffffffffffffc6481484ffffffffffffffffc95b93887ffffffffffff * 2 ^ 240 +
                0xfffcc8b6fe1dfffffffffffffffcfd9db834fffffffffffffffd34a3057b))))) *
      2 ^ 4800 +
    ((((0xfffffffffffffffd6e0408c1fffffffffffffffda9c82b50ffffffffffff * 2 ^ 240 +
                  0xfffde7a75386fffffffffffffffe27288a25fffffffffffffffe679fd6ad) *
                2 ^ 720 +
              (0xfffffffffffffffea81658c1fffffffffffffffee7473246ffffffffffff * 2 ^ 480 +
                (0xffff23a6908affffffffffffffff5b9071e0ffffffffffffffff8d6c3b77 * 2 ^ 240 +
                  0xffffffffffffffffb7eddc79ffffffffffffffffda28af31ffffffffffff))) *
            2 ^ 1200 +
          ((0xfffff3b2f7b2000000000000000004c59dfb00000000000000000e41a292 * 2 ^ 240 +
                0x000000000000000011851ff50000000000000000104446cb000000000000) *
              2 ^ 720 +
            (0x00000c45532a000000000000000007289f8d0000000000000000025164f9 * 2 ^ 480 +
              (0xfffffffffffffffffeb6de10fffffffffffffffffcab5356ffffffffffff * 2 ^ 240 +
                0xfffffc1ae2f5fffffffffffffffffcab2229fffffffffffffffffde3fe3d)))) *
        2 ^ 2400 +
      (((0xffffffffffffffffff27ddbc000000000000000000140cb8000000000000 * 2 ^ 240 +
                0x0000008d79fe0000000000000000009b80a5000000000000000000531166) *
              2 ^ 720 +
            (0xffffffffffffffffffed6c5dffffffffffffffffffaabdd1ffffffffffff * 2 ^ 480 +
              (0xffffff952daaffffffffffffffffffa90b8effffffffffffffffffdebf57 * 2 ^ 240 +
                0x00000000000000000015436e0000000000000000002892a2000000000000))) *
          2 ^ 1200 +
        ((0x0000002068d200000000000000000009c05cffffffffffffffffffeae196 * 2 ^ 240 +
              0xffffffffffffffffffdf503ffffffffffffffffffff016a4000000000000) *
            2 ^ 720 +
          (0x00000001c2ff00000000000000000010e3d00000000000000000001451a3 * 2 ^ 480 +
            (0x000000000000000000002bf3fffffffffffffffffff1d75cffffffffffff * 2 ^ 240 +
              0xffffffef4bc30000000000000000000ac7080000000000000000000165e7))))))

/-- Magnitude block 1 of the packed heights for mid row 29,
starting at bit 9600 of the signed polynomial's absolute value. -/
private def midRow29Part1 : ℤ :=
  (((((0xffffffffffffffff8e3e059affffffffffffffff8d79f848ffffffffffff * 2 ^ 240 +
                    0xffff8ca39f80ffffffffffffffff8bbac45effffffffffffffff8abf6606) *
                  2 ^ 720 +
                (0xffffffffffffffff89b14ff9ffffffffffffffff88902e38ffffffffffff * 2 ^ 480 +
                  (0xffff875c0357ffffffffffffffff861482a3ffffffffffffffff84b9705d * 2 ^ 240 +
                    0xffffffffffffffff834aa3b7ffffffffffffffff81c7ddacffffffffffff))) *
              2 ^ 1200 +
            ((0xffff8030f81cffffffffffffffff7e85a678ffffffffffffffff7cc5941e * 2 ^ 240 +
                  0xffffffffffffffff7af08661ffffffffffffffff79061702ffffffffffff) *
                2 ^ 720 +
              (0xffff770619a5ffffffffffffffff74f02ce0ffffffffffffffff72c40bbd * 2 ^ 480 +
                (0xffffffffffffffff70813fd8ffffffffffffffff6e2779f3ffffffffffff * 2 ^ 240 +
                  0xffff6bb65edbffffffffffffffff692da4f5ffffffffffffffff668ccbdd)))) *
          2 ^ 2400 +
        (((0xffffffffffffffff63d357eaffffffffffffffff6100d06affffffffffff * 2 ^ 240 +
                  0xffff5e14e1d9ffffffffffffffff5b0f050fffffffffffffffff57eec987) *
                2 ^ 720 +
              (0xffffffffffffffff54b3b661ffffffffffffffff515d4309ffffffffffff * 2 ^ 480 +
                (0xffff4deacd05ffffffffffffffff4a5bd36dffffffffffffffff46afdd88 * 2 ^ 240 +
                  0xffffffffffffffff42e63397ffffffffffffffff3efe3f4affffffffffff))) *
            2 ^ 1200 +
          ((0xffff3af76218ffffffffffffffff36d114ffffffffffffffffff328a8c99 * 2 ^ 240 +
                0xffffffffffffffff2e232d9dffffffffffffffff299a24ceffffffffffff) *
              2 ^ 720 +
            (0xffff24eef88fffffffffffffffff2020a7fcffffffffffffffff1b2e7f3f * 2 ^ 480 +
              (0xffffffffffffffff1617aa41ffffffffffffffff10db654dffffffffffff * 2 ^ 240 +
                0xffff0b78f675ffffffffffffffff05ef611effffffffffffffff003dcf7f))))) *
      2 ^ 4800 +
    ((((0xfffffffffffffffefa635e10fffffffffffffffef45ef118ffffffffffff * 2 ^ 240 +
                  0xfffeee2fb498fffffffffffffffee7d4ac02fffffffffffffffee14cd6ae) *
                2 ^ 720 +
              (0xfffffffffffffffeda972e00fffffffffffffffed3b261beffffffffffff * 2 ^ 480 +
                (0xfffecc9daaa1fffffffffffffffec557c7d9fffffffffffffffebddf8ec2 * 2 ^ 240 +
                  0xfffffffffffffffeb633dccffffffffffffffffeae5341adffffffffffff))) *
            2 ^ 1200 +
          ((0xfffea63ca301fffffffffffffffe9deeabfffffffffffffffffe956806f8 * 2 ^ 240 +
                0xfffffffffffffffe8ca77d92fffffffffffffffe83ab7887ffffffffffff) *
              2 ^ 720 +
            (0xfffe7a729d78fffffffffffffffe70fb799afffffffffffffffe67446bc2 * 2 ^ 480 +
              (0xfffffffffffffffe5d4bf906fffffffffffffffe53107ffbffffffffffff * 2 ^ 240 +
                0xfffe48906546fffffffffffffffe3dca0997fffffffffffffffe32bb9679)))) *
        2 ^ 2400 +
      (((0xfffffffffffffffe27635478fffffffffffffffe1bc4bbc9ffffffffffff * 2 ^ 240 +
                0xfffe0fd3534dfffffffffffffffe038d152bfffffffffffffffdf6f7b130) *
              2 ^ 720 +
            (0xfffffffffffffffdea124943fffffffffffffffddcd94122ffffffffffff * 2 ^ 480 +
              (0xfffdcf492cfbfffffffffffffffdc15ed41afffffffffffffffdb316b3be * 2 ^ 240 +
                0xfffffffffffffffda46e72e9fffffffffffffffd956473faffffffffffff))) *
          2 ^ 1200 +
        ((0xfffd85f7a22afffffffffffffffd76273a6efffffffffffffffd65f1f8cf * 2 ^ 240 +
              0xfffffffffffffffd5555c4e2fffffffffffffffd444f5a19ffffffffffff) *
            2 ^ 720 +
          (0xfffd32d96a3bfffffffffffffffd20ed70a2fffffffffffffffd0e8588d8 * 2 ^ 480 +
            (0xfffffffffffffffcfb9daf66fffffffffffffffce8345c45ffffffffffff * 2 ^ 240 +
              0xfffcd44b214cfffffffffffffffcbfe58869fffffffffffffffcab075521))))))

/-- Magnitude block 2 of the packed heights for mid row 29,
starting at bit 19200 of the signed polynomial's absolute value. -/
private def midRow29Part2 : ℤ :=
  (((((0xfffffffffffffffdf6f7b130fffffffffffffffe038d152bffffffffffff * 2 ^ 240 +
                    0xfffe0fd3534dfffffffffffffffe1bc4bbc9fffffffffffffffe27635478) *
                  2 ^ 720 +
                (0xfffffffffffffffe32bb9679fffffffffffffffe3dca0997ffffffffffff * 2 ^ 480 +
                  (0xfffe48906546fffffffffffffffe53107ffbfffffffffffffffe5d4bf906 * 2 ^ 240 +
                    0xfffffffffffffffe67446bc2fffffffffffffffe70fb799affffffffffff))) *
              2 ^ 1200 +
            ((0xfffe7a729d78fffffffffffffffe83ab7887fffffffffffffffe8ca77d92 * 2 ^ 240 +
                  0xfffffffffffffffe956806f8fffffffffffffffe9deeabffffffffffffff) *
                2 ^ 720 +
              (0xfffea63ca301fffffffffffffffeae5341adfffffffffffffffeb633dccf * 2 ^ 480 +
                (0xfffffffffffffffebddf8ec2fffffffffffffffec557c7d9ffffffffffff * 2 ^ 240 +
                  0xfffecc9daaa1fffffffffffffffed3b261befffffffffffffffeda972e00)))) *
          2 ^ 2400 +
        (((0xfffffffffffffffee14cd6aefffffffffffffffee7d4ac02ffffffffffff * 2 ^ 240 +
                  0xfffeee2fb498fffffffffffffffef45ef118fffffffffffffffefa635e10) *
                2 ^ 720 +
              (0xffffffffffffffff003dcf7fffffffffffffffff05ef611effffffffffff * 2 ^ 480 +
                (0xffff0b78f675ffffffffffffffff10db654dffffffffffffffff1617aa41 * 2 ^ 240 +
                  0xffffffffffffffff1b2e7f3fffffffffffffffff2020a7fcffffffffffff))) *
            2 ^ 1200 +
          ((0xffff24eef88fffffffffffffffff299a24ceffffffffffffffff2e232d9d * 2 ^ 240 +
                0xffffffffffffffff328a8c99ffffffffffffffff36d114ffffffffffffff) *
              2 ^ 720 +
            (0xffff3af76218ffffffffffffffff3efe3f4affffffffffffffff42e63397 * 2 ^ 480 +
              (0xffffffffffffffff46afdd88ffffffffffffffff4a5bd36dffffffffffff * 2 ^ 240 +
                0xffff4deacd05ffffffffffffffff515d4309ffffffffffffffff54b3b661))))) *
      2 ^ 4800 +
    ((((0xffffffffffffffff57eec987ffffffffffffffff5b0f050fffffffffffff * 2 ^ 240 +
                  0xffff5e14e1d9ffffffffffffffff6100d06affffffffffffffff63d357ea) *
                2 ^ 720 +
              (0xffffffffffffffff668ccbddffffffffffffffff692da4f5ffffffffffff * 2 ^ 480 +
                (0xffff6bb65edbffffffffffffffff6e2779f3ffffffffffffffff70813fd8 * 2 ^ 240 +
                  0xffffffffffffffff72c40bbdffffffffffffffff74f02ce0ffffffffffff))) *
            2 ^ 1200 +
          ((0xffff770619a5ffffffffffffffff79061702ffffffffffffffff7af08661 * 2 ^ 240 +
                0xffffffffffffffff7cc5941effffffffffffffff7e85a678ffffffffffff) *
              2 ^ 720 +
            (0xffff8030f81cffffffffffffffff81c7ddacffffffffffffffff834aa3b7 * 2 ^ 480 +
              (0xffffffffffffffff84b9705dffffffffffffffff861482a3ffffffffffff * 2 ^ 240 +
                0xffff875c0357ffffffffffffffff88902e38ffffffffffffffff89b14ff9)))) *
        2 ^ 2400 +
      (((0xffffffffffffffff8abf6606ffffffffffffffff8bbac45effffffffffff * 2 ^ 240 +
                0xffff8ca39f80ffffffffffffffff8d79f848ffffffffffffffff8e3e059a) *
              2 ^ 720 +
            (0xffffffffffffffff8eefc020ffffffffffffffff8f8f7d8fffffffffffff * 2 ^ 480 +
              (0xffff901d355affffffffffffffff9098f058ffffffffffffffff9102f136 * 2 ^ 240 +
                0xffffffffffffffff915b1e5dffffffffffffffff91a1954fffffffffffff))) *
          2 ^ 1200 +
        ((0xffff91d66f13ffffffffffffffff91f9abe2ffffffffffffffff920b5e39 * 2 ^ 240 +
              0xffffffffffffffff920b5e39ffffffffffffffff91f9abe2ffffffffffff) *
            2 ^ 720 +
          (0xffff91d66f13ffffffffffffffff91a1954fffffffffffffffff915b1e5d * 2 ^ 480 +
            (0xffffffffffffffff9102f136ffffffffffffffff9098f058ffffffffffff * 2 ^ 240 +
              0xffff901d355affffffffffffffff8f8f7d8fffffffffffffffff8eefc020))))))

/-- Magnitude block 3 of the packed heights for mid row 29,
starting at bit 28800 of the signed polynomial's absolute value. -/
private def midRow29Part3 : ℤ :=
  (((((0x0000000000000000005311670000000000000000009b80a5000000000000 * 2 ^ 240 +
                    0x0000008d79fe000000000000000000140cb7ffffffffffffffffff27ddbb) *
                  2 ^ 720 +
                (0xfffffffffffffffffde3fe3dfffffffffffffffffcab2229ffffffffffff * 2 ^ 480 +
                  (0xfffffc1ae2f5fffffffffffffffffcab5356fffffffffffffffffeb6de11 * 2 ^ 240 +
                    0x0000000000000000025164fa000000000000000007289f8d000000000000))) *
              2 ^ 1200 +
            ((0x00000c45532a0000000000000000104446cb000000000000000011851ff5 * 2 ^ 240 +
                  0x00000000000000000e41a292000000000000000004c59dfaffffffffffff) *
                2 ^ 720 +
              (0xfffff3b2f7b1ffffffffffffffffda28af31ffffffffffffffffb7eddc79 * 2 ^ 480 +
                (0xffffffffffffffff8d6c3b77ffffffffffffffff5b9071e0ffffffffffff * 2 ^ 240 +
                  0xffff23a6908afffffffffffffffee7473246fffffffffffffffea81658c1)))) *
          2 ^ 2400 +
        (((0xfffffffffffffffe679fd6adfffffffffffffffe27288a25ffffffffffff * 2 ^ 240 +
                  0xfffde7a75386fffffffffffffffda9c82b50fffffffffffffffd6e0408c1) *
                2 ^ 720 +
              (0xfffffffffffffffd34a3057bfffffffffffffffcfd9db834ffffffffffff * 2 ^ 480 +
                (0xfffcc8b6fe1dfffffffffffffffc95b93887fffffffffffffffc6481484f * 2 ^ 240 +
                  0xfffffffffffffffc34fc9d3afffffffffffffffc0730faaeffffffffffff))) *
            2 ^ 1200 +
          ((0xfffbdb305db0fffffffffffffffbb106e79efffffffffffffffb88d80953 * 2 ^ 240 +
                0xfffffffffffffffb630008defffffffffffffffb3fc75530ffffffffffff) *
              2 ^ 720 +
            (0xfffb1f25c4cafffffffffffffffb0121ecb0fffffffffffffffae5c6365b * 2 ^ 480 +
              (0xfffffffffffffffacd1342e0fffffffffffffffab7055594ffffffffffff * 2 ^ 240 +
                0xfffaa3a155aefffffffffffffffa92f25f5afffffffffffffffa850287ca))))) *
      2 ^ 4800 +
    ((((0xfffffffffffffffa79e06830fffffffffffffffa7197ad93ffffffffffff * 2 ^ 240 +
                  0xfffa6c26ea9dfffffffffffffffa697e4349fffffffffffffffa69cdd53b) *
                2 ^ 720 +
              (0xfffffffffffffffa6d223b35fffffffffffffffa737ace76ffffffffffff * 2 ^ 480 +
                (0xfffa7cd85b40fffffffffffffffa89360ce9fffffffffffffffa989085ca * 2 ^ 240 +
                  0xfffffffffffffffaaae1b94cfffffffffffffffabfd4e767ffffffffffff))) *
            2 ^ 1200 +
          ((0xfffad7286c01fffffffffffffffaf08ef31afffffffffffffffb0ba43a0d * 2 ^ 240 +
                0xfffffffffffffffb27f8cec7fffffffffffffffb451aa742ffffffffffff) *
              2 ^ 720 +
            (0xfffb629bd5fbfffffffffffffffb8017a246fffffffffffffffb9d36a5ec * 2 ^ 480 +
              (0xfffffffffffffffbb9b4fd76fffffffffffffffbd5658598ffffffffffff * 2 ^ 240 +
                0xfffbf03098edfffffffffffffffc0a114bacfffffffffffffffc23110d58)))) *
        2 ^ 2400 +
      (((0xfffffffffffffffc3b427ed2fffffffffffffffc52bcf2e9ffffffffffff * 2 ^ 240 +
                0xfffc69975e7bfffffffffffffffc7fe4c5d5fffffffffffffffc95b2644c) *
              2 ^ 720 +
            (0xfffffffffffffffcab075521fffffffffffffffcbfe58869ffffffffffff * 2 ^ 480 +
              (0xfffcd44b214cfffffffffffffffce8345c45fffffffffffffffcfb9daf66 * 2 ^ 240 +
                0xfffffffffffffffd0e8588d8fffffffffffffffd20ed70a2ffffffffffff))) *
          2 ^ 1200 +
        ((0xfffd32d96a3bfffffffffffffffd444f5a19fffffffffffffffd5555c4e2 * 2 ^ 240 +
              0xfffffffffffffffd65f1f8cffffffffffffffffd76273a6effffffffffff) *
            2 ^ 720 +
          (0xfffd85f7a22afffffffffffffffd956473fafffffffffffffffda46e72e9 * 2 ^ 480 +
            (0xfffffffffffffffdb316b3befffffffffffffffdc15ed41affffffffffff * 2 ^ 240 +
              0xfffdcf492cfbfffffffffffffffddcd94122fffffffffffffffdea124943))))))

/-- Magnitude block 4 of the packed heights for mid row 29,
starting at bit 38400 of the signed polynomial's absolute value. -/
private def midRow29Part4 : ℤ :=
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
            (0x0000000000000000000165e70000000000000000000ac707ffffffffffff * 2 ^ 480 +
              (0xffffffef4bc2fffffffffffffffffff1d75d000000000000000000002bf4 * 2 ^ 240 +
                0x0000000000000000001451a300000000000000000010e3d0000000000000))) *
          2 ^ 1200 +
        ((0x00000001c2fefffffffffffffffffff016a3ffffffffffffffffffdf503f * 2 ^ 240 +
              0xffffffffffffffffffeae19700000000000000000009c05d000000000000) *
            2 ^ 720 +
          (0x0000002068d20000000000000000002892a200000000000000000015436d * 2 ^ 480 +
            (0xffffffffffffffffffdebf56ffffffffffffffffffa90b8effffffffffff * 2 ^ 240 +
              0xffffff952daaffffffffffffffffffaabdd1ffffffffffffffffffed6c5e))))))

/-- The 420 mirrored heights of mid row 29 evaluated at 2^96.
Each entry combines 5 consecutive original heights. -/
private def midRow29Packed : ℤ :=
  -(midRow29Part0 * 2 ^ 0 + midRow29Part1 * 2 ^ 9600 + midRow29Part2 * 2 ^ 19200 +
      midRow29Part3 * 2 ^ 28800 +
      midRow29Part4 * 2 ^ 38400)

/-- Row 29 of the mid comparisons, with stride 5, energy, drop bound
and the outward integer bound on the scaled gamma correction. -/
def midRow29 : ShortRow :=
  ⟨420, 5, midRow29Packed, 23999921334, 249979433090260743124980, 757414424953180265319, 1,
    -979228164046317184669623⟩

-- The finite sums and symmetry check visit up to 2100 entries.
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
-- Decode signed digits and check the grouped gamma contribution in the kernel.
/-- The energy, normalized knots and gamma estimate of mid row 29 follow
from checking the packed square, the height bound and the signed products. -/
theorem mid_row_29_valid : midRow29.Valid := by exact ShortRow.valid_of_check (by decide +kernel)

/-- Magnitude block 0 of the packed heights for mid row 30,
starting at bit 0 of the signed polynomial's absolute value. -/
private def midRow30Part0 : ℤ :=
  (((((0x000000000000000354d2792800000000000000036a3acde0000000000000 * 2 ^ 240 +
                    0x0003801ef87e000000000000000396807dc60000000000000003ad6728da) *
                  2 ^ 720 +
                (0x0000000000000003c4e2923e0000000000000003dd08e186000000000000 * 2 ^ 480 +
                  (0x0003f5f3342600000000000000040fb8cd0100000000000000042a690717 * 2 ^ 240 +
                    0x00000000000000044604f61900000000000000046279d059000000000000))) *
              2 ^ 1200 +
            ((0x00047f9cd1da00000000000000049d2a2c270000000000000004bac82c04 * 2 ^ 240 +
                  0x0000000000000004d80c214f0000000000000004f481ae24000000000000) *
                2 ^ 720 +
              (0x00050fb257370000000000000005292d30160000000000000005408d28fb * 2 ^ 480 +
                (0x0000000000000005557e3a87000000000000000567bae749000000000000 * 2 ^ 240 +
                  0x000577088b11000000000000000583607fa400000000000000058cc44aac)))) *
          2 ^ 2400 +
        (((0x00000000000000059330a5b0000000000000000596a29ec7000000000000 * 2 ^ 240 +
                  0x0005971abb8a000000000000000594a2200300000000000000058f454d2d) *
                2 ^ 720 +
              (0x0000000000000005870126a000000000000000057bcccec5000000000000 * 2 ^ 480 +
                (0x00056db61e6300000000000000055cd488c30000000000000005494058d3 * 2 ^ 240 +
                  0x0000000000000005330cd4ca00000000000000051a43b513000000000000))) *
            2 ^ 1200 +
          ((0x0004fee852410000000000000004e0fb01d20000000000000004c07bd873 * 2 ^ 240 +
                0x00000000000000049d7c38be000000000000000477e4c6cc000000000000) *
              2 ^ 720 +
            (0x00044fc2f8ac00000000000000042578508b0000000000000003f93ccab9 * 2 ^ 480 +
              (0x0000000000000003cb1f72f400000000000000039b33cb6c000000000000 * 2 ^ 240 +
                0x00036990a3c500000000000000033641c8da0000000000000003013c12c4))))) *
      2 ^ 4800 +
    ((((0x0000000000000002ca5cf251000000000000000291654585000000000000 * 2 ^ 240 +
                  0x0002562ae154000000000000000218c377270000000000000001d992b6bf) *
                2 ^ 720 +
              (0x00000000000000019938e49a0000000000000001589f5618000000000000 * 2 ^ 480 +
                (0x0001190bb9d90000000000000000dc10748d0000000000000000a36c583b * 2 ^ 240 +
                  0x000000000000000070de590a000000000000000045e49f7b000000000000))) *
            2 ^ 1200 +
          ((0x00002387e05000000000000000000a39392cfffffffffffffffff9bb2d75 * 2 ^ 240 +
                0xfffffffffffffffff1229498ffffffffffffffffeee237e2ffffffffffff) *
              2 ^ 720 +
            (0xfffff10cab26fffffffffffffffff5a13dc8fffffffffffffffffad28549 * 2 ^ 480 +
              (0xffffffffffffffffff43e2c10000000000000000022b5640000000000000 * 2 ^ 240 +
                0x0000035f72880000000000000000033410620000000000000000023c7a46)))) *
        2 ^ 2400 +
      (((0x0000000000000000010e3f7a0000000000000000002141a5ffffffffffff * 2 ^ 240 +
                0xffffffade4c6ffffffffffffffffffaad65affffffffffffffffffe921f9) *
              2 ^ 720 +
            (0x0000000000000000002f0cbc000000000000000000507c6e000000000000 * 2 ^ 480 +
              (0x00000043683a0000000000000000001bb7d6fffffffffffffffffff5bd0d * 2 ^ 240 +
                0xffffffffffffffffffe63baafffffffffffffffffff0a283000000000000))) *
          2 ^ 1200 +
        ((0x00000008c2f00000000000000000001b0bab00000000000000000018630c * 2 ^ 240 +
              0x00000000000000000002bbd7ffffffffffffffffffecb538ffffffffffff) *
            2 ^ 720 +
          (0xffffffe6160efffffffffffffffffff39e480000000000000000000bcd4b * 2 ^ 480 +
            (0x0000000000000000001cb64a00000000000000000015ab82ffffffffffff * 2 ^ 240 +
              0xfffffff5bc55ffffffffffffffffffda40da00000000000000000011dba7))))))

/-- Magnitude block 1 of the packed heights for mid row 30,
starting at bit 9600 of the signed polynomial's absolute value. -/
private def midRow30Part1 : ℤ :=
  (((((0x00000000000000006ef9578700000000000000006fb8975b000000000000 * 2 ^ 240 +
                    0x00007089aebb0000000000000000716cb19100000000000000007261d7a7) *
                  2 ^ 720 +
                (0x0000000000000000736944d5000000000000000074832507000000000000 * 2 ^ 480 +
                  (0x000075afc505000000000000000076ef348b00000000000000007841a175 * 2 ^ 240 +
                    0x000000000000000079a75e2800000000000000007b209c22000000000000))) *
              2 ^ 1200 +
            ((0x00007cad805c00000000000000007e4e44cf000000000000000080032ee7 * 2 ^ 240 +
                  0x000000000000000081cc9cfd000000000000000083aad9e7000000000000) *
                2 ^ 720 +
              (0x0000859e368b000000000000000087a6fa40000000000000000089c56c15 * 2 ^ 480 +
                (0x00000000000000008bf9ecd100000000000000008e44d158000000000000 * 2 ^ 240 +
                  0x000090a65bcb0000000000000000931f0f42000000000000000095af50c5)))) *
          2 ^ 2400 +
        (((0x000000000000000098578e1400000000000000009b183177000000000000 * 2 ^ 240 +
                  0x00009df1b3710000000000000000a0e478de0000000000000000a3f0f4a0) *
                2 ^ 720 +
              (0x0000000000000000a717a5960000000000000000aa590ddb000000000000 * 2 ^ 480 +
                (0x0000adb5b7a80000000000000000b12e20380000000000000000b4c2e494 * 2 ^ 240 +
                  0x0000000000000000b874a8d90000000000000000bc440928000000000000))) *
            2 ^ 1200 +
          ((0x0000c03183670000000000000000c43db32d0000000000000000c8692ff6 * 2 ^ 240 +
                0x0000000000000000ccb4b9360000000000000000d1211457000000000000) *
              2 ^ 720 +
            (0x0000d5aee7230000000000000000da5edaae0000000000000000df31dacd * 2 ^ 480 +
              (0x0000000000000000e42897e50000000000000000e943ca57000000000000 * 2 ^ 240 +
                0x0000ee845f2b0000000000000000f3eb0e1e0000000000000000f978b01a))))) *
      2 ^ 4800 +
    ((((0x0000000000000000ff2e3c810000000000000001050ca305000000000000 * 2 ^ 240 +
                  0x00010b14d8c000000000000000011147d784000000000000000117a696e1) *
                2 ^ 720 +
              (0x00000000000000011e320dd9000000000000000124eb4fa9000000000000 * 2 ^ 480 +
                (0x00012bd369a0000000000000000132eb6a8c00000000000000013a347caf * 2 ^ 240 +
                  0x000000000000000141afe80c0000000000000001495edc3b000000000000))) *
            2 ^ 1200 +
          ((0x000151428b5e0000000000000001595c2b73000000000000000161ad054c * 2 ^ 240 +
                0x00000000000000016a368523000000000000000172f9ea94000000000000) *
              2 ^ 720 +
            (0x00017bf8a47b00000000000000018534245900000000000000018eade055 * 2 ^ 480 +
              (0x000000000000000198677f760000000000000001a2628634000000000000 * 2 ^ 240 +
                0x0001aca0868c0000000000000001b723184a0000000000000001c1ebdc6c)))) *
        2 ^ 2400 +
      (((0x0000000000000001ccfc92170000000000000001d85707c5000000000000 * 2 ^ 240 +
                0x0001e3fd13c20000000000000001eff475040000000000000001fc3fd8e5) *
              2 ^ 720 +
            (0x000000000000000208d80830000000000000000215bca683000000000000 * 2 ^ 480 +
              (0x000222f197010000000000000002307c94ea00000000000000023e636b62 * 2 ^ 240 +
                0x00000000000000024caae1c300000000000000025b55a4e5000000000000))) *
          2 ^ 1200 +
        ((0x00026a65007a000000000000000279d94c16000000000000000289b2733f * 2 ^ 240 +
              0x000000000000000299f08f570000000000000002aa947d3a000000000000) *
            2 ^ 720 +
          (0x0002bba06d880000000000000002cd182f8d0000000000000002df00ef48 * 2 ^ 480 +
            (0x0000000000000002f1609dea0000000000000003043d5039000000000000 * 2 ^ 240 +
              0x0003179c297800000000000000032b7ff1e700000000000000033fe850eb))))))

/-- Magnitude block 2 of the packed heights for mid row 30,
starting at bit 19200 of the signed polynomial's absolute value. -/
private def midRow30Part2 : ℤ :=
  (((((0x0000000000000001fc3fd8e50000000000000001eff47504000000000000 * 2 ^ 240 +
                    0x0001e3fd13c20000000000000001d85707c50000000000000001ccfc9217) *
                  2 ^ 720 +
                (0x0000000000000001c1ebdc6c0000000000000001b723184a000000000000 * 2 ^ 480 +
                  (0x0001aca0868c0000000000000001a2628634000000000000000198677f76 * 2 ^ 240 +
                    0x00000000000000018eade055000000000000000185342459000000000000))) *
              2 ^ 1200 +
            ((0x00017bf8a47b000000000000000172f9ea9400000000000000016a368523 * 2 ^ 240 +
                  0x000000000000000161ad054c0000000000000001595c2b73000000000000) *
                2 ^ 720 +
              (0x000151428b5e0000000000000001495edc3b000000000000000141afe80c * 2 ^ 480 +
                (0x00000000000000013a347caf000000000000000132eb6a8c000000000000 * 2 ^ 240 +
                  0x00012bd369a0000000000000000124eb4fa900000000000000011e320dd9)))) *
          2 ^ 2400 +
        (((0x000000000000000117a696e100000000000000011147d784000000000000 * 2 ^ 240 +
                  0x00010b14d8c00000000000000001050ca3050000000000000000ff2e3c81) *
                2 ^ 720 +
              (0x0000000000000000f978b01a0000000000000000f3eb0e1e000000000000 * 2 ^ 480 +
                (0x0000ee845f2b0000000000000000e943ca570000000000000000e42897e5 * 2 ^ 240 +
                  0x0000000000000000df31dacd0000000000000000da5edaae000000000000))) *
            2 ^ 1200 +
          ((0x0000d5aee7230000000000000000d12114570000000000000000ccb4b936 * 2 ^ 240 +
                0x0000000000000000c8692ff60000000000000000c43db32d000000000000) *
              2 ^ 720 +
            (0x0000c03183670000000000000000bc4409280000000000000000b874a8d9 * 2 ^ 480 +
              (0x0000000000000000b4c2e4940000000000000000b12e2038000000000000 * 2 ^ 240 +
                0x0000adb5b7a80000000000000000aa590ddb0000000000000000a717a596))))) *
      2 ^ 4800 +
    ((((0x0000000000000000a3f0f4a00000000000000000a0e478de000000000000 * 2 ^ 240 +
                  0x00009df1b37100000000000000009b183177000000000000000098578e14) *
                2 ^ 720 +
              (0x000000000000000095af50c50000000000000000931f0f42000000000000 * 2 ^ 480 +
                (0x000090a65bcb00000000000000008e44d15800000000000000008bf9ecd1 * 2 ^ 240 +
                  0x000000000000000089c56c15000000000000000087a6fa40000000000000))) *
            2 ^ 1200 +
          ((0x0000859e368b000000000000000083aad9e7000000000000000081cc9cfd * 2 ^ 240 +
                0x000000000000000080032ee700000000000000007e4e44cf000000000000) *
              2 ^ 720 +
            (0x00007cad805c00000000000000007b209c22000000000000000079a75e28 * 2 ^ 480 +
              (0x00000000000000007841a175000000000000000076ef348b000000000000 * 2 ^ 240 +
                0x000075afc5050000000000000000748325070000000000000000736944d5)))) *
        2 ^ 2400 +
      (((0x00000000000000007261d7a70000000000000000716cb191000000000000 * 2 ^ 240 +
                0x00007089aebb00000000000000006fb8975b00000000000000006ef95787) *
              2 ^ 720 +
            (0x00000000000000006e4be12f00000000000000006db02831000000000000 * 2 ^ 480 +
              (0x00006d25ff9000000000000000006cad56eb00000000000000006c460a76 * 2 ^ 240 +
                0x00000000000000006beffe0400000000000000006bab39bf000000000000))) *
          2 ^ 1200 +
        ((0x00006b77b34800000000000000006b5545cc00000000000000006b440eaa * 2 ^ 240 +
              0x00000000000000006b440eaa00000000000000006b5545cc000000000000) *
            2 ^ 720 +
          (0x00006b77b34800000000000000006bab39bf00000000000000006beffe04 * 2 ^ 480 +
            (0x00000000000000006c460a7600000000000000006cad56eb000000000000 * 2 ^ 240 +
              0x00006d25ff9000000000000000006db0283100000000000000006e4be12f))))))

/-- Magnitude block 3 of the packed heights for mid row 30,
starting at bit 28800 of the signed polynomial's absolute value. -/
private def midRow30Part3 : ℤ :=
  (((((0xffffffffffffffffffe921f8ffffffffffffffffffaad65affffffffffff * 2 ^ 240 +
                    0xffffffade4c70000000000000000002141a60000000000000000010e3f7a) *
                  2 ^ 720 +
                (0x0000000000000000023c7a46000000000000000003341062000000000000 * 2 ^ 480 +
                  (0x0000035f72880000000000000000022b563fffffffffffffffffff43e2c0 * 2 ^ 240 +
                    0xfffffffffffffffffad28549fffffffffffffffff5a13dc8ffffffffffff))) *
              2 ^ 1200 +
            ((0xfffff10cab26ffffffffffffffffeee237e2fffffffffffffffff1229498 * 2 ^ 240 +
                  0xfffffffffffffffff9bb2d7600000000000000000a39392d000000000000) *
                2 ^ 720 +
              (0x00002387e050000000000000000045e49f7b000000000000000070de590a * 2 ^ 480 +
                (0x0000000000000000a36c583b0000000000000000dc10748d000000000000 * 2 ^ 240 +
                  0x0001190bb9d90000000000000001589f561800000000000000019938e49a)))) *
          2 ^ 2400 +
        (((0x0000000000000001d992b6bf000000000000000218c37727000000000000 * 2 ^ 240 +
                  0x0002562ae1540000000000000002916545850000000000000002ca5cf251) *
                2 ^ 720 +
              (0x0000000000000003013c12c400000000000000033641c8da000000000000 * 2 ^ 480 +
                (0x00036990a3c500000000000000039b33cb6c0000000000000003cb1f72f4 * 2 ^ 240 +
                  0x0000000000000003f93ccab900000000000000042578508b000000000000))) *
            2 ^ 1200 +
          ((0x00044fc2f8ac000000000000000477e4c6cc00000000000000049d7c38be * 2 ^ 240 +
                0x0000000000000004c07bd8730000000000000004e0fb01d2000000000000) *
              2 ^ 720 +
            (0x0004fee8524100000000000000051a43b5130000000000000005330cd4ca * 2 ^ 480 +
              (0x0000000000000005494058d300000000000000055cd488c3000000000000 * 2 ^ 240 +
                0x00056db61e6300000000000000057bcccec50000000000000005870126a0))))) *
      2 ^ 4800 +
    ((((0x00000000000000058f454d2d000000000000000594a22003000000000000 * 2 ^ 240 +
                  0x0005971abb8a000000000000000596a29ec700000000000000059330a5b0) *
                2 ^ 720 +
              (0x00000000000000058cc44aac000000000000000583607fa4000000000000 * 2 ^ 480 +
                (0x000577088b11000000000000000567bae7490000000000000005557e3a87 * 2 ^ 240 +
                  0x0000000000000005408d28fb0000000000000005292d3016000000000000))) *
            2 ^ 1200 +
          ((0x00050fb257370000000000000004f481ae240000000000000004d80c214f * 2 ^ 240 +
                0x0000000000000004bac82c0400000000000000049d2a2c27000000000000) *
              2 ^ 720 +
            (0x00047f9cd1da00000000000000046279d05900000000000000044604f619 * 2 ^ 480 +
              (0x00000000000000042a69071700000000000000040fb8cd01000000000000 * 2 ^ 240 +
                0x0003f5f334260000000000000003dd08e1860000000000000003c4e2923e)))) *
        2 ^ 2400 +
      (((0x0000000000000003ad6728da000000000000000396807dc6000000000000 * 2 ^ 240 +
                0x0003801ef87e00000000000000036a3acde0000000000000000354d27928) *
              2 ^ 720 +
            (0x00000000000000033fe850eb00000000000000032b7ff1e7000000000000 * 2 ^ 480 +
              (0x0003179c29780000000000000003043d50390000000000000002f1609dea * 2 ^ 240 +
                0x0000000000000002df00ef480000000000000002cd182f8d000000000000))) *
          2 ^ 1200 +
        ((0x0002bba06d880000000000000002aa947d3a000000000000000299f08f57 * 2 ^ 240 +
              0x000000000000000289b2733f000000000000000279d94c16000000000000) *
            2 ^ 720 +
          (0x00026a65007a00000000000000025b55a4e500000000000000024caae1c3 * 2 ^ 480 +
            (0x00000000000000023e636b620000000000000002307c94ea000000000000 * 2 ^ 240 +
              0x000222f19701000000000000000215bca683000000000000000208d80830))))))

/-- Magnitude block 4 of the packed heights for mid row 30,
starting at bit 38400 of the signed polynomial's absolute value. -/
private def midRow30Part4 : ℤ :=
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
            (0x00000000000000000011dba6ffffffffffffffffffda40d9ffffffffffff * 2 ^ 480 +
              (0xfffffff5bc5600000000000000000015ab830000000000000000001cb64a * 2 ^ 240 +
                0x0000000000000000000bcd4afffffffffffffffffff39e47ffffffffffff))) *
          2 ^ 1200 +
        ((0xffffffe6160effffffffffffffffffecb53900000000000000000002bbd8 * 2 ^ 240 +
              0x00000000000000000018630c0000000000000000001b0bab000000000000) *
            2 ^ 720 +
          (0x00000008c2effffffffffffffffffff0a282ffffffffffffffffffe63baa * 2 ^ 480 +
            (0xfffffffffffffffffff5bd0e0000000000000000001bb7d7000000000000 * 2 ^ 240 +
              0x00000043683a000000000000000000507c6e0000000000000000002f0cbb))))))

/-- The 420 mirrored heights of mid row 30 evaluated at 2^96.
Each entry combines 5 consecutive original heights. -/
private def midRow30Packed : ℤ :=
  (midRow30Part0 * 2 ^ 0 + midRow30Part1 * 2 ^ 9600 + midRow30Part2 * 2 ^ 19200 +
    midRow30Part3 * 2 ^ 28800 +
    midRow30Part4 * 2 ^ 38400)

/-- Row 30 of the mid comparisons, with stride 5, energy, drop bound
and the outward integer bound on the scaled gamma correction. -/
def midRow30 : ShortRow :=
  ⟨420, 5, midRow30Packed, 24009948042, 249979376635341479118540, 758163016276430029621, 1,
    -978604650759754371950503⟩

-- The finite sums and symmetry check visit up to 2100 entries.
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
-- Decode signed digits and check the grouped gamma contribution in the kernel.
/-- The energy, normalized knots and gamma estimate of mid row 30 follow
from checking the packed square, the height bound and the signed products. -/
theorem mid_row_30_valid : midRow30.Valid := by exact ShortRow.valid_of_check (by decide +kernel)

/-- Magnitude block 0 of the packed heights for mid row 31,
starting at bit 0 of the signed polynomial's absolute value. -/
private def midRow31Part0 : ℤ :=
  (((((0x00000000000000033fe74995000000000000000354ccf98b000000000000 * 2 ^ 240 +
                    0x00036a2c5aa0000000000000000380055ee50000000000000003965ca39f) *
                  2 ^ 720 +
                (0x0000000000000003ad3d18fb0000000000000003c4b90632000000000000 * 2 ^ 480 +
                  (0x0003dce799f70000000000000003f5e0c86c00000000000000040fb910f6 * 2 ^ 240 +
                    0x00000000000000042a7c0b9100000000000000044626ef45000000000000))) *
              2 ^ 1200 +
            ((0x000462a41a1400000000000000047fc7175900000000000000049d4caf22 * 2 ^ 240 +
                  0x0000000000000004baddbf060000000000000004d8139608000000000000) *
                2 ^ 720 +
              (0x0004f47dd40200000000000000050fa8fdfd00000000000000052925f136 * 2 ^ 480 +
                (0x000000000000000540902071000000000000000555920c4e000000000000 * 2 ^ 240 +
                  0x000567e7c1830000000000000005776367cc000000000000000583e05c8c)))) *
          2 ^ 2400 +
        (((0x00000000000000058d46aa70000000000000000593a4f8ee000000000000 * 2 ^ 240 +
                  0x000597050dea0000000000000005976d8761000000000000000594e4550c) *
                2 ^ 720 +
              (0x00000000000000058f6c53f5000000000000000587180cd3000000000000 * 2 ^ 480 +
                (0x00057bfd13b600000000000000056e1240bb00000000000000055d5cf46d * 2 ^ 240 +
                  0x000000000000000549e9fbfe000000000000000533c6dd63000000000000))) *
            2 ^ 1200 +
          ((0x00051afd63580000000000000004ff92627c0000000000000004e1862926 * 2 ^ 240 +
                0x0000000000000004c0dba11e00000000000000049d9dafab000000000000) *
              2 ^ 720 +
            (0x000477ea097b00000000000000044fc900870000000000000004256774f4 * 2 ^ 480 +
              (0x0000000000000003f92285b30000000000000003cb286644000000000000 * 2 ^ 240 +
                0x00039b80feb700000000000000036a24a5d0000000000000000336ff0c17))))) *
      2 ^ 4800 +
    ((((0x000000000000000301eed92d0000000000000002cad01d8b000000000000 * 2 ^ 240 +
                  0x00029180c2ba000000000000000255df4ca2000000000000000218035f62) *
                2 ^ 720 +
              (0x0000000000000001d86058d0000000000000000197c60539000000000000 * 2 ^ 480 +
                (0x00015733de60000000000000000117eedf9a0000000000000000db7b3ef3 * 2 ^ 240 +
                  0x0000000000000000a37d2d810000000000000000719497ea000000000000))) *
            2 ^ 1200 +
          ((0x000047157dd8000000000000000024f4c4f000000000000000000b9c7d48 * 2 ^ 240 +
                0xfffffffffffffffffac91886fffffffffffffffff19fe5c7ffffffffffff) *
              2 ^ 720 +
            (0xffffeeb89d1bfffffffffffffffff04b4697fffffffffffffffff4770650 * 2 ^ 480 +
              (0xfffffffffffffffff9906abefffffffffffffffffe3fdce1000000000000 * 2 ^ 240 +
                0x0000019b08440000000000000000035b57b0000000000000000003a66bc0)))) *
        2 ^ 2400 +
      (((0x000000000000000002e36d700000000000000000019f3c4e000000000000 * 2 ^ 240 +
                0x0000007a61d2ffffffffffffffffffc037ceffffffffffffffffff7e4485) *
              2 ^ 720 +
            (0xffffffffffffffffffa0e2f7fffffffffffffffffffcd19e000000000000 * 2 ^ 480 +
              (0x000000453d4c00000000000000000060e62c00000000000000000054bb5a * 2 ^ 240 +
                0x00000000000000000025fae1fffffffffffffffffff2c681ffffffffffff))) *
          2 ^ 1200 +
        ((0xffffffde43eeffffffffffffffffffe2bb4efffffffffffffffffff6ff9c * 2 ^ 240 +
              0x000000000000000000131734000000000000000000173977000000000000) *
            2 ^ 720 +
          (0x0000000be090ffffffffffffffffffff9052fffffffffffffffffff19f02 * 2 ^ 480 +
            (0xfffffffffffffffffff87253000000000000000000030423000000000000 * 2 ^ 240 +
              0x0000000bdbeffffffffffffffffffffa717c000000000000000000004c8a))))))

/-- Magnitude block 1 of the packed heights for mid row 31,
starting at bit 9600 of the signed polynomial's absolute value. -/
private def midRow31Part1 : ℤ :=
  (((((0x00000000000000006c3e9bdc00000000000000006cf91d27000000000000 * 2 ^ 240 +
                    0x00006dc5036200000000000000006ea2794e00000000000000006f919e41) *
                  2 ^ 720 +
                (0x000000000000000070929db6000000000000000071a5aac9000000000000 * 2 ^ 480 +
                  (0x000072cae4ec0000000000000000740278110000000000000000754c986d * 2 ^ 240 +
                    0x000000000000000076a98166000000000000000078196d05000000000000))) *
              2 ^ 1200 +
            ((0x0000799c8c9500000000000000007b33207900000000000000007cdd645f * 2 ^ 240 +
                  0x00000000000000007e9ba3980000000000000000806e2a98000000000000) *
                2 ^ 720 +
              (0x000082553bc60000000000000000845132a4000000000000000086624811 * 2 ^ 480 +
                (0x00000000000000008888e3a400000000000000008ac55a4a000000000000 * 2 ^ 240 +
                  0x00008d17fefc00000000000000008f81350000000000000000009201668a)))) *
          2 ^ 2400 +
        (((0x00000000000000009498f36d000000000000000097484dd9000000000000 * 2 ^ 240 +
                  0x00009a0fd4f000000000000000009cf004ef00000000000000009fe951d8) *
                2 ^ 720 +
              (0x0000000000000000a2fc36b00000000000000000a6292ed8000000000000 * 2 ^ 480 +
                (0x0000a970be490000000000000000acd364630000000000000000b051ae9b * 2 ^ 240 +
                  0x0000000000000000b3ec376a0000000000000000b7a39087000000000000))) *
            2 ^ 1200 +
          ((0x0000bb784db20000000000000000bf6afc1a0000000000000000c37c4e13 * 2 ^ 240 +
                0x0000000000000000c7ace09e0000000000000000cbfd7866000000000000) *
              2 ^ 720 +
            (0x0000d06ea9910000000000000000d50132a70000000000000000d9b5d5d4 * 2 ^ 480 +
              (0x0000000000000000de8d4e070000000000000000e388600e000000000000 * 2 ^ 240 +
                0x0000e8a7def00000000000000000edec981d0000000000000000f3575e3f))))) *
      2 ^ 4800 +
    ((((0x0000000000000000f8e9106b0000000000000000fea29c30000000000000 * 2 ^ 240 +
                  0x00010484e4c700000000000000010a90e07d000000000000000110c782ff) *
                2 ^ 720 +
              (0x00000000000000011729c62300000000000000011db8c10a000000000000 * 2 ^ 480 +
                (0x00012475648800000000000000012b60d7110000000000000001327c2ffa * 2 ^ 240 +
                  0x000000000000000139c890a50000000000000001414735c3000000000000))) *
            2 ^ 1200 +
          ((0x000148f93acf000000000000000150dfdeb2000000000000000158fc6c99 * 2 ^ 240 +
                0x000000000000000161502de8000000000000000169dc7aaa000000000000) *
              2 ^ 720 +
            (0x000172a2ae9900000000000000017ba42a27000000000000000184e25f2c * 2 ^ 480 +
              (0x00000000000000018e5ed4760000000000000001981b0f34000000000000 * 2 ^ 240 +
                0x0001a21894f00000000000000001ac58ff9f0000000000000001b6ddefe3)))) *
        2 ^ 2400 +
      (((0x0000000000000001c1a918480000000000000001ccbc2fe7000000000000 * 2 ^ 240 +
                0x0001d8190b4e0000000000000001e3c16d240000000000000001efb73750) *
              2 ^ 720 +
            (0x0000000000000001fbfa523d000000000000000208922cd7000000000000 * 2 ^ 480 +
              (0x0002157ea9a5000000000000000222bdbf8000000000000000023051af64 * 2 ^ 240 +
                0x00000000000000023e3ea14000000000000000024c891a14000000000000))) *
          2 ^ 1200 +
        ((0x00025b348ba900000000000000026a42c0a5000000000000000279b479d1 * 2 ^ 240 +
              0x0000000000000002898a69c2000000000000000299c579c3000000000000) *
            2 ^ 720 +
          (0x0002aa6763db0000000000000002bb73765b0000000000000002ccee47bc * 2 ^ 480 +
            (0x0000000000000002dedd1b920000000000000002f1458dd2000000000000 * 2 ^ 240 +
              0x0003042c400900000000000000031794383500000000000000032b7df1f3))))))

/-- Magnitude block 2 of the packed heights for mid row 31,
starting at bit 19200 of the signed polynomial's absolute value. -/
private def midRow31Part2 : ℤ :=
  (((((0x0000000000000001efb737500000000000000001e3c16d24000000000000 * 2 ^ 240 +
                    0x0001d8190b4e0000000000000001ccbc2fe70000000000000001c1a91848) *
                  2 ^ 720 +
                (0x0000000000000001b6ddefe30000000000000001ac58ff9f000000000000 * 2 ^ 480 +
                  (0x0001a21894f00000000000000001981b0f3400000000000000018e5ed476 * 2 ^ 240 +
                    0x000000000000000184e25f2c00000000000000017ba42a27000000000000))) *
              2 ^ 1200 +
            ((0x000172a2ae99000000000000000169dc7aaa000000000000000161502de8 * 2 ^ 240 +
                  0x000000000000000158fc6c99000000000000000150dfdeb2000000000000) *
                2 ^ 720 +
              (0x000148f93acf0000000000000001414735c3000000000000000139c890a5 * 2 ^ 480 +
                (0x0000000000000001327c2ffa00000000000000012b60d711000000000000 * 2 ^ 240 +
                  0x00012475648800000000000000011db8c10a00000000000000011729c623)))) *
          2 ^ 2400 +
        (((0x000000000000000110c782ff00000000000000010a90e07d000000000000 * 2 ^ 240 +
                  0x00010484e4c70000000000000000fea29c300000000000000000f8e9106b) *
                2 ^ 720 +
              (0x0000000000000000f3575e3f0000000000000000edec981d000000000000 * 2 ^ 480 +
                (0x0000e8a7def00000000000000000e388600e0000000000000000de8d4e07 * 2 ^ 240 +
                  0x0000000000000000d9b5d5d40000000000000000d50132a7000000000000))) *
            2 ^ 1200 +
          ((0x0000d06ea9910000000000000000cbfd78660000000000000000c7ace09e * 2 ^ 240 +
                0x0000000000000000c37c4e130000000000000000bf6afc1a000000000000) *
              2 ^ 720 +
            (0x0000bb784db20000000000000000b7a390870000000000000000b3ec376a * 2 ^ 480 +
              (0x0000000000000000b051ae9b0000000000000000acd36463000000000000 * 2 ^ 240 +
                0x0000a970be490000000000000000a6292ed80000000000000000a2fc36b0))))) *
      2 ^ 4800 +
    ((((0x00000000000000009fe951d800000000000000009cf004ef000000000000 * 2 ^ 240 +
                  0x00009a0fd4f0000000000000000097484dd900000000000000009498f36d) *
                2 ^ 720 +
              (0x00000000000000009201668a00000000000000008f813500000000000000 * 2 ^ 480 +
                (0x00008d17fefc00000000000000008ac55a4a00000000000000008888e3a4 * 2 ^ 240 +
                  0x0000000000000000866248110000000000000000845132a4000000000000))) *
            2 ^ 1200 +
          ((0x000082553bc60000000000000000806e2a9800000000000000007e9ba398 * 2 ^ 240 +
                0x00000000000000007cdd645f00000000000000007b332079000000000000) *
              2 ^ 720 +
            (0x0000799c8c95000000000000000078196d05000000000000000076a98166 * 2 ^ 480 +
              (0x0000000000000000754c986d000000000000000074027811000000000000 * 2 ^ 240 +
                0x000072cae4ec000000000000000071a5aac9000000000000000070929db6)))) *
        2 ^ 2400 +
      (((0x00000000000000006f919e4100000000000000006ea2794e000000000000 * 2 ^ 240 +
                0x00006dc5036200000000000000006cf91d2700000000000000006c3e9bdc) *
              2 ^ 720 +
            (0x00000000000000006b95798e00000000000000006afd8a99000000000000 * 2 ^ 480 +
              (0x00006a76be0200000000000000006a00fece0000000000000000699c2d99 * 2 ^ 240 +
                0x000000000000000069484044000000000000000069052da8000000000000))) *
          2 ^ 1200 +
        ((0x000068d2ebdf000000000000000068b16d19000000000000000068a0ac4b * 2 ^ 240 +
              0x000000000000000068a0ac4b000000000000000068b16d19000000000000) *
            2 ^ 720 +
          (0x000068d2ebdf000000000000000069052da8000000000000000069484044 * 2 ^ 480 +
            (0x0000000000000000699c2d9900000000000000006a00fece000000000000 * 2 ^ 240 +
              0x00006a76be0200000000000000006afd8a9900000000000000006b95798e))))))

/-- Magnitude block 3 of the packed heights for mid row 31,
starting at bit 28800 of the signed polynomial's absolute value. -/
private def midRow31Part3 : ℤ :=
  (((((0xffffffffffffffffff7e4485ffffffffffffffffffc037cf000000000000 * 2 ^ 240 +
                    0x0000007a61d30000000000000000019f3c4e000000000000000002e36d70) *
                  2 ^ 720 +
                (0x000000000000000003a66bc00000000000000000035b57b0000000000000 * 2 ^ 480 +
                  (0x0000019b0843fffffffffffffffffe3fdce0fffffffffffffffff9906abe * 2 ^ 240 +
                    0xfffffffffffffffff4770650fffffffffffffffff04b4697ffffffffffff))) *
              2 ^ 1200 +
            ((0xffffeeb89d1bfffffffffffffffff19fe5c7fffffffffffffffffac91887 * 2 ^ 240 +
                  0x00000000000000000b9c7d49000000000000000024f4c4f0000000000000) *
                2 ^ 720 +
              (0x000047157dd80000000000000000719497ea0000000000000000a37d2d81 * 2 ^ 480 +
                (0x0000000000000000db7b3ef3000000000000000117eedf9a000000000000 * 2 ^ 240 +
                  0x00015733de60000000000000000197c605390000000000000001d86058d0)))) *
          2 ^ 2400 +
        (((0x000000000000000218035f62000000000000000255df4ca2000000000000 * 2 ^ 240 +
                  0x00029180c2ba0000000000000002cad01d8b000000000000000301eed92d) *
                2 ^ 720 +
              (0x000000000000000336ff0c1700000000000000036a24a5d0000000000000 * 2 ^ 480 +
                (0x00039b80feb70000000000000003cb2866440000000000000003f92285b3 * 2 ^ 240 +
                  0x0000000000000004256774f400000000000000044fc90087000000000000))) *
            2 ^ 1200 +
          ((0x000477ea097b00000000000000049d9dafab0000000000000004c0dba11e * 2 ^ 240 +
                0x0000000000000004e18629260000000000000004ff92627c000000000000) *
              2 ^ 720 +
            (0x00051afd6358000000000000000533c6dd63000000000000000549e9fbfe * 2 ^ 480 +
              (0x00000000000000055d5cf46d00000000000000056e1240bb000000000000 * 2 ^ 240 +
                0x00057bfd13b6000000000000000587180cd300000000000000058f6c53f5))))) *
      2 ^ 4800 +
    ((((0x000000000000000594e4550c0000000000000005976d8761000000000000 * 2 ^ 240 +
                  0x000597050dea000000000000000593a4f8ee00000000000000058d46aa70) *
                2 ^ 720 +
              (0x000000000000000583e05c8c0000000000000005776367cc000000000000 * 2 ^ 480 +
                (0x000567e7c183000000000000000555920c4e000000000000000540902071 * 2 ^ 240 +
                  0x00000000000000052925f13600000000000000050fa8fdfd000000000000))) *
            2 ^ 1200 +
          ((0x0004f47dd4020000000000000004d81396080000000000000004baddbf06 * 2 ^ 240 +
                0x00000000000000049d4caf2200000000000000047fc71759000000000000) *
              2 ^ 720 +
            (0x000462a41a1400000000000000044626ef4500000000000000042a7c0b91 * 2 ^ 480 +
              (0x00000000000000040fb910f60000000000000003f5e0c86c000000000000 * 2 ^ 240 +
                0x0003dce799f70000000000000003c4b906320000000000000003ad3d18fb)))) *
        2 ^ 2400 +
      (((0x0000000000000003965ca39f000000000000000380055ee5000000000000 * 2 ^ 240 +
                0x00036a2c5aa0000000000000000354ccf98b00000000000000033fe74995) *
              2 ^ 720 +
            (0x00000000000000032b7df1f3000000000000000317943835000000000000 * 2 ^ 480 +
              (0x0003042c40090000000000000002f1458dd20000000000000002dedd1b92 * 2 ^ 240 +
                0x0000000000000002ccee47bc0000000000000002bb73765b000000000000))) *
          2 ^ 1200 +
        ((0x0002aa6763db000000000000000299c579c30000000000000002898a69c2 * 2 ^ 240 +
              0x000000000000000279b479d100000000000000026a42c0a5000000000000) *
            2 ^ 720 +
          (0x00025b348ba900000000000000024c891a1400000000000000023e3ea140 * 2 ^ 480 +
            (0x00000000000000023051af64000000000000000222bdbf80000000000000 * 2 ^ 240 +
              0x0002157ea9a5000000000000000208922cd70000000000000001fbfa523d))))))

/-- Magnitude block 4 of the packed heights for mid row 31,
starting at bit 38400 of the signed polynomial's absolute value. -/
private def midRow31Part4 : ℤ :=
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
            (0x000000000000000000004c89fffffffffffffffffffa717c000000000000 * 2 ^ 480 +
              (0x0000000bdbf0000000000000000000030422fffffffffffffffffff87252 * 2 ^ 240 +
                0xfffffffffffffffffff19f02ffffffffffffffffffff9053000000000000))) *
          2 ^ 1200 +
        ((0x0000000be091000000000000000000173977000000000000000000131733 * 2 ^ 240 +
              0xfffffffffffffffffff6ff9bffffffffffffffffffe2bb4effffffffffff) *
            2 ^ 720 +
          (0xffffffde43eefffffffffffffffffff2c68200000000000000000025fae2 * 2 ^ 480 +
            (0x00000000000000000054bb5a00000000000000000060e62c000000000000 * 2 ^ 240 +
              0x000000453d4bfffffffffffffffffffcd19dffffffffffffffffffa0e2f7))))))

/-- The 420 mirrored heights of mid row 31 evaluated at 2^96.
Each entry combines 5 consecutive original heights. -/
private def midRow31Packed : ℤ :=
  (midRow31Part0 * 2 ^ 0 + midRow31Part1 * 2 ^ 9600 + midRow31Part2 * 2 ^ 19200 +
    midRow31Part3 * 2 ^ 28800 +
    midRow31Part4 * 2 ^ 38400)

/-- Row 31 of the mid comparisons, with stride 5, energy, drop bound
and the outward integer bound on the scaled gamma correction. -/
def midRow31 : ShortRow :=
  ⟨420, 5, midRow31Packed, 24015374177, 249979381129472327052270, 758819038301819548348, 1,
    -978057529391092394211469⟩

-- The finite sums and symmetry check visit up to 2100 entries.
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
-- Decode signed digits and check the grouped gamma contribution in the kernel.
/-- The energy, normalized knots and gamma estimate of mid row 31 follow
from checking the packed square, the height bound and the signed products. -/
theorem mid_row_31_valid : midRow31.Valid := by exact ShortRow.valid_of_check (by decide +kernel)

/-- Magnitude block 0 of the packed heights for mid row 32,
starting at bit 0 of the signed polynomial's absolute value. -/
private def midRow32Part0 : ℤ :=
  (((((0xfffffffffffffffcd48d85e9fffffffffffffffcc021ee40ffffffffffff * 2 ^ 240 +
                    0xfffcab36f802fffffffffffffffc95cf9875fffffffffffffffc7fed3b01) *
                  2 ^ 720 +
                (0xfffffffffffffffc698d6fbefffffffffffffffc52a73731ffffffffffff * 2 ^ 480 +
                  (0xfffc3b29792efffffffffffffffc22fdbeedfffffffffffffffc0a0b6f02 * 2 ^ 240 +
                    0xfffffffffffffffbf03c142bfffffffffffffffbd58175abffffffffffff))) *
              2 ^ 1200 +
            ((0xfffbb9dbb3c8fffffffffffffffb9d5efd67fffffffffffffffb803751d9 * 2 ^ 240 +
                  0xfffffffffffffffb62a7d14bfffffffffffffffb4508a429ffffffffffff) *
                2 ^ 720 +
              (0xfffb27c28bb0fffffffffffffffb0b47fc6efffffffffffffffaf00dd2b3 * 2 ^ 480 +
                (0xfffffffffffffffad6846ea5fffffffffffffffabf116607ffffffffffff * 2 ^ 240 +
                  0xfffaaa0aa0e8fffffffffffffffa97b2b959fffffffffffffffa8839bd9d)))) *
          2 ^ 2400 +
        (((0xfffffffffffffffa7bbe0c61fffffffffffffffa72571498ffffffffffff * 2 ^ 240 +
                  0xfffa6bf83e7bfffffffffffffffa6894a554fffffffffffffffa6825eab6) *
                2 ^ 720 +
              (0xfffffffffffffffa6aa70f92fffffffffffffffa70131c68ffffffffffff * 2 ^ 480 +
                (0xfffa78609afafffffffffffffffa837fff6cfffffffffffffffa917295ed * 2 ^ 240 +
                  0xfffffffffffffffaa237a332fffffffffffffffab5bfc537ffffffffffff))) *
            2 ^ 1200 +
          ((0xfffacbf8e537fffffffffffffffae4d4246ffffffffffffffffb0049b0e2 * 2 ^ 240 +
                0xfffffffffffffffb1e56aa7efffffffffffffffb3efbe199ffffffffffff) *
              2 ^ 720 +
            (0xfffb623253a5fffffffffffffffb87e8eb9bfffffffffffffffbafff18d1 * 2 ^ 480 +
              (0xfffffffffffffffbda5edc12fffffffffffffffc06c887a5ffffffffffff * 2 ^ 240 +
                0xfffc34f22b65fffffffffffffffc64c7f43bfffffffffffffffc9649c9d5))))) *
      2 ^ 4800 +
    ((((0xfffffffffffffffcc98ad413fffffffffffffffcfea925b9ffffffffffff * 2 ^ 240 +
                  0xfffd35ca41d8fffffffffffffffd6f0f3f91fffffffffffffffdaa95fba2) *
                2 ^ 720 +
              (0xfffffffffffffffde859021cfffffffffffffffe27f0d305ffffffffffff * 2 ^ 480 +
                (0xfffe68944c03fffffffffffffffea9394330fffffffffffffffee89f749c * 2 ^ 240 +
                  0xffffffffffffffff253f799affffffffffffffff5d68dda6ffffffffffff))) *
            2 ^ 1200 +
          ((0xffff8f6de8e8ffffffffffffffffb9ebe41cffffffffffffffffdbf377ec * 2 ^ 240 +
                0xfffffffffffffffff5299df8000000000000000005bcde63000000000000) *
              2 ^ 720 +
            (0x00000e91044d0000000000000000111e545600000000000000000f405309 * 2 ^ 480 +
              (0x00000000000000000ae0875b000000000000000005b2bdfb000000000000 * 2 ^ 240 +
                0x00000114f14cfffffffffffffffffdecadacfffffffffffffffffc725517)))) *
        2 ^ 2400 +
      (((0xfffffffffffffffffc6ff866fffffffffffffffffd6b7faaffffffffffff * 2 ^ 240 +
                0xfffffec5d5c6ffffffffffffffffffded98200000000000000000079b811) *
              2 ^ 720 +
            (0x00000000000000000092f675000000000000000000497865ffffffffffff * 2 ^ 480 +
              (0xffffffe635daffffffffffffffffffa72edeffffffffffffffffff96bbfd * 2 ^ 240 +
                0xffffffffffffffffffb571befffffffffffffffffff44116000000000000))) *
          2 ^ 1200 +
        ((0x0000001f909b0000000000000000002a4c44000000000000000000173e10 * 2 ^ 240 +
              0xfffffffffffffffffff14115ffffffffffffffffffe1b5ceffffffffffff) *
            2 ^ 720 +
          (0xffffffe8a439fffffffffffffffffff9619a000000000000000000126617 * 2 ^ 480 +
            (0x00000000000000000014eaa300000000000000000006f1d8ffffffffffff * 2 ^ 240 +
              0xffffffefa07efffffffffffffffffff22b49000000000000000000084f0e))))))

/-- Magnitude block 1 of the packed heights for mid row 32,
starting at bit 9600 of the signed polynomial's absolute value. -/
private def midRow32Part1 : ℤ :=
  (((((0xffffffffffffffff966a48feffffffffffffffff95b45a39ffffffffffff * 2 ^ 240 +
                    0xffff94ed6aa7ffffffffffffffff94156342ffffffffffffffff932c176c) *
                  2 ^ 720 +
                (0xffffffffffffffff92315f49ffffffffffffffff912512f6ffffffffffff * 2 ^ 480 +
                  (0xffff9006fe69ffffffffffffffff8ed706ddffffffffffffffff8d950083 * 2 ^ 240 +
                    0xffffffffffffffff8c40a204ffffffffffffffff8ad9aef0ffffffffffff))) *
              2 ^ 1200 +
            ((0xffff896003deffffffffffffffff87d3660affffffffffffffff86339142 * 2 ^ 240 +
                  0xffffffffffffffff84803cd9ffffffffffffffff82b91d95ffffffffffff) *
                2 ^ 720 +
              (0xffff80ddeca4ffffffffffffffff7eee6bd1ffffffffffffffff7cea46a2 * 2 ^ 480 +
                (0xffffffffffffffff7ad11d91ffffffffffffffff78a2a70cffffffffffff * 2 ^ 240 +
                  0xffff765e8f2bffffffffffffffff74046f74ffffffffffffffff7193ea68)))) *
          2 ^ 2400 +
        (((0xffffffffffffffff6f0c9665ffffffffffffffff6c6e101effffffffffff * 2 ^ 240 +
                  0xffff69b7ed88ffffffffffffffff66e9c037ffffffffffffffff640314f0) *
                2 ^ 720 +
              (0xffffffffffffffff610375feffffffffffffffff5dea649cffffffffffff * 2 ^ 480 +
                (0xffff5ab75b7cffffffffffffffff5769ed7bffffffffffffffff54018c82 * 2 ^ 240 +
                  0xffffffffffffffff507d9b9affffffffffffffff4cdd88c6ffffffffffff))) *
            2 ^ 1200 +
          ((0xffff4920cd31ffffffffffffffff4546da6bffffffffffffffff414f1265 * 2 ^ 240 +
                0xffffffffffffffff3d38bfcdffffffffffffffff390335beffffffffffff) *
              2 ^ 720 +
            (0xffff34add8f0ffffffffffffffff3038006cffffffffffffffff2ba0dfa5 * 2 ^ 480 +
              (0xffffffffffffffff26e7bfdaffffffffffffffff220be9faffffffffffff * 2 ^ 240 +
                0xffff1d0c88ecffffffffffffffff17e8d83affffffffffffffff12a00d29))))) *
      2 ^ 4800 +
    ((((0xffffffffffffffff0d31493affffffffffffffff079ba583ffffffffffff * 2 ^ 240 +
                  0xffff01de40affffffffffffffffefbf8305cfffffffffffffffef5e8868e) *
                2 ^ 720 +
              (0xfffffffffffffffeefae4db8fffffffffffffffee9487a34ffffffffffff * 2 ^ 480 +
                (0xfffee2b60c17fffffffffffffffedbf60349fffffffffffffffed5074707 * 2 ^ 240 +
                  0xfffffffffffffffecde8a701fffffffffffffffec6990677ffffffffffff))) *
            2 ^ 1200 +
          ((0xfffebf174396fffffffffffffffeb7622bd5fffffffffffffffeaf788811 * 2 ^ 240 +
                0xfffffffffffffffea758ffd6fffffffffffffffe9f024da6ffffffffffff) *
              2 ^ 720 +
            (0xfffe96732523fffffffffffffffe8daa2a75fffffffffffffffe84a5f062 * 2 ^ 480 +
              (0xfffffffffffffffe7b64fce1fffffffffffffffe71e5d673ffffffffffff * 2 ^ 240 +
                0xfffe6826f6c8fffffffffffffffe5e26db07fffffffffffffffe53e3eae5)))) *
        2 ^ 2400 +
      (((0xfffffffffffffffe495c792afffffffffffffffe3e8ed9cfffffffffffff * 2 ^ 240 +
                0xfffe33794a10fffffffffffffffe281a031dfffffffffffffffe1c6f473f) *
              2 ^ 720 +
            (0xfffffffffffffffe10772f23fffffffffffffffe042fbed3ffffffffffff * 2 ^ 480 +
              (0xfffdf7959bddfffffffffffffffdeaa657e2fffffffffffffffddd64cb36 * 2 ^ 240 +
                0xfffffffffffffffdcfcf5b82fffffffffffffffdc1e1e625ffffffffffff))) *
          2 ^ 1200 +
        ((0xfffdb397837efffffffffffffffda4ebe1e1fffffffffffffffd95dc27fa * 2 ^ 240 +
              0xfffffffffffffffd86671a40fffffffffffffffd768cbe06ffffffffffff) *
            2 ^ 720 +
          (0xfffd664cc47ffffffffffffffffd55a62dbbfffffffffffffffd44965c56 * 2 ^ 480 +
            (0xfffffffffffffffd33192d84fffffffffffffffd2129bbd3ffffffffffff * 2 ^ 240 +
              0xfffd0ec267f1fffffffffffffffcfbdd89e4fffffffffffffffce8770d7a))))))

/-- Magnitude block 2 of the packed heights for mid row 32,
starting at bit 19200 of the signed polynomial's absolute value. -/
private def midRow32Part2 : ℤ :=
  (((((0xfffffffffffffffe1c6f473ffffffffffffffffe281a031dffffffffffff * 2 ^ 240 +
                    0xfffe33794a10fffffffffffffffe3e8ed9cffffffffffffffffe495c792a) *
                  2 ^ 720 +
                (0xfffffffffffffffe53e3eae5fffffffffffffffe5e26db07ffffffffffff * 2 ^ 480 +
                  (0xfffe6826f6c8fffffffffffffffe71e5d673fffffffffffffffe7b64fce1 * 2 ^ 240 +
                    0xfffffffffffffffe84a5f062fffffffffffffffe8daa2a75ffffffffffff))) *
              2 ^ 1200 +
            ((0xfffe96732523fffffffffffffffe9f024da6fffffffffffffffea758ffd6 * 2 ^ 240 +
                  0xfffffffffffffffeaf788811fffffffffffffffeb7622bd5ffffffffffff) *
                2 ^ 720 +
              (0xfffebf174396fffffffffffffffec6990677fffffffffffffffecde8a701 * 2 ^ 480 +
                (0xfffffffffffffffed5074707fffffffffffffffedbf60349ffffffffffff * 2 ^ 240 +
                  0xfffee2b60c17fffffffffffffffee9487a34fffffffffffffffeefae4db8)))) *
          2 ^ 2400 +
        (((0xfffffffffffffffef5e8868efffffffffffffffefbf8305cffffffffffff * 2 ^ 240 +
                  0xffff01de40afffffffffffffffff079ba583ffffffffffffffff0d31493a) *
                2 ^ 720 +
              (0xffffffffffffffff12a00d29ffffffffffffffff17e8d83affffffffffff * 2 ^ 480 +
                (0xffff1d0c88ecffffffffffffffff220be9faffffffffffffffff26e7bfda * 2 ^ 240 +
                  0xffffffffffffffff2ba0dfa5ffffffffffffffff3038006cffffffffffff))) *
            2 ^ 1200 +
          ((0xffff34add8f0ffffffffffffffff390335beffffffffffffffff3d38bfcd * 2 ^ 240 +
                0xffffffffffffffff414f1265ffffffffffffffff4546da6bffffffffffff) *
              2 ^ 720 +
            (0xffff4920cd31ffffffffffffffff4cdd88c6ffffffffffffffff507d9b9a * 2 ^ 480 +
              (0xffffffffffffffff54018c82ffffffffffffffff5769ed7bffffffffffff * 2 ^ 240 +
                0xffff5ab75b7cffffffffffffffff5dea649cffffffffffffffff610375fe))))) *
      2 ^ 4800 +
    ((((0xffffffffffffffff640314f0ffffffffffffffff66e9c037ffffffffffff * 2 ^ 240 +
                  0xffff69b7ed88ffffffffffffffff6c6e101effffffffffffffff6f0c9665) *
                2 ^ 720 +
              (0xffffffffffffffff7193ea68ffffffffffffffff74046f74ffffffffffff * 2 ^ 480 +
                (0xffff765e8f2bffffffffffffffff78a2a70cffffffffffffffff7ad11d91 * 2 ^ 240 +
                  0xffffffffffffffff7cea46a2ffffffffffffffff7eee6bd1ffffffffffff))) *
            2 ^ 1200 +
          ((0xffff80ddeca4ffffffffffffffff82b91d95ffffffffffffffff84803cd9 * 2 ^ 240 +
                0xffffffffffffffff86339142ffffffffffffffff87d3660affffffffffff) *
              2 ^ 720 +
            (0xffff896003deffffffffffffffff8ad9aef0ffffffffffffffff8c40a204 * 2 ^ 480 +
              (0xffffffffffffffff8d950083ffffffffffffffff8ed706ddffffffffffff * 2 ^ 240 +
                0xffff9006fe69ffffffffffffffff912512f6ffffffffffffffff92315f49)))) *
        2 ^ 2400 +
      (((0xffffffffffffffff932c176cffffffffffffffff94156342ffffffffffff * 2 ^ 240 +
                0xffff94ed6aa7ffffffffffffffff95b45a39ffffffffffffffff966a48fe) *
              2 ^ 720 +
            (0xffffffffffffffff970f4cc2ffffffffffffffff97a38269ffffffffffff * 2 ^ 480 +
              (0xffff98270028ffffffffffffffff9899ddf6ffffffffffffffff98fc39b8 * 2 ^ 240 +
                0xffffffffffffffff994e1d94ffffffffffffffff998f8891ffffffffffff))) *
          2 ^ 1200 +
        ((0xffff99c089a0ffffffffffffffff99e13c9fffffffffffffffff99f19919 * 2 ^ 240 +
              0xffffffffffffffff99f19919ffffffffffffffff99e13c9fffffffffffff) *
            2 ^ 720 +
          (0xffff99c089a0ffffffffffffffff998f8891ffffffffffffffff994e1d94 * 2 ^ 480 +
            (0xffffffffffffffff98fc39b8ffffffffffffffff9899ddf6ffffffffffff * 2 ^ 240 +
              0xffff98270028ffffffffffffffff97a38269ffffffffffffffff970f4cc2))))))

/-- Magnitude block 3 of the packed heights for mid row 32,
starting at bit 28800 of the signed polynomial's absolute value. -/
private def midRow32Part3 : ℤ :=
  (((((0x00000000000000000079b810ffffffffffffffffffded981ffffffffffff * 2 ^ 240 +
                    0xfffffec5d5c6fffffffffffffffffd6b7faafffffffffffffffffc6ff866) *
                  2 ^ 720 +
                (0xfffffffffffffffffc725517fffffffffffffffffdecadad000000000000 * 2 ^ 480 +
                  (0x00000114f14d000000000000000005b2bdfb00000000000000000ae0875b * 2 ^ 240 +
                    0x00000000000000000f4053090000000000000000111e5456000000000000))) *
              2 ^ 1200 +
            ((0x00000e91044d000000000000000005bcde62fffffffffffffffff5299df7 * 2 ^ 240 +
                  0xffffffffffffffffdbf377ecffffffffffffffffb9ebe41cffffffffffff) *
                2 ^ 720 +
              (0xffff8f6de8e8ffffffffffffffff5d68dda6ffffffffffffffff253f799a * 2 ^ 480 +
                (0xfffffffffffffffee89f749cfffffffffffffffea9394330ffffffffffff * 2 ^ 240 +
                  0xfffe68944c03fffffffffffffffe27f0d305fffffffffffffffde859021c)))) *
          2 ^ 2400 +
        (((0xfffffffffffffffdaa95fba2fffffffffffffffd6f0f3f91ffffffffffff * 2 ^ 240 +
                  0xfffd35ca41d8fffffffffffffffcfea925b9fffffffffffffffcc98ad413) *
                2 ^ 720 +
              (0xfffffffffffffffc9649c9d5fffffffffffffffc64c7f43bffffffffffff * 2 ^ 480 +
                (0xfffc34f22b65fffffffffffffffc06c887a5fffffffffffffffbda5edc12 * 2 ^ 240 +
                  0xfffffffffffffffbafff18d1fffffffffffffffb87e8eb9bffffffffffff))) *
            2 ^ 1200 +
          ((0xfffb623253a5fffffffffffffffb3efbe199fffffffffffffffb1e56aa7e * 2 ^ 240 +
                0xfffffffffffffffb0049b0e2fffffffffffffffae4d4246fffffffffffff) *
              2 ^ 720 +
            (0xfffacbf8e537fffffffffffffffab5bfc537fffffffffffffffaa237a332 * 2 ^ 480 +
              (0xfffffffffffffffa917295edfffffffffffffffa837fff6cffffffffffff * 2 ^ 240 +
                0xfffa78609afafffffffffffffffa70131c68fffffffffffffffa6aa70f92))))) *
      2 ^ 4800 +
    ((((0xfffffffffffffffa6825eab6fffffffffffffffa6894a554ffffffffffff * 2 ^ 240 +
                  0xfffa6bf83e7bfffffffffffffffa72571498fffffffffffffffa7bbe0c61) *
                2 ^ 720 +
              (0xfffffffffffffffa8839bd9dfffffffffffffffa97b2b959ffffffffffff * 2 ^ 480 +
                (0xfffaaa0aa0e8fffffffffffffffabf116607fffffffffffffffad6846ea5 * 2 ^ 240 +
                  0xfffffffffffffffaf00dd2b3fffffffffffffffb0b47fc6effffffffffff))) *
            2 ^ 1200 +
          ((0xfffb27c28bb0fffffffffffffffb4508a429fffffffffffffffb62a7d14b * 2 ^ 240 +
                0xfffffffffffffffb803751d9fffffffffffffffb9d5efd67ffffffffffff) *
              2 ^ 720 +
            (0xfffbb9dbb3c8fffffffffffffffbd58175abfffffffffffffffbf03c142b * 2 ^ 480 +
              (0xfffffffffffffffc0a0b6f02fffffffffffffffc22fdbeedffffffffffff * 2 ^ 240 +
                0xfffc3b29792efffffffffffffffc52a73731fffffffffffffffc698d6fbe)))) *
        2 ^ 2400 +
      (((0xfffffffffffffffc7fed3b01fffffffffffffffc95cf9875ffffffffffff * 2 ^ 240 +
                0xfffcab36f802fffffffffffffffcc021ee40fffffffffffffffcd48d85e9) *
              2 ^ 720 +
            (0xfffffffffffffffce8770d7afffffffffffffffcfbdd89e4ffffffffffff * 2 ^ 480 +
              (0xfffd0ec267f1fffffffffffffffd2129bbd3fffffffffffffffd33192d84 * 2 ^ 240 +
                0xfffffffffffffffd44965c56fffffffffffffffd55a62dbbffffffffffff))) *
          2 ^ 1200 +
        ((0xfffd664cc47ffffffffffffffffd768cbe06fffffffffffffffd86671a40 * 2 ^ 240 +
              0xfffffffffffffffd95dc27fafffffffffffffffda4ebe1e1ffffffffffff) *
            2 ^ 720 +
          (0xfffdb397837efffffffffffffffdc1e1e625fffffffffffffffdcfcf5b82 * 2 ^ 480 +
            (0xfffffffffffffffddd64cb36fffffffffffffffdeaa657e2ffffffffffff * 2 ^ 240 +
              0xfffdf7959bddfffffffffffffffe042fbed3fffffffffffffffe10772f23))))))

/-- Magnitude block 4 of the packed heights for mid row 32,
starting at bit 38400 of the signed polynomial's absolute value. -/
private def midRow32Part4 : ℤ :=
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
            (0x000000000000000000084f0dfffffffffffffffffff22b48ffffffffffff * 2 ^ 480 +
              (0xffffffefa07f00000000000000000006f1d900000000000000000014eaa3 * 2 ^ 240 +
                0x000000000000000000126616fffffffffffffffffff96199ffffffffffff))) *
          2 ^ 1200 +
        ((0xffffffe8a439ffffffffffffffffffe1b5cefffffffffffffffffff14116 * 2 ^ 240 +
              0x000000000000000000173e110000000000000000002a4c44000000000000) *
            2 ^ 720 +
          (0x0000001f909afffffffffffffffffff44115ffffffffffffffffffb571be * 2 ^ 480 +
            (0xffffffffffffffffff96bbfdffffffffffffffffffa72edeffffffffffff * 2 ^ 240 +
              0xffffffe635db00000000000000000049786600000000000000000092f675))))))

/-- The 420 mirrored heights of mid row 32 evaluated at 2^96.
Each entry combines 5 consecutive original heights. -/
private def midRow32Packed : ℤ :=
  -(midRow32Part0 * 2 ^ 0 + midRow32Part1 * 2 ^ 9600 + midRow32Part2 * 2 ^ 19200 +
      midRow32Part3 * 2 ^ 28800 +
      midRow32Part4 * 2 ^ 38400)

/-- Row 32 of the mid comparisons, with stride 5, energy, drop bound
and the outward integer bound on the scaled gamma correction. -/
def midRow32 : ShortRow :=
  ⟨420, 5, midRow32Packed, 24022488393, 249979348112894453764040, 759515868566691301295, 1,
    -977486180658198235370258⟩

-- The finite sums and symmetry check visit up to 2100 entries.
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
-- Decode signed digits and check the grouped gamma contribution in the kernel.
/-- The energy, normalized knots and gamma estimate of mid row 32 follow
from checking the packed square, the height bound and the signed products. -/
theorem mid_row_32_valid : midRow32.Valid := by exact ShortRow.valid_of_check (by decide +kernel)

end PseudoPrime.PrimeTestBounds.MillerRabin
