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

/-- Magnitude block 0 of the packed heights for mid row 3,
starting at bit 0 of the signed polynomial's absolute value. -/
private def midRow3Part0 : ℤ :=
  (((((0xfffffffffffffffe4ea599b9fffffffffffffffe482fd2ebffffffffffff * 2 ^ 240 +
                    0xfffe40a0db96fffffffffffffffe37f5248cfffffffffffffffe2e243196) *
                  2 ^ 720 +
                (0xfffffffffffffffe2325fcd0fffffffffffffffe16fbbd71ffffffffffff * 2 ^ 480 +
                  (0xfffe09953c7ffffffffffffffffdfaf01122fffffffffffffffdeafbec4d * 2 ^ 240 +
                    0xfffffffffffffffdd9b4666efffffffffffffffdc70cba32ffffffffffff))) *
              2 ^ 1200 +
            ((0xfffdb3602ca4fffffffffffffffd9db507f7fffffffffffffffd86442380 * 2 ^ 240 +
                  0xfffffffffffffffd6d915bcbfffffffffffffffd536e70c1ffffffffffff) *
                2 ^ 720 +
              (0xfffd378490a7fffffffffffffffd19ad35effffffffffffffffcf9ecad1d * 2 ^ 480 +
                (0xfffffffffffffffcd8430fdcfffffffffffffffcb4b09decffffffffffff * 2 ^ 240 +
                  0xfffc8f05eb1ffffffffffffffffc6729fe11fffffffffffffffc3cf90c48)))) *
          2 ^ 2400 +
        (((0xfffffffffffffffc10541e7cfffffffffffffffbe1222bdaffffffffffff * 2 ^ 240 +
                  0xfffbaf4f08f3fffffffffffffffb7ac4845ffffffffffffffffb43620b80) *
                2 ^ 720 +
              (0xfffffffffffffffb08f4a273fffffffffffffffacb54c907ffffffffffff * 2 ^ 480 +
                (0xfffa8a4fcc00fffffffffffffffa45c998c0fffffffffffffff9fd00dd22 * 2 ^ 240 +
                  0xfffffffffffffff9b059e3effffffffffffffff961a3e312ffffffffffff))) *
            2 ^ 1200 +
          ((0xfff90e5d9a7dfffffffffffffff8b6e1d300fffffffffffffff8582b64fb * 2 ^ 240 +
                0xfffffffffffffff7f4855172fffffffffffffff78ba6a9b2ffffffffffff) *
              2 ^ 720 +
            (0xfff71c988bd3fffffffffffffff6a9ac14dafffffffffffffff6396ade6a * 2 ^ 480 +
              (0xfffffffffffffff5d437bf5cfffffffffffffff5800f822bffffffffffff * 2 ^ 240 +
                0xfff5407ca389fffffffffffffff51703edd4fffffffffffffff50348e339))))) *
      2 ^ 4800 +
    ((((0xfffffffffffffff504fbff09fffffffffffffff51b9eb880ffffffffffff * 2 ^ 240 +
                  0xfff547129f28fffffffffffffff5873aeb03fffffffffffffff5dc11a3ff) *
                2 ^ 720 +
              (0xfffffffffffffff6452caccdfffffffffffffff6c14f3f01ffffffffffff * 2 ^ 480 +
                (0xfff74f5afc4afffffffffffffff7eddb857cfffffffffffffff89b435905 * 2 ^ 240 +
                  0xfffffffffffffff956b6fed3fffffffffffffffa200c010affffffffffff))) *
            2 ^ 1200 +
          ((0xfffaf7160698fffffffffffffffbdbbe4cfbfffffffffffffffccdb52353 * 2 ^ 240 +
                0xfffffffffffffffdc30af82bfffffffffffffffea876c9fcffffffffffff) *
              2 ^ 720 +
            (0xffff6197210dffffffffffffffffdb0570fd000000000000000013faad73 * 2 ^ 480 +
              (0x00000000000000001de6262d0000000000000000115a6a4c000000000000 * 2 ^ 240 +
                0x000001fce8dcfffffffffffffffff9f4b714fffffffffffffffff9e7f576)))) *
        2 ^ 2400 +
      (((0xfffffffffffffffffd92f807000000000000000000b158d7000000000000 * 2 ^ 240 +
                0x0000017675e8000000000000000000601788ffffffffffffffffff32edf8) *
              2 ^ 720 +
            (0xffffffffffffffffff1c362bffffffffffffffffffc9341e000000000000 * 2 ^ 480 +
              (0x0000006dbfe200000000000000000068e5d40000000000000000001df972 * 2 ^ 240 +
                0xffffffffffffffffffc8b536ffffffffffffffffffbf06b9ffffffffffff))) *
          2 ^ 1200 +
        ((0xffffffe49dae000000000000000000153ec800000000000000000030a70d * 2 ^ 240 +
              0x000000000000000000197ce300000000000000000004f402ffffffffffff) *
            2 ^ 720 +
          (0xffffffc811e7ffffffffffffffffffc6765300000000000000000014819f * 2 ^ 480 +
            (0x00000000000000000065caf10000000000000000003a9470ffffffffffff * 2 ^ 240 +
              0xffffff3f40c0ffffffffffffffffffdd153d00000000000000000071c60c))))))

/-- Magnitude block 1 of the packed heights for mid row 3,
starting at bit 9600 of the signed polynomial's absolute value. -/
private def midRow3Part1 : ℤ :=
  (((((0x00000000000000000030a70d000000000000000000153ec7ffffffffffff * 2 ^ 240 +
                    0xffffffe49dadffffffffffffffffffbf06b9ffffffffffffffffffc8b537) *
                  2 ^ 720 +
                (0x0000000000000000001df97300000000000000000068e5d4000000000000 * 2 ^ 480 +
                  (0x0000006dbfe1ffffffffffffffffffc9341dffffffffffffffffff1c362b * 2 ^ 240 +
                    0xffffffffffffffffff32edf9000000000000000000601789000000000000))) *
              2 ^ 1200 +
            ((0x0000017675e8000000000000000000b158d6fffffffffffffffffd92f806 * 2 ^ 240 +
                  0xfffffffffffffffff9e7f576fffffffffffffffff9f4b715000000000000) *
                2 ^ 720 +
              (0x000001fce8dd0000000000000000115a6a4c00000000000000001de6262d * 2 ^ 480 +
                (0x000000000000000013faad72ffffffffffffffffdb0570fcffffffffffff * 2 ^ 240 +
                  0xffff6197210dfffffffffffffffea876c9fcfffffffffffffffdc30af82b)))) *
          2 ^ 2400 +
        (((0xfffffffffffffffccdb52353fffffffffffffffbdbbe4cfbffffffffffff * 2 ^ 240 +
                  0xfffaf7160698fffffffffffffffa200c010afffffffffffffff956b6fed3) *
                2 ^ 720 +
              (0xfffffffffffffff89b435905fffffffffffffff7eddb857cffffffffffff * 2 ^ 480 +
                (0xfff74f5afc4afffffffffffffff6c14f3f01fffffffffffffff6452caccd * 2 ^ 240 +
                  0xfffffffffffffff5dc11a3fffffffffffffffff5873aeb03ffffffffffff))) *
            2 ^ 1200 +
          ((0xfff547129f28fffffffffffffff51b9eb880fffffffffffffff504fbff09 * 2 ^ 240 +
                0xfffffffffffffff50348e339fffffffffffffff51703edd4ffffffffffff) *
              2 ^ 720 +
            (0xfff5407ca389fffffffffffffff5800f822bfffffffffffffff5d437bf5c * 2 ^ 480 +
              (0xfffffffffffffff6396ade6afffffffffffffff6a9ac14daffffffffffff * 2 ^ 240 +
                0xfff71c988bd3fffffffffffffff78ba6a9b2fffffffffffffff7f4855172))))) *
      2 ^ 4800 +
    ((((0xfffffffffffffff8582b64fbfffffffffffffff8b6e1d300ffffffffffff * 2 ^ 240 +
                  0xfff90e5d9a7dfffffffffffffff961a3e312fffffffffffffff9b059e3ef) *
                2 ^ 720 +
              (0xfffffffffffffff9fd00dd22fffffffffffffffa45c998c0ffffffffffff * 2 ^ 480 +
                (0xfffa8a4fcc00fffffffffffffffacb54c907fffffffffffffffb08f4a273 * 2 ^ 240 +
                  0xfffffffffffffffb43620b80fffffffffffffffb7ac4845fffffffffffff))) *
            2 ^ 1200 +
          ((0xfffbaf4f08f3fffffffffffffffbe1222bdafffffffffffffffc10541e7c * 2 ^ 240 +
                0xfffffffffffffffc3cf90c48fffffffffffffffc6729fe11ffffffffffff) *
              2 ^ 720 +
            (0xfffc8f05eb1ffffffffffffffffcb4b09decfffffffffffffffcd8430fdc * 2 ^ 480 +
              (0xfffffffffffffffcf9ecad1dfffffffffffffffd19ad35efffffffffffff * 2 ^ 240 +
                0xfffd378490a7fffffffffffffffd536e70c1fffffffffffffffd6d915bcb)))) *
        2 ^ 2400 +
      (((0xfffffffffffffffd86442380fffffffffffffffd9db507f7ffffffffffff * 2 ^ 240 +
                0xfffdb3602ca4fffffffffffffffdc70cba32fffffffffffffffdd9b4666e) *
              2 ^ 720 +
            (0xfffffffffffffffdeafbec4dfffffffffffffffdfaf01122ffffffffffff * 2 ^ 480 +
              (0xfffe09953c7ffffffffffffffffe16fbbd71fffffffffffffffe2325fcd0 * 2 ^ 240 +
                0xfffffffffffffffe2e243196fffffffffffffffe37f5248cffffffffffff))) *
          2 ^ 1200 +
        ((0xfffe40a0db96fffffffffffffffe482fd2ebfffffffffffffffe4ea599b9 * 2 ^ 240 +
              0xfffffffffffffffe54055cb4fffffffffffffffe58547257ffffffffffff) *
            2 ^ 720 +
          (0xfffe5b900058fffffffffffffffe5dc16f2bfffffffffffffffe5ed92f08 * 2 ^ 480 +
            (0xfffffffffffffffe5ed92f08fffffffffffffffe5dc16f2bffffffffffff * 2 ^ 240 +
              0xfffe5b900058fffffffffffffffe58547257fffffffffffffffe54055cb4))))))

/-- Magnitude block 2 of the packed heights for mid row 3,
starting at bit 19200 of the signed polynomial's absolute value. -/
private def midRow3Part2 : ℤ :=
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
              0x00000000000000000071c60bffffffffffffffffffdd153cffffffffffff) *
            2 ^ 720 +
          (0xffffff3f40c10000000000000000003a947100000000000000000065caf1 * 2 ^ 480 +
            (0x00000000000000000014819effffffffffffffffffc67652ffffffffffff * 2 ^ 240 +
              0xffffffc811e800000000000000000004f403000000000000000000197ce3))))))

/-- The 210 mirrored heights of mid row 3 evaluated at 2^96.
Each entry combines 10 consecutive original heights. -/
private def midRow3Packed : ℤ :=
  -(midRow3Part0 * 2 ^ 0 + midRow3Part1 * 2 ^ 9600 + midRow3Part2 * 2 ^ 19200)

/-- Row 3 of the mid comparisons, with stride 10, energy, drop bound
and the outward integer bound on the scaled gamma correction. -/
def midRow3 : ShortRow :=
  ⟨210, 10, midRow3Packed, 47189531846, 999682627571101436546900, 2885937109019990609730, 1,
    -4015091745291436222588705⟩

-- The finite sums and symmetry check visit up to 2100 entries.
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
-- Decode signed digits and check the grouped gamma contribution in the kernel.
/-- The energy, normalized knots and gamma estimate of mid row 3 follow
from checking the packed square, the height bound and the signed products. -/
theorem mid_row_3_valid : midRow3.Valid := by exact ShortRow.valid_of_check (by decide +kernel)

/-- Magnitude block 0 of the packed heights for mid row 4,
starting at bit 0 of the signed polynomial's absolute value. -/
private def midRow4Part0 : ℤ :=
  (((((0x0000000000000004a93506790000000000000004cd46fc72000000000000 * 2 ^ 240 +
                    0x0004f29a9df50000000000000005194c7a3c0000000000000005414fb61b) *
                  2 ^ 720 +
                (0x00000000000000056a622f8b000000000000000593f26c4a000000000000 * 2 ^ 480 +
                  (0x0005bd1abd280000000000000005e4d4338700000000000000060a03a190 * 2 ^ 240 +
                    0x00000000000000062b9394b800000000000000064906f7ef000000000000))) *
              2 ^ 1200 +
            ((0x00066223f176000000000000000676b4b4be0000000000000006868de442 * 2 ^ 240 +
                  0x000000000000000691a7fcad00000000000000069817ad8d000000000000) *
                2 ^ 720 +
              (0x000699ea0b9100000000000000069713f82b00000000000000068f96c3f1 * 2 ^ 480 +
                (0x0000000000000006838c65a5000000000000000672f7c77a000000000000 * 2 ^ 240 +
                  0x00065df0bab700000000000000064482da71000000000000000626abc098)))) *
          2 ^ 2400 +
        (((0x0000000000000006046e2c800000000000000005dddc3c75000000000000 * 2 ^ 240 +
                  0x0005b32756c3000000000000000584795f41000000000000000551f6badd) *
                2 ^ 720 +
              (0x00000000000000051bc5e5850000000000000004e214e7aa000000000000 * 2 ^ 480 +
                (0x0004a52600e5000000000000000464faf62a000000000000000421b965f0 * 2 ^ 240 +
                  0x0000000000000003db7441250000000000000003922e3ba7000000000000))) *
            2 ^ 1200 +
          ((0x000345f0251a0000000000000002f712b6450000000000000002a595d5b3 * 2 ^ 240 +
                0x000000000000000250a0b8db0000000000000001f8eb445f000000000000) *
              2 ^ 720 +
            (0x0001a01b67d000000000000000014837092b0000000000000000f3d5c58e * 2 ^ 480 +
              (0x0000000000000000a73bff61000000000000000066194adc000000000000 * 2 ^ 240 +
                0x000032e3d68600000000000000000eb40263fffffffffffffffff8bf3c95))))) *
      2 ^ 4800 +
    ((((0xffffffffffffffffeea13971ffffffffffffffffed3a31b5ffffffffffff * 2 ^ 240 +
                  0xfffff128af9cfffffffffffffffff6fa1dd9fffffffffffffffffc957a68) *
                2 ^ 720 +
              (0x000000000000000000d61c7b0000000000000000034c44d0000000000000 * 2 ^ 480 +
                (0x00000403f67600000000000000000360de24000000000000000002167a61 * 2 ^ 240 +
                  0x000000000000000000b5cc88ffffffffffffffffffa2e2a5ffffffffffff))) *
            2 ^ 1200 +
          ((0xffffff278494ffffffffffffffffff2d80fcffffffffffffffffff8b50f2 * 2 ^ 240 +
                0x0000000000000000001a1ecf00000000000000000094ab1b000000000000) *
              2 ^ 720 +
            (0x000000a83ef00000000000000000008143d60000000000000000003fd5d7 * 2 ^ 480 +
              (0xffffffffffffffffffe4e922ffffffffffffffffffa6451affffffffffff * 2 ^ 240 +
                0xffffffa37cc9ffffffffffffffffffbe4b16ffffffffffffffffffe5d3c4)))) *
        2 ^ 2400 +
      (((0x00000000000000000015e707000000000000000000342f08000000000000 * 2 ^ 240 +
                0x00000033a6990000000000000000002aae1d0000000000000000001434a6) *
              2 ^ 720 +
            (0xffffffffffffffffffe8138effffffffffffffffffdda33dffffffffffff * 2 ^ 480 +
              (0xffffffe67f5dffffffffffffffffffe5e7c5fffffffffffffffffffa8458 * 2 ^ 240 +
                0x00000000000000000009e91e0000000000000000000b8dfc000000000000))) *
          2 ^ 1200 +
        ((0x0000001aacd00000000000000000000e84430000000000000000001bc67e * 2 ^ 240 +
              0x0000000000000000000692f0ffffffffffffffffffd5da69ffffffffffff) *
            2 ^ 720 +
          (0xfffffff5a40affffffffffffffffffb7f3e9fffffffffffffffffff6d773 * 2 ^ 480 +
            (0x00000000000000000025d88a0000000000000000007ad5ea000000000000 * 2 ^ 240 +
              0x000000373675ffffffffffffffffff531b8600000000000000000025a952))))))

/-- Magnitude block 1 of the packed heights for mid row 4,
starting at bit 9600 of the signed polynomial's absolute value. -/
private def midRow4Part1 : ℤ :=
  (((((0x00000000000000013a9b83ed000000000000000134d6d15e000000000000 * 2 ^ 240 +
                    0x00012f597f0e00000000000000012a2126e80000000000000001252e1c8b) *
                  2 ^ 720 +
                (0x0000000000000001207cccf600000000000000011c10e109000000000000 * 2 ^ 480 +
                  (0x000117e603c2000000000000000113fb0a5a0000000000000001104ccace * 2 ^ 240 +
                    0x00000000000000010ce05bc4000000000000000109b30736000000000000))) *
              2 ^ 1200 +
            ((0x000106c14f670000000000000001040bc1df00000000000000010190c4c2 * 2 ^ 240 +
                  0x0000000000000000ff53f9c40000000000000000fd50bd65000000000000) *
                2 ^ 720 +
              (0x0000fb8994970000000000000000f9f973a40000000000000000f8a38409 * 2 ^ 480 +
                (0x0000000000000000f7877b230000000000000000f6a6a5d2000000000000 * 2 ^ 240 +
                  0x0000f5fc079b0000000000000000f589c6440000000000000000f551e544)))) *
          2 ^ 2400 +
        (((0x0000000000000000f551e5440000000000000000f589c644000000000000 * 2 ^ 240 +
                  0x0000f5fc079b0000000000000000f6a6a5d20000000000000000f7877b23) *
                2 ^ 720 +
              (0x0000000000000000f8a384090000000000000000f9f973a4000000000000 * 2 ^ 480 +
                (0x0000fb8994970000000000000000fd50bd650000000000000000ff53f9c4 * 2 ^ 240 +
                  0x00000000000000010190c4c20000000000000001040bc1df000000000000))) *
            2 ^ 1200 +
          ((0x000106c14f67000000000000000109b3073600000000000000010ce05bc4 * 2 ^ 240 +
                0x0000000000000001104ccace000000000000000113fb0a5a000000000000) *
              2 ^ 720 +
            (0x000117e603c200000000000000011c10e1090000000000000001207cccf6 * 2 ^ 480 +
              (0x0000000000000001252e1c8b00000000000000012a2126e8000000000000 * 2 ^ 240 +
                0x00012f597f0e000000000000000134d6d15e00000000000000013a9b83ed))))) *
      2 ^ 4800 +
    ((((0x000000000000000140a8e3c30000000000000001470027b9000000000000 * 2 ^ 240 +
                  0x00014da4770d00000000000000015492bc8500000000000000015bd06980) *
                2 ^ 720 +
              (0x00000000000000016333822900000000000000016afdc2d1000000000000 * 2 ^ 480 +
                (0x00017348940900000000000000017bf0a6d1000000000000000184e58938 * 2 ^ 240 +
                  0x00000000000000018e24761d000000000000000197b4297a000000000000))) *
            2 ^ 1200 +
          ((0x0001a1a110f00000000000000001abee41c70000000000000001b69ef863 * 2 ^ 240 +
                0x0000000000000001c1bc5df90000000000000001cd4431c9000000000000) *
              2 ^ 720 +
            (0x0001d93705a60000000000000001e5935de40000000000000001f25f6ad8 * 2 ^ 480 +
              (0x0000000000000001ff9cf97300000000000000020d4cca3a000000000000 * 2 ^ 240 +
                0x00021b76991e00000000000000022a1bdd890000000000000002393fbf30)))) *
        2 ^ 2400 +
      (((0x000000000000000248eb5ed80000000000000002591ec749000000000000 * 2 ^ 240 +
                0x000269dbeade00000000000000027b29b1ff00000000000000028d079db3) *
              2 ^ 720 +
            (0x00000000000000029f7cb0f00000000000000002b2889636000000000000 * 2 ^ 480 +
              (0x0002c634264b0000000000000002da8224330000000000000002ef78e074 * 2 ^ 240 +
                0x0000000000000003051d149900000000000000031b75e5ef000000000000))) *
          2 ^ 1200 +
        ((0x00033288443b00000000000000034a562e0b000000000000000362e8bc32 * 2 ^ 240 +
              0x00000000000000037c419d910000000000000003966b04dd000000000000) *
            2 ^ 720 +
          (0x0003b1b6ddb90000000000000003cdefaafc0000000000000003ea612495 * 2 ^ 480 +
            (0x000000000000000407887915000000000000000425b2ac28000000000000 * 2 ^ 240 +
              0x000444e1de6f000000000000000464cfe5910000000000000004862ee594))))))

/-- Magnitude block 2 of the packed heights for mid row 4,
starting at bit 19200 of the signed polynomial's absolute value. -/
private def midRow4Part2 : ℤ :=
  (((((0xfffffffffffffffff8bf3c9600000000000000000eb40264000000000000 * 2 ^ 240 +
                    0x000032e3d686000000000000000066194adc0000000000000000a73bff61) *
                  2 ^ 720 +
                (0x0000000000000000f3d5c58e00000000000000014837092b000000000000 * 2 ^ 480 +
                  (0x0001a01b67d00000000000000001f8eb445f000000000000000250a0b8db * 2 ^ 240 +
                    0x0000000000000002a595d5b30000000000000002f712b645000000000000))) *
              2 ^ 1200 +
            ((0x000345f0251a0000000000000003922e3ba70000000000000003db744125 * 2 ^ 240 +
                  0x000000000000000421b965f0000000000000000464faf62a000000000000) *
                2 ^ 720 +
              (0x0004a52600e50000000000000004e214e7aa00000000000000051bc5e585 * 2 ^ 480 +
                (0x000000000000000551f6badd000000000000000584795f41000000000000 * 2 ^ 240 +
                  0x0005b32756c30000000000000005dddc3c750000000000000006046e2c80)))) *
          2 ^ 2400 +
        (((0x000000000000000626abc09800000000000000064482da71000000000000 * 2 ^ 240 +
                  0x00065df0bab7000000000000000672f7c77a0000000000000006838c65a5) *
                2 ^ 720 +
              (0x00000000000000068f96c3f100000000000000069713f82b000000000000 * 2 ^ 480 +
                (0x000699ea0b9100000000000000069817ad8d000000000000000691a7fcad * 2 ^ 240 +
                  0x0000000000000006868de442000000000000000676b4b4be000000000000))) *
            2 ^ 1200 +
          ((0x00066223f17600000000000000064906f7ef00000000000000062b9394b8 * 2 ^ 240 +
                0x00000000000000060a03a1900000000000000005e4d43387000000000000) *
              2 ^ 720 +
            (0x0005bd1abd28000000000000000593f26c4a00000000000000056a622f8b * 2 ^ 480 +
              (0x0000000000000005414fb61b0000000000000005194c7a3c000000000000 * 2 ^ 240 +
                0x0004f29a9df50000000000000004cd46fc720000000000000004a9350679))))) *
      2 ^ 4800 +
    ((((0x0000000000000004862ee594000000000000000464cfe591000000000000 * 2 ^ 240 +
                  0x000444e1de6f000000000000000425b2ac28000000000000000407887915) *
                2 ^ 720 +
              (0x0000000000000003ea6124950000000000000003cdefaafc000000000000 * 2 ^ 480 +
                (0x0003b1b6ddb90000000000000003966b04dd00000000000000037c419d91 * 2 ^ 240 +
                  0x000000000000000362e8bc3200000000000000034a562e0b000000000000))) *
            2 ^ 1200 +
          ((0x00033288443b00000000000000031b75e5ef0000000000000003051d1499 * 2 ^ 240 +
                0x0000000000000002ef78e0740000000000000002da822433000000000000) *
              2 ^ 720 +
            (0x0002c634264b0000000000000002b288963600000000000000029f7cb0f0 * 2 ^ 480 +
              (0x00000000000000028d079db300000000000000027b29b1ff000000000000 * 2 ^ 240 +
                0x000269dbeade0000000000000002591ec749000000000000000248eb5ed8)))) *
        2 ^ 2400 +
      (((0x0000000000000002393fbf3000000000000000022a1bdd89000000000000 * 2 ^ 240 +
                0x00021b76991e00000000000000020d4cca3a0000000000000001ff9cf973) *
              2 ^ 720 +
            (0x0000000000000001f25f6ad80000000000000001e5935de4000000000000 * 2 ^ 480 +
              (0x0001d93705a60000000000000001cd4431c90000000000000001c1bc5df9 * 2 ^ 240 +
                0x0000000000000001b69ef8630000000000000001abee41c7000000000000))) *
          2 ^ 1200 +
        ((0x0001a1a110f0000000000000000197b4297a00000000000000018e24761d * 2 ^ 240 +
              0x000000000000000184e5893800000000000000017bf0a6d1000000000000) *
            2 ^ 720 +
          (0x00017348940900000000000000016afdc2d1000000000000000163338229 * 2 ^ 480 +
            (0x00000000000000015bd0698000000000000000015492bc85000000000000 * 2 ^ 240 +
              0x00014da4770d0000000000000001470027b9000000000000000140a8e3c3))))))

/-- Magnitude block 3 of the packed heights for mid row 4,
starting at bit 28800 of the signed polynomial's absolute value. -/
private def midRow4Part3 : ℤ :=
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
    ((((0x00000000000000000025a951ffffffffffffffffff531b86000000000000 * 2 ^ 240 +
                  0x0000003736760000000000000000007ad5ea00000000000000000025d889) *
                2 ^ 720 +
              (0xfffffffffffffffffff6d772ffffffffffffffffffb7f3e9ffffffffffff * 2 ^ 480 +
                (0xfffffff5a40affffffffffffffffffd5da6a0000000000000000000692f1 * 2 ^ 240 +
                  0x0000000000000000001bc67e0000000000000000000e8443000000000000))) *
            2 ^ 1200 +
          ((0x0000001aacd00000000000000000000b8dfc00000000000000000009e91d * 2 ^ 240 +
                0xfffffffffffffffffffa8457ffffffffffffffffffe5e7c5ffffffffffff) *
              2 ^ 720 +
            (0xffffffe67f5dffffffffffffffffffdda33dffffffffffffffffffe8138f * 2 ^ 480 +
              (0x0000000000000000001434a70000000000000000002aae1d000000000000 * 2 ^ 240 +
                0x00000033a699000000000000000000342f0800000000000000000015e706)))) *
        2 ^ 2400 +
      (((0xffffffffffffffffffe5d3c3ffffffffffffffffffbe4b16ffffffffffff * 2 ^ 240 +
                0xffffffa37cc9ffffffffffffffffffa6451affffffffffffffffffe4e923) *
              2 ^ 720 +
            (0x0000000000000000003fd5d80000000000000000008143d6000000000000 * 2 ^ 480 +
              (0x000000a83ef000000000000000000094ab1b0000000000000000001a1ece * 2 ^ 240 +
                0xffffffffffffffffff8b50f1ffffffffffffffffff2d80fcffffffffffff))) *
          2 ^ 1200 +
        ((0xffffff278494ffffffffffffffffffa2e2a6000000000000000000b5cc89 * 2 ^ 240 +
              0x000000000000000002167a6100000000000000000360de24000000000000) *
            2 ^ 720 +
          (0x00000403f6760000000000000000034c44d0000000000000000000d61c7a * 2 ^ 480 +
            (0xfffffffffffffffffc957a67fffffffffffffffff6fa1dd9ffffffffffff * 2 ^ 240 +
              0xfffff128af9cffffffffffffffffed3a31b5ffffffffffffffffeea13971))))))

/-- The 350 mirrored heights of mid row 4 evaluated at 2^96.
Each entry combines 6 consecutive original heights. -/
private def midRow4Packed : ℤ :=
  (midRow4Part0 * 2 ^ 0 + midRow4Part1 * 2 ^ 9600 + midRow4Part2 * 2 ^ 19200 +
    midRow4Part3 * 2 ^ 28800)

/-- Row 4 of the mid comparisons, with stride 6, energy, drop bound
and the outward integer bound on the scaled gamma correction. -/
def midRow4 : ShortRow :=
  ⟨350, 6, midRow4Packed, 28352056209, 359959485204943571906508, 1041637291285504417375, 1,
    -1444491708444924014231991⟩

-- The finite sums and symmetry check visit up to 2100 entries.
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
-- Decode signed digits and check the grouped gamma contribution in the kernel.
/-- The energy, normalized knots and gamma estimate of mid row 4 follow
from checking the packed square, the height bound and the signed products. -/
theorem mid_row_4_valid : midRow4.Valid := by exact ShortRow.valid_of_check (by decide +kernel)

end PseudoPrime.PrimeTestBounds.MillerRabin
