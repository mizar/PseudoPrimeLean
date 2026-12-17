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

/-- Magnitude block 0 of the packed heights for mid row 12,
starting at bit 0 of the signed polynomial's absolute value. -/
private def midRow12Part0 : ℤ :=
  (((((0xfffffffffffffffc2bb00258fffffffffffffffc0e8f1adeffffffffffff * 2 ^ 240 +
                    0xfffbf09dd65efffffffffffffffbd1cd5723fffffffffffffffbb20473e6) *
                  2 ^ 720 +
                (0xfffffffffffffffb90d46840fffffffffffffffb6e634b29ffffffffffff * 2 ^ 480 +
                  (0xfffb4b6038c3fffffffffffffffb27141228fffffffffffffffb01265d46 * 2 ^ 240 +
                    0xfffffffffffffffad9a506edfffffffffffffffab13828b8ffffffffffff))) *
              2 ^ 1200 +
            ((0xfffa87b015bbfffffffffffffffa5d5bfaf1fffffffffffffffa33b96f00 * 2 ^ 240 +
                  0xfffffffffffffffa0bfc9355fffffffffffffff9e7153a69ffffffffffff) *
                2 ^ 720 +
              (0xfff9c5bc321afffffffffffffff9a8778ea4fffffffffffffff98f9b695e * 2 ^ 480 +
                (0xfffffffffffffff97b57acadfffffffffffffff96bca8088ffffffffffff * 2 ^ 240 +
                  0xfff96146457cfffffffffffffff95bf77df9fffffffffffffff95b710dac)))) *
          2 ^ 2400 +
        (((0xfffffffffffffff95f8bafe0fffffffffffffff9686e481fffffffffffff * 2 ^ 240 +
                  0xfff97610343efffffffffffffff98854443bfffffffffffffff99f2dca07) *
                2 ^ 720 +
              (0xfffffffffffffff9ba847341fffffffffffffff9da3ae009ffffffffffff * 2 ^ 480 +
                (0xfff9fe9ce7dbfffffffffffffffa2792301bfffffffffffffffa54bac630 * 2 ^ 240 +
                  0xfffffffffffffffa85d86f08fffffffffffffffabad7d406ffffffffffff))) *
            2 ^ 1200 +
          ((0xfffaf371d819fffffffffffffffb2f59c257fffffffffffffffb6e50a2dc * 2 ^ 240 +
                0xfffffffffffffffbb05248e0fffffffffffffffbf58104efffffffffffff) *
              2 ^ 720 +
            (0xfffc3e0eb33dfffffffffffffffc8a190797fffffffffffffffcd9c6dd68 * 2 ^ 480 +
              (0xfffffffffffffffd2d14dad0fffffffffffffffd83cd5723ffffffffffff * 2 ^ 240 +
                0xfffddd38ed48fffffffffffffffe37f084c3fffffffffffffffe91d3d0b2))))) *
      2 ^ 4800 +
    ((((0xfffffffffffffffee81e2b33ffffffffffffffff37a6a908ffffffffffff * 2 ^ 240 +
                  0xffff7d3318f6ffffffffffffffffb63872d8ffffffffffffffffe12804cb) *
                2 ^ 720 +
              (0xfffffffffffffffffddf033800000000000000000dcf079b000000000000 * 2 ^ 480 +
                (0x0000138ee53d000000000000000012571e5400000000000000000d4b8701 * 2 ^ 240 +
                  0x00000000000000000716109b0000000000000000014d234effffffffffff))) *
            2 ^ 1200 +
          ((0xfffffd64a736fffffffffffffffffb8c6fa3fffffffffffffffffb9a2365 * 2 ^ 240 +
                0xfffffffffffffffffcd2bc4efffffffffffffffffe792460ffffffffffff) *
              2 ^ 720 +
            (0xfffffffd70fa000000000000000000e03ab9000000000000000000fc4fa6 * 2 ^ 480 +
              (0x0000000000000000008e6ebffffffffffffffffffff31d73ffffffffffff * 2 ^ 240 +
                0xffffff647e90ffffffffffffffffff2e1cfcffffffffffffffffff5e4a84)))) *
        2 ^ 2400 +
      (((0xffffffffffffffffffd016bc0000000000000000004894e0000000000000 * 2 ^ 240 +
                0x000000863707000000000000000000775bbd00000000000000000030932d) *
              2 ^ 720 +
            (0xffffffffffffffffffda4811ffffffffffffffffffa05d0fffffffffffff * 2 ^ 480 +
              (0xffffff9847a9ffffffffffffffffffc49b200000000000000000000a748a * 2 ^ 240 +
                0x00000000000000000041e9bb0000000000000000005929ad000000000000))) *
          2 ^ 1200 +
        ((0x0000003af30e0000000000000000000601ceffffffffffffffffffd10d83 * 2 ^ 240 +
              0xffffffffffffffffffb631afffffffffffffffffffc3ba3effffffffffff) *
            2 ^ 720 +
          (0xfffffff36e1b0000000000000000002ab7850000000000000000004903bc * 2 ^ 480 +
            (0x000000000000000000333decfffffffffffffffffff11fedffffffffffff * 2 ^ 240 +
              0xffffffb5a03affffffffffffffffffdc013800000000000000000030ce52))))))

/-- Magnitude block 1 of the packed heights for mid row 12,
starting at bit 9600 of the signed polynomial's absolute value. -/
private def midRow12Part1 : ℤ :=
  (((((0xfffffffffffffffefe72b69cffffffffffffffff03358260ffffffffffff * 2 ^ 240 +
                    0xffff07bdc4c8ffffffffffffffff0c0d45edffffffffffffffff10241f0f) *
                  2 ^ 720 +
                (0xffffffffffffffff14048eeaffffffffffffffff17adc1f7ffffffffffff * 2 ^ 480 +
                  (0xffff1b20c5b2ffffffffffffffff1e606d75ffffffffffffffff216cbb7f * 2 ^ 240 +
                    0xffffffffffffffff24444765ffffffffffffffff26e8c650ffffffffffff))) *
              2 ^ 1200 +
            ((0xffff295c58cfffffffffffffffff2b9d5782ffffffffffffffff2daf8560 * 2 ^ 240 +
                  0xffffffffffffffff2f8ea916ffffffffffffffff313c33aeffffffffffff) *
                2 ^ 720 +
              (0xffff32b9ad97ffffffffffffffff34072701ffffffffffffffff3523bb80 * 2 ^ 480 +
                (0xffffffffffffffff3610f39fffffffffffffffff36cd8f66ffffffffffff * 2 ^ 240 +
                  0xffff375b8d94ffffffffffffffff37ba4dd5ffffffffffffffff37e9f5a3)))) *
          2 ^ 2400 +
        (((0xffffffffffffffff37e9f5a3ffffffffffffffff37ba4dd5ffffffffffff * 2 ^ 240 +
                  0xffff375b8d94ffffffffffffffff36cd8f66ffffffffffffffff3610f39f) *
                2 ^ 720 +
              (0xffffffffffffffff3523bb80ffffffffffffffff34072701ffffffffffff * 2 ^ 480 +
                (0xffff32b9ad97ffffffffffffffff313c33aeffffffffffffffff2f8ea916 * 2 ^ 240 +
                  0xffffffffffffffff2daf8560ffffffffffffffff2b9d5782ffffffffffff))) *
            2 ^ 1200 +
          ((0xffff295c58cfffffffffffffffff26e8c650ffffffffffffffff24444765 * 2 ^ 240 +
                0xffffffffffffffff216cbb7fffffffffffffffff1e606d75ffffffffffff) *
              2 ^ 720 +
            (0xffff1b20c5b2ffffffffffffffff17adc1f7ffffffffffffffff14048eea * 2 ^ 480 +
              (0xffffffffffffffff10241f0fffffffffffffffff0c0d45edffffffffffff * 2 ^ 240 +
                0xffff07bdc4c8ffffffffffffffff03358260fffffffffffffffefe72b69c))))) *
      2 ^ 4800 +
    ((((0xfffffffffffffffef9748fe1fffffffffffffffef439feb2ffffffffffff * 2 ^ 240 +
                  0xfffeeec0d520fffffffffffffffee90adbcbfffffffffffffffee3133653) *
                2 ^ 720 +
              (0xfffffffffffffffedcd96189fffffffffffffffed65ddb5fffffffffffff * 2 ^ 480 +
                (0xfffecf9bfe53fffffffffffffffec89516c6fffffffffffffffec146fa5e * 2 ^ 240 +
                  0xfffffffffffffffeb9af54b0fffffffffffffffeb1cad7dcffffffffffff))) *
            2 ^ 1200 +
          ((0xfffea99ac080fffffffffffffffea11b944afffffffffffffffe984b83e6 * 2 ^ 240 +
                0xfffffffffffffffe8f29066efffffffffffffffe85afc18bffffffffffff) *
              2 ^ 720 +
            (0xfffe7be0f349fffffffffffffffe71d2a9e6fffffffffffffffe677a848b * 2 ^ 480 +
              (0xfffffffffffffffe5c7db13afffffffffffffffe51153d3affffffffffff * 2 ^ 240 +
                0xfffe4554e967fffffffffffffffe39414db4fffffffffffffffe2cd2063a)))) *
        2 ^ 2400 +
      (((0xfffffffffffffffe1ffcbbf7fffffffffffffffe12b931d3ffffffffffff * 2 ^ 240 +
                0xfffe050056f4fffffffffffffffdf6cd01d6fffffffffffffffde81de44b) *
              2 ^ 720 +
            (0xfffffffffffffffdd8ef605cfffffffffffffffdc943a40effffffffffff * 2 ^ 480 +
              (0xfffdb917513bfffffffffffffffda86629a4fffffffffffffffd972db148 * 2 ^ 240 +
                0xfffffffffffffffd8567f31cfffffffffffffffd730e4237ffffffffffff))) *
          2 ^ 1200 +
        ((0xfffd601ad496fffffffffffffffd4c8b4b3cfffffffffffffffd385b0509 * 2 ^ 240 +
              0xfffffffffffffffd238a1d83fffffffffffffffd0e129c75ffffffffffff) *
            2 ^ 720 +
          (0xfffcf7f1f666fffffffffffffffce1214285fffffffffffffffcc996eb40 * 2 ^ 480 +
            (0xfffffffffffffffcb1494594fffffffffffffffc9830243fffffffffffff * 2 ^ 240 +
              0xfffc7e46df73fffffffffffffffc638d1d0cfffffffffffffffc48053ec1))))))

/-- Magnitude block 2 of the packed heights for mid row 12,
starting at bit 19200 of the signed polynomial's absolute value. -/
private def midRow12Part2 : ℤ :=
  (((((0xfffffffffffffffe91d3d0b2fffffffffffffffe37f084c3ffffffffffff * 2 ^ 240 +
                    0xfffddd38ed48fffffffffffffffd83cd5723fffffffffffffffd2d14dad0) *
                  2 ^ 720 +
                (0xfffffffffffffffcd9c6dd68fffffffffffffffc8a190797ffffffffffff * 2 ^ 480 +
                  (0xfffc3e0eb33dfffffffffffffffbf58104effffffffffffffffbb05248e0 * 2 ^ 240 +
                    0xfffffffffffffffb6e50a2dcfffffffffffffffb2f59c257ffffffffffff))) *
              2 ^ 1200 +
            ((0xfffaf371d819fffffffffffffffabad7d406fffffffffffffffa85d86f08 * 2 ^ 240 +
                  0xfffffffffffffffa54bac630fffffffffffffffa2792301bffffffffffff) *
                2 ^ 720 +
              (0xfff9fe9ce7dbfffffffffffffff9da3ae009fffffffffffffff9ba847341 * 2 ^ 480 +
                (0xfffffffffffffff99f2dca07fffffffffffffff98854443bffffffffffff * 2 ^ 240 +
                  0xfff97610343efffffffffffffff9686e481ffffffffffffffff95f8bafe0)))) *
          2 ^ 2400 +
        (((0xfffffffffffffff95b710dacfffffffffffffff95bf77df9ffffffffffff * 2 ^ 240 +
                  0xfff96146457cfffffffffffffff96bca8088fffffffffffffff97b57acad) *
                2 ^ 720 +
              (0xfffffffffffffff98f9b695efffffffffffffff9a8778ea4ffffffffffff * 2 ^ 480 +
                (0xfff9c5bc321afffffffffffffff9e7153a69fffffffffffffffa0bfc9355 * 2 ^ 240 +
                  0xfffffffffffffffa33b96f00fffffffffffffffa5d5bfaf1ffffffffffff))) *
            2 ^ 1200 +
          ((0xfffa87b015bbfffffffffffffffab13828b8fffffffffffffffad9a506ed * 2 ^ 240 +
                0xfffffffffffffffb01265d46fffffffffffffffb27141228ffffffffffff) *
              2 ^ 720 +
            (0xfffb4b6038c3fffffffffffffffb6e634b29fffffffffffffffb90d46840 * 2 ^ 480 +
              (0xfffffffffffffffbb20473e6fffffffffffffffbd1cd5723ffffffffffff * 2 ^ 240 +
                0xfffbf09dd65efffffffffffffffc0e8f1adefffffffffffffffc2bb00258))))) *
      2 ^ 4800 +
    ((((0xfffffffffffffffc48053ec1fffffffffffffffc638d1d0cffffffffffff * 2 ^ 240 +
                  0xfffc7e46df73fffffffffffffffc9830243ffffffffffffffffcb1494594) *
                2 ^ 720 +
              (0xfffffffffffffffcc996eb40fffffffffffffffce1214285ffffffffffff * 2 ^ 480 +
                (0xfffcf7f1f666fffffffffffffffd0e129c75fffffffffffffffd238a1d83 * 2 ^ 240 +
                  0xfffffffffffffffd385b0509fffffffffffffffd4c8b4b3cffffffffffff))) *
            2 ^ 1200 +
          ((0xfffd601ad496fffffffffffffffd730e4237fffffffffffffffd8567f31c * 2 ^ 240 +
                0xfffffffffffffffd972db148fffffffffffffffda86629a4ffffffffffff) *
              2 ^ 720 +
            (0xfffdb917513bfffffffffffffffdc943a40efffffffffffffffdd8ef605c * 2 ^ 480 +
              (0xfffffffffffffffde81de44bfffffffffffffffdf6cd01d6ffffffffffff * 2 ^ 240 +
                0xfffe050056f4fffffffffffffffe12b931d3fffffffffffffffe1ffcbbf7)))) *
        2 ^ 2400 +
      (((0xfffffffffffffffe2cd2063afffffffffffffffe39414db4ffffffffffff * 2 ^ 240 +
                0xfffe4554e967fffffffffffffffe51153d3afffffffffffffffe5c7db13a) *
              2 ^ 720 +
            (0xfffffffffffffffe677a848bfffffffffffffffe71d2a9e6ffffffffffff * 2 ^ 480 +
              (0xfffe7be0f349fffffffffffffffe85afc18bfffffffffffffffe8f29066e * 2 ^ 240 +
                0xfffffffffffffffe984b83e6fffffffffffffffea11b944affffffffffff))) *
          2 ^ 1200 +
        ((0xfffea99ac080fffffffffffffffeb1cad7dcfffffffffffffffeb9af54b0 * 2 ^ 240 +
              0xfffffffffffffffec146fa5efffffffffffffffec89516c6ffffffffffff) *
            2 ^ 720 +
          (0xfffecf9bfe53fffffffffffffffed65ddb5ffffffffffffffffedcd96189 * 2 ^ 480 +
            (0xfffffffffffffffee3133653fffffffffffffffee90adbcbffffffffffff * 2 ^ 240 +
              0xfffeeec0d520fffffffffffffffef439feb2fffffffffffffffef9748fe1))))))

/-- Magnitude block 3 of the packed heights for mid row 12,
starting at bit 28800 of the signed polynomial's absolute value. -/
private def midRow12Part3 : ℤ :=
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
    ((((0x00000000000000000030ce51ffffffffffffffffffdc0137ffffffffffff * 2 ^ 240 +
                  0xffffffb5a03afffffffffffffffffff11fee000000000000000000333ded) *
                2 ^ 720 +
              (0x0000000000000000004903bc0000000000000000002ab784ffffffffffff * 2 ^ 480 +
                (0xfffffff36e1affffffffffffffffffc3ba3effffffffffffffffffb631af * 2 ^ 240 +
                  0xffffffffffffffffffd10d840000000000000000000601cf000000000000))) *
            2 ^ 1200 +
          ((0x0000003af30e0000000000000000005929ad00000000000000000041e9bb * 2 ^ 240 +
                0x0000000000000000000a7489ffffffffffffffffffc49b1fffffffffffff) *
              2 ^ 720 +
            (0xffffff9847a9ffffffffffffffffffa05d0fffffffffffffffffffda4812 * 2 ^ 480 +
              (0x00000000000000000030932e000000000000000000775bbd000000000000 * 2 ^ 240 +
                0x0000008637070000000000000000004894dfffffffffffffffffffd016bb)))) *
        2 ^ 2400 +
      (((0xffffffffffffffffff5e4a84ffffffffffffffffff2e1cfcffffffffffff * 2 ^ 240 +
                0xffffff647e90fffffffffffffffffff31d740000000000000000008e6ec0) *
              2 ^ 720 +
            (0x000000000000000000fc4fa6000000000000000000e03ab8ffffffffffff * 2 ^ 480 +
              (0xfffffffd70f9fffffffffffffffffe792460fffffffffffffffffcd2bc4e * 2 ^ 240 +
                0xfffffffffffffffffb9a2365fffffffffffffffffb8c6fa3ffffffffffff))) *
          2 ^ 1200 +
        ((0xfffffd64a7370000000000000000014d234f00000000000000000716109b * 2 ^ 240 +
              0x00000000000000000d4b8701000000000000000012571e54000000000000) *
            2 ^ 720 +
          (0x0000138ee53d00000000000000000dcf079afffffffffffffffffddf0337 * 2 ^ 480 +
            (0xffffffffffffffffe12804cbffffffffffffffffb63872d8ffffffffffff * 2 ^ 240 +
              0xffff7d3318f6ffffffffffffffff37a6a908fffffffffffffffee81e2b33))))))

/-- The 350 mirrored heights of mid row 12 evaluated at 2^96.
Each entry combines 6 consecutive original heights. -/
private def midRow12Packed : ℤ :=
  -(midRow12Part0 * 2 ^ 0 + midRow12Part1 * 2 ^ 9600 + midRow12Part2 * 2 ^ 19200 +
      midRow12Part3 * 2 ^ 28800)

/-- Row 12 of the mid comparisons, with stride 6, energy, drop bound
and the outward integer bound on the scaled gamma correction. -/
def midRow12 : ShortRow :=
  ⟨350, 6, midRow12Packed, 28530635347, 359958441357386981465952, 1062814602106327463191, 1,
    -1430504354321907033827077⟩

-- The finite sums and symmetry check visit up to 2100 entries.
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
-- Decode signed digits and check the grouped gamma contribution in the kernel.
/-- The energy, normalized knots and gamma estimate of mid row 12 follow
from checking the packed square, the height bound and the signed products. -/
theorem mid_row_12_valid : midRow12.Valid := by exact ShortRow.valid_of_check (by decide +kernel)

/-- Magnitude block 0 of the packed heights for mid row 13,
starting at bit 0 of the signed polynomial's absolute value. -/
private def midRow13Part0 : ℤ :=
  (((((0x0000000000000003bc8203130000000000000003d8fa8062000000000000 * 2 ^ 240 +
                    0x0003f64055a20000000000000004145e4e8900000000000000043362e805) *
                  2 ^ 720 +
                (0x00000000000000045362e5930000000000000004748a6da4000000000000 * 2 ^ 480 +
                  (0x0004979d14b20000000000000004bb6e59260000000000000004dfef781f * 2 ^ 240 +
                    0x000000000000000505dd4e7f00000000000000052d632824000000000000))) *
              2 ^ 1200 +
            ((0x0005562351bc00000000000000057f29530c0000000000000005a90e5f43 * 2 ^ 240 +
                  0x0000000000000005d2bf13b50000000000000005fa97f145000000000000) *
                2 ^ 720 +
              (0x00061f63d52c000000000000000640508f5100000000000000065ce15258 * 2 ^ 480 +
                (0x000000000000000674d9160500000000000000068821694f000000000000 * 2 ^ 240 +
                  0x000696ab19450000000000000006a07b7a290000000000000006a55aaff8)))) *
          2 ^ 2400 +
        (((0x0000000000000006a52c1b7f0000000000000006a03774b2000000000000 * 2 ^ 240 +
                  0x0006968c4bd90000000000000006882d985400000000000000067528760c) *
                2 ^ 720 +
              (0x00000000000000065d90b8180000000000000006416f1327000000000000 * 2 ^ 480 +
                (0x000620c99fd80000000000000005fb9cb1c30000000000000005d1e6556f * 2 ^ 240 +
                  0x0000000000000005a3f37a5a00000000000000057219236e000000000000))) *
            2 ^ 1200 +
          ((0x00053c81718a00000000000000050355395e0000000000000004c6d7b843 * 2 ^ 240 +
                0x00000000000000048739224d0000000000000004447ed46d000000000000) *
              2 ^ 720 +
            (0x0003fe8957070000000000000003b51c56eb00000000000000036813c239 * 2 ^ 480 +
              (0x0000000000000003175a21720000000000000002c3309caa000000000000 * 2 ^ 240 +
                0x00026bd7edbc00000000000000021221b6bf0000000000000001b7924819))))) *
      2 ^ 4800 +
    ((((0x00000000000000015e54e7f50000000000000001091e6eef000000000000 * 2 ^ 240 +
                  0x0000bb212c280000000000000000778c7a96000000000000000040e46485) *
                2 ^ 720 +
              (0x00000000000000001889b1d0fffffffffffffffffe56ae2dffffffffffff * 2 ^ 480 +
                (0xfffff06cd403ffffffffffffffffec0b652bffffffffffffffffee0aeddc * 2 ^ 240 +
                  0xfffffffffffffffff360d907fffffffffffffffff995e032ffffffffffff))) *
            2 ^ 1200 +
          ((0xffffff455510000000000000000003046308000000000000000004b901f3 * 2 ^ 240 +
                0x000000000000000004a6536000000000000000000361ef5d000000000000) *
              2 ^ 720 +
            (0x00000188e27dffffffffffffffffffe5a6effffffffffffffffffee99e58 * 2 ^ 480 +
              (0xfffffffffffffffffead5299ffffffffffffffffff164897ffffffffffff * 2 ^ 240 +
                0xffffffe9a87600000000000000000097a58a000000000000000000ecf26e)))) *
        2 ^ 2400 +
      (((0x000000000000000000d8d7320000000000000000006d5d96ffffffffffff * 2 ^ 240 +
                0xffffffd7f453ffffffffffffffffff874ad2ffffffffffffffffff76e662) *
              2 ^ 720 +
            (0xffffffffffffffffff9d3ce6fffffffffffffffffff9cb0b000000000000 * 2 ^ 480 +
              (0x00000047173f0000000000000000005b13a1000000000000000000499267 * 2 ^ 240 +
                0x00000000000000000021c6a9ffffffffffffffffffe43902ffffffffffff))) *
          2 ^ 1200 +
        ((0xffffffc4538cffffffffffffffffffcda3c6ffffffffffffffffffe739ba * 2 ^ 240 +
              0x0000000000000000000331e40000000000000000001cbb94000000000000) *
            2 ^ 720 +
          (0x00000020fb770000000000000000000659de00000000000000000002128d * 2 ^ 480 +
            (0xfffffffffffffffffffb30cb0000000000000000000f3548ffffffffffff * 2 ^ 240 +
              0xfffffffed641ffffffffffffffffffc638620000000000000000001fe5b7))))))

/-- Magnitude block 1 of the packed heights for mid row 13,
starting at bit 9600 of the signed polynomial's absolute value. -/
private def midRow13Part1 : ℤ :=
  (((((0x0000000000000000fb2d6e3f0000000000000000f6878766000000000000 * 2 ^ 240 +
                    0x0000f21a711e0000000000000000ede4392b0000000000000000e9e5644b) *
                  2 ^ 720 +
                (0x0000000000000000e61b66d00000000000000000e287d4a9000000000000 * 2 ^ 480 +
                  (0x0000df2935b70000000000000000dbfc54bc0000000000000000d901a9e4 * 2 ^ 240 +
                    0x0000000000000000d63a74990000000000000000d3a4e383000000000000))) *
              2 ^ 1200 +
            ((0x0000d13ea9520000000000000000cf0a36b50000000000000000cd03e86b * 2 ^ 240 +
                  0x0000000000000000cb3014f90000000000000000c98c999b000000000000) *
                2 ^ 720 +
              (0x0000c8186eab0000000000000000c6d25bd60000000000000000c5bc29a7 * 2 ^ 480 +
                (0x0000000000000000c4d3fade0000000000000000c41be8c7000000000000 * 2 ^ 240 +
                  0x0000c39176640000000000000000c3351b480000000000000000c3067387)))) *
          2 ^ 2400 +
        (((0x0000000000000000c30673870000000000000000c3351b48000000000000 * 2 ^ 240 +
                  0x0000c39176640000000000000000c41be8c70000000000000000c4d3fade) *
                2 ^ 720 +
              (0x0000000000000000c5bc29a70000000000000000c6d25bd6000000000000 * 2 ^ 480 +
                (0x0000c8186eab0000000000000000c98c999b0000000000000000cb3014f9 * 2 ^ 240 +
                  0x0000000000000000cd03e86b0000000000000000cf0a36b5000000000000))) *
            2 ^ 1200 +
          ((0x0000d13ea9520000000000000000d3a4e3830000000000000000d63a7499 * 2 ^ 240 +
                0x0000000000000000d901a9e40000000000000000dbfc54bc000000000000) *
              2 ^ 720 +
            (0x0000df2935b70000000000000000e287d4a90000000000000000e61b66d0 * 2 ^ 480 +
              (0x0000000000000000e9e5644b0000000000000000ede4392b000000000000 * 2 ^ 240 +
                0x0000f21a711e0000000000000000f68787660000000000000000fb2d6e3f))))) *
      2 ^ 4800 +
    ((((0x0000000000000001000d556100000000000000010528cbdd000000000000 * 2 ^ 240 +
                  0x00010a8163c400000000000000011014c1ee000000000000000115e8532d) *
                2 ^ 720 +
              (0x00000000000000011bfcba6100000000000000012250abff000000000000 * 2 ^ 480 +
                (0x000128e9542b00000000000000012fc54b5a000000000000000136e6e509 * 2 ^ 240 +
                  0x00000000000000013e5072e50000000000000001460542eb000000000000))) *
            2 ^ 1200 +
          ((0x00014e0329c00000000000000001564e3e2300000000000000015ee80d4e * 2 ^ 240 +
                0x000000000000000167d25cfc00000000000000017111ae81000000000000) *
              2 ^ 720 +
            (0x00017aa47fe20000000000000001848e867d00000000000000018ed1d452 * 2 ^ 480 +
              (0x00000000000000019930e3720000000000000001a4132edd000000000000 * 2 ^ 240 +
                0x0001af9d33a30000000000000001bb8e4b8e0000000000000001c7d2dabd)))) *
        2 ^ 2400 +
      (((0x0000000000000001d46c32510000000000000001e162b17c000000000000 * 2 ^ 240 +
                0x0001eebfcc1a0000000000000001fc8ebc7400000000000000020ad67e8e) *
              2 ^ 720 +
            (0x0000000000000002199fdb3a000000000000000228e90e61000000000000 * 2 ^ 480 +
              (0x000238b4f37c0000000000000002490565ca000000000000000259d9645e * 2 ^ 240 +
                0x00000000000000026b34594800000000000000027d1bc5b7000000000000))) *
          2 ^ 1200 +
        ((0x00028f95d9890000000000000002a2a665c90000000000000002b65538ac * 2 ^ 240 +
              0x0000000000000002caa357460000000000000002df97d9a9000000000000) *
            2 ^ 720 +
          (0x0002f5341db400000000000000030b7c9dcb000000000000000322777b1c * 2 ^ 480 +
            (0x00000000000000033a2d63e8000000000000000352a66495000000000000 * 2 ^ 240 +
              0x00036be95f82000000000000000385f93b270000000000000003a0d6690e))))))

/-- Magnitude block 2 of the packed heights for mid row 13,
starting at bit 19200 of the signed polynomial's absolute value. -/
private def midRow13Part2 : ℤ :=
  (((((0x0000000000000001b792481900000000000000021221b6bf000000000000 * 2 ^ 240 +
                    0x00026bd7edbc0000000000000002c3309caa0000000000000003175a2172) *
                  2 ^ 720 +
                (0x00000000000000036813c2390000000000000003b51c56eb000000000000 * 2 ^ 480 +
                  (0x0003fe8957070000000000000004447ed46d00000000000000048739224d * 2 ^ 240 +
                    0x0000000000000004c6d7b84300000000000000050355395e000000000000))) *
              2 ^ 1200 +
            ((0x00053c81718a00000000000000057219236e0000000000000005a3f37a5a * 2 ^ 240 +
                  0x0000000000000005d1e6556f0000000000000005fb9cb1c3000000000000) *
                2 ^ 720 +
              (0x000620c99fd80000000000000006416f132700000000000000065d90b818 * 2 ^ 480 +
                (0x00000000000000067528760c0000000000000006882d9854000000000000 * 2 ^ 240 +
                  0x0006968c4bd90000000000000006a03774b20000000000000006a52c1b7f)))) *
          2 ^ 2400 +
        (((0x0000000000000006a55aaff80000000000000006a07b7a29000000000000 * 2 ^ 240 +
                  0x000696ab194500000000000000068821694f000000000000000674d91605) *
                2 ^ 720 +
              (0x00000000000000065ce15258000000000000000640508f51000000000000 * 2 ^ 480 +
                (0x00061f63d52c0000000000000005fa97f1450000000000000005d2bf13b5 * 2 ^ 240 +
                  0x0000000000000005a90e5f4300000000000000057f29530c000000000000))) *
            2 ^ 1200 +
          ((0x0005562351bc00000000000000052d632824000000000000000505dd4e7f * 2 ^ 240 +
                0x0000000000000004dfef781f0000000000000004bb6e5926000000000000) *
              2 ^ 720 +
            (0x0004979d14b20000000000000004748a6da400000000000000045362e593 * 2 ^ 480 +
              (0x00000000000000043362e8050000000000000004145e4e89000000000000 * 2 ^ 240 +
                0x0003f64055a20000000000000003d8fa80620000000000000003bc820313))))) *
      2 ^ 4800 +
    ((((0x0000000000000003a0d6690e000000000000000385f93b27000000000000 * 2 ^ 240 +
                  0x00036be95f82000000000000000352a6649500000000000000033a2d63e8) *
                2 ^ 720 +
              (0x000000000000000322777b1c00000000000000030b7c9dcb000000000000 * 2 ^ 480 +
                (0x0002f5341db40000000000000002df97d9a90000000000000002caa35746 * 2 ^ 240 +
                  0x0000000000000002b65538ac0000000000000002a2a665c9000000000000))) *
            2 ^ 1200 +
          ((0x00028f95d98900000000000000027d1bc5b700000000000000026b345948 * 2 ^ 240 +
                0x000000000000000259d9645e0000000000000002490565ca000000000000) *
              2 ^ 720 +
            (0x000238b4f37c000000000000000228e90e610000000000000002199fdb3a * 2 ^ 480 +
              (0x00000000000000020ad67e8e0000000000000001fc8ebc74000000000000 * 2 ^ 240 +
                0x0001eebfcc1a0000000000000001e162b17c0000000000000001d46c3251)))) *
        2 ^ 2400 +
      (((0x0000000000000001c7d2dabd0000000000000001bb8e4b8e000000000000 * 2 ^ 240 +
                0x0001af9d33a30000000000000001a4132edd00000000000000019930e372) *
              2 ^ 720 +
            (0x00000000000000018ed1d4520000000000000001848e867d000000000000 * 2 ^ 480 +
              (0x00017aa47fe200000000000000017111ae81000000000000000167d25cfc * 2 ^ 240 +
                0x00000000000000015ee80d4e0000000000000001564e3e23000000000000))) *
          2 ^ 1200 +
        ((0x00014e0329c00000000000000001460542eb00000000000000013e5072e5 * 2 ^ 240 +
              0x000000000000000136e6e50900000000000000012fc54b5a000000000000) *
            2 ^ 720 +
          (0x000128e9542b00000000000000012250abff00000000000000011bfcba61 * 2 ^ 480 +
            (0x000000000000000115e8532d00000000000000011014c1ee000000000000 * 2 ^ 240 +
              0x00010a8163c400000000000000010528cbdd0000000000000001000d5561))))))

/-- Magnitude block 3 of the packed heights for mid row 13,
starting at bit 28800 of the signed polynomial's absolute value. -/
private def midRow13Part3 : ℤ :=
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
    ((((0x0000000000000000001fe5b6ffffffffffffffffffc63861ffffffffffff * 2 ^ 240 +
                  0xfffffffed6420000000000000000000f3548fffffffffffffffffffb30cb) *
                2 ^ 720 +
              (0x00000000000000000002128e0000000000000000000659de000000000000 * 2 ^ 480 +
                (0x00000020fb770000000000000000001cbb940000000000000000000331e3 * 2 ^ 240 +
                  0xffffffffffffffffffe739b9ffffffffffffffffffcda3c6ffffffffffff))) *
            2 ^ 1200 +
          ((0xffffffc4538cffffffffffffffffffe4390300000000000000000021c6aa * 2 ^ 240 +
                0x0000000000000000004992670000000000000000005b13a1000000000000) *
              2 ^ 720 +
            (0x00000047173efffffffffffffffffff9cb0affffffffffffffffff9d3ce6 * 2 ^ 480 +
              (0xffffffffffffffffff76e662ffffffffffffffffff874ad2ffffffffffff * 2 ^ 240 +
                0xffffffd7f4540000000000000000006d5d97000000000000000000d8d732)))) *
        2 ^ 2400 +
      (((0x000000000000000000ecf26e00000000000000000097a589ffffffffffff * 2 ^ 240 +
                0xffffffe9a875ffffffffffffffffff164897fffffffffffffffffead5299) *
              2 ^ 720 +
            (0xfffffffffffffffffee99e58ffffffffffffffffffe5a6f0000000000000 * 2 ^ 480 +
              (0x00000188e27e00000000000000000361ef5d000000000000000004a65360 * 2 ^ 240 +
                0x000000000000000004b901f3000000000000000003046307ffffffffffff))) *
          2 ^ 1200 +
        ((0xffffff45550ffffffffffffffffff995e032fffffffffffffffff360d907 * 2 ^ 240 +
              0xffffffffffffffffee0aeddcffffffffffffffffec0b652bffffffffffff) *
            2 ^ 720 +
          (0xfffff06cd403fffffffffffffffffe56ae2e00000000000000001889b1d1 * 2 ^ 480 +
            (0x000000000000000040e464850000000000000000778c7a96000000000000 * 2 ^ 240 +
              0x0000bb212c280000000000000001091e6eef00000000000000015e54e7f5))))))

/-- The 350 mirrored heights of mid row 13 evaluated at 2^96.
Each entry combines 6 consecutive original heights. -/
private def midRow13Packed : ℤ :=
  (midRow13Part0 * 2 ^ 0 + midRow13Part1 * 2 ^ 9600 + midRow13Part2 * 2 ^ 19200 +
    midRow13Part3 * 2 ^ 28800)

/-- Row 13 of the mid comparisons, with stride 6, energy, drop bound
and the outward integer bound on the scaled gamma correction. -/
def midRow13 : ShortRow :=
  ⟨350, 6, midRow13Packed, 28543987704, 359958360189121639439208, 1064824480979934131121, 1,
    -1429054148776521982360803⟩

-- The finite sums and symmetry check visit up to 2100 entries.
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
-- Decode signed digits and check the grouped gamma contribution in the kernel.
/-- The energy, normalized knots and gamma estimate of mid row 13 follow
from checking the packed square, the height bound and the signed products. -/
theorem mid_row_13_valid : midRow13.Valid := by exact ShortRow.valid_of_check (by decide +kernel)

/-- Magnitude block 0 of the packed heights for mid row 14,
starting at bit 0 of the signed polynomial's absolute value. -/
private def midRow14Part0 : ℤ :=
  (((((0xfffffffffffffffeb4dc81aefffffffffffffffeaffe8959ffffffffffff * 2 ^ 240 +
                    0xfffeaa493094fffffffffffffffea3b8fe7afffffffffffffffe9c4aacaf) *
                  2 ^ 720 +
                (0xfffffffffffffffe93f6c378fffffffffffffffe8abc80bbffffffffffff * 2 ^ 480 +
                  (0xfffe80912cd6fffffffffffffffe75707cf8fffffffffffffffe69546605 * 2 ^ 240 +
                    0xfffffffffffffffe5c33eab7fffffffffffffffe4e04a99fffffffffffff))) *
              2 ^ 1200 +
            ((0xfffe3ec29ab1fffffffffffffffe2e5ed214fffffffffffffffe1cd14f0b * 2 ^ 240 +
                  0xfffffffffffffffe0a0f93fbfffffffffffffffdf60bb645ffffffffffff) *
                2 ^ 720 +
              (0xfffde0b8e1a2fffffffffffffffdca0c20cafffffffffffffffdb1f4713e * 2 ^ 480 +
                (0xfffffffffffffffd986157d6fffffffffffffffd7d47105effffffffffff * 2 ^ 240 +
                  0xfffd608f7ca8fffffffffffffffd427103e0fffffffffffffffd22168145)))) *
          2 ^ 2400 +
        (((0xfffffffffffffffcffdc2527fffffffffffffffcdc01e6bcffffffffffff * 2 ^ 240 +
                  0xfffcb63f6e75fffffffffffffffc8e4b9c8afffffffffffffffc6409d466) *
                2 ^ 720 +
              (0xfffffffffffffffc3771ead3fffffffffffffffc087c32bdffffffffffff * 2 ^ 480 +
                (0xfffbd704639ffffffffffffffffba2de4adcfffffffffffffffb6bdfdd19 * 2 ^ 240 +
                  0xfffffffffffffffb31f3535afffffffffffffffaf50ccef6ffffffffffff))) *
            2 ^ 1200 +
          ((0xfffab4ffc906fffffffffffffffa71800d9efffffffffffffffa2a436eb6 * 2 ^ 240 +
                0xfffffffffffffff9df27bedbfffffffffffffff99047213dffffffffffff) *
              2 ^ 720 +
            (0xfff93dbb36f4fffffffffffffff8e74ee49afffffffffffffff88c52e46a * 2 ^ 480 +
              (0xfffffffffffffff82ae99f54fffffffffffffff7c3cdd442ffffffffffff * 2 ^ 240 +
                0xfff7566d0104fffffffffffffff6e3980d01fffffffffffffff6700a1f85))))) *
      2 ^ 4800 +
    ((((0xfffffffffffffff600bab0b4fffffffffffffff59ed04fe8ffffffffffff * 2 ^ 240 +
                  0xfff54fd38590fffffffffffffff5164bbcf2fffffffffffffff4f35420d5) *
                2 ^ 720 +
              (0xfffffffffffffff4e7adfd80fffffffffffffff4f3a521e8ffffffffffff * 2 ^ 480 +
                (0xfff514b6ca73fffffffffffffff54b3deae2fffffffffffffff59732de2b * 2 ^ 240 +
                  0xfffffffffffffff5f8359a21fffffffffffffff66e83a1e6ffffffffffff))) *
            2 ^ 1200 +
          ((0xfff6f8a1d63efffffffffffffff793bedd02fffffffffffffff83e8a92cc * 2 ^ 240 +
                0xfffffffffffffff8f778f510fffffffffffffff9be6bdc42ffffffffffff) *
              2 ^ 720 +
            (0xfffa9568bd83fffffffffffffffb7dc16d4dfffffffffffffffc7588b413 * 2 ^ 480 +
              (0xfffffffffffffffd732e2c3cfffffffffffffffe631ce4c3ffffffffffff * 2 ^ 240 +
                0xffff2cc8e40bffffffffffffffffbbca32ac0000000000000000098df2f8)))) *
        2 ^ 2400 +
      (((0x000000000000000020ece3fe0000000000000000183172d1000000000000 * 2 ^ 240 +
                0x000006696595fffffffffffffffffa6163d5fffffffffffffffff8727a91) *
              2 ^ 720 +
            (0xfffffffffffffffffc7ea032000000000000000000a86efe000000000000 * 2 ^ 480 +
              (0x000001a7cffa0000000000000000004da55dffffffffffffffffff06622a * 2 ^ 240 +
                0xffffffffffffffffff2e59e30000000000000000001981f4000000000000))) *
          2 ^ 1200 +
        ((0x0000008f3ad2000000000000000000345a51ffffffffffffffffffa7cedc * 2 ^ 240 +
              0xffffffffffffffffffa912a00000000000000000001cf2f7000000000000) *
            2 ^ 720 +
          (0x0000005013010000000000000000000b9969ffffffffffffffffffb961b4 * 2 ^ 480 +
            (0xffffffffffffffffffe7625b0000000000000000003b84fb000000000000 * 2 ^ 240 +
              0x0000000965afffffffffffffffffffd181a0000000000000000000155594))))))

/-- Magnitude block 1 of the packed heights for mid row 14,
starting at bit 9600 of the signed polynomial's absolute value. -/
private def midRow14Part1 : ℤ :=
  (((((0xffffffffffffffffffa7cedd000000000000000000345a52000000000000 * 2 ^ 240 +
                    0x0000008f3ad20000000000000000001981f3ffffffffffffffffff2e59e2) *
                  2 ^ 720 +
                (0xffffffffffffffffff06622b0000000000000000004da55e000000000000 * 2 ^ 480 +
                  (0x000001a7cffa000000000000000000a86efdfffffffffffffffffc7ea031 * 2 ^ 240 +
                    0xfffffffffffffffff8727a91fffffffffffffffffa6163d6000000000000))) *
              2 ^ 1200 +
            ((0x0000066965960000000000000000183172d1000000000000000020ece3fe * 2 ^ 240 +
                  0x0000000000000000098df2f7ffffffffffffffffbbca32abffffffffffff) *
                2 ^ 720 +
              (0xffff2cc8e40bfffffffffffffffe631ce4c3fffffffffffffffd732e2c3c * 2 ^ 480 +
                (0xfffffffffffffffc7588b413fffffffffffffffb7dc16d4dffffffffffff * 2 ^ 240 +
                  0xfffa9568bd83fffffffffffffff9be6bdc42fffffffffffffff8f778f510)))) *
          2 ^ 2400 +
        (((0xfffffffffffffff83e8a92ccfffffffffffffff793bedd02ffffffffffff * 2 ^ 240 +
                  0xfff6f8a1d63efffffffffffffff66e83a1e6fffffffffffffff5f8359a21) *
                2 ^ 720 +
              (0xfffffffffffffff59732de2bfffffffffffffff54b3deae2ffffffffffff * 2 ^ 480 +
                (0xfff514b6ca73fffffffffffffff4f3a521e8fffffffffffffff4e7adfd80 * 2 ^ 240 +
                  0xfffffffffffffff4f35420d5fffffffffffffff5164bbcf2ffffffffffff))) *
            2 ^ 1200 +
          ((0xfff54fd38590fffffffffffffff59ed04fe8fffffffffffffff600bab0b4 * 2 ^ 240 +
                0xfffffffffffffff6700a1f85fffffffffffffff6e3980d01ffffffffffff) *
              2 ^ 720 +
            (0xfff7566d0104fffffffffffffff7c3cdd442fffffffffffffff82ae99f54 * 2 ^ 480 +
              (0xfffffffffffffff88c52e46afffffffffffffff8e74ee49affffffffffff * 2 ^ 240 +
                0xfff93dbb36f4fffffffffffffff99047213dfffffffffffffff9df27bedb))))) *
      2 ^ 4800 +
    ((((0xfffffffffffffffa2a436eb6fffffffffffffffa71800d9effffffffffff * 2 ^ 240 +
                  0xfffab4ffc906fffffffffffffffaf50ccef6fffffffffffffffb31f3535a) *
                2 ^ 720 +
              (0xfffffffffffffffb6bdfdd19fffffffffffffffba2de4adcffffffffffff * 2 ^ 480 +
                (0xfffbd704639ffffffffffffffffc087c32bdfffffffffffffffc3771ead3 * 2 ^ 240 +
                  0xfffffffffffffffc6409d466fffffffffffffffc8e4b9c8affffffffffff))) *
            2 ^ 1200 +
          ((0xfffcb63f6e75fffffffffffffffcdc01e6bcfffffffffffffffcffdc2527 * 2 ^ 240 +
                0xfffffffffffffffd22168145fffffffffffffffd427103e0ffffffffffff) *
              2 ^ 720 +
            (0xfffd608f7ca8fffffffffffffffd7d47105efffffffffffffffd986157d6 * 2 ^ 480 +
              (0xfffffffffffffffdb1f4713efffffffffffffffdca0c20caffffffffffff * 2 ^ 240 +
                0xfffde0b8e1a2fffffffffffffffdf60bb645fffffffffffffffe0a0f93fb)))) *
        2 ^ 2400 +
      (((0xfffffffffffffffe1cd14f0bfffffffffffffffe2e5ed214ffffffffffff * 2 ^ 240 +
                0xfffe3ec29ab1fffffffffffffffe4e04a99ffffffffffffffffe5c33eab7) *
              2 ^ 720 +
            (0xfffffffffffffffe69546605fffffffffffffffe75707cf8ffffffffffff * 2 ^ 480 +
              (0xfffe80912cd6fffffffffffffffe8abc80bbfffffffffffffffe93f6c378 * 2 ^ 240 +
                0xfffffffffffffffe9c4aacaffffffffffffffffea3b8fe7affffffffffff))) *
          2 ^ 1200 +
        ((0xfffeaa493094fffffffffffffffeaffe8959fffffffffffffffeb4dc81ae * 2 ^ 240 +
              0xfffffffffffffffeb8e44bc1fffffffffffffffebc1d2fecffffffffffff) *
            2 ^ 720 +
          (0xfffebe852b28fffffffffffffffec01e354dfffffffffffffffec0eb2d5a * 2 ^ 480 +
            (0xfffffffffffffffec0eb2d5afffffffffffffffec01e354dffffffffffff * 2 ^ 240 +
              0xfffebe852b28fffffffffffffffebc1d2fecfffffffffffffffeb8e44bc1))))))

/-- Magnitude block 2 of the packed heights for mid row 14,
starting at bit 19200 of the signed polynomial's absolute value. -/
private def midRow14Part2 : ℤ :=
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
              0x000000000000000000155593ffffffffffffffffffd181a0000000000000) *
            2 ^ 720 +
          (0x0000000965b00000000000000000003b84faffffffffffffffffffe7625a * 2 ^ 480 +
            (0xffffffffffffffffffb961b50000000000000000000b996a000000000000 * 2 ^ 240 +
              0x0000005013010000000000000000001cf2f6ffffffffffffffffffa9129f))))))

/-- The 210 mirrored heights of mid row 14 evaluated at 2^96.
Each entry combines 10 consecutive original heights. -/
private def midRow14Packed : ℤ :=
  -(midRow14Part0 * 2 ^ 0 + midRow14Part1 * 2 ^ 9600 + midRow14Part2 * 2 ^ 19200)

/-- Row 14 of the mid comparisons, with stride 10, energy, drop bound
and the outward integer bound on the scaled gamma correction. -/
def midRow14 : ShortRow :=
  ⟨210, 10, midRow14Packed, 47652668031, 999670759405189671765180, 2963659768290806225908, 1,
    -3963353395785070761959551⟩

-- The finite sums and symmetry check visit up to 2100 entries.
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
-- Decode signed digits and check the grouped gamma contribution in the kernel.
/-- The energy, normalized knots and gamma estimate of mid row 14 follow
from checking the packed square, the height bound and the signed products. -/
theorem mid_row_14_valid : midRow14.Valid := by exact ShortRow.valid_of_check (by decide +kernel)

/-- Magnitude block 0 of the packed heights for mid row 15,
starting at bit 0 of the signed polynomial's absolute value. -/
private def midRow15Part0 : ℤ :=
  (((((0xfffffffffffffffebe020c4afffffffffffffffeb937b98affffffffffff * 2 ^ 240 +
                    0xfffeb39914d7fffffffffffffffead23c0fefffffffffffffffea5d58548) *
                  2 ^ 720 +
                (0xfffffffffffffffe9da746aefffffffffffffffe949a3596ffffffffffff * 2 ^ 480 +
                  (0xfffe8aa0dc91fffffffffffffffe7fba01f6fffffffffffffffe73dd1443 * 2 ^ 240 +
                    0xfffffffffffffffe6703337cfffffffffffffffe59218d4dffffffffffff))) *
              2 ^ 1200 +
            ((0xfffe4a33c8b8fffffffffffffffe3a2c0501fffffffffffffffe2901b2ca * 2 ^ 240 +
                  0xfffffffffffffffe16ab01dbfffffffffffffffe031adea9ffffffffffff) *
                2 ^ 720 +
              (0xfffdee434a16fffffffffffffffdd81afc9efffffffffffffffdc0908181 * 2 ^ 480 +
                (0xfffffffffffffffda793da11fffffffffffffffd8d1ab3cdffffffffffff * 2 ^ 240 +
                  0xfffd710cb1d4fffffffffffffffd535c9973fffffffffffffffd34629c78)))) *
          2 ^ 2400 +
        (((0xfffffffffffffffd12ed62aefffffffffffffffcef7741a9ffffffffffff * 2 ^ 240 +
                  0xfffcca796e41fffffffffffffffca39ec55ffffffffffffffffc7a8d380f) *
                2 ^ 720 +
              (0xfffffffffffffffc4f0edb63fffffffffffffffc2120e6f4ffffffffffff * 2 ^ 480 +
                (0xfffbf0bd377efffffffffffffffbbdd1709cfffffffffffffffb882e54c9 * 2 ^ 240 +
                  0xfffffffffffffffb4fa9180ffffffffffffffffb142d8a98ffffffffffff))) *
            2 ^ 1200 +
          ((0xfffad59c31d7fffffffffffffffa93c0a248fffffffffffffffa4e4cf8f2 * 2 ^ 240 +
                0xfffffffffffffffa0503552dfffffffffffffff9b7e67f4cffffffffffff) *
              2 ^ 720 +
            (0xfff96716a593fffffffffffffff9128f186afffffffffffffff8b9e2cd14 * 2 ^ 480 +
              (0xfffffffffffffff85c1c276bfffffffffffffff7f6e83a2affffffffffff * 2 ^ 240 +
                0xfff78c38b847fffffffffffffff71c5aae58fffffffffffffff6a8a64db6))))) *
      2 ^ 4800 +
    ((((0xfffffffffffffff6371520cefffffffffffffff5cc799ebbffffffffffff * 2 ^ 240 +
                  0xfff5728bce62fffffffffffffff52e37e551fffffffffffffff50092a413) *
                2 ^ 720 +
              (0xfffffffffffffff4e97f3e5efffffffffffffff4e97d2a15ffffffffffff * 2 ^ 480 +
                (0xfff50023636afffffffffffffff52beff955fffffffffffffff56d2582d9 * 2 ^ 240 +
                  0xfffffffffffffff5c3f9ba6dfffffffffffffff6301024ccffffffffffff))) *
            2 ^ 1200 +
          ((0xfff6b0e0ed86fffffffffffffff7448facd4fffffffffffffff7e82880a0 * 2 ^ 240 +
                0xfffffffffffffff89a239b0ffffffffffffffff959ea011bffffffffffff) *
              2 ^ 720 +
            (0xfffa2896c355fffffffffffffffb09160e45fffffffffffffffbfba2bf69 * 2 ^ 480 +
              (0xfffffffffffffffcf9480fbffffffffffffffffdf29fa71cffffffffffff * 2 ^ 240 +
                0xfffed0a7ef3fffffffffffffffff7cdbbd3cffffffffffffffffea3177be)))) *
        2 ^ 2400 +
      (((0x00000000000000001a74ea7100000000000000001f1fe935000000000000 * 2 ^ 240 +
                0x00000fdfcd46ffffffffffffffffffa72202fffffffffffffffff87fbe9b) *
              2 ^ 720 +
            (0xfffffffffffffffffa1a7aecfffffffffffffffffebde9a2000000000000 * 2 ^ 480 +
              (0x00000177769a000000000000000001022538ffffffffffffffffff73efce * 2 ^ 240 +
                0xfffffffffffffffffee3bd1fffffffffffffffffff9c49be000000000000))) *
          2 ^ 1200 +
        ((0x000000851008000000000000000000736cbcfffffffffffffffffff09224 * 2 ^ 240 +
              0xffffffffffffffffff84527dffffffffffffffffffee3454000000000000) *
            2 ^ 720 +
          (0x00000048e346000000000000000000283038ffffffffffffffffffcdc971 * 2 ^ 480 +
            (0xffffffffffffffffffcc79dd00000000000000000038777b000000000000 * 2 ^ 240 +
              0x00000019aa74ffffffffffffffffffba124d00000000000000000024259e))))))

/-- Magnitude block 1 of the packed heights for mid row 15,
starting at bit 9600 of the signed polynomial's absolute value. -/
private def midRow15Part1 : ℤ :=
  (((((0xfffffffffffffffffff09225000000000000000000736cbd000000000000 * 2 ^ 240 +
                    0x000000851007ffffffffffffffffff9c49bdfffffffffffffffffee3bd1f) *
                  2 ^ 720 +
                (0xffffffffffffffffff73efcf000000000000000001022539000000000000 * 2 ^ 480 +
                  (0x000001777699fffffffffffffffffebde9a1fffffffffffffffffa1a7aec * 2 ^ 240 +
                    0xfffffffffffffffff87fbe9bffffffffffffffffffa72203000000000000))) *
              2 ^ 1200 +
            ((0x00000fdfcd4700000000000000001f1fe93500000000000000001a74ea70 * 2 ^ 240 +
                  0xffffffffffffffffea3177bdffffffffffffffff7cdbbd3cffffffffffff) *
                2 ^ 720 +
              (0xfffed0a7ef3ffffffffffffffffdf29fa71cfffffffffffffffcf9480fbf * 2 ^ 480 +
                (0xfffffffffffffffbfba2bf69fffffffffffffffb09160e45ffffffffffff * 2 ^ 240 +
                  0xfffa2896c355fffffffffffffff959ea011bfffffffffffffff89a239b0f)))) *
          2 ^ 2400 +
        (((0xfffffffffffffff7e82880a0fffffffffffffff7448facd4ffffffffffff * 2 ^ 240 +
                  0xfff6b0e0ed86fffffffffffffff6301024ccfffffffffffffff5c3f9ba6d) *
                2 ^ 720 +
              (0xfffffffffffffff56d2582d9fffffffffffffff52beff955ffffffffffff * 2 ^ 480 +
                (0xfff50023636afffffffffffffff4e97d2a15fffffffffffffff4e97f3e5e * 2 ^ 240 +
                  0xfffffffffffffff50092a413fffffffffffffff52e37e551ffffffffffff))) *
            2 ^ 1200 +
          ((0xfff5728bce62fffffffffffffff5cc799ebbfffffffffffffff6371520ce * 2 ^ 240 +
                0xfffffffffffffff6a8a64db6fffffffffffffff71c5aae58ffffffffffff) *
              2 ^ 720 +
            (0xfff78c38b847fffffffffffffff7f6e83a2afffffffffffffff85c1c276b * 2 ^ 480 +
              (0xfffffffffffffff8b9e2cd14fffffffffffffff9128f186affffffffffff * 2 ^ 240 +
                0xfff96716a593fffffffffffffff9b7e67f4cfffffffffffffffa0503552d))))) *
      2 ^ 4800 +
    ((((0xfffffffffffffffa4e4cf8f2fffffffffffffffa93c0a248ffffffffffff * 2 ^ 240 +
                  0xfffad59c31d7fffffffffffffffb142d8a98fffffffffffffffb4fa9180f) *
                2 ^ 720 +
              (0xfffffffffffffffb882e54c9fffffffffffffffbbdd1709cffffffffffff * 2 ^ 480 +
                (0xfffbf0bd377efffffffffffffffc2120e6f4fffffffffffffffc4f0edb63 * 2 ^ 240 +
                  0xfffffffffffffffc7a8d380ffffffffffffffffca39ec55fffffffffffff))) *
            2 ^ 1200 +
          ((0xfffcca796e41fffffffffffffffcef7741a9fffffffffffffffd12ed62ae * 2 ^ 240 +
                0xfffffffffffffffd34629c78fffffffffffffffd535c9973ffffffffffff) *
              2 ^ 720 +
            (0xfffd710cb1d4fffffffffffffffd8d1ab3cdfffffffffffffffda793da11 * 2 ^ 480 +
              (0xfffffffffffffffdc0908181fffffffffffffffdd81afc9effffffffffff * 2 ^ 240 +
                0xfffdee434a16fffffffffffffffe031adea9fffffffffffffffe16ab01db)))) *
        2 ^ 2400 +
      (((0xfffffffffffffffe2901b2cafffffffffffffffe3a2c0501ffffffffffff * 2 ^ 240 +
                0xfffe4a33c8b8fffffffffffffffe59218d4dfffffffffffffffe6703337c) *
              2 ^ 720 +
            (0xfffffffffffffffe73dd1443fffffffffffffffe7fba01f6ffffffffffff * 2 ^ 480 +
              (0xfffe8aa0dc91fffffffffffffffe949a3596fffffffffffffffe9da746ae * 2 ^ 240 +
                0xfffffffffffffffea5d58548fffffffffffffffead23c0feffffffffffff))) *
          2 ^ 1200 +
        ((0xfffeb39914d7fffffffffffffffeb937b98afffffffffffffffebe020c4a * 2 ^ 240 +
              0xfffffffffffffffec1f94114fffffffffffffffec525c7beffffffffffff) *
            2 ^ 720 +
          (0xfffec7836d78fffffffffffffffec9168953fffffffffffffffec9e00828 * 2 ^ 480 +
            (0xfffffffffffffffec9e00828fffffffffffffffec9168953ffffffffffff * 2 ^ 240 +
              0xfffec7836d78fffffffffffffffec525c7befffffffffffffffec1f94114))))))

/-- Magnitude block 2 of the packed heights for mid row 15,
starting at bit 19200 of the signed polynomial's absolute value. -/
private def midRow15Part2 : ℤ :=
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
              0x00000000000000000024259dffffffffffffffffffba124d000000000000) *
            2 ^ 720 +
          (0x00000019aa7500000000000000000038777affffffffffffffffffcc79dc * 2 ^ 480 +
            (0xffffffffffffffffffcdc972000000000000000000283039000000000000 * 2 ^ 240 +
              0x00000048e345ffffffffffffffffffee3453ffffffffffffffffff84527d))))))

/-- The 210 mirrored heights of mid row 15 evaluated at 2^96.
Each entry combines 10 consecutive original heights. -/
private def midRow15Packed : ℤ :=
  -(midRow15Part0 * 2 ^ 0 + midRow15Part1 * 2 ^ 9600 + midRow15Part2 * 2 ^ 19200)

/-- Row 15 of the mid comparisons, with stride 10, energy, drop bound
and the outward integer bound on the scaled gamma correction. -/
def midRow15 : ShortRow :=
  ⟨210, 10, midRow15Packed, 47622313450, 999670233176099031522940, 2969487177731766631091, 1,
    -3959230918972691548757994⟩

-- The finite sums and symmetry check visit up to 2100 entries.
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
-- Decode signed digits and check the grouped gamma contribution in the kernel.
/-- The energy, normalized knots and gamma estimate of mid row 15 follow
from checking the packed square, the height bound and the signed products. -/
theorem mid_row_15_valid : midRow15.Valid := by exact ShortRow.valid_of_check (by decide +kernel)

/-- Magnitude block 0 of the packed heights for mid row 16,
starting at bit 0 of the signed polynomial's absolute value. -/
private def midRow16Part0 : ℤ :=
  (((((0xfffffffffffffffec5dc3d8dfffffffffffffffec130cd22ffffffffffff * 2 ^ 240 +
                    0xfffebbb6d567fffffffffffffffeb569b2f7fffffffffffffffeae495fb7) *
                  2 ^ 720 +
                (0xfffffffffffffffea64efd22fffffffffffffffe9d799921ffffffffffff * 2 ^ 480 +
                  (0xfffe93beb234fffffffffffffffe891b6ce1fffffffffffffffe7d88f80f * 2 ^ 240 +
                    0xfffffffffffffffe70ff92c5fffffffffffffffe63742ff0ffffffffffff))) *
              2 ^ 1200 +
            ((0xfffe54e37f59fffffffffffffffe453f92e8fffffffffffffffe348145e3 * 2 ^ 240 +
                  0xfffffffffffffffe229ce2ddfffffffffffffffe0f861f9affffffffffff) *
                2 ^ 720 +
              (0xfffdfb314ad1fffffffffffffffde5931923fffffffffffffffdce9c016a * 2 ^ 480 +
                (0xfffffffffffffffdb63b7d9cfffffffffffffffd9c667d4fffffffffffff * 2 ^ 240 +
                  0xfffd8108b636fffffffffffffffd6412083ffffffffffffffffd457067ba)))) *
          2 ^ 2400 +
        (((0xfffffffffffffffd256fea21fffffffffffffffd02f78f2cffffffffffff * 2 ^ 240 +
                  0xfffcde80ce7efffffffffffffffcb86bc42afffffffffffffffc90664d00) *
                2 ^ 720 +
              (0xfffffffffffffffc66174155fffffffffffffffc395d5b10ffffffffffff * 2 ^ 480 +
                (0xfffc0a2b38fdfffffffffffffffbd873c6eefffffffffffffffba4172fef * 2 ^ 240 +
                  0xfffffffffffffffb6cef57c0fffffffffffffffb32e2fee5ffffffffffff))) *
            2 ^ 1200 +
          ((0xfffaf5d460abfffffffffffffffab59371c3fffffffffffffffa71df053e * 2 ^ 240 +
                0xfffffffffffffffa2a75641cfffffffffffffff9df3a337fffffffffffff) *
              2 ^ 720 +
            (0xfff990367235fffffffffffffff93d7704d7fffffffffffffff8e6d2ef2b * 2 ^ 480 +
              (0xfffffffffffffff88ba4f713fffffffffffffff82ad3bbfaffffffffffff * 2 ^ 240 +
                0xfff7c244f4c6fffffffffffffff75481fddffffffffffffffff6e249d14d))))) *
      2 ^ 4800 +
    ((((0xfffffffffffffff66ea1f90efffffffffffffff60049ed1effffffffffff * 2 ^ 240 +
                  0xfff59cbdc22dfffffffffffffff54c922723fffffffffffffff5133d9730) *
                2 ^ 720 +
              (0xfffffffffffffff4f1073529fffffffffffffff4e58c22a4ffffffffffff * 2 ^ 480 +
                (0xfff4f0dd42d5fffffffffffffff512739a45fffffffffffffff548f7f457 * 2 ^ 240 +
                  0xfffffffffffffff594e97196fffffffffffffff5f66cee8cffffffffffff))) *
            2 ^ 1200 +
          ((0xfff66ce49c4cfffffffffffffff6f76dc99efffffffffffffff793952d8e * 2 ^ 240 +
                0xfffffffffffffff83ec1e453fffffffffffffff8f7f9a491ffffffffffff) *
              2 ^ 720 +
            (0xfff9bf6e80b9fffffffffffffffa97277e73fffffffffffffffb81018e58 * 2 ^ 480 +
              (0xfffffffffffffffc7a485e23fffffffffffffffd7856f307ffffffffffff * 2 ^ 240 +
                0xfffe677bbdbeffffffffffffffff2f78dbc4ffffffffffffffffbcc80c3a)))) *
        2 ^ 2400 +
      (((0x0000000000000000098bba43000000000000000020b29525000000000000 * 2 ^ 240 +
                0x0000181aff6d00000000000000000685ed7bfffffffffffffffffa7fa83a) *
              2 ^ 720 +
            (0xfffffffffffffffff848cb74fffffffffffffffffc42276c000000000000 * 2 ^ 480 +
              (0x000000a20cb50000000000000000020bed4d000000000000000000b60686 * 2 ^ 240 +
                0xffffffffffffffffff00cd34fffffffffffffffffeaf96bcffffffffffff))) *
          2 ^ 1200 +
        ((0xffffffb92e0b0000000000000000009fe2da000000000000000000ad366d * 2 ^ 240 +
              0xfffffffffffffffffffec2baffffffffffffffffff859907ffffffffffff) *
            2 ^ 720 +
          (0xffffffa7f2c70000000000000000000f8ae00000000000000000005ab432 * 2 ^ 480 +
            (0x000000000000000000413f64ffffffffffffffffffce9167ffffffffffff * 2 ^ 240 +
              0xffffff7eb3420000000000000000003e99540000000000000000001c5cb0))))))

/-- Magnitude block 1 of the packed heights for mid row 16,
starting at bit 9600 of the signed polynomial's absolute value. -/
private def midRow16Part1 : ℤ :=
  (((((0x000000000000000000ad366e0000000000000000009fe2d9ffffffffffff * 2 ^ 240 +
                    0xffffffb92e0afffffffffffffffffeaf96bcffffffffffffffffff00cd35) *
                  2 ^ 720 +
                (0x000000000000000000b606870000000000000000020bed4d000000000000 * 2 ^ 480 +
                  (0x000000a20cb4fffffffffffffffffc42276bfffffffffffffffff848cb74 * 2 ^ 240 +
                    0xfffffffffffffffffa7fa83b00000000000000000685ed7c000000000000))) *
              2 ^ 1200 +
            ((0x0000181aff6d000000000000000020b295250000000000000000098bba42 * 2 ^ 240 +
                  0xffffffffffffffffbcc80c39ffffffffffffffff2f78dbc4ffffffffffff) *
                2 ^ 720 +
              (0xfffe677bbdbefffffffffffffffd7856f307fffffffffffffffc7a485e23 * 2 ^ 480 +
                (0xfffffffffffffffb81018e58fffffffffffffffa97277e73ffffffffffff * 2 ^ 240 +
                  0xfff9bf6e80b9fffffffffffffff8f7f9a491fffffffffffffff83ec1e453)))) *
          2 ^ 2400 +
        (((0xfffffffffffffff793952d8efffffffffffffff6f76dc99effffffffffff * 2 ^ 240 +
                  0xfff66ce49c4cfffffffffffffff5f66cee8cfffffffffffffff594e97196) *
                2 ^ 720 +
              (0xfffffffffffffff548f7f457fffffffffffffff512739a45ffffffffffff * 2 ^ 480 +
                (0xfff4f0dd42d5fffffffffffffff4e58c22a4fffffffffffffff4f1073529 * 2 ^ 240 +
                  0xfffffffffffffff5133d9730fffffffffffffff54c922723ffffffffffff))) *
            2 ^ 1200 +
          ((0xfff59cbdc22dfffffffffffffff60049ed1efffffffffffffff66ea1f90e * 2 ^ 240 +
                0xfffffffffffffff6e249d14dfffffffffffffff75481fddfffffffffffff) *
              2 ^ 720 +
            (0xfff7c244f4c6fffffffffffffff82ad3bbfafffffffffffffff88ba4f713 * 2 ^ 480 +
              (0xfffffffffffffff8e6d2ef2bfffffffffffffff93d7704d7ffffffffffff * 2 ^ 240 +
                0xfff990367235fffffffffffffff9df3a337ffffffffffffffffa2a75641c))))) *
      2 ^ 4800 +
    ((((0xfffffffffffffffa71df053efffffffffffffffab59371c3ffffffffffff * 2 ^ 240 +
                  0xfffaf5d460abfffffffffffffffb32e2fee5fffffffffffffffb6cef57c0) *
                2 ^ 720 +
              (0xfffffffffffffffba4172feffffffffffffffffbd873c6eeffffffffffff * 2 ^ 480 +
                (0xfffc0a2b38fdfffffffffffffffc395d5b10fffffffffffffffc66174155 * 2 ^ 240 +
                  0xfffffffffffffffc90664d00fffffffffffffffcb86bc42affffffffffff))) *
            2 ^ 1200 +
          ((0xfffcde80ce7efffffffffffffffd02f78f2cfffffffffffffffd256fea21 * 2 ^ 240 +
                0xfffffffffffffffd457067bafffffffffffffffd6412083fffffffffffff) *
              2 ^ 720 +
            (0xfffd8108b636fffffffffffffffd9c667d4ffffffffffffffffdb63b7d9c * 2 ^ 480 +
              (0xfffffffffffffffdce9c016afffffffffffffffde5931923ffffffffffff * 2 ^ 240 +
                0xfffdfb314ad1fffffffffffffffe0f861f9afffffffffffffffe229ce2dd)))) *
        2 ^ 2400 +
      (((0xfffffffffffffffe348145e3fffffffffffffffe453f92e8ffffffffffff * 2 ^ 240 +
                0xfffe54e37f59fffffffffffffffe63742ff0fffffffffffffffe70ff92c5) *
              2 ^ 720 +
            (0xfffffffffffffffe7d88f80ffffffffffffffffe891b6ce1ffffffffffff * 2 ^ 480 +
              (0xfffe93beb234fffffffffffffffe9d799921fffffffffffffffea64efd22 * 2 ^ 240 +
                0xfffffffffffffffeae495fb7fffffffffffffffeb569b2f7ffffffffffff))) *
          2 ^ 1200 +
        ((0xfffebbb6d567fffffffffffffffec130cd22fffffffffffffffec5dc3d8d * 2 ^ 240 +
              0xfffffffffffffffec9ba015dfffffffffffffffeccd1a6c6ffffffffffff) *
            2 ^ 720 +
          (0xfffecf210a0efffffffffffffffed0a9947ffffffffffffffffed16db5b5 * 2 ^ 480 +
            (0xfffffffffffffffed16db5b5fffffffffffffffed0a9947fffffffffffff * 2 ^ 240 +
              0xfffecf210a0efffffffffffffffeccd1a6c6fffffffffffffffec9ba015d))))))

/-- Magnitude block 2 of the packed heights for mid row 16,
starting at bit 19200 of the signed polynomial's absolute value. -/
private def midRow16Part2 : ℤ :=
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
              0x0000000000000000001c5cb00000000000000000003e9953ffffffffffff) *
            2 ^ 720 +
          (0xffffff7eb341ffffffffffffffffffce9168000000000000000000413f65 * 2 ^ 480 +
            (0x0000000000000000005ab4320000000000000000000f8adfffffffffffff * 2 ^ 240 +
              0xffffffa7f2c6ffffffffffffffffff859907fffffffffffffffffffec2bb))))))

/-- The 210 mirrored heights of mid row 16 evaluated at 2^96.
Each entry combines 10 consecutive original heights. -/
private def midRow16Packed : ℤ :=
  -(midRow16Part0 * 2 ^ 0 + midRow16Part1 * 2 ^ 9600 + midRow16Part2 * 2 ^ 19200)

/-- Row 16 of the mid comparisons, with stride 10, energy, drop bound
and the outward integer bound on the scaled gamma correction. -/
def midRow16 : ShortRow :=
  ⟨210, 10, midRow16Packed, 47688441179, 999669654868680091600660, 2973926938444952905315, 1,
    -3955781234535864143420816⟩

-- The finite sums and symmetry check visit up to 2100 entries.
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
-- Decode signed digits and check the grouped gamma contribution in the kernel.
/-- The energy, normalized knots and gamma estimate of mid row 16 follow
from checking the packed square, the height bound and the signed products. -/
theorem mid_row_16_valid : midRow16.Valid := by exact ShortRow.valid_of_check (by decide +kernel)

/-- Magnitude block 0 of the packed heights for mid row 17,
starting at bit 0 of the signed polynomial's absolute value. -/
private def midRow17Part0 : ℤ :=
  (((((0xfffffffffffffffecc7237affffffffffffffffec7ec300fffffffffffff * 2 ^ 240 +
                    0xfffec29c6fddfffffffffffffffebc80e36afffffffffffffffeb5973d5b) *
                  2 ^ 720 +
                (0xfffffffffffffffeadd8ee3ffffffffffffffffea54420a3ffffffffffff * 2 ^ 480 +
                  (0xfffe9bce129ffffffffffffffffe9174ff62fffffffffffffffe863312ea * 2 ^ 240 +
                    0xfffffffffffffffe79ff2e9efffffffffffffffe6cceee11ffffffffffff))) *
              2 ^ 1200 +
            ((0xfffe5e9eacbcfffffffffffffffe4f62b3d9fffffffffffffffe3f125eb7 * 2 ^ 240 +
                  0xfffffffffffffffe2da2d65afffffffffffffffe1b0774ccffffffffffff) *
                2 ^ 720 +
              (0xfffe073518ccfffffffffffffffdf2228e20fffffffffffffffddbbe716c * 2 ^ 480 +
                (0xfffffffffffffffdc3f887e1fffffffffffffffdaac788c4ffffffffffff * 2 ^ 240 +
                  0xfffd9016f38efffffffffffffffd73d79210fffffffffffffffd55f707f4)))) *
          2 ^ 2400 +
        (((0xfffffffffffffffd36605f19fffffffffffffffd1563bd5fffffffffffff * 2 ^ 240 +
                  0xfffcf1f32a13fffffffffffffffccc6f1d5efffffffffffffffca53945fb) *
                2 ^ 720 +
              (0xfffffffffffffffc7bf9f2e4fffffffffffffffc506b1120ffffffffffff * 2 ^ 480 +
                (0xfffc22695cfffffffffffffffffbf1e6e685fffffffffffffffbbecbd330 * 2 ^ 240 +
                  0xfffffffffffffffb88f90046fffffffffffffffb505563ebffffffffffff))) *
            2 ^ 1200 +
          ((0xfffb14bdddddfffffffffffffffad607f19afffffffffffffffa93fd8842 * 2 ^ 240 +
                0xfffffffffffffffa4e5fb9cffffffffffffffffa0503187dffffffffffff) *
              2 ^ 720 +
            (0xfff9b7d6ff47fffffffffffffff966ddd40dfffffffffffffff9120ca85c * 2 ^ 480 +
              (0xfffffffffffffff8b910f9f9fffffffffffffff85b2664daffffffffffff * 2 ^ 240 +
                0xfff7f71ec3abfffffffffffffff78b25f438fffffffffffffff71a6a220a))))) *
      2 ^ 4800 +
    ((((0xfffffffffffffff6a6d8cf25fffffffffffffff634f12d8cffffffffffff * 2 ^ 240 +
                  0xfff5cc376920fffffffffffffff571a464c3fffffffffffffff52c90eedf) *
                2 ^ 720 +
              (0xfffffffffffffff4ff07e37ffffffffffffffff4e87e6a3affffffffffff * 2 ^ 480 +
                (0xfff4e869aa62fffffffffffffff4ff192db5fffffffffffffff52b8b9c79 * 2 ^ 240 +
                  0xfffffffffffffff56cc8daf0fffffffffffffff5c35a42b0ffffffffffff))) *
            2 ^ 1200 +
          ((0xfff62f52a59afffffffffffffff6afd4fd21fffffffffffffff743898b41 * 2 ^ 240 +
                0xfffffffffffffff7e7a60883fffffffffffffff89a2c8056ffffffffffff) *
              2 ^ 720 +
            (0xfff95ab59854fffffffffffffffa2a152efcfffffffffffffffb0a5303b8 * 2 ^ 480 +
              (0xfffffffffffffffbfb9cd74ffffffffffffffffcf849ef69ffffffffffff * 2 ^ 240 +
                0xfffdf21a7903fffffffffffffffed216dc68ffffffffffffffff7ff06cc8)))) *
        2 ^ 2400 +
      (((0xffffffffffffffffed0a923400000000000000001b68747e000000000000 * 2 ^ 240 +
                0x00001e23c1c100000000000000000e20ac93fffffffffffffffffea7af1e) *
              2 ^ 720 +
            (0xfffffffffffffffff875cdcdfffffffffffffffffa81e841ffffffffffff * 2 ^ 480 +
              (0xffffff103a5c00000000000000000185696300000000000000000100f192 * 2 ^ 240 +
                0xffffffffffffffffff4cf82bfffffffffffffffffedea5e9ffffffffffff))) *
          2 ^ 1200 +
        ((0xffffffb470b3000000000000000000a4476d00000000000000000078728c * 2 ^ 240 +
              0xffffffffffffffffffc1b526ffffffffffffffffff921008ffffffffffff) *
            2 ^ 720 +
          (0xffffffe8e41100000000000000000049eb25000000000000000000297fca * 2 ^ 480 +
            (0xffffffffffffffffffe58b56ffffffffffffffffffeacc7dffffffffffff * 2 ^ 240 +
              0xffffffe42f69000000000000000000072e7200000000000000000017ac3b))))))

/-- Magnitude block 1 of the packed heights for mid row 17,
starting at bit 9600 of the signed polynomial's absolute value. -/
private def midRow17Part1 : ℤ :=
  (((((0x00000000000000000078728d000000000000000000a4476cffffffffffff * 2 ^ 240 +
                    0xffffffb470b2fffffffffffffffffedea5e9ffffffffffffffffff4cf82c) *
                  2 ^ 720 +
                (0x00000000000000000100f193000000000000000001856962ffffffffffff * 2 ^ 480 +
                  (0xffffff103a5bfffffffffffffffffa81e841fffffffffffffffff875cdcd * 2 ^ 240 +
                    0xfffffffffffffffffea7af1f00000000000000000e20ac94000000000000))) *
              2 ^ 1200 +
            ((0x00001e23c1c100000000000000001b68747dffffffffffffffffed0a9233 * 2 ^ 240 +
                  0xffffffffffffffff7ff06cc8fffffffffffffffed216dc68ffffffffffff) *
                2 ^ 720 +
              (0xfffdf21a7903fffffffffffffffcf849ef69fffffffffffffffbfb9cd74f * 2 ^ 480 +
                (0xfffffffffffffffb0a5303b8fffffffffffffffa2a152efcffffffffffff * 2 ^ 240 +
                  0xfff95ab59854fffffffffffffff89a2c8056fffffffffffffff7e7a60883)))) *
          2 ^ 2400 +
        (((0xfffffffffffffff743898b41fffffffffffffff6afd4fd21ffffffffffff * 2 ^ 240 +
                  0xfff62f52a59afffffffffffffff5c35a42b0fffffffffffffff56cc8daf0) *
                2 ^ 720 +
              (0xfffffffffffffff52b8b9c79fffffffffffffff4ff192db5ffffffffffff * 2 ^ 480 +
                (0xfff4e869aa62fffffffffffffff4e87e6a3afffffffffffffff4ff07e37f * 2 ^ 240 +
                  0xfffffffffffffff52c90eedffffffffffffffff571a464c3ffffffffffff))) *
            2 ^ 1200 +
          ((0xfff5cc376920fffffffffffffff634f12d8cfffffffffffffff6a6d8cf25 * 2 ^ 240 +
                0xfffffffffffffff71a6a220afffffffffffffff78b25f438ffffffffffff) *
              2 ^ 720 +
            (0xfff7f71ec3abfffffffffffffff85b2664dafffffffffffffff8b910f9f9 * 2 ^ 480 +
              (0xfffffffffffffff9120ca85cfffffffffffffff966ddd40dffffffffffff * 2 ^ 240 +
                0xfff9b7d6ff47fffffffffffffffa0503187dfffffffffffffffa4e5fb9cf))))) *
      2 ^ 4800 +
    ((((0xfffffffffffffffa93fd8842fffffffffffffffad607f19affffffffffff * 2 ^ 240 +
                  0xfffb14bdddddfffffffffffffffb505563ebfffffffffffffffb88f90046) *
                2 ^ 720 +
              (0xfffffffffffffffbbecbd330fffffffffffffffbf1e6e685ffffffffffff * 2 ^ 480 +
                (0xfffc22695cfffffffffffffffffc506b1120fffffffffffffffc7bf9f2e4 * 2 ^ 240 +
                  0xfffffffffffffffca53945fbfffffffffffffffccc6f1d5effffffffffff))) *
            2 ^ 1200 +
          ((0xfffcf1f32a13fffffffffffffffd1563bd5ffffffffffffffffd36605f19 * 2 ^ 240 +
                0xfffffffffffffffd55f707f4fffffffffffffffd73d79210ffffffffffff) *
              2 ^ 720 +
            (0xfffd9016f38efffffffffffffffdaac788c4fffffffffffffffdc3f887e1 * 2 ^ 480 +
              (0xfffffffffffffffddbbe716cfffffffffffffffdf2228e20ffffffffffff * 2 ^ 240 +
                0xfffe073518ccfffffffffffffffe1b0774ccfffffffffffffffe2da2d65a)))) *
        2 ^ 2400 +
      (((0xfffffffffffffffe3f125eb7fffffffffffffffe4f62b3d9ffffffffffff * 2 ^ 240 +
                0xfffe5e9eacbcfffffffffffffffe6cceee11fffffffffffffffe79ff2e9e) *
              2 ^ 720 +
            (0xfffffffffffffffe863312eafffffffffffffffe9174ff62ffffffffffff * 2 ^ 480 +
              (0xfffe9bce129ffffffffffffffffea54420a3fffffffffffffffeadd8ee3f * 2 ^ 240 +
                0xfffffffffffffffeb5973d5bfffffffffffffffebc80e36affffffffffff))) *
          2 ^ 1200 +
        ((0xfffec29c6fddfffffffffffffffec7ec300ffffffffffffffffecc7237af * 2 ^ 240 +
              0xfffffffffffffffed0314722fffffffffffffffed3311f95ffffffffffff) *
            2 ^ 720 +
          (0xfffed56e957ffffffffffffffffed6eb06edfffffffffffffffed7a8a533 * 2 ^ 480 +
            (0xfffffffffffffffed7a8a533fffffffffffffffed6eb06edffffffffffff * 2 ^ 240 +
              0xfffed56e957ffffffffffffffffed3311f95fffffffffffffffed0314722))))))

/-- Magnitude block 2 of the packed heights for mid row 17,
starting at bit 19200 of the signed polynomial's absolute value. -/
private def midRow17Part2 : ℤ :=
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
              0x00000000000000000017ac3b000000000000000000072e71ffffffffffff) *
            2 ^ 720 +
          (0xffffffe42f68ffffffffffffffffffeacc7dffffffffffffffffffe58b57 * 2 ^ 480 +
            (0x000000000000000000297fcb00000000000000000049eb24ffffffffffff * 2 ^ 240 +
              0xffffffe8e410ffffffffffffffffff921008ffffffffffffffffffc1b527))))))

/-- The 210 mirrored heights of mid row 17 evaluated at 2^96.
Each entry combines 10 consecutive original heights. -/
private def midRow17Packed : ℤ :=
  -(midRow17Part0 * 2 ^ 0 + midRow17Part1 * 2 ^ 9600 + midRow17Part2 * 2 ^ 19200)

/-- Row 17 of the mid comparisons, with stride 10, energy, drop bound
and the outward integer bound on the scaled gamma correction. -/
def midRow17 : ShortRow :=
  ⟨210, 10, midRow17Packed, 47640368541, 999669391538381650314200, 2976126812261291639916, 1,
    -3953398780780557649956450⟩

-- The finite sums and symmetry check visit up to 2100 entries.
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
-- Decode signed digits and check the grouped gamma contribution in the kernel.
/-- The energy, normalized knots and gamma estimate of mid row 17 follow
from checking the packed square, the height bound and the signed products. -/
theorem mid_row_17_valid : midRow17.Valid := by exact ShortRow.valid_of_check (by decide +kernel)

/-- Magnitude block 0 of the packed heights for mid row 18,
starting at bit 0 of the signed polynomial's absolute value. -/
private def midRow18Part0 : ℤ :=
  (((((0xfffffffffffffffed558d32ffffffffffffffffed0e7b52fffffffffffff * 2 ^ 240 +
                    0xfffecbb129b8fffffffffffffffec5b136a1fffffffffffffffebee7efce) *
                  2 ^ 720 +
                (0xfffffffffffffffeb74ea542fffffffffffffffeaee40edfffffffffffff * 2 ^ 480 +
                  (0xfffea59ec4bbfffffffffffffffe9b7cf572fffffffffffffffe90784ee1 * 2 ^ 240 +
                    0xfffffffffffffffe8488c269fffffffffffffffe77a33345ffffffffffff))) *
              2 ^ 1200 +
            ((0xfffe69c49997fffffffffffffffe5ae14585fffffffffffffffe4af1f046 * 2 ^ 240 +
                  0xfffffffffffffffe39e9b7c8fffffffffffffffe27bdc1e5ffffffffffff) *
                2 ^ 720 +
              (0xfffe1463cf69fffffffffffffffdffd13454fffffffffffffffde9f6163b * 2 ^ 480 +
                (0xfffffffffffffffdd2c2dbcffffffffffffffffdba2c8ed5ffffffffffff * 2 ^ 240 +
                  0xfffda021e0fcfffffffffffffffd84928efcfffffffffffffffd676c04aa)))) *
          2 ^ 2400 +
        (((0xfffffffffffffffd489af22ffffffffffffffffd280ccf6fffffffffffff * 2 ^ 240 +
                  0xfffd060651d3fffffffffffffffce17a3be4fffffffffffffffcbae207f2) *
                2 ^ 720 +
              (0xfffffffffffffffc92903ad7fffffffffffffffc68312f14ffffffffffff * 2 ^ 480 +
                (0xfffc3b772959fffffffffffffffc0c3b525dfffffffffffffffbda636863 * 2 ^ 240 +
                  0xfffffffffffffffba5d77913fffffffffffffffb6e86263cffffffffffff))) *
            2 ^ 1200 +
          ((0xfffb345cf3c5fffffffffffffffaf73c10dbfffffffffffffffab6eab326 * 2 ^ 240 +
                0xfffffffffffffffa731ac25ffffffffffffffffa2b8f0b59ffffffffffff) *
              2 ^ 720 +
            (0xfff9e0318f47fffffffffffffff991144a58fffffffffffffff93e411834 * 2 ^ 480 +
              (0xfffffffffffffff8e78602c6fffffffffffffff88c4cae36ffffffffffff * 2 ^ 240 +
                0xfff82b7253f8fffffffffffffff7c3d137a6fffffffffffffff7547a9a3f))))) *
      2 ^ 4800 +
    ((((0xfffffffffffffff6e1cc3306fffffffffffffff66e550ae2ffffffffffff * 2 ^ 240 +
                  0xfff5ffac86dffffffffffffffff59cfc3df7fffffffffffffff54ada45f0) *
                2 ^ 720 +
              (0xfffffffffffffff50fbc9b4cfffffffffffffff4ecf93866ffffffffffff * 2 ^ 480 +
                (0xfff4e1ab55f7fffffffffffffff4ecfad2bafffffffffffffff50e7f3d1e * 2 ^ 240 +
                  0xfffffffffffffff545851e58fffffffffffffff5914dc74fffffffffffff))) *
            2 ^ 1200 +
          ((0xfff5f2c263cffffffffffffffff669e6f026fffffffffffffff6f5459e33 * 2 ^ 240 +
                0xfffffffffffffff792747459fffffffffffffff83eaa336fffffffffffff) *
              2 ^ 720 +
            (0xfff8f850f07ffffffffffffffff9c054e541fffffffffffffffa9908e8d9 * 2 ^ 480 +
              (0xfffffffffffffffb8436c87afffffffffffffffc7ec83826ffffffffffff * 2 ^ 240 +
                0xfffd7da9b760fffffffffffffffe6cdf85c0ffffffffffffffff3447047d)))) *
        2 ^ 2400 +
      (((0xffffffffffffffffc0b4149d00000000000000000c5c7c13000000000000 * 2 ^ 240 +
                0x000021fc502f000000000000000017fc8948000000000000000005c56287) *
              2 ^ 720 +
            (0xfffffffffffffffff9ea33b7fffffffffffffffff8405f2affffffffffff * 2 ^ 480 +
              (0xfffffc7d1ab9000000000000000000cbb8ac000000000000000001dc2e05 * 2 ^ 240 +
                0x00000000000000000064e056fffffffffffffffffeda95ecffffffffffff))) *
          2 ^ 1200 +
        ((0xfffffefc52ff0000000000000000001d1c04000000000000000000c266f1 * 2 ^ 240 +
              0x0000000000000000004eb351ffffffffffffffffff8cca50ffffffffffff) *
            2 ^ 720 +
          (0xffffff7ff88e0000000000000000000ce1fd0000000000000000006f0363 * 2 ^ 480 +
            (0x00000000000000000043b5c2ffffffffffffffffffbcf016ffffffffffff * 2 ^ 240 +
              0xffffff7b503c0000000000000000005003ed00000000000000000015cacd))))))

/-- Magnitude block 1 of the packed heights for mid row 18,
starting at bit 9600 of the signed polynomial's absolute value. -/
private def midRow18Part1 : ℤ :=
  (((((0x000000000000000000c266f10000000000000000001d1c03ffffffffffff * 2 ^ 240 +
                    0xfffffefc52fefffffffffffffffffeda95ed00000000000000000064e057) *
                  2 ^ 720 +
                (0x000000000000000001dc2e05000000000000000000cbb8abffffffffffff * 2 ^ 480 +
                  (0xfffffc7d1ab8fffffffffffffffff8405f2afffffffffffffffff9ea33b8 * 2 ^ 240 +
                    0x000000000000000005c56288000000000000000017fc8948000000000000))) *
              2 ^ 1200 +
            ((0x000021fc502f00000000000000000c5c7c12ffffffffffffffffc0b4149c * 2 ^ 240 +
                  0xffffffffffffffff3447047dfffffffffffffffe6cdf85c0ffffffffffff) *
                2 ^ 720 +
              (0xfffd7da9b760fffffffffffffffc7ec83826fffffffffffffffb8436c87a * 2 ^ 480 +
                (0xfffffffffffffffa9908e8d9fffffffffffffff9c054e541ffffffffffff * 2 ^ 240 +
                  0xfff8f850f07ffffffffffffffff83eaa336ffffffffffffffff792747459)))) *
          2 ^ 2400 +
        (((0xfffffffffffffff6f5459e33fffffffffffffff669e6f026ffffffffffff * 2 ^ 240 +
                  0xfff5f2c263cffffffffffffffff5914dc74ffffffffffffffff545851e58) *
                2 ^ 720 +
              (0xfffffffffffffff50e7f3d1efffffffffffffff4ecfad2baffffffffffff * 2 ^ 480 +
                (0xfff4e1ab55f7fffffffffffffff4ecf93866fffffffffffffff50fbc9b4c * 2 ^ 240 +
                  0xfffffffffffffff54ada45f0fffffffffffffff59cfc3df7ffffffffffff))) *
            2 ^ 1200 +
          ((0xfff5ffac86dffffffffffffffff66e550ae2fffffffffffffff6e1cc3306 * 2 ^ 240 +
                0xfffffffffffffff7547a9a3ffffffffffffffff7c3d137a6ffffffffffff) *
              2 ^ 720 +
            (0xfff82b7253f8fffffffffffffff88c4cae36fffffffffffffff8e78602c6 * 2 ^ 480 +
              (0xfffffffffffffff93e411834fffffffffffffff991144a58ffffffffffff * 2 ^ 240 +
                0xfff9e0318f47fffffffffffffffa2b8f0b59fffffffffffffffa731ac25f))))) *
      2 ^ 4800 +
    ((((0xfffffffffffffffab6eab326fffffffffffffffaf73c10dbffffffffffff * 2 ^ 240 +
                  0xfffb345cf3c5fffffffffffffffb6e86263cfffffffffffffffba5d77913) *
                2 ^ 720 +
              (0xfffffffffffffffbda636863fffffffffffffffc0c3b525dffffffffffff * 2 ^ 480 +
                (0xfffc3b772959fffffffffffffffc68312f14fffffffffffffffc92903ad7 * 2 ^ 240 +
                  0xfffffffffffffffcbae207f2fffffffffffffffce17a3be4ffffffffffff))) *
            2 ^ 1200 +
          ((0xfffd060651d3fffffffffffffffd280ccf6ffffffffffffffffd489af22f * 2 ^ 240 +
                0xfffffffffffffffd676c04aafffffffffffffffd84928efcffffffffffff) *
              2 ^ 720 +
            (0xfffda021e0fcfffffffffffffffdba2c8ed5fffffffffffffffdd2c2dbcf * 2 ^ 480 +
              (0xfffffffffffffffde9f6163bfffffffffffffffdffd13454ffffffffffff * 2 ^ 240 +
                0xfffe1463cf69fffffffffffffffe27bdc1e5fffffffffffffffe39e9b7c8)))) *
        2 ^ 2400 +
      (((0xfffffffffffffffe4af1f046fffffffffffffffe5ae14585ffffffffffff * 2 ^ 240 +
                0xfffe69c49997fffffffffffffffe77a33345fffffffffffffffe8488c269) *
              2 ^ 720 +
            (0xfffffffffffffffe90784ee1fffffffffffffffe9b7cf572ffffffffffff * 2 ^ 480 +
              (0xfffea59ec4bbfffffffffffffffeaee40edffffffffffffffffeb74ea542 * 2 ^ 240 +
                0xfffffffffffffffebee7efcefffffffffffffffec5b136a1ffffffffffff))) *
          2 ^ 1200 +
        ((0xfffecbb129b8fffffffffffffffed0e7b52ffffffffffffffffed558d32f * 2 ^ 240 +
              0xfffffffffffffffed9068088fffffffffffffffedbf83599ffffffffffff) *
            2 ^ 720 +
          (0xfffede2b99c3fffffffffffffffedfa111a3fffffffffffffffee05b0ae5 * 2 ^ 480 +
            (0xfffffffffffffffee05b0ae5fffffffffffffffedfa111a3ffffffffffff * 2 ^ 240 +
              0xfffede2b99c3fffffffffffffffedbf83599fffffffffffffffed9068088))))))

/-- Magnitude block 2 of the packed heights for mid row 18,
starting at bit 19200 of the signed polynomial's absolute value. -/
private def midRow18Part2 : ℤ :=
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
              0x00000000000000000015cacd0000000000000000005003ecffffffffffff) *
            2 ^ 720 +
          (0xffffff7b503bffffffffffffffffffbcf01700000000000000000043b5c3 * 2 ^ 480 +
            (0x0000000000000000006f03630000000000000000000ce1fcffffffffffff * 2 ^ 240 +
              0xffffff7ff88dffffffffffffffffff8cca510000000000000000004eb352))))))

/-- The 210 mirrored heights of mid row 18 evaluated at 2^96.
Each entry combines 10 consecutive original heights. -/
private def midRow18Packed : ℤ :=
  -(midRow18Part0 * 2 ^ 0 + midRow18Part1 * 2 ^ 9600 + midRow18Part2 * 2 ^ 19200)

/-- Row 18 of the mid comparisons, with stride 10, energy, drop bound
and the outward integer bound on the scaled gamma correction. -/
def midRow18 : ShortRow :=
  ⟨210, 10, midRow18Packed, 47753505288, 999667725749829286526000, 2985083957084497781446, 1,
    -3947949273987482449659676⟩

-- The finite sums and symmetry check visit up to 2100 entries.
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
-- Decode signed digits and check the grouped gamma contribution in the kernel.
/-- The energy, normalized knots and gamma estimate of mid row 18 follow
from checking the packed square, the height bound and the signed products. -/
theorem mid_row_18_valid : midRow18.Valid := by exact ShortRow.valid_of_check (by decide +kernel)

/-- Magnitude block 0 of the packed heights for mid row 19,
starting at bit 0 of the signed polynomial's absolute value. -/
private def midRow19Part0 : ℤ :=
  (((((0x000000000000000463828f9c0000000000000004808cc5c0000000000000 * 2 ^ 240 +
                    0x00049d91a9730000000000000004ba8941b10000000000000004d72ef234) *
                  2 ^ 720 +
                (0x0000000000000004f3145b7e00000000000000050daba2e7000000000000 * 2 ^ 480 +
                  (0x00052646cfa100000000000000053d10d3f8000000000000000551b6876f * 2 ^ 240 +
                    0x000000000000000563b76189000000000000000572c21a06000000000000))) *
              2 ^ 1200 +
            ((0x00057eb687ad0000000000000005879566b800000000000000058d6d6fc0 * 2 ^ 240 +
                  0x0000000000000005904dc45e000000000000000590472207000000000000) *
                2 ^ 720 +
              (0x00058d675e7f000000000000000587bc5ef500000000000000057f51aded * 2 ^ 480 +
                (0x0000000000000005741feaf200000000000000056632e248000000000000 * 2 ^ 240 +
                  0x000555ba66a8000000000000000542be547300000000000000052d213de4)))) *
          2 ^ 2400 +
        (((0x000000000000000514c8fdae0000000000000004f9af2ca8000000000000 * 2 ^ 240 +
                  0x0004dbdfae2b0000000000000004bb72d093000000000000000498857a51) *
                2 ^ 720 +
              (0x00000000000000047346bffb00000000000000044bd63633000000000000 * 2 ^ 480 +
                (0x00042264a26d0000000000000003f726462c0000000000000003ca41434e * 2 ^ 240 +
                  0x00000000000000039bc0538e00000000000000036b8d0290000000000000))) *
            2 ^ 1200 +
          ((0x00033981c4be00000000000000030572f8d20000000000000002cf333491 * 2 ^ 240 +
                0x0000000000000002969be9dc00000000000000025bb813e5000000000000) *
              2 ^ 720 +
            (0x00021e9908120000000000000001dfae1c1e00000000000000019fa43761 * 2 ^ 480 +
              (0x00000000000000015f88cbe3000000000000000120abf56a000000000000 * 2 ^ 240 +
                0x0000e4894ce60000000000000000acb2be9400000000000000007a9ac476))))) *
      2 ^ 4800 +
    ((((0x00000000000000004f94af3900000000000000002c8b3260000000000000 * 2 ^ 240 +
                  0x000011d41e2affffffffffffffffff3c9c4dfffffffffffffffff40d9520) *
                2 ^ 720 +
              (0xffffffffffffffffef2a1ffdffffffffffffffffef200251ffffffffffff * 2 ^ 480 +
                (0xfffff237fdf2fffffffffffffffff6d435e3fffffffffffffffffb99982d * 2 ^ 240 +
                  0xffffffffffffffffffa4e91c000000000000000002679302000000000000))) *
            2 ^ 1200 +
          ((0x000003c55a4e000000000000000003d394a2000000000000000002fd1e57 * 2 ^ 240 +
                0x000000000000000001caa6dc000000000000000000a197beffffffffffff) *
              2 ^ 720 +
            (0xffffffc301d9ffffffffffffffffff4e6f71ffffffffffffffffff528ea4 * 2 ^ 480 +
              (0xffffffffffffffffffa14b670000000000000000000813c7000000000000 * 2 ^ 240 +
                0x0000005f4ed000000000000000000091fe7e00000000000000000082f2a2)))) *
        2 ^ 2400 +
      (((0x0000000000000000004a35960000000000000000000475cfffffffffffff * 2 ^ 240 +
                0xffffffcb59a0ffffffffffffffffffaa76cfffffffffffffffffffba1a35) *
              2 ^ 720 +
            (0xffffffffffffffffffe125e400000000000000000009a53e000000000000 * 2 ^ 480 +
              (0x0000002d2508000000000000000000400215000000000000000000307ca9 * 2 ^ 240 +
                0x0000000000000000001424b4fffffffffffffffffff5067affffffffffff))) *
          2 ^ 1200 +
        ((0xffffffd6e6c6ffffffffffffffffffd607e6ffffffffffffffffffe6d108 * 2 ^ 240 +
              0xfffffffffffffffffff67eee0000000000000000000bdf35000000000000) *
            2 ^ 720 +
          (0x000000125c8f00000000000000000016f78300000000000000000017b6ef * 2 ^ 480 +
            (0x00000000000000000011a00c000000000000000000025df9ffffffffffff * 2 ^ 240 +
              0xffffffdf83e5ffffffffffffffffffc26c460000000000000000003099a1))))))

/-- Magnitude block 1 of the packed heights for mid row 19,
starting at bit 9600 of the signed polynomial's absolute value. -/
private def midRow19Part1 : ℤ :=
  (((((0x0000000000000000917af5e70000000000000000927751e6000000000000 * 2 ^ 240 +
                    0x0000938b4653000000000000000094b79585000000000000000095fb5787) *
                  2 ^ 720 +
                (0x0000000000000000975731ba000000000000000098cc3691000000000000 * 2 ^ 480 +
                  (0x00009a58fc5c00000000000000009bfeae5900000000000000009dbdf0ae * 2 ^ 240 +
                    0x00000000000000009f9677f20000000000000000a1886c18000000000000))) *
              2 ^ 1200 +
            ((0x0000a393f5f60000000000000000a5ba05620000000000000000a7faf8b7 * 2 ^ 240 +
                  0x0000000000000000aa567a990000000000000000accd61f7000000000000) *
                2 ^ 720 +
              (0x0000af5f8eee0000000000000000b20e11b30000000000000000b4d88e5d * 2 ^ 480 +
                (0x0000000000000000b7c036680000000000000000bac5ad44000000000000 * 2 ^ 240 +
                  0x0000bde94ca80000000000000000c12aa37e0000000000000000c48af80b)))) *
          2 ^ 2400 +
        (((0x0000000000000000c80acbb20000000000000000cbab0ada000000000000 * 2 ^ 240 +
                  0x0000cf6b2b1d0000000000000000d34ccd990000000000000000d750629a) *
                2 ^ 720 +
              (0x0000000000000000db76310b0000000000000000dfbf1133000000000000 * 2 ^ 480 +
                (0x0000e42c03870000000000000000e8bdd9b70000000000000000ed746b6e * 2 ^ 240 +
                  0x0000000000000000f250df540000000000000000f754034b000000000000))) *
            2 ^ 1200 +
          ((0x0000fc7efe06000000000000000101d1ed380000000000000001074ece4f * 2 ^ 240 +
                0x00000000000000010cf5a17c000000000000000112c7eb4a000000000000) *
              2 ^ 720 +
            (0x000118c5141a00000000000000011eefd7f700000000000000012548622e * 2 ^ 480 +
              (0x00000000000000012bcff282000000000000000132877ac0000000000000 * 2 ^ 240 +
                0x0001396f991a0000000000000001408a4f4f000000000000000147d86e46))))) *
      2 ^ 4800 +
    ((((0x00000000000000014f5aaaa6000000000000000157131b42000000000000 * 2 ^ 240 +
                  0x00015f025680000000000000000167294fe900000000000000016f89861d) *
                2 ^ 720 +
              (0x000000000000000178247d17000000000000000180e346d1000000000000 * 2 ^ 480 +
                (0x000189ef9cdf000000000000000193595dfd00000000000000019d07a042 * 2 ^ 240 +
                  0x0000000000000001a6ef0c050000000000000001b10e108f000000000000))) *
            2 ^ 1200 +
          ((0x0001bb692a370000000000000001c60657200000000000000001d0ebc5ea * 2 ^ 240 +
                0x0000000000000001dc1be8c20000000000000001e7995174000000000000) *
              2 ^ 720 +
            (0x0001f36757f80000000000000001ff87154b00000000000000020bfbf411 * 2 ^ 480 +
              (0x000000000000000218c74479000000000000000225eaeca1000000000000 * 2 ^ 240 +
                0x00023367d6540000000000000002413f624200000000000000024f729ab7)))) *
        2 ^ 2400 +
      (((0x00000000000000025e0216ba00000000000000026ceef216000000000000 * 2 ^ 240 +
                0x00027c3b245100000000000000028be9bc6200000000000000029bfeaaa3) *
              2 ^ 720 +
            (0x0000000000000002ac80097b0000000000000002bd72eb23000000000000 * 2 ^ 480 +
              (0x0002cedbcb3a0000000000000002e0be3cbf0000000000000002f31d0b7a * 2 ^ 240 +
                0x000000000000000305f75ac90000000000000003194c9605000000000000))) *
          2 ^ 1200 +
        ((0x00032d19e9800000000000000003415cf30b000000000000000356160a47 * 2 ^ 240 +
              0x00000000000000036b475539000000000000000380f4f843000000000000) *
            2 ^ 720 +
          (0x00039728dd150000000000000003adf209fc0000000000000003c562a8ca * 2 ^ 480 +
            (0x0000000000000003dd8f26360000000000000003f691f5e3000000000000 * 2 ^ 240 +
              0x0004107258b600000000000000042b33c60f000000000000000446d30cb0))))))

/-- Magnitude block 2 of the packed heights for mid row 19,
starting at bit 19200 of the signed polynomial's absolute value. -/
private def midRow19Part2 : ℤ :=
  (((((0x00000000000000029bfeaaa300000000000000028be9bc62000000000000 * 2 ^ 240 +
                    0x00027c3b245100000000000000026ceef21600000000000000025e0216ba) *
                  2 ^ 720 +
                (0x00000000000000024f729ab70000000000000002413f6242000000000000 * 2 ^ 480 +
                  (0x00023367d654000000000000000225eaeca1000000000000000218c74479 * 2 ^ 240 +
                    0x00000000000000020bfbf4110000000000000001ff87154b000000000000))) *
              2 ^ 1200 +
            ((0x0001f36757f80000000000000001e79951740000000000000001dc1be8c2 * 2 ^ 240 +
                  0x0000000000000001d0ebc5ea0000000000000001c6065720000000000000) *
                2 ^ 720 +
              (0x0001bb692a370000000000000001b10e108f0000000000000001a6ef0c05 * 2 ^ 480 +
                (0x00000000000000019d07a042000000000000000193595dfd000000000000 * 2 ^ 240 +
                  0x000189ef9cdf000000000000000180e346d1000000000000000178247d17)))) *
          2 ^ 2400 +
        (((0x00000000000000016f89861d000000000000000167294fe9000000000000 * 2 ^ 240 +
                  0x00015f025680000000000000000157131b4200000000000000014f5aaaa6) *
                2 ^ 720 +
              (0x000000000000000147d86e460000000000000001408a4f4f000000000000 * 2 ^ 480 +
                (0x0001396f991a000000000000000132877ac000000000000000012bcff282 * 2 ^ 240 +
                  0x00000000000000012548622e00000000000000011eefd7f7000000000000))) *
            2 ^ 1200 +
          ((0x000118c5141a000000000000000112c7eb4a00000000000000010cf5a17c * 2 ^ 240 +
                0x0000000000000001074ece4f000000000000000101d1ed38000000000000) *
              2 ^ 720 +
            (0x0000fc7efe060000000000000000f754034b0000000000000000f250df54 * 2 ^ 480 +
              (0x0000000000000000ed746b6e0000000000000000e8bdd9b7000000000000 * 2 ^ 240 +
                0x0000e42c03870000000000000000dfbf11330000000000000000db76310b))))) *
      2 ^ 4800 +
    ((((0x0000000000000000d750629a0000000000000000d34ccd99000000000000 * 2 ^ 240 +
                  0x0000cf6b2b1d0000000000000000cbab0ada0000000000000000c80acbb2) *
                2 ^ 720 +
              (0x0000000000000000c48af80b0000000000000000c12aa37e000000000000 * 2 ^ 480 +
                (0x0000bde94ca80000000000000000bac5ad440000000000000000b7c03668 * 2 ^ 240 +
                  0x0000000000000000b4d88e5d0000000000000000b20e11b3000000000000))) *
            2 ^ 1200 +
          ((0x0000af5f8eee0000000000000000accd61f70000000000000000aa567a99 * 2 ^ 240 +
                0x0000000000000000a7faf8b70000000000000000a5ba0562000000000000) *
              2 ^ 720 +
            (0x0000a393f5f60000000000000000a1886c1800000000000000009f9677f2 * 2 ^ 480 +
              (0x00000000000000009dbdf0ae00000000000000009bfeae59000000000000 * 2 ^ 240 +
                0x00009a58fc5c000000000000000098cc36910000000000000000975731ba)))) *
        2 ^ 2400 +
      (((0x000000000000000095fb5787000000000000000094b79585000000000000 * 2 ^ 240 +
                0x0000938b46530000000000000000927751e60000000000000000917af5e7) *
              2 ^ 720 +
            (0x000000000000000090968b2800000000000000008fc88058000000000000 * 2 ^ 480 +
              (0x00008f11960700000000000000008e723dbe00000000000000008de96ddc * 2 ^ 240 +
                0x00000000000000008d77e3ab00000000000000008d1d317d000000000000))) *
          2 ^ 1200 +
        ((0x00008cd9261c00000000000000008cac17e700000000000000008c951cca * 2 ^ 240 +
              0x00000000000000008c951cca00000000000000008cac17e7000000000000) *
            2 ^ 720 +
          (0x00008cd9261c00000000000000008d1d317d00000000000000008d77e3ab * 2 ^ 480 +
            (0x00000000000000008de96ddc00000000000000008e723dbe000000000000 * 2 ^ 240 +
              0x00008f11960700000000000000008fc88058000000000000000090968b28))))))

/-- Magnitude block 3 of the packed heights for mid row 19,
starting at bit 28800 of the signed polynomial's absolute value. -/
private def midRow19Part3 : ℤ :=
  (((((0xffffffffffffffffffba1a35ffffffffffffffffffaa76cfffffffffffff * 2 ^ 240 +
                    0xffffffcb59a10000000000000000000475d00000000000000000004a3596) *
                  2 ^ 720 +
                (0x00000000000000000082f2a200000000000000000091fe7e000000000000 * 2 ^ 480 +
                  (0x0000005f4ed00000000000000000000813c6ffffffffffffffffffa14b66 * 2 ^ 240 +
                    0xffffffffffffffffff528ea4ffffffffffffffffff4e6f71ffffffffffff))) *
              2 ^ 1200 +
            ((0xffffffc301da000000000000000000a197bf000000000000000001caa6dc * 2 ^ 240 +
                  0x000000000000000002fd1e57000000000000000003d394a2000000000000) *
                2 ^ 720 +
              (0x000003c55a4e000000000000000002679301ffffffffffffffffffa4e91b * 2 ^ 480 +
                (0xfffffffffffffffffb99982dfffffffffffffffff6d435e3ffffffffffff * 2 ^ 240 +
                  0xfffff237fdf2ffffffffffffffffef200251ffffffffffffffffef2a1ffd)))) *
          2 ^ 2400 +
        (((0xfffffffffffffffff40d9520ffffffffffffffffff3c9c4e000000000000 * 2 ^ 240 +
                  0x000011d41e2b00000000000000002c8b326000000000000000004f94af39) *
                2 ^ 720 +
              (0x00000000000000007a9ac4760000000000000000acb2be94000000000000 * 2 ^ 480 +
                (0x0000e4894ce6000000000000000120abf56a00000000000000015f88cbe3 * 2 ^ 240 +
                  0x00000000000000019fa437610000000000000001dfae1c1e000000000000))) *
            2 ^ 1200 +
          ((0x00021e99081200000000000000025bb813e50000000000000002969be9dc * 2 ^ 240 +
                0x0000000000000002cf33349100000000000000030572f8d2000000000000) *
              2 ^ 720 +
            (0x00033981c4be00000000000000036b8d029000000000000000039bc0538e * 2 ^ 480 +
              (0x0000000000000003ca41434e0000000000000003f726462c000000000000 * 2 ^ 240 +
                0x00042264a26d00000000000000044bd6363300000000000000047346bffb))))) *
      2 ^ 4800 +
    ((((0x000000000000000498857a510000000000000004bb72d093000000000000 * 2 ^ 240 +
                  0x0004dbdfae2b0000000000000004f9af2ca8000000000000000514c8fdae) *
                2 ^ 720 +
              (0x00000000000000052d213de4000000000000000542be5473000000000000 * 2 ^ 480 +
                (0x000555ba66a800000000000000056632e2480000000000000005741feaf2 * 2 ^ 240 +
                  0x00000000000000057f51aded000000000000000587bc5ef5000000000000))) *
            2 ^ 1200 +
          ((0x00058d675e7f0000000000000005904722070000000000000005904dc45e * 2 ^ 240 +
                0x00000000000000058d6d6fc00000000000000005879566b8000000000000) *
              2 ^ 720 +
            (0x00057eb687ad000000000000000572c21a06000000000000000563b76189 * 2 ^ 480 +
              (0x000000000000000551b6876f00000000000000053d10d3f8000000000000 * 2 ^ 240 +
                0x00052646cfa100000000000000050daba2e70000000000000004f3145b7e)))) *
        2 ^ 2400 +
      (((0x0000000000000004d72ef2340000000000000004ba8941b1000000000000 * 2 ^ 240 +
                0x00049d91a9730000000000000004808cc5c0000000000000000463828f9c) *
              2 ^ 720 +
            (0x000000000000000446d30cb000000000000000042b33c60f000000000000 * 2 ^ 480 +
              (0x0004107258b60000000000000003f691f5e30000000000000003dd8f2636 * 2 ^ 240 +
                0x0000000000000003c562a8ca0000000000000003adf209fc000000000000))) *
          2 ^ 1200 +
        ((0x00039728dd15000000000000000380f4f84300000000000000036b475539 * 2 ^ 240 +
              0x000000000000000356160a470000000000000003415cf30b000000000000) *
            2 ^ 720 +
          (0x00032d19e9800000000000000003194c9605000000000000000305f75ac9 * 2 ^ 480 +
            (0x0000000000000002f31d0b7a0000000000000002e0be3cbf000000000000 * 2 ^ 240 +
              0x0002cedbcb3a0000000000000002bd72eb230000000000000002ac80097b))))))

/-- Magnitude block 4 of the packed heights for mid row 19,
starting at bit 38400 of the signed polynomial's absolute value. -/
private def midRow19Part4 : ℤ :=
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
            (0x0000000000000000003099a0ffffffffffffffffffc26c45ffffffffffff * 2 ^ 480 +
              (0xffffffdf83e6000000000000000000025dfa00000000000000000011a00c * 2 ^ 240 +
                0x00000000000000000017b6ef00000000000000000016f783000000000000))) *
          2 ^ 1200 +
        ((0x000000125c8f0000000000000000000bdf34fffffffffffffffffff67eed * 2 ^ 240 +
              0xffffffffffffffffffe6d108ffffffffffffffffffd607e6ffffffffffff) *
            2 ^ 720 +
          (0xffffffd6e6c6fffffffffffffffffff5067b0000000000000000001424b5 * 2 ^ 480 +
            (0x000000000000000000307ca9000000000000000000400215000000000000 * 2 ^ 240 +
              0x0000002d250800000000000000000009a53dffffffffffffffffffe125e3))))))

/-- The 420 mirrored heights of mid row 19 evaluated at 2^96.
Each entry combines 5 consecutive original heights. -/
private def midRow19Packed : ℤ :=
  (midRow19Part0 * 2 ^ 0 + midRow19Part1 * 2 ^ 9600 + midRow19Part2 * 2 ^ 19200 +
    midRow19Part3 * 2 ^ 28800 +
    midRow19Part4 * 2 ^ 38400)

/-- Row 19 of the mid comparisons, with stride 5, energy, drop bound
and the outward integer bound on the scaled gamma correction. -/
def midRow19 : ShortRow :=
  ⟨420, 5, midRow19Packed, 23895852126, 249979806144600038038460, 747942845393053124007, 1,
    -986587877854102614638173⟩

-- The finite sums and symmetry check visit up to 2100 entries.
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
-- Decode signed digits and check the grouped gamma contribution in the kernel.
/-- The energy, normalized knots and gamma estimate of mid row 19 follow
from checking the packed square, the height bound and the signed products. -/
theorem mid_row_19_valid : midRow19.Valid := by exact ShortRow.valid_of_check (by decide +kernel)

/-- Magnitude block 0 of the packed heights for mid row 20,
starting at bit 0 of the signed polynomial's absolute value. -/
private def midRow20Part0 : ℤ :=
  (((((0x000000000000000447aa3b9b0000000000000004640b613c000000000000 * 2 ^ 240 +
                    0x0004812f4d7700000000000000049e7d26a30000000000000004bb828e09) *
                  2 ^ 720 +
                (0x0000000000000004d8127d4c0000000000000004f3d2373f000000000000 * 2 ^ 480 +
                  (0x00050e55f0c70000000000000005271be26500000000000000053d8574cb * 2 ^ 240 +
                    0x000000000000000551a0f8980000000000000005634fe438000000000000))) *
              2 ^ 1200 +
            ((0x0005723acf4300000000000000057e2ad12c000000000000000587167139 * 2 ^ 240 +
                  0x00000000000000058d05cafb00000000000000059008f3a4000000000000) *
                2 ^ 720 +
              (0x0005902bf9d500000000000000058d74e7e3000000000000000587eab396 * 2 ^ 480 +
                (0x00000000000000057f98d5a50000000000000005748ca2fb000000000000 * 2 ^ 240 +
                  0x000566ab8621000000000000000555f168dd00000000000000054295c31c)))) *
          2 ^ 2400 +
        (((0x00000000000000052cae03e400000000000000051425efda000000000000 * 2 ^ 240 +
                  0x0004f8f0dae50000000000000004db1888ce0000000000000004bab7c107) *
                2 ^ 720 +
              (0x000000000000000497f2490f000000000000000472f5ae45000000000000 * 2 ^ 480 +
                (0x00044be865f3000000000000000422ddceeb0000000000000003f7dd83c6 * 2 ^ 240 +
                  0x0000000000000003cafe2bae00000000000000039c58da46000000000000))) *
            2 ^ 1200 +
          ((0x00036be4cad800000000000000033980ff1a000000000000000305062ed5 * 2 ^ 240 +
                0x0000000000000002ce572743000000000000000295672886000000000000) *
              2 ^ 720 +
            (0x00025a4e5bf600000000000000021d37c87c0000000000000001de91c3f8 * 2 ^ 480 +
              (0x00000000000000019eeb555900000000000000015f4329b5000000000000 * 2 ^ 240 +
                0x000120c5e2a60000000000000000e4ee73f80000000000000000ad3c3fd0))))) *
      2 ^ 4800 +
    ((((0x00000000000000007b30d3f3000000000000000050208ec1000000000000 * 2 ^ 240 +
                  0x00002cfa9af6000000000000000012292c71ffffffffffffffffff8036b3) *
                2 ^ 720 +
              (0xfffffffffffffffff43f8e52ffffffffffffffffef4bc088ffffffffffff * 2 ^ 480 +
                (0xffffef1f841efffffffffffffffff21b3c50fffffffffffffffff69c9642 * 2 ^ 240 +
                  0xfffffffffffffffffb5b52b4ffffffffffffffffff5ff0df000000000000))) *
            2 ^ 1200 +
          ((0x000002272ca7000000000000000003915fcf000000000000000003c86bc0 * 2 ^ 240 +
                0x0000000000000000030bebc3000000000000000001d45d22000000000000) *
              2 ^ 720 +
            (0x000000ad3246ffffffffffffffffffd86d75ffffffffffffffffff62f59b * 2 ^ 480 +
              (0xffffffffffffffffff569617ffffffffffffffffffa70fd3000000000000 * 2 ^ 240 +
                0x000000185ca10000000000000000006d1dd0000000000000000000944da2)))) *
        2 ^ 2400 +
      (((0x000000000000000000800a910000000000000000003662bbffffffffffff * 2 ^ 240 +
                0xffffffeb941affffffffffffffffffb86981ffffffffffffffffffa2c05b) *
              2 ^ 720 +
            (0xffffffffffffffffffc07ed2fffffffffffffffffffaaf2e000000000000 * 2 ^ 480 +
              (0x00000025c0a50000000000000000003e265300000000000000000047e17c * 2 ^ 240 +
                0x00000000000000000029dbbbfffffffffffffffffffd2d07ffffffffffff))) *
          2 ^ 1200 +
        ((0xffffffd970f8ffffffffffffffffffc34e0cffffffffffffffffffd44ecc * 2 ^ 240 +
              0xffffffffffffffffffeed31700000000000000000008fd84000000000000) *
            2 ^ 720 +
          (0x000000231f0200000000000000000023e4f00000000000000000001caa48 * 2 ^ 480 +
            (0x0000000000000000000ec8f2fffffffffffffffffffe06b1ffffffffffff * 2 ^ 240 +
              0xffffffd93f7affffffffffffffffffbc8f4700000000000000000037144e))))))

/-- Magnitude block 1 of the packed heights for mid row 20,
starting at bit 9600 of the signed polynomial's absolute value. -/
private def midRow20Part1 : ℤ :=
  (((((0x00000000000000008e264d3000000000000000008f1c4716000000000000 * 2 ^ 240 +
                    0x00009029368d0000000000000000914ddaec000000000000000092895162) *
                  2 ^ 720 +
                (0x000000000000000093dc074b000000000000000095470cf9000000000000 * 2 ^ 480 +
                  (0x000096c95822000000000000000098643fc900000000000000009a1844d0 * 2 ^ 240 +
                    0x00000000000000009be4de6100000000000000009dca233a000000000000))) *
              2 ^ 1200 +
            ((0x00009fc860a40000000000000000a1e065b90000000000000000a412a41d * 2 ^ 240 +
                  0x0000000000000000a65ee0af0000000000000000a8c5f0cb000000000000) *
                2 ^ 720 +
              (0x0000ab479fa50000000000000000ade534af0000000000000000b09e3914 * 2 ^ 480 +
                (0x0000000000000000b373a50b0000000000000000b665eff4000000000000 * 2 ^ 240 +
                  0x0000b97591ce0000000000000000bca24e690000000000000000bfed2803)))) *
          2 ^ 2400 +
        (((0x0000000000000000c356efb30000000000000000c6e05323000000000000 * 2 ^ 240 +
                  0x0000ca89457a0000000000000000ce52dd0d0000000000000000d23d7cb0) *
                2 ^ 720 +
              (0x0000000000000000d6496c620000000000000000da77592d000000000000 * 2 ^ 480 +
                (0x0000dec871f10000000000000000e33dae450000000000000000e7d709d9 * 2 ^ 240 +
                  0x0000000000000000ec956dfe0000000000000000f179742d000000000000))) *
            2 ^ 1200 +
          ((0x0000f68475b10000000000000000fbb68e46000000000000000101119641 * 2 ^ 240 +
                0x00000000000000010695501600000000000000010c4329d0000000000000) *
              2 ^ 720 +
            (0x0001121b1c5b0000000000000001181fb2f400000000000000011e512c6b * 2 ^ 480 +
              (0x000000000000000124b097a500000000000000012b3eec51000000000000 * 2 ^ 240 +
                0x000131fc7d73000000000000000138eb3bfb0000000000000001400c28a9))))) *
      2 ^ 4800 +
    ((((0x0000000000000001475ffb6900000000000000014ee8ac03000000000000 * 2 ^ 240 +
                  0x000156a6eb9a00000000000000015e9bcc1e000000000000000166c8b5e1) *
                2 ^ 720 +
              (0x00000000000000016f2ee192000000000000000177d0adba000000000000 * 2 ^ 480 +
                (0x000180ada959000000000000000189b3c476000000000000000193080186 * 2 ^ 240 +
                  0x00000000000000019cb40b4c0000000000000001a6a1cc30000000000000))) *
            2 ^ 1200 +
          ((0x0001b0ca175c0000000000000001bb2eeaea0000000000000001c5d6700a * 2 ^ 240 +
                0x0000000000000001d0c5df7a0000000000000001dc00ed1e000000000000) *
              2 ^ 720 +
            (0x0001e789ca330000000000000001f360bd940000000000000001ff887219 * 2 ^ 480 +
              (0x00000000000000020c0264de000000000000000218d07346000000000000 * 2 ^ 240 +
                0x000225f49ab500000000000000023371671200000000000000024148e154)))) *
        2 ^ 2400 +
      (((0x00000000000000024f7c47f300000000000000025e0cf220000000000000 * 2 ^ 240 +
                0x00026cfd42b900000000000000027c4fc70700000000000000028c07de15) *
              2 ^ 720 +
            (0x00000000000000029c29b06d0000000000000002acb8b467000000000000 * 2 ^ 480 +
              (0x0002bdb870670000000000000002cf2ba6330000000000000002e115098d * 2 ^ 240 +
                0x0000000000000002f374f30d0000000000000003064ca2ed000000000000))) *
          2 ^ 1200 +
        ((0x0003199b746e00000000000000032d608ed30000000000000003419d57b5 * 2 ^ 240 +
              0x000000000000000356537f5200000000000000036b8627ce000000000000) *
            2 ^ 720 +
          (0x0003813c2d4a0000000000000003977fb6250000000000000003ae5e55db * 2 ^ 480 +
            (0x0000000000000003c5e827b10000000000000003de2fd823000000000000 * 2 ^ 240 +
              0x0003f747458700000000000000041138650700000000000000042c06b2e0))))))

/-- Magnitude block 2 of the packed heights for mid row 20,
starting at bit 19200 of the signed polynomial's absolute value. -/
private def midRow20Part2 : ℤ :=
  (((((0x00000000000000028c07de1500000000000000027c4fc707000000000000 * 2 ^ 240 +
                    0x00026cfd42b900000000000000025e0cf22000000000000000024f7c47f3) *
                  2 ^ 720 +
                (0x00000000000000024148e154000000000000000233716712000000000000 * 2 ^ 480 +
                  (0x000225f49ab5000000000000000218d0734600000000000000020c0264de * 2 ^ 240 +
                    0x0000000000000001ff8872190000000000000001f360bd94000000000000))) *
              2 ^ 1200 +
            ((0x0001e789ca330000000000000001dc00ed1e0000000000000001d0c5df7a * 2 ^ 240 +
                  0x0000000000000001c5d6700a0000000000000001bb2eeaea000000000000) *
                2 ^ 720 +
              (0x0001b0ca175c0000000000000001a6a1cc3000000000000000019cb40b4c * 2 ^ 480 +
                (0x000000000000000193080186000000000000000189b3c476000000000000 * 2 ^ 240 +
                  0x000180ada959000000000000000177d0adba00000000000000016f2ee192)))) *
          2 ^ 2400 +
        (((0x000000000000000166c8b5e100000000000000015e9bcc1e000000000000 * 2 ^ 240 +
                  0x000156a6eb9a00000000000000014ee8ac030000000000000001475ffb69) *
                2 ^ 720 +
              (0x0000000000000001400c28a9000000000000000138eb3bfb000000000000 * 2 ^ 480 +
                (0x000131fc7d7300000000000000012b3eec51000000000000000124b097a5 * 2 ^ 240 +
                  0x00000000000000011e512c6b0000000000000001181fb2f4000000000000))) *
            2 ^ 1200 +
          ((0x0001121b1c5b00000000000000010c4329d0000000000000000106955016 * 2 ^ 240 +
                0x0000000000000001011196410000000000000000fbb68e46000000000000) *
              2 ^ 720 +
            (0x0000f68475b10000000000000000f179742d0000000000000000ec956dfe * 2 ^ 480 +
              (0x0000000000000000e7d709d90000000000000000e33dae45000000000000 * 2 ^ 240 +
                0x0000dec871f10000000000000000da77592d0000000000000000d6496c62))))) *
      2 ^ 4800 +
    ((((0x0000000000000000d23d7cb00000000000000000ce52dd0d000000000000 * 2 ^ 240 +
                  0x0000ca89457a0000000000000000c6e053230000000000000000c356efb3) *
                2 ^ 720 +
              (0x0000000000000000bfed28030000000000000000bca24e69000000000000 * 2 ^ 480 +
                (0x0000b97591ce0000000000000000b665eff40000000000000000b373a50b * 2 ^ 240 +
                  0x0000000000000000b09e39140000000000000000ade534af000000000000))) *
            2 ^ 1200 +
          ((0x0000ab479fa50000000000000000a8c5f0cb0000000000000000a65ee0af * 2 ^ 240 +
                0x0000000000000000a412a41d0000000000000000a1e065b9000000000000) *
              2 ^ 720 +
            (0x00009fc860a400000000000000009dca233a00000000000000009be4de61 * 2 ^ 480 +
              (0x00000000000000009a1844d0000000000000000098643fc9000000000000 * 2 ^ 240 +
                0x000096c95822000000000000000095470cf9000000000000000093dc074b)))) *
        2 ^ 2400 +
      (((0x0000000000000000928951620000000000000000914ddaec000000000000 * 2 ^ 240 +
                0x00009029368d00000000000000008f1c471600000000000000008e264d30) *
              2 ^ 720 +
            (0x00000000000000008d47a08300000000000000008c7edecd000000000000 * 2 ^ 480 +
              (0x00008bccccaf00000000000000008b31a68600000000000000008aaca187 * 2 ^ 240 +
                0x00000000000000008a3e3ca4000000000000000089e5c3f3000000000000))) *
          2 ^ 1200 +
        ((0x000089a33f5400000000000000008977133900000000000000008960aa08 * 2 ^ 240 +
              0x00000000000000008960aa08000000000000000089771339000000000000) *
            2 ^ 720 +
          (0x000089a33f54000000000000000089e5c3f300000000000000008a3e3ca4 * 2 ^ 480 +
            (0x00000000000000008aaca18700000000000000008b31a686000000000000 * 2 ^ 240 +
              0x00008bccccaf00000000000000008c7edecd00000000000000008d47a083))))))

/-- Magnitude block 3 of the packed heights for mid row 20,
starting at bit 28800 of the signed polynomial's absolute value. -/
private def midRow20Part3 : ℤ :=
  (((((0xffffffffffffffffffa2c05bffffffffffffffffffb86981ffffffffffff * 2 ^ 240 +
                    0xffffffeb941b0000000000000000003662bc000000000000000000800a91) *
                  2 ^ 720 +
                (0x000000000000000000944da20000000000000000006d1dd0000000000000 * 2 ^ 480 +
                  (0x000000185ca0ffffffffffffffffffa70fd2ffffffffffffffffff569617 * 2 ^ 240 +
                    0xffffffffffffffffff62f59bffffffffffffffffffd86d76000000000000))) *
              2 ^ 1200 +
            ((0x000000ad3247000000000000000001d45d220000000000000000030bebc3 * 2 ^ 240 +
                  0x000000000000000003c86bc0000000000000000003915fcf000000000000) *
                2 ^ 720 +
              (0x000002272ca6ffffffffffffffffff5ff0defffffffffffffffffb5b52b4 * 2 ^ 480 +
                (0xfffffffffffffffff69c9642fffffffffffffffff21b3c50ffffffffffff * 2 ^ 240 +
                  0xffffef1f841effffffffffffffffef4bc088fffffffffffffffff43f8e52)))) *
          2 ^ 2400 +
        (((0xffffffffffffffffff8036b4000000000000000012292c72000000000000 * 2 ^ 240 +
                  0x00002cfa9af6000000000000000050208ec100000000000000007b30d3f3) *
                2 ^ 720 +
              (0x0000000000000000ad3c3fd00000000000000000e4ee73f8000000000000 * 2 ^ 480 +
                (0x000120c5e2a600000000000000015f4329b500000000000000019eeb5559 * 2 ^ 240 +
                  0x0000000000000001de91c3f800000000000000021d37c87c000000000000))) *
            2 ^ 1200 +
          ((0x00025a4e5bf60000000000000002956728860000000000000002ce572743 * 2 ^ 240 +
                0x000000000000000305062ed500000000000000033980ff1a000000000000) *
              2 ^ 720 +
            (0x00036be4cad800000000000000039c58da460000000000000003cafe2bae * 2 ^ 480 +
              (0x0000000000000003f7dd83c6000000000000000422ddceeb000000000000 * 2 ^ 240 +
                0x00044be865f3000000000000000472f5ae45000000000000000497f2490f))))) *
      2 ^ 4800 +
    ((((0x0000000000000004bab7c1070000000000000004db1888ce000000000000 * 2 ^ 240 +
                  0x0004f8f0dae500000000000000051425efda00000000000000052cae03e4) *
                2 ^ 720 +
              (0x00000000000000054295c31c000000000000000555f168dd000000000000 * 2 ^ 480 +
                (0x000566ab86210000000000000005748ca2fb00000000000000057f98d5a5 * 2 ^ 240 +
                  0x000000000000000587eab39600000000000000058d74e7e3000000000000))) *
            2 ^ 1200 +
          ((0x0005902bf9d500000000000000059008f3a400000000000000058d05cafb * 2 ^ 240 +
                0x00000000000000058716713900000000000000057e2ad12c000000000000) *
              2 ^ 720 +
            (0x0005723acf430000000000000005634fe438000000000000000551a0f898 * 2 ^ 480 +
              (0x00000000000000053d8574cb0000000000000005271be265000000000000 * 2 ^ 240 +
                0x00050e55f0c70000000000000004f3d2373f0000000000000004d8127d4c)))) *
        2 ^ 2400 +
      (((0x0000000000000004bb828e0900000000000000049e7d26a3000000000000 * 2 ^ 240 +
                0x0004812f4d770000000000000004640b613c000000000000000447aa3b9b) *
              2 ^ 720 +
            (0x00000000000000042c06b2e0000000000000000411386507000000000000 * 2 ^ 480 +
              (0x0003f74745870000000000000003de2fd8230000000000000003c5e827b1 * 2 ^ 240 +
                0x0000000000000003ae5e55db0000000000000003977fb625000000000000))) *
          2 ^ 1200 +
        ((0x0003813c2d4a00000000000000036b8627ce000000000000000356537f52 * 2 ^ 240 +
              0x0000000000000003419d57b500000000000000032d608ed3000000000000) *
            2 ^ 720 +
          (0x0003199b746e0000000000000003064ca2ed0000000000000002f374f30d * 2 ^ 480 +
            (0x0000000000000002e115098d0000000000000002cf2ba633000000000000 * 2 ^ 240 +
              0x0002bdb870670000000000000002acb8b46700000000000000029c29b06d))))))

/-- Magnitude block 4 of the packed heights for mid row 20,
starting at bit 38400 of the signed polynomial's absolute value. -/
private def midRow20Part4 : ℤ :=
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
            (0x00000000000000000037144dffffffffffffffffffbc8f46ffffffffffff * 2 ^ 480 +
              (0xffffffd93f7afffffffffffffffffffe06b20000000000000000000ec8f3 * 2 ^ 240 +
                0x0000000000000000001caa4800000000000000000023e4f0000000000000))) *
          2 ^ 1200 +
        ((0x000000231f0200000000000000000008fd83ffffffffffffffffffeed316 * 2 ^ 240 +
              0xffffffffffffffffffd44eccffffffffffffffffffc34e0cffffffffffff) *
            2 ^ 720 +
          (0xffffffd970f8fffffffffffffffffffd2d0800000000000000000029dbbc * 2 ^ 480 +
            (0x00000000000000000047e17c0000000000000000003e2653000000000000 * 2 ^ 240 +
              0x00000025c0a4fffffffffffffffffffaaf2dffffffffffffffffffc07ed2))))))

/-- The 420 mirrored heights of mid row 20 evaluated at 2^96.
Each entry combines 5 consecutive original heights. -/
private def midRow20Packed : ℤ :=
  (midRow20Part0 * 2 ^ 0 + midRow20Part1 * 2 ^ 9600 + midRow20Part2 * 2 ^ 19200 +
    midRow20Part3 * 2 ^ 28800 +
    midRow20Part4 * 2 ^ 38400)

/-- Row 20 of the mid comparisons, with stride 5, energy, drop bound
and the outward integer bound on the scaled gamma correction. -/
def midRow20 : ShortRow :=
  ⟨420, 5, midRow20Packed, 23893637589, 249979821783825606401810, 748496351091188393692, 1,
    -986026931244033633017746⟩

-- The finite sums and symmetry check visit up to 2100 entries.
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
-- Decode signed digits and check the grouped gamma contribution in the kernel.
/-- The energy, normalized knots and gamma estimate of mid row 20 follow
from checking the packed square, the height bound and the signed products. -/
theorem mid_row_20_valid : midRow20.Valid := by exact ShortRow.valid_of_check (by decide +kernel)

end PseudoPrime.PrimeTestBounds.MillerRabin
