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

/-- Magnitude block 0 of the packed heights for mid row 33,
starting at bit 0 of the signed polynomial's absolute value. -/
private def midRow33Part0 : ℤ :=
  (((((0xfffffffffffffffce889d714fffffffffffffffcd4a2c723ffffffffffff * 2 ^ 240 +
                    0xfffcc0378c2dfffffffffffffffcab49cf63fffffffffffffffc95dc6207) *
                  2 ^ 720 +
                (0xfffffffffffffffc7ff17462fffffffffffffffc698870ceffffffffffff * 2 ^ 480 +
                  (0xfffc529b0be9fffffffffffffffc3b1a349bfffffffffffffffc22f010d5 * 2 ^ 240 +
                    0xfffffffffffffffc0a03561cfffffffffffffffbf03c63e8ffffffffffff))) *
              2 ^ 1200 +
            ((0xfffbd58af2dafffffffffffffffbb9ec850dfffffffffffffffb9d72d7d1 * 2 ^ 240 +
                  0xfffffffffffffffb8048d3c2fffffffffffffffb62b1bd40ffffffffffff) *
                2 ^ 720 +
              (0xfffb4506c751fffffffffffffffb27b1e17ffffffffffffffffb0b2760d3 * 2 ^ 480 +
                (0xfffffffffffffffaefde256bfffffffffffffffad6483749ffffffffffff * 2 ^ 240 +
                  0xfffabecc1ddbfffffffffffffffaa9bf6c23fffffffffffffffa9764741a)))) *
          2 ^ 2400 +
        (((0xfffffffffffffffa87eaa22dfffffffffffffffa7b6e9803ffffffffffff * 2 ^ 240 +
                  0xfffa7202bf48fffffffffffffffa6bac83abfffffffffffffffa684e315c) *
                2 ^ 720 +
              (0xfffffffffffffffa67db2ba0fffffffffffffffa6a4f26dbffffffffffff * 2 ^ 480 +
                (0xfffa6fa8cacdfffffffffffffffa77e64f81fffffffffffffffa82fc6423 * 2 ^ 240 +
                  0xfffffffffffffffa90e44535fffffffffffffffaa1a65d01ffffffffffff))) *
            2 ^ 1200 +
          ((0xfffab53ac313fffffffffffffffacb8c45c6fffffffffffffffae485de4d * 2 ^ 240 +
                0xfffffffffffffffb00166d63fffffffffffffffb1e32f6cbffffffffffff) *
              2 ^ 720 +
            (0xfffb3ed70b5afffffffffffffffb6200d43ffffffffffffffffb87a8dc38 * 2 ^ 480 +
              (0xfffffffffffffffbafb763f6fffffffffffffffbda0a63b4ffffffffffff * 2 ^ 240 +
                0xfffc0683921ffffffffffffffffc34e243b1fffffffffffffffc64edd444))))) *
      2 ^ 4800 +
    ((((0xfffffffffffffffc969b85a5fffffffffffffffcc9f0f992ffffffffffff * 2 ^ 240 +
                  0xfffcff132670fffffffffffffffd362c5bbafffffffffffffffd6f62f09b) *
                2 ^ 720 +
              (0xfffffffffffffffdaacb734ffffffffffffffffde863e3f4ffffffffffff * 2 ^ 480 +
                (0xfffe27e8741efffffffffffffffe689d8c67fffffffffffffffea967b28c * 2 ^ 240 +
                  0xfffffffffffffffee8f6382fffffffffffffffff25c062d6ffffffffffff))) *
            2 ^ 1200 +
          ((0xffff5e1a034fffffffffffffffff904e7761ffffffffffffffffbaee0720 * 2 ^ 240 +
                0xffffffffffffffffdd023b02fffffffffffffffff622752f000000000000) *
              2 ^ 720 +
            (0x0000068fd99e00000000000000000f2f82f5000000000000000011760d85 * 2 ^ 480 +
              (0x00000000000000000f48affd00000000000000000aa899f5000000000000 * 2 ^ 240 +
                0x0000055b078d000000000000000000c41c7cfffffffffffffffffdb429fe)))) *
        2 ^ 2400 +
      (((0xfffffffffffffffffc6128ebfffffffffffffffffc8af59cffffffffffff * 2 ^ 240 +
                0xfffffda3691efffffffffffffffffeefedcfffffffffffffffffffea9d92) *
              2 ^ 720 +
            (0x000000000000000000618a260000000000000000005d5eb8000000000000 * 2 ^ 480 +
              (0x0000000d1283ffffffffffffffffffbf104affffffffffffffffff97607d * 2 ^ 240 +
                0xffffffffffffffffffa298f5ffffffffffffffffffdb2ec1000000000000))) *
          2 ^ 1200 +
        ((0x0000001431700000000000000000002c22080000000000000000001e55bd * 2 ^ 240 +
              0xfffffffffffffffffffc28a5ffffffffffffffffffe6ff31ffffffffffff) *
            2 ^ 720 +
          (0xffffffe5c8b8fffffffffffffffffff0f07f0000000000000000000838db * 2 ^ 480 +
            (0x00000000000000000011dc300000000000000000000a2e9effffffffffff * 2 ^ 240 +
              0xfffffff99d75fffffffffffffffffff5bcdb00000000000000000002ee27))))))

/-- Magnitude block 1 of the packed heights for mid row 33,
starting at bit 9600 of the signed polynomial's absolute value. -/
private def midRow33Part1 : ℤ :=
  (((((0xffffffffffffffff9901282affffffffffffffff984fafbdffffffffffff * 2 ^ 240 +
                    0xffff978da91affffffffffffffff96baf72bffffffffffffffff95d76578) *
                  2 ^ 720 +
                (0xffffffffffffffff94e2d9ffffffffffffffffff93dd2db5ffffffffffff * 2 ^ 480 +
                  (0xffff92c62124ffffffffffffffff919da22bffffffffffffffff90638a83 * 2 ^ 240 +
                    0xffffffffffffffff8f178debffffffffffffffff8db9726cffffffffffff))) *
              2 ^ 1200 +
            ((0xffff8c490e3effffffffffffffff8ac630cbffffffffffffffff89309d6e * 2 ^ 240 +
                  0xffffffffffffffff8787ff7fffffffffffffffff85cc17beffffffffffff) *
                2 ^ 720 +
              (0xffff83fc9cb0ffffffffffffffff82194890ffffffffffffffff8021d177 * 2 ^ 480 +
                (0xffffffffffffffff7e15e249ffffffffffffffff7bf52b45ffffffffffff * 2 ^ 240 +
                  0xffff79bf63a3ffffffffffffffff77741645ffffffffffffffff7512e8a1)))) *
          2 ^ 2400 +
        (((0xffffffffffffffff729b81ceffffffffffffffff700d83a6ffffffffffff * 2 ^ 240 +
                  0xffff6d68723dffffffffffffffff6aabef41ffffffffffffffff67d78b60) *
                2 ^ 720 +
              (0xffffffffffffffff64eacbdaffffffffffffffff61e53787ffffffffffff * 2 ^ 480 +
                (0xffff5ec65a46ffffffffffffffff5b8dbc9fffffffffffffffff583acf1b * 2 ^ 240 +
                  0xffffffffffffffff54ccfeccffffffffffffffff5143bc52ffffffffffff))) *
            2 ^ 1200 +
          ((0xffff4d9e8958ffffffffffffffff49dcd0b1ffffffffffffffff45fe03d4 * 2 ^ 240 +
                0xffffffffffffffff42016ff7ffffffffffffffff3de6691cffffffffffff) *
              2 ^ 720 +
            (0xffff39ac4d96ffffffffffffffff3552891cffffffffffffffff30d848ea * 2 ^ 480 +
              (0xffffffffffffffff2c3ce63fffffffffffffffff277fa7afffffffffffff * 2 ^ 240 +
                0xffff229fb63fffffffffffffffff1d9c5d6bffffffffffffffff1874d339))))) *
      2 ^ 4800 +
    ((((0xffffffffffffffff13283d9fffffffffffffffff0db5c4afffffffffffff * 2 ^ 240 +
                  0xffff081c84acffffffffffffffff025b90fbfffffffffffffffefc720393) *
                2 ^ 720 +
              (0xfffffffffffffffef65ef4fbfffffffffffffffef02169e2ffffffffffff * 2 ^ 480 +
                (0xfffee9b85953fffffffffffffffee322c9aefffffffffffffffedc5fad34 * 2 ^ 240 +
                  0xfffffffffffffffed56dd8b7fffffffffffffffece4c3788ffffffffffff))) *
            2 ^ 1200 +
          ((0xfffec6f9adb8fffffffffffffffebf751b51fffffffffffffffeb7bd41dc * 2 ^ 240 +
                0xfffffffffffffffeafd0ccc2fffffffffffffffea7ae9503ffffffffffff) *
              2 ^ 720 +
            (0xfffe9f5548a0fffffffffffffffe96c3922efffffffffffffffe8df81854 * 2 ^ 480 +
              (0xfffffffffffffffe84f15d03fffffffffffffffe7badf55effffffffffff * 2 ^ 240 +
                0xfffe722c66edfffffffffffffffe686b2fbbfffffffffffffffe5e68cc0b)))) *
        2 ^ 2400 +
      (((0xfffffffffffffffe5423a07bfffffffffffffffe4999fa85ffffffffffff * 2 ^ 240 +
                0xfffe3eca285ffffffffffffffffe33b26bacfffffffffffffffe2851155d) *
              2 ^ 720 +
            (0xfffffffffffffffe1ca448ddfffffffffffffffe10aa17a1ffffffffffff * 2 ^ 480 +
              (0xfffe0460a8a1fffffffffffffffdf7c601c6fffffffffffffffdead46f16 * 2 ^ 240 +
                0xfffffffffffffffddd8bff0bfffffffffffffffdcff1986fffffffffffff))) *
          2 ^ 1200 +
        ((0xfffdc2021226fffffffffffffffdb3b84169fffffffffffffffda50e968f * 2 ^ 240 +
              0xfffffffffffffffd9600a165fffffffffffffffd868bd6cdffffffffffff) *
            2 ^ 720 +
          (0xfffd76af6b5bfffffffffffffffd666b5d4afffffffffffffffd55bf5033 * 2 ^ 480 +
            (0xfffffffffffffffd44aa1178fffffffffffffffd3328aa82ffffffffffff * 2 ^ 240 +
              0xfffd2136ebc3fffffffffffffffd0ecfb554fffffffffffffffcfbed1b56))))))

/-- Magnitude block 2 of the packed heights for mid row 33,
starting at bit 19200 of the signed polynomial's absolute value. -/
private def midRow33Part2 : ℤ :=
  (((((0xfffffffffffffffe2851155dfffffffffffffffe33b26bacffffffffffff * 2 ^ 240 +
                    0xfffe3eca285ffffffffffffffffe4999fa85fffffffffffffffe5423a07b) *
                  2 ^ 720 +
                (0xfffffffffffffffe5e68cc0bfffffffffffffffe686b2fbbffffffffffff * 2 ^ 480 +
                  (0xfffe722c66edfffffffffffffffe7badf55efffffffffffffffe84f15d03 * 2 ^ 240 +
                    0xfffffffffffffffe8df81854fffffffffffffffe96c3922effffffffffff))) *
              2 ^ 1200 +
            ((0xfffe9f5548a0fffffffffffffffea7ae9503fffffffffffffffeafd0ccc2 * 2 ^ 240 +
                  0xfffffffffffffffeb7bd41dcfffffffffffffffebf751b51ffffffffffff) *
                2 ^ 720 +
              (0xfffec6f9adb8fffffffffffffffece4c3788fffffffffffffffed56dd8b7 * 2 ^ 480 +
                (0xfffffffffffffffedc5fad34fffffffffffffffee322c9aeffffffffffff * 2 ^ 240 +
                  0xfffee9b85953fffffffffffffffef02169e2fffffffffffffffef65ef4fb)))) *
          2 ^ 2400 +
        (((0xfffffffffffffffefc720393ffffffffffffffff025b90fbffffffffffff * 2 ^ 240 +
                  0xffff081c84acffffffffffffffff0db5c4afffffffffffffffff13283d9f) *
                2 ^ 720 +
              (0xffffffffffffffff1874d339ffffffffffffffff1d9c5d6bffffffffffff * 2 ^ 480 +
                (0xffff229fb63fffffffffffffffff277fa7afffffffffffffffff2c3ce63f * 2 ^ 240 +
                  0xffffffffffffffff30d848eaffffffffffffffff3552891cffffffffffff))) *
            2 ^ 1200 +
          ((0xffff39ac4d96ffffffffffffffff3de6691cffffffffffffffff42016ff7 * 2 ^ 240 +
                0xffffffffffffffff45fe03d4ffffffffffffffff49dcd0b1ffffffffffff) *
              2 ^ 720 +
            (0xffff4d9e8958ffffffffffffffff5143bc52ffffffffffffffff54ccfecc * 2 ^ 480 +
              (0xffffffffffffffff583acf1bffffffffffffffff5b8dbc9fffffffffffff * 2 ^ 240 +
                0xffff5ec65a46ffffffffffffffff61e53787ffffffffffffffff64eacbda))))) *
      2 ^ 4800 +
    ((((0xffffffffffffffff67d78b60ffffffffffffffff6aabef41ffffffffffff * 2 ^ 240 +
                  0xffff6d68723dffffffffffffffff700d83a6ffffffffffffffff729b81ce) *
                2 ^ 720 +
              (0xffffffffffffffff7512e8a1ffffffffffffffff77741645ffffffffffff * 2 ^ 480 +
                (0xffff79bf63a3ffffffffffffffff7bf52b45ffffffffffffffff7e15e249 * 2 ^ 240 +
                  0xffffffffffffffff8021d177ffffffffffffffff82194890ffffffffffff))) *
            2 ^ 1200 +
          ((0xffff83fc9cb0ffffffffffffffff85cc17beffffffffffffffff8787ff7f * 2 ^ 240 +
                0xffffffffffffffff89309d6effffffffffffffff8ac630cbffffffffffff) *
              2 ^ 720 +
            (0xffff8c490e3effffffffffffffff8db9726cffffffffffffffff8f178deb * 2 ^ 480 +
              (0xffffffffffffffff90638a83ffffffffffffffff919da22bffffffffffff * 2 ^ 240 +
                0xffff92c62124ffffffffffffffff93dd2db5ffffffffffffffff94e2d9ff)))) *
        2 ^ 2400 +
      (((0xffffffffffffffff95d76578ffffffffffffffff96baf72bffffffffffff * 2 ^ 240 +
                0xffff978da91affffffffffffffff984fafbdffffffffffffffff9901282a) *
              2 ^ 720 +
            (0xffffffffffffffff99a2252cffffffffffffffff9a32afabffffffffffff * 2 ^ 480 +
              (0xffff9ab2eeeaffffffffffffffff9b22f94effffffffffffffff9b82e270 * 2 ^ 240 +
                0xffffffffffffffff9bd2c4d7ffffffffffffffff9c129897ffffffffffff))) *
          2 ^ 1200 +
        ((0xffff9c42664cffffffffffffffff9c624b64ffffffffffffffff9c723b7c * 2 ^ 240 +
              0xffffffffffffffff9c723b7cffffffffffffffff9c624b64ffffffffffff) *
            2 ^ 720 +
          (0xffff9c42664cffffffffffffffff9c129897ffffffffffffffff9bd2c4d7 * 2 ^ 480 +
            (0xffffffffffffffff9b82e270ffffffffffffffff9b22f94effffffffffff * 2 ^ 240 +
              0xffff9ab2eeeaffffffffffffffff9a32afabffffffffffffffff99a2252c))))))

/-- Magnitude block 3 of the packed heights for mid row 33,
starting at bit 28800 of the signed polynomial's absolute value. -/
private def midRow33Part3 : ℤ :=
  (((((0xffffffffffffffffffea9d91fffffffffffffffffeefedcfffffffffffff * 2 ^ 240 +
                    0xfffffda3691efffffffffffffffffc8af59cfffffffffffffffffc6128eb) *
                  2 ^ 720 +
                (0xfffffffffffffffffdb429ff000000000000000000c41c7d000000000000 * 2 ^ 480 +
                  (0x0000055b078d00000000000000000aa899f500000000000000000f48affd * 2 ^ 240 +
                    0x000000000000000011760d8500000000000000000f2f82f5000000000000))) *
              2 ^ 1200 +
            ((0x0000068fd99dfffffffffffffffff622752effffffffffffffffdd023b02 * 2 ^ 240 +
                  0xffffffffffffffffbaee0720ffffffffffffffff904e7761ffffffffffff) *
                2 ^ 720 +
              (0xffff5e1a034fffffffffffffffff25c062d6fffffffffffffffee8f6382f * 2 ^ 480 +
                (0xfffffffffffffffea967b28cfffffffffffffffe689d8c67ffffffffffff * 2 ^ 240 +
                  0xfffe27e8741efffffffffffffffde863e3f4fffffffffffffffdaacb734f)))) *
          2 ^ 2400 +
        (((0xfffffffffffffffd6f62f09bfffffffffffffffd362c5bbaffffffffffff * 2 ^ 240 +
                  0xfffcff132670fffffffffffffffcc9f0f992fffffffffffffffc969b85a5) *
                2 ^ 720 +
              (0xfffffffffffffffc64edd444fffffffffffffffc34e243b1ffffffffffff * 2 ^ 480 +
                (0xfffc0683921ffffffffffffffffbda0a63b4fffffffffffffffbafb763f6 * 2 ^ 240 +
                  0xfffffffffffffffb87a8dc38fffffffffffffffb6200d43fffffffffffff))) *
            2 ^ 1200 +
          ((0xfffb3ed70b5afffffffffffffffb1e32f6cbfffffffffffffffb00166d63 * 2 ^ 240 +
                0xfffffffffffffffae485de4dfffffffffffffffacb8c45c6ffffffffffff) *
              2 ^ 720 +
            (0xfffab53ac313fffffffffffffffaa1a65d01fffffffffffffffa90e44535 * 2 ^ 480 +
              (0xfffffffffffffffa82fc6423fffffffffffffffa77e64f81ffffffffffff * 2 ^ 240 +
                0xfffa6fa8cacdfffffffffffffffa6a4f26dbfffffffffffffffa67db2ba0))))) *
      2 ^ 4800 +
    ((((0xfffffffffffffffa684e315cfffffffffffffffa6bac83abffffffffffff * 2 ^ 240 +
                  0xfffa7202bf48fffffffffffffffa7b6e9803fffffffffffffffa87eaa22d) *
                2 ^ 720 +
              (0xfffffffffffffffa9764741afffffffffffffffaa9bf6c23ffffffffffff * 2 ^ 480 +
                (0xfffabecc1ddbfffffffffffffffad6483749fffffffffffffffaefde256b * 2 ^ 240 +
                  0xfffffffffffffffb0b2760d3fffffffffffffffb27b1e17fffffffffffff))) *
            2 ^ 1200 +
          ((0xfffb4506c751fffffffffffffffb62b1bd40fffffffffffffffb8048d3c2 * 2 ^ 240 +
                0xfffffffffffffffb9d72d7d1fffffffffffffffbb9ec850dffffffffffff) *
              2 ^ 720 +
            (0xfffbd58af2dafffffffffffffffbf03c63e8fffffffffffffffc0a03561c * 2 ^ 480 +
              (0xfffffffffffffffc22f010d5fffffffffffffffc3b1a349bffffffffffff * 2 ^ 240 +
                0xfffc529b0be9fffffffffffffffc698870cefffffffffffffffc7ff17462)))) *
        2 ^ 2400 +
      (((0xfffffffffffffffc95dc6207fffffffffffffffcab49cf63ffffffffffff * 2 ^ 240 +
                0xfffcc0378c2dfffffffffffffffcd4a2c723fffffffffffffffce889d714) *
              2 ^ 720 +
            (0xfffffffffffffffcfbed1b56fffffffffffffffd0ecfb554ffffffffffff * 2 ^ 480 +
              (0xfffd2136ebc3fffffffffffffffd3328aa82fffffffffffffffd44aa1178 * 2 ^ 240 +
                0xfffffffffffffffd55bf5033fffffffffffffffd666b5d4affffffffffff))) *
          2 ^ 1200 +
        ((0xfffd76af6b5bfffffffffffffffd868bd6cdfffffffffffffffd9600a165 * 2 ^ 240 +
              0xfffffffffffffffda50e968ffffffffffffffffdb3b84169ffffffffffff) *
            2 ^ 720 +
          (0xfffdc2021226fffffffffffffffdcff1986ffffffffffffffffddd8bff0b * 2 ^ 480 +
            (0xfffffffffffffffdead46f16fffffffffffffffdf7c601c6ffffffffffff * 2 ^ 240 +
              0xfffe0460a8a1fffffffffffffffe10aa17a1fffffffffffffffe1ca448dd))))))

/-- Magnitude block 4 of the packed heights for mid row 33,
starting at bit 38400 of the signed polynomial's absolute value. -/
private def midRow33Part4 : ℤ :=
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
            (0x00000000000000000002ee26fffffffffffffffffff5bcdaffffffffffff * 2 ^ 480 +
              (0xfffffff99d760000000000000000000a2e9f00000000000000000011dc30 * 2 ^ 240 +
                0x0000000000000000000838dafffffffffffffffffff0f07effffffffffff))) *
          2 ^ 1200 +
        ((0xffffffe5c8b8ffffffffffffffffffe6ff31fffffffffffffffffffc28a6 * 2 ^ 240 +
              0x0000000000000000001e55be0000000000000000002c2208000000000000) *
            2 ^ 720 +
          (0x00000014316fffffffffffffffffffdb2ec0ffffffffffffffffffa298f5 * 2 ^ 480 +
            (0xffffffffffffffffff97607dffffffffffffffffffbf104b000000000000 * 2 ^ 240 +
              0x0000000d12840000000000000000005d5eb8000000000000000000618a25))))))

/-- The 420 mirrored heights of mid row 33 evaluated at 2^96.
Each entry combines 5 consecutive original heights. -/
private def midRow33Packed : ℤ :=
  -(midRow33Part0 * 2 ^ 0 + midRow33Part1 * 2 ^ 9600 + midRow33Part2 * 2 ^ 19200 +
      midRow33Part3 * 2 ^ 28800 +
      midRow33Part4 * 2 ^ 38400)

/-- Row 33 of the mid comparisons, with stride 5, energy, drop bound
and the outward integer bound on the scaled gamma correction. -/
def midRow33 : ShortRow :=
  ⟨420, 5, midRow33Packed, 24027386975, 249979310698391004569560, 760203246650644485684, 1,
    -976914378116965110984926⟩

-- The finite sums and symmetry check visit up to 2100 entries.
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
-- Decode signed digits and check the grouped gamma contribution in the kernel.
/-- The energy, normalized knots and gamma estimate of mid row 33 follow
from checking the packed square, the height bound and the signed products. -/
theorem mid_row_33_valid : midRow33.Valid := by exact ShortRow.valid_of_check (by decide +kernel)

/-- Magnitude block 0 of the packed heights for mid row 34,
starting at bit 0 of the signed polynomial's absolute value. -/
private def midRow34Part0 : ℤ :=
  (((((0x0000000000000003040760830000000000000003176a4e61000000000000 * 2 ^ 240 +
                    0x00032b52e67d00000000000000033fc172a3000000000000000354b36e34) *
                  2 ^ 720 +
                (0x00000000000000036a255c010000000000000003801482a6000000000000 * 2 ^ 480 +
                  (0x00039680e3e70000000000000003ad708ddc0000000000000003c4f266c7 * 2 ^ 240 +
                    0x0000000000000003dd1c83380000000000000003f6088dc1000000000000))) *
              2 ^ 1200 +
            ((0x00040fcee13b00000000000000042a806121000000000000000446202a38 * 2 ^ 240 +
                  0x0000000000000004629c4c9e00000000000000047fc9d8f3000000000000) *
                2 ^ 720 +
              (0x00049d659af70000000000000004bb16828e0000000000000004d8724d61 * 2 ^ 480 +
                (0x0000000000000004f504a22500000000000000051056277e000000000000 * 2 ^ 240 +
                  0x000529f41ddd00000000000000054177689f0000000000000005568a289e)))) *
          2 ^ 2400 +
        (((0x000000000000000568ea463200000000000000057868c77c000000000000 * 2 ^ 240 +
                  0x000584e94be800000000000000058e5f5e1b000000000000000594bb79e4) *
                2 ^ 720 +
              (0x0000000000000005980313d10000000000000005986fcdfc000000000000 * 2 ^ 480 +
                (0x000596039265000000000000000590b87f8900000000000000058887d23a * 2 ^ 240 +
                  0x00000000000000057d6f794800000000000000056f84ed91000000000000))) *
            2 ^ 1200 +
          ((0x00055ecca92000000000000000054b307291000000000000000534c911d9 * 2 ^ 240 +
                0x00000000000000051bb6ff2d0000000000000005001430d2000000000000) *
              2 ^ 720 +
            (0x0004e1f082c40000000000000004c1505fbb00000000000000049e309694 * 2 ^ 480 +
              (0x0000000000000004788fe5800000000000000004507baac2000000000000 * 2 ^ 240 +
                0x0004261592ae0000000000000003f989b5ab0000000000000003cb0c1408))))) *
      2 ^ 4800 +
    ((((0x00000000000000039ae21a4200000000000000036929bd26000000000000 * 2 ^ 240 +
                  0x000335d098d0000000000000000300aa87250000000000000002c9880033) *
                2 ^ 720 +
              (0x000000000000000290414add000000000000000254c5618e000000000000 * 2 ^ 480 +
                (0x0002172805df0000000000000001d7a134df000000000000000196dfcd40 * 2 ^ 240 +
                  0x00000000000000015609313000000000000000011675955b000000000000))) *
            2 ^ 1200 +
          ((0x0000d99ad1440000000000000000a12abb0500000000000000006ed527b1 * 2 ^ 240 +
                0x00000000000000004416bcba000000000000000022019a54000000000000) *
              2 ^ 720 +
            (0x000008e95db1fffffffffffffffff89f9c66fffffffffffffffff044780d * 2 ^ 480 +
              (0xffffffffffffffffee481c1ffffffffffffffffff0b02720ffffffffffff * 2 ^ 240 +
                0xfffff56de962fffffffffffffffffac39423ffffffffffffffffff55bdbc)))) *
        2 ^ 2400 +
      (((0x0000000000000000024f626300000000000000000388ef79000000000000 * 2 ^ 240 +
                0x00000353130d00000000000000000249610700000000000000000110fca4) *
              2 ^ 720 +
            (0x00000000000000000028da9fffffffffffffffffffb6b02dffffffffffff * 2 ^ 480 +
              (0xffffffb164b2fffffffffffffffffff2d4800000000000000000002d9ce6 * 2 ^ 240 +
                0x0000000000000000004cc9520000000000000000004aa090000000000000))) *
          2 ^ 1200 +
        ((0x0000001fd4f3fffffffffffffffffffaacc3ffffffffffffffffffed84f1 * 2 ^ 240 +
              0xfffffffffffffffffff43b1300000000000000000004f8dd000000000000) *
            2 ^ 720 +
          (0x0000000643dd00000000000000000007ec01000000000000000000033eea * 2 ^ 480 +
            (0x00000000000000000000ab4400000000000000000001885c000000000000 * 2 ^ 240 +
              0x000000018012fffffffffffffffffff73be800000000000000000004fd94))))))

/-- Magnitude block 1 of the packed heights for mid row 34,
starting at bit 9600 of the signed polynomial's absolute value. -/
private def midRow34Part1 : ℤ :=
  (((((0x000000000000000064772f30000000000000000065245dbe000000000000 * 2 ^ 240 +
                    0x000065e1b2cd000000000000000066af2fc90000000000000000678d1f82) *
                  2 ^ 720 +
                (0x0000000000000000687ba8ff0000000000000000697adbf4000000000000 * 2 ^ 480 +
                  (0x00006a8b18cc00000000000000006bac538800000000000000006cdeb31d * 2 ^ 240 +
                    0x00000000000000006e2293cc00000000000000006f782677000000000000))) *
              2 ^ 1200 +
            ((0x000070df8c7700000000000000007258ea87000000000000000073e47be6 * 2 ^ 240 +
                  0x00000000000000007582a156000000000000000077339a78000000000000) *
                2 ^ 720 +
              (0x000078f7c37600000000000000007acf47cc00000000000000007cba750e * 2 ^ 480 +
                (0x00000000000000007eb9932b000000000000000080cced75000000000000 * 2 ^ 240 +
                  0x000082f4c74100000000000000008531a61500000000000000008783daba)))) *
          2 ^ 2400 +
        (((0x000000000000000089ebc5d600000000000000008c69bd42000000000000 * 2 ^ 240 +
                  0x00008efe3de4000000000000000091a998370000000000000000946c3c7c) *
                2 ^ 720 +
              (0x00000000000000009746a3e100000000000000009a393fd7000000000000 * 2 ^ 480 +
                (0x00009d447d150000000000000000a068cadb0000000000000000a3a6d137 * 2 ^ 240 +
                  0x0000000000000000a6ff1c610000000000000000aa723e97000000000000))) *
            2 ^ 1200 +
          ((0x0000ae009cad0000000000000000b1aac9790000000000000000b5713982 * 2 ^ 240 +
                0x0000000000000000b954b84a0000000000000000bd55e8b7000000000000) *
              2 ^ 720 +
            (0x0000c1757ff90000000000000000c5b3ee2b0000000000000000ca1210f4 * 2 ^ 480 +
              (0x0000000000000000ce9089fd0000000000000000d33007ea000000000000 * 2 ^ 240 +
                0x0000d7f16d960000000000000000dcd54c4a0000000000000000e1dc6a68))))) *
      2 ^ 4800 +
    ((((0x0000000000000000e707ae3e0000000000000000ec57e043000000000000 * 2 ^ 240 +
                  0x0000f1cdf3b20000000000000000f76ac9780000000000000000fd2f42a3) *
                2 ^ 720 +
              (0x0000000000000001031c3ec0000000000000000109329305000000000000 * 2 ^ 480 +
                (0x00010f736182000000000000000115df85af00000000000000011c781689 * 2 ^ 240 +
                  0x0000000000000001233e50c700000000000000012a332693000000000000))) *
            2 ^ 1200 +
          ((0x00013157ba3c000000000000000138ad1cbc000000000000000140347615 * 2 ^ 240 +
                0x000000000000000147ef31cd00000000000000014fde541d000000000000) *
              2 ^ 720 +
            (0x000158032c040000000000000001605f0373000000000000000168f32a06 * 2 ^ 480 +
              (0x000000000000000171c12db600000000000000017aca6fd7000000000000 * 2 ^ 240 +
                0x000184105e1a00000000000000018d945ffc00000000000000019757de53)))) *
        2 ^ 2400 +
      (((0x0000000000000001a15c79f60000000000000001aba3e672000000000000 * 2 ^ 240 +
                0x0001b62fbfe00000000000000001c101d4350000000000000001cc1baaf0) *
              2 ^ 720 +
            (0x0000000000000001d77f24c10000000000000001e32e28ef000000000000 * 2 ^ 480 +
              (0x0001ef2a66250000000000000001fb75ec41000000000000000208128fd7 * 2 ^ 240 +
                0x0000000000000002150275f20000000000000002224f8d8d000000000000))) *
          2 ^ 1200 +
        ((0x00022ff3aa6900000000000000023de6707500000000000000024c2f0b15 * 2 ^ 240 +
              0x00000000000000025ad59d35000000000000000269e13d6a000000000000) *
            2 ^ 720 +
          (0x000279562a8500000000000000028935c3e20000000000000002997f47e5 * 2 ^ 480 +
            (0x0000000000000002aa31240a0000000000000002bb4ac48a000000000000 * 2 ^ 240 +
              0x0002ccce3e430000000000000002dec009a90000000000000002f1261961))))))

/-- Magnitude block 2 of the packed heights for mid row 34,
starting at bit 19200 of the signed polynomial's absolute value. -/
private def midRow34Part2 : ℤ :=
  (((((0x0000000000000001cc1baaf00000000000000001c101d435000000000000 * 2 ^ 240 +
                    0x0001b62fbfe00000000000000001aba3e6720000000000000001a15c79f6) *
                  2 ^ 720 +
                (0x00000000000000019757de5300000000000000018d945ffc000000000000 * 2 ^ 480 +
                  (0x000184105e1a00000000000000017aca6fd7000000000000000171c12db6 * 2 ^ 240 +
                    0x000000000000000168f32a060000000000000001605f0373000000000000))) *
              2 ^ 1200 +
            ((0x000158032c0400000000000000014fde541d000000000000000147ef31cd * 2 ^ 240 +
                  0x000000000000000140347615000000000000000138ad1cbc000000000000) *
                2 ^ 720 +
              (0x00013157ba3c00000000000000012a3326930000000000000001233e50c7 * 2 ^ 480 +
                (0x00000000000000011c781689000000000000000115df85af000000000000 * 2 ^ 240 +
                  0x00010f7361820000000000000001093293050000000000000001031c3ec0)))) *
          2 ^ 2400 +
        (((0x0000000000000000fd2f42a30000000000000000f76ac978000000000000 * 2 ^ 240 +
                  0x0000f1cdf3b20000000000000000ec57e0430000000000000000e707ae3e) *
                2 ^ 720 +
              (0x0000000000000000e1dc6a680000000000000000dcd54c4a000000000000 * 2 ^ 480 +
                (0x0000d7f16d960000000000000000d33007ea0000000000000000ce9089fd * 2 ^ 240 +
                  0x0000000000000000ca1210f40000000000000000c5b3ee2b000000000000))) *
            2 ^ 1200 +
          ((0x0000c1757ff90000000000000000bd55e8b70000000000000000b954b84a * 2 ^ 240 +
                0x0000000000000000b57139820000000000000000b1aac979000000000000) *
              2 ^ 720 +
            (0x0000ae009cad0000000000000000aa723e970000000000000000a6ff1c61 * 2 ^ 480 +
              (0x0000000000000000a3a6d1370000000000000000a068cadb000000000000 * 2 ^ 240 +
                0x00009d447d1500000000000000009a393fd700000000000000009746a3e1))))) *
      2 ^ 4800 +
    ((((0x0000000000000000946c3c7c000000000000000091a99837000000000000 * 2 ^ 240 +
                  0x00008efe3de400000000000000008c69bd42000000000000000089ebc5d6) *
                2 ^ 720 +
              (0x00000000000000008783daba00000000000000008531a615000000000000 * 2 ^ 480 +
                (0x000082f4c741000000000000000080cced7500000000000000007eb9932b * 2 ^ 240 +
                  0x00000000000000007cba750e00000000000000007acf47cc000000000000))) *
            2 ^ 1200 +
          ((0x000078f7c376000000000000000077339a7800000000000000007582a156 * 2 ^ 240 +
                0x000000000000000073e47be600000000000000007258ea87000000000000) *
              2 ^ 720 +
            (0x000070df8c7700000000000000006f78267700000000000000006e2293cc * 2 ^ 480 +
              (0x00000000000000006cdeb31d00000000000000006bac5388000000000000 * 2 ^ 240 +
                0x00006a8b18cc0000000000000000697adbf40000000000000000687ba8ff)))) *
        2 ^ 2400 +
      (((0x0000000000000000678d1f82000000000000000066af2fc9000000000000 * 2 ^ 240 +
                0x000065e1b2cd000000000000000065245dbe000000000000000064772f30) *
              2 ^ 720 +
            (0x000000000000000063da103e0000000000000000634d1899000000000000 * 2 ^ 480 +
              (0x000062d00dec00000000000000006262cc570000000000000000620549ab * 2 ^ 240 +
                0x000000000000000061b7599f000000000000000061790ff7000000000000))) *
          2 ^ 1200 +
        ((0x0000614a6a650000000000000000612b3ec30000000000000000611bb100 * 2 ^ 240 +
              0x0000000000000000611bb1000000000000000000612b3ec3000000000000) *
            2 ^ 720 +
          (0x0000614a6a65000000000000000061790ff7000000000000000061b7599f * 2 ^ 480 +
            (0x0000000000000000620549ab00000000000000006262cc57000000000000 * 2 ^ 240 +
              0x000062d00dec0000000000000000634d1899000000000000000063da103e))))))

/-- Magnitude block 3 of the packed heights for mid row 34,
starting at bit 28800 of the signed polynomial's absolute value. -/
private def midRow34Part3 : ℤ :=
  (((((0x00000000000000000110fca4000000000000000002496107000000000000 * 2 ^ 240 +
                    0x00000353130d00000000000000000388ef790000000000000000024f6262) *
                  2 ^ 720 +
                (0xffffffffffffffffff55bdbbfffffffffffffffffac39423ffffffffffff * 2 ^ 480 +
                  (0xfffff56de962fffffffffffffffff0b02720ffffffffffffffffee481c1f * 2 ^ 240 +
                    0xfffffffffffffffff044780dfffffffffffffffff89f9c67000000000000))) *
              2 ^ 1200 +
            ((0x000008e95db2000000000000000022019a5400000000000000004416bcba * 2 ^ 240 +
                  0x00000000000000006ed527b10000000000000000a12abb05000000000000) *
                2 ^ 720 +
              (0x0000d99ad14400000000000000011675955b000000000000000156093130 * 2 ^ 480 +
                (0x000000000000000196dfcd400000000000000001d7a134df000000000000 * 2 ^ 240 +
                  0x0002172805df000000000000000254c5618e000000000000000290414add)))) *
          2 ^ 2400 +
        (((0x0000000000000002c9880033000000000000000300aa8725000000000000 * 2 ^ 240 +
                  0x000335d098d000000000000000036929bd2600000000000000039ae21a42) *
                2 ^ 720 +
              (0x0000000000000003cb0c14080000000000000003f989b5ab000000000000 * 2 ^ 480 +
                (0x0004261592ae0000000000000004507baac20000000000000004788fe580 * 2 ^ 240 +
                  0x00000000000000049e3096940000000000000004c1505fbb000000000000))) *
            2 ^ 1200 +
          ((0x0004e1f082c40000000000000005001430d200000000000000051bb6ff2d * 2 ^ 240 +
                0x000000000000000534c911d900000000000000054b307291000000000000) *
              2 ^ 720 +
            (0x00055ecca92000000000000000056f84ed9100000000000000057d6f7948 * 2 ^ 480 +
              (0x00000000000000058887d23a000000000000000590b87f89000000000000 * 2 ^ 240 +
                0x0005960392650000000000000005986fcdfc0000000000000005980313d1))))) *
      2 ^ 4800 +
    ((((0x000000000000000594bb79e400000000000000058e5f5e1b000000000000 * 2 ^ 240 +
                  0x000584e94be800000000000000057868c77c000000000000000568ea4632) *
                2 ^ 720 +
              (0x0000000000000005568a289e00000000000000054177689f000000000000 * 2 ^ 480 +
                (0x000529f41ddd00000000000000051056277e0000000000000004f504a225 * 2 ^ 240 +
                  0x0000000000000004d8724d610000000000000004bb16828e000000000000))) *
            2 ^ 1200 +
          ((0x00049d659af700000000000000047fc9d8f30000000000000004629c4c9e * 2 ^ 240 +
                0x000000000000000446202a3800000000000000042a806121000000000000) *
              2 ^ 720 +
            (0x00040fcee13b0000000000000003f6088dc10000000000000003dd1c8338 * 2 ^ 480 +
              (0x0000000000000003c4f266c70000000000000003ad708ddc000000000000 * 2 ^ 240 +
                0x00039680e3e70000000000000003801482a600000000000000036a255c01)))) *
        2 ^ 2400 +
      (((0x000000000000000354b36e3400000000000000033fc172a3000000000000 * 2 ^ 240 +
                0x00032b52e67d0000000000000003176a4e61000000000000000304076083) *
              2 ^ 720 +
            (0x0000000000000002f12619610000000000000002dec009a9000000000000 * 2 ^ 480 +
              (0x0002ccce3e430000000000000002bb4ac48a0000000000000002aa31240a * 2 ^ 240 +
                0x0000000000000002997f47e500000000000000028935c3e2000000000000))) *
          2 ^ 1200 +
        ((0x000279562a85000000000000000269e13d6a00000000000000025ad59d35 * 2 ^ 240 +
              0x00000000000000024c2f0b1500000000000000023de67075000000000000) *
            2 ^ 720 +
          (0x00022ff3aa690000000000000002224f8d8d0000000000000002150275f2 * 2 ^ 480 +
            (0x000000000000000208128fd70000000000000001fb75ec41000000000000 * 2 ^ 240 +
              0x0001ef2a66250000000000000001e32e28ef0000000000000001d77f24c1))))))

/-- Magnitude block 4 of the packed heights for mid row 34,
starting at bit 38400 of the signed polynomial's absolute value. -/
private def midRow34Part4 : ℤ :=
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
            (0x00000000000000000004fd93fffffffffffffffffff73be8000000000000 * 2 ^ 480 +
              (0x00000001801300000000000000000001885c00000000000000000000ab44 * 2 ^ 240 +
                0x000000000000000000033eea00000000000000000007ec01000000000000))) *
          2 ^ 1200 +
        ((0x0000000643dd00000000000000000004f8dcfffffffffffffffffff43b12 * 2 ^ 240 +
              0xffffffffffffffffffed84f1fffffffffffffffffffaacc4000000000000) *
            2 ^ 720 +
          (0x0000001fd4f40000000000000000004aa0900000000000000000004cc952 * 2 ^ 480 +
            (0x0000000000000000002d9ce5fffffffffffffffffff2d47fffffffffffff * 2 ^ 240 +
              0xffffffb164b2ffffffffffffffffffb6b02e00000000000000000028daa0))))))

/-- The 420 mirrored heights of mid row 34 evaluated at 2^96.
Each entry combines 5 consecutive original heights. -/
private def midRow34Packed : ℤ :=
  (midRow34Part0 * 2 ^ 0 + midRow34Part1 * 2 ^ 9600 + midRow34Part2 * 2 ^ 19200 +
    midRow34Part3 * 2 ^ 28800 +
    midRow34Part4 * 2 ^ 38400)

/-- Row 34 of the mid comparisons, with stride 5, energy, drop bound
and the outward integer bound on the scaled gamma correction. -/
def midRow34 : ShortRow :=
  ⟨420, 5, midRow34Packed, 24032300540, 249979275890294027925120, 760902531091532156791, 1,
    -976347712087475080825720⟩

-- The finite sums and symmetry check visit up to 2100 entries.
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
-- Decode signed digits and check the grouped gamma contribution in the kernel.
/-- The energy, normalized knots and gamma estimate of mid row 34 follow
from checking the packed square, the height bound and the signed products. -/
theorem mid_row_34_valid : midRow34.Valid := by exact ShortRow.valid_of_check (by decide +kernel)

/-- Magnitude block 0 of the packed heights for mid row 35,
starting at bit 0 of the signed polynomial's absolute value. -/
private def midRow35Part0 : ℤ :=
  (((((0x000000000000000322d6aa6a00000000000000031a2bc0a2000000000000 * 2 ^ 240 +
                    0x000310ed3ba10000000000000003071fde470000000000000002fcc78e3f) *
                  2 ^ 720 +
                (0x0000000000000002f1e6ccb10000000000000002e67e9912000000000000 * 2 ^ 480 +
                  (0x0002da8efe510000000000000002ce1790540000000000000002c117a8a9 * 2 ^ 240 +
                    0x0000000000000002b38ebbb00000000000000002a57d5765000000000000))) *
              2 ^ 1200 +
            ((0x000296e571e4000000000000000287ca685f000000000000000278316d01 * 2 ^ 240 +
                  0x000000000000000268215efb000000000000000257a0100f000000000000) *
                2 ^ 720 +
              (0x000246b76ccd0000000000000002357474ea000000000000000223d823e1 * 2 ^ 480 +
                (0x000000000000000211eaa18b0000000000000001ffa5c3c4000000000000 * 2 ^ 240 +
                  0x0001ed035d6a0000000000000001da02e5f10000000000000001c69a7bba)))) *
          2 ^ 2400 +
        (((0x0000000000000001b2c3c16500000000000000019e79531f000000000000 * 2 ^ 240 +
                  0x000189b67fad000000000000000174783be300000000000000015ebe0085) *
                2 ^ 720 +
              (0x0000000000000001488bcfe2000000000000000131ece52a000000000000 * 2 ^ 480 +
                (0x00011af1c154000000000000000103b0c0f70000000000000000ec4afddb * 2 ^ 240 +
                  0x0000000000000000d4e65fb30000000000000000bdb31b3a000000000000))) *
            2 ^ 1200 +
          ((0x0000a6e2c633000000000000000090a9f47900000000000000007b3fc611 * 2 ^ 240 +
                0x000000000000000066dd230e000000000000000053bad64f000000000000) *
              2 ^ 720 +
            (0x0000420f22f10000000000000000320be898000000000000000023d8ba1b * 2 ^ 480 +
              (0x0000000000000000179245b200000000000000000d45de41000000000000 * 2 ^ 240 +
                0x000004f12e26fffffffffffffffffe87a015fffffffffffffffff9efe1f0))))) *
      2 ^ 4800 +
    ((((0xfffffffffffffffff704aafdfffffffffffffffff590e4a4ffffffffffff * 2 ^ 240 +
                  0xfffff55589d8fffffffffffffffff60d2909fffffffffffffffff7716eb7) *
                2 ^ 720 +
              (0xfffffffffffffffff93eb50bfffffffffffffffffb35d882ffffffffffff * 2 ^ 480 +
                (0xfffffd239e2cfffffffffffffffffedff98d00000000000000000049d0c4 * 2 ^ 240 +
                  0x000000000000000001514400000000000000000001f36671000000000000))) *
            2 ^ 1200 +
          ((0x0000023721840000000000000000022be486000000000000000001e72d00 * 2 ^ 240 +
                0x0000000000000000017ea0bb00000000000000000105d69d000000000000) *
              2 ^ 720 +
            (0x000000930d1f000000000000000000323ac1ffffffffffffffffffea682a * 2 ^ 480 +
              (0xffffffffffffffffffbeccbbffffffffffffffffffaddd76ffffffffffff * 2 ^ 240 +
                0xffffffb3bbe1ffffffffffffffffffcbc408ffffffffffffffffffead5d1)))) *
        2 ^ 2400 +
      (((0x0000000000000000000a8847000000000000000000254a3c000000000000 * 2 ^ 240 +
                0x0000003714aa0000000000000000003dbdc30000000000000000003818d1) *
              2 ^ 720 +
            (0x0000000000000000002a9c2700000000000000000019ff9f000000000000 * 2 ^ 480 +
              (0x00000007c11cfffffffffffffffffff7237fffffffffffffffffffebc5ce * 2 ^ 240 +
                0xffffffffffffffffffe90666ffffffffffffffffffeca41dffffffffffff))) *
          2 ^ 1200 +
        ((0xfffffff2a33efffffffffffffffffffabbdf00000000000000000003f8b5 * 2 ^ 240 +
              0x0000000000000000000b94020000000000000000000f609c000000000000) *
            2 ^ 720 +
          (0x00000010e9bd0000000000000000000e8d3d00000000000000000006a240 * 2 ^ 480 +
            (0xfffffffffffffffffffb95aefffffffffffffffffff08b09ffffffffffff * 2 ^ 240 +
              0xffffffea3880fffffffffffffffffff355d30000000000000000001c66d8))))))

/-- Magnitude block 1 of the packed heights for mid row 35,
starting at bit 9600 of the signed polynomial's absolute value. -/
private def midRow35Part1 : ℤ :=
  (((((0x00000000000000011296086c000000000000000116a593da000000000000 * 2 ^ 240 +
                    0x00011ac5413c00000000000000011ef51a32000000000000000123357809) *
                  2 ^ 720 +
                (0x00000000000000012786ad4800000000000000012be8e383000000000000 * 2 ^ 480 +
                  (0x0001305c50a2000000000000000134e1509b0000000000000001397829c9 * 2 ^ 240 +
                    0x00000000000000013e20e6e2000000000000000142dc0b3c000000000000))) *
              2 ^ 1200 +
            ((0x000147a9d23800000000000000014c8cbeb700000000000000015187e01a * 2 ^ 240 +
                  0x0000000000000001569260f800000000000000015bacc99b000000000000) *
                2 ^ 720 +
              (0x000160d8a66600000000000000016617805f00000000000000016b6ad800 * 2 ^ 480 +
                (0x000000000000000170d3d2be000000000000000176536a17000000000000 * 2 ^ 240 +
                  0x00017bea483300000000000000018198b3bb0000000000000001875ed8cd)))) *
          2 ^ 2400 +
        (((0x00000000000000018d3c892f0000000000000001933162cd000000000000 * 2 ^ 240 +
                  0x0001993d312000000000000000019f5f8b320000000000000001a5985e5a) *
                2 ^ 720 +
              (0x0000000000000001abe7d2c60000000000000001b24e6478000000000000 * 2 ^ 480 +
                (0x0001b8ccd1950000000000000001bf63fc650000000000000001c614c075 * 2 ^ 240 +
                  0x0000000000000001cce031e70000000000000001d3c75e75000000000000))) *
            2 ^ 1200 +
          ((0x0001dacb04110000000000000001e1ebdd940000000000000001e92a1010 * 2 ^ 240 +
                0x0000000000000001f08568d90000000000000001f7fd98ad000000000000) *
              2 ^ 720 +
            (0x0001ff9241b000000000000000020742de9500000000000000020f0ef6c6 * 2 ^ 480 +
              (0x000000000000000216f60bf100000000000000021ef8033f000000000000 * 2 ^ 240 +
                0x000227150db700000000000000022f4e1b4e000000000000000237a4dabe))))) *
      2 ^ 4800 +
    ((((0x0000000000000002401baae3000000000000000248b5466b000000000000 * 2 ^ 240 +
                  0x00025174e2b400000000000000025a5df7be00000000000000026373d797) *
                2 ^ 720 +
              (0x00000000000000026cb97e9b0000000000000002763162c9000000000000 * 2 ^ 480 +
                (0x00027fdd2f57000000000000000289bd2185000000000000000293cf8738 * 2 ^ 240 +
                  0x00000000000000029e10c0530000000000000002a87b387a000000000000))) *
            2 ^ 1200 +
          ((0x0002b3079fa30000000000000002bdacc5020000000000000002c85f964a * 2 ^ 240 +
                0x0000000000000002d31382ee0000000000000002ddbabc40000000000000) *
              2 ^ 720 +
            (0x0002e84681760000000000000002f2a760ef0000000000000002fccd94eb * 2 ^ 480 +
              (0x000000000000000306a97ff20000000000000003102beb35000000000000 * 2 ^ 240 +
                0x000319467fc3000000000000000321ec223500000000000000032a11448d)))) *
        2 ^ 2400 +
      (((0x000000000000000331aba935000000000000000338b2dca8000000000000 * 2 ^ 240 +
                0x00033f1ff72e000000000000000344ed918d00000000000000034a17a1a5) *
              2 ^ 720 +
            (0x00000000000000034e9b287b000000000000000352764a65000000000000 * 2 ^ 480 +
              (0x000355a8682000000000000000035831a4b900000000000000035a12da8d * 2 ^ 240 +
                0x00000000000000035b47568600000000000000035bc87246000000000000))) *
          2 ^ 1200 +
        ((0x00035bb0086e00000000000000035b005eb6000000000000000359b788a2 * 2 ^ 240 +
              0x000000000000000357d333c000000000000000035550f8cf000000000000) *
            2 ^ 720 +
          (0x0003522e980c00000000000000034e6ab03200000000000000034a050d9d * 2 ^ 480 +
            (0x000000000000000344fef2ff00000000000000033f5c79a8000000000000 * 2 ^ 240 +
              0x00033928a7e100000000000000033259dca600000000000000032ae804ad))))))

/-- Magnitude block 2 of the packed heights for mid row 35,
starting at bit 19200 of the signed polynomial's absolute value. -/
private def midRow35Part2 : ℤ :=
  (((((0x000000000000000049ed31dd00000000000000004aa4e81f000000000000 * 2 ^ 240 +
                    0x00004b60ec3400000000000000004c21385700000000000000004ce5e32d) *
                  2 ^ 720 +
                (0x00000000000000004daf0eee00000000000000004e7cb699000000000000 * 2 ^ 480 +
                  (0x00004f4eddf6000000000000000050258b7300000000000000005100ef0d * 2 ^ 240 +
                    0x000000000000000051e0e4e0000000000000000052c5a135000000000000))) *
              2 ^ 1200 +
            ((0x000053af30b10000000000000000549d88bd00000000000000005590b4c2 * 2 ^ 240 +
                  0x00000000000000005688d18600000000000000005785f58e000000000000) *
                2 ^ 720 +
              (0x0000588813120000000000000000598f519300000000000000005a9bbef9 * 2 ^ 480 +
                (0x00000000000000005bad5e7600000000000000005cc43188000000000000 * 2 ^ 240 +
                  0x00005de062b300000000000000005f0203010000000000000000602929e3)))) *
          2 ^ 2400 +
        (((0x00000000000000006155d430000000000000000062881e2f000000000000 * 2 ^ 240 +
                  0x000063c01dbf000000000000000064fdd8490000000000000000664153d5) *
                2 ^ 720 +
              (0x0000000000000000678ac9e5000000000000000068da2959000000000000 * 2 ^ 480 +
                (0x00006a2f83f600000000000000006b8affee00000000000000006cecb5fb * 2 ^ 240 +
                  0x00000000000000006e54a62f00000000000000006fc2f93a000000000000))) *
            2 ^ 1200 +
          ((0x00007137ce1f000000000000000072b319ae00000000000000007434f45e * 2 ^ 240 +
                0x000000000000000075bd937e0000000000000000774d01cf000000000000) *
              2 ^ 720 +
            (0x000078e3420d00000000000000007a807d5600000000000000007c24bf40 * 2 ^ 480 +
              (0x00000000000000007dd0416400000000000000007f82ed93000000000000 * 2 ^ 240 +
                0x0000813cf0ba000000000000000082fe59d8000000000000000084c75cfe))))) *
      2 ^ 4800 +
    ((((0x0000000000000000869800940000000000000000887066df000000000000 * 2 ^ 240 +
                  0x00008a50a02300000000000000008c38d04500000000000000008e2924a1) *
                2 ^ 720 +
              (0x00000000000000009021ad050000000000000000922276ea000000000000 * 2 ^ 480 +
                (0x0000942bc10a0000000000000000963d908100000000000000009857fc32 * 2 ^ 240 +
                  0x00000000000000009a7b1cfe00000000000000009ca7359a000000000000))) *
            2 ^ 1200 +
          ((0x00009edc54ce0000000000000000a11a95750000000000000000a3621457 * 2 ^ 240 +
                0x0000000000000000a5b2fd6d0000000000000000a80d6a58000000000000) *
              2 ^ 720 +
            (0x0000aa71a0f30000000000000000acdf9a660000000000000000af5795a7 * 2 ^ 480 +
              (0x0000000000000000b1d9a8000000000000000000b465f3e6000000000000 * 2 ^ 240 +
                0x0000b6fca7b30000000000000000b99dd6470000000000000000bc49c03b)))) *
        2 ^ 2400 +
      (((0x0000000000000000bf00915f0000000000000000c1c26180000000000000 * 2 ^ 240 +
                0x0000c48f47130000000000000000c767779f0000000000000000ca4b34af) *
              2 ^ 720 +
            (0x0000000000000000cd3a926e0000000000000000d035b91b000000000000 * 2 ^ 480 +
              (0x0000d33ce3830000000000000000d65045130000000000000000d96ffb9b * 2 ^ 240 +
                0x0000000000000000dc9c38630000000000000000dfd52d56000000000000))) *
          2 ^ 1200 +
        ((0x0000e31b0f470000000000000000e66e01800000000000000000e9ce40b5 * 2 ^ 240 +
              0x0000000000000000ed3be65e0000000000000000f0b73067000000000000) *
            2 ^ 720 +
          (0x0000f44054890000000000000000f7d791ba0000000000000000fb7d18eb * 2 ^ 480 +
            (0x0000000000000000ff310dfa000000000000000102f3cd8a000000000000 * 2 ^ 240 +
              0x000106c5743a00000000000000010aa6375700000000000000010e964c37))))))

/-- Magnitude block 3 of the packed heights for mid row 35,
starting at bit 28800 of the signed polynomial's absolute value. -/
private def midRow35Part3 : ℤ :=
  (((((0x00000000000000004939b8120000000000000000488a7428000000000000 * 2 ^ 240 +
                    0x000047df5b6e000000000000000047387529000000000000000046959d86) *
                  2 ^ 720 +
                (0x000000000000000045f6d8860000000000000000455c28ee000000000000 * 2 ^ 480 +
                  (0x000044c5750400000000000000004432b447000000000000000043a3e744 * 2 ^ 240 +
                    0x00000000000000004319095200000000000000004291fc32000000000000))) *
              2 ^ 1200 +
            ((0x0000420ec43f0000000000000000418f4be6000000000000000041139dbb * 2 ^ 240 +
                  0x0000000000000000409bad21000000000000000040278089000000000000) *
                2 ^ 720 +
              (0x00003fb6fdb700000000000000003f4a2fb800000000000000003ee10b3a * 2 ^ 480 +
                (0x00000000000000003e7b76ba00000000000000003e197b08000000000000 * 2 ^ 240 +
                  0x00003dbb158000000000000000003d60582000000000000000003d091b23)))) *
          2 ^ 2400 +
        (((0x00000000000000003cb5555c00000000000000003c651063000000000000 * 2 ^ 240 +
                  0x00003c1843c200000000000000003bcf06d400000000000000003b891918) *
                2 ^ 720 +
              (0x00000000000000003b469fe100000000000000003b07958c000000000000 * 2 ^ 480 +
                (0x00003acbe69200000000000000003a93909900000000000000003a5eacc9 * 2 ^ 240 +
                  0x00000000000000003a2d3625000000000000000039ff086e000000000000))) *
            2 ^ 1200 +
          ((0x000039d44677000000000000000039accb35000000000000000039889d2b * 2 ^ 240 +
                0x00000000000000003967ce840000000000000000394a4a12000000000000) *
              2 ^ 720 +
            (0x0000392ffe0b000000000000000039190ca00000000000000000390557fd * 2 ^ 480 +
              (0x000000000000000038f4fc55000000000000000038e7d759000000000000 * 2 ^ 240 +
                0x000038ddf9dd000000000000000038d76c76000000000000000038d42f64))))) *
      2 ^ 4800 +
    ((((0x000000000000000038d42f64000000000000000038d76c76000000000000 * 2 ^ 240 +
                  0x000038ddf9dd000000000000000038e7d759000000000000000038f4fc55) *
                2 ^ 720 +
              (0x0000000000000000390557fd000000000000000039190ca0000000000000 * 2 ^ 480 +
                (0x0000392ffe0b0000000000000000394a4a1200000000000000003967ce84 * 2 ^ 240 +
                  0x000000000000000039889d2b000000000000000039accb35000000000000))) *
            2 ^ 1200 +
          ((0x000039d44677000000000000000039ff086e00000000000000003a2d3625 * 2 ^ 240 +
                0x00000000000000003a5eacc900000000000000003a939099000000000000) *
              2 ^ 720 +
            (0x00003acbe69200000000000000003b07958c00000000000000003b469fe1 * 2 ^ 480 +
              (0x00000000000000003b89191800000000000000003bcf06d4000000000000 * 2 ^ 240 +
                0x00003c1843c200000000000000003c65106300000000000000003cb5555c)))) *
        2 ^ 2400 +
      (((0x00000000000000003d091b2300000000000000003d605820000000000000 * 2 ^ 240 +
                0x00003dbb158000000000000000003e197b0800000000000000003e7b76ba) *
              2 ^ 720 +
            (0x00000000000000003ee10b3a00000000000000003f4a2fb8000000000000 * 2 ^ 480 +
              (0x00003fb6fdb70000000000000000402780890000000000000000409bad21 * 2 ^ 240 +
                0x000000000000000041139dbb0000000000000000418f4be6000000000000))) *
          2 ^ 1200 +
        ((0x0000420ec43f00000000000000004291fc32000000000000000043190952 * 2 ^ 240 +
              0x000000000000000043a3e74400000000000000004432b447000000000000) *
            2 ^ 720 +
          (0x000044c575040000000000000000455c28ee000000000000000045f6d886 * 2 ^ 480 +
            (0x000000000000000046959d86000000000000000047387529000000000000 * 2 ^ 240 +
              0x000047df5b6e0000000000000000488a742800000000000000004939b812))))))

/-- Magnitude block 4 of the packed heights for mid row 35,
starting at bit 38400 of the signed polynomial's absolute value. -/
private def midRow35Part4 : ℤ :=
  (((((0x00000000000000010e964c3700000000000000010aa63757000000000000 * 2 ^ 240 +
                    0x000106c5743a000000000000000102f3cd8a0000000000000000ff310dfa) *
                  2 ^ 720 +
                (0x0000000000000000fb7d18eb0000000000000000f7d791ba000000000000 * 2 ^ 480 +
                  (0x0000f44054890000000000000000f0b730670000000000000000ed3be65e * 2 ^ 240 +
                    0x0000000000000000e9ce40b50000000000000000e66e0180000000000000))) *
              2 ^ 1200 +
            ((0x0000e31b0f470000000000000000dfd52d560000000000000000dc9c3863 * 2 ^ 240 +
                  0x0000000000000000d96ffb9b0000000000000000d6504513000000000000) *
                2 ^ 720 +
              (0x0000d33ce3830000000000000000d035b91b0000000000000000cd3a926e * 2 ^ 480 +
                (0x0000000000000000ca4b34af0000000000000000c767779f000000000000 * 2 ^ 240 +
                  0x0000c48f47130000000000000000c1c261800000000000000000bf00915f)))) *
          2 ^ 2400 +
        (((0x0000000000000000bc49c03b0000000000000000b99dd647000000000000 * 2 ^ 240 +
                  0x0000b6fca7b30000000000000000b465f3e60000000000000000b1d9a800) *
                2 ^ 720 +
              (0x0000000000000000af5795a70000000000000000acdf9a66000000000000 * 2 ^ 480 +
                (0x0000aa71a0f30000000000000000a80d6a580000000000000000a5b2fd6d * 2 ^ 240 +
                  0x0000000000000000a36214570000000000000000a11a9575000000000000))) *
            2 ^ 1200 +
          ((0x00009edc54ce00000000000000009ca7359a00000000000000009a7b1cfe * 2 ^ 240 +
                0x00000000000000009857fc320000000000000000963d9081000000000000) *
              2 ^ 720 +
            (0x0000942bc10a0000000000000000922276ea00000000000000009021ad05 * 2 ^ 480 +
              (0x00000000000000008e2924a100000000000000008c38d045000000000000 * 2 ^ 240 +
                0x00008a50a0230000000000000000887066df000000000000000086980094))))) *
      2 ^ 4800 +
    ((((0x000000000000000084c75cfe000000000000000082fe59d8000000000000 * 2 ^ 240 +
                  0x0000813cf0ba00000000000000007f82ed9300000000000000007dd04164) *
                2 ^ 720 +
              (0x00000000000000007c24bf4000000000000000007a807d56000000000000 * 2 ^ 480 +
                (0x000078e3420d0000000000000000774d01cf000000000000000075bd937e * 2 ^ 240 +
                  0x00000000000000007434f45e000000000000000072b319ae000000000000))) *
            2 ^ 1200 +
          ((0x00007137ce1f00000000000000006fc2f93a00000000000000006e54a62f * 2 ^ 240 +
                0x00000000000000006cecb5fb00000000000000006b8affee000000000000) *
              2 ^ 720 +
            (0x00006a2f83f6000000000000000068da29590000000000000000678ac9e5 * 2 ^ 480 +
              (0x0000000000000000664153d5000000000000000064fdd849000000000000 * 2 ^ 240 +
                0x000063c01dbf000000000000000062881e2f00000000000000006155d430)))) *
        2 ^ 2400 +
      (((0x0000000000000000602929e300000000000000005f020301000000000000 * 2 ^ 240 +
                0x00005de062b300000000000000005cc4318800000000000000005bad5e76) *
              2 ^ 720 +
            (0x00000000000000005a9bbef90000000000000000598f5193000000000000 * 2 ^ 480 +
              (0x00005888131200000000000000005785f58e00000000000000005688d186 * 2 ^ 240 +
                0x00000000000000005590b4c20000000000000000549d88bd000000000000))) *
          2 ^ 1200 +
        ((0x000053af30b1000000000000000052c5a135000000000000000051e0e4e0 * 2 ^ 240 +
              0x00000000000000005100ef0d000000000000000050258b73000000000000) *
            2 ^ 720 +
          (0x00004f4eddf600000000000000004e7cb69900000000000000004daf0eee * 2 ^ 480 +
            (0x00000000000000004ce5e32d00000000000000004c213857000000000000 * 2 ^ 240 +
              0x00004b60ec3400000000000000004aa4e81f000000000000000049ed31dd))))))

/-- Magnitude block 5 of the packed heights for mid row 35,
starting at bit 48000 of the signed polynomial's absolute value. -/
private def midRow35Part5 : ℤ :=
  (((((0x00000000000000032ae804ad00000000000000033259dca6000000000000 * 2 ^ 240 +
                    0x00033928a7e100000000000000033f5c79a8000000000000000344fef2ff) *
                  2 ^ 720 +
                (0x00000000000000034a050d9d00000000000000034e6ab032000000000000 * 2 ^ 480 +
                  (0x0003522e980c00000000000000035550f8cf000000000000000357d333c0 * 2 ^ 240 +
                    0x000000000000000359b788a200000000000000035b005eb6000000000000))) *
              2 ^ 1200 +
            ((0x00035bb0086e00000000000000035bc8724600000000000000035b475686 * 2 ^ 240 +
                  0x00000000000000035a12da8d00000000000000035831a4b9000000000000) *
                2 ^ 720 +
              (0x000355a86820000000000000000352764a6500000000000000034e9b287b * 2 ^ 480 +
                (0x00000000000000034a17a1a5000000000000000344ed918d000000000000 * 2 ^ 240 +
                  0x00033f1ff72e000000000000000338b2dca8000000000000000331aba935)))) *
          2 ^ 2400 +
        (((0x00000000000000032a11448d000000000000000321ec2235000000000000 * 2 ^ 240 +
                  0x000319467fc30000000000000003102beb35000000000000000306a97ff2) *
                2 ^ 720 +
              (0x0000000000000002fccd94eb0000000000000002f2a760ef000000000000 * 2 ^ 480 +
                (0x0002e84681760000000000000002ddbabc400000000000000002d31382ee * 2 ^ 240 +
                  0x0000000000000002c85f964a0000000000000002bdacc502000000000000))) *
            2 ^ 1200 +
          ((0x0002b3079fa30000000000000002a87b387a00000000000000029e10c053 * 2 ^ 240 +
                0x000000000000000293cf8738000000000000000289bd2185000000000000) *
              2 ^ 720 +
            (0x00027fdd2f570000000000000002763162c900000000000000026cb97e9b * 2 ^ 480 +
              (0x00000000000000026373d79700000000000000025a5df7be000000000000 * 2 ^ 240 +
                0x00025174e2b4000000000000000248b5466b0000000000000002401baae3))))) *
      2 ^ 4800 +
    ((((0x000000000000000237a4dabe00000000000000022f4e1b4e000000000000 * 2 ^ 240 +
                  0x000227150db700000000000000021ef8033f000000000000000216f60bf1) *
                2 ^ 720 +
              (0x00000000000000020f0ef6c600000000000000020742de95000000000000 * 2 ^ 480 +
                (0x0001ff9241b00000000000000001f7fd98ad0000000000000001f08568d9 * 2 ^ 240 +
                  0x0000000000000001e92a10100000000000000001e1ebdd94000000000000))) *
            2 ^ 1200 +
          ((0x0001dacb04110000000000000001d3c75e750000000000000001cce031e7 * 2 ^ 240 +
                0x0000000000000001c614c0750000000000000001bf63fc65000000000000) *
              2 ^ 720 +
            (0x0001b8ccd1950000000000000001b24e64780000000000000001abe7d2c6 * 2 ^ 480 +
              (0x0000000000000001a5985e5a00000000000000019f5f8b32000000000000 * 2 ^ 240 +
                0x0001993d31200000000000000001933162cd00000000000000018d3c892f)))) *
        2 ^ 2400 +
      (((0x0000000000000001875ed8cd00000000000000018198b3bb000000000000 * 2 ^ 240 +
                0x00017bea4833000000000000000176536a17000000000000000170d3d2be) *
              2 ^ 720 +
            (0x00000000000000016b6ad80000000000000000016617805f000000000000 * 2 ^ 480 +
              (0x000160d8a66600000000000000015bacc99b0000000000000001569260f8 * 2 ^ 240 +
                0x00000000000000015187e01a00000000000000014c8cbeb7000000000000))) *
          2 ^ 1200 +
        ((0x000147a9d238000000000000000142dc0b3c00000000000000013e20e6e2 * 2 ^ 240 +
              0x0000000000000001397829c9000000000000000134e1509b000000000000) *
            2 ^ 720 +
          (0x0001305c50a200000000000000012be8e38300000000000000012786ad48 * 2 ^ 480 +
            (0x00000000000000012335780900000000000000011ef51a32000000000000 * 2 ^ 240 +
              0x00011ac5413c000000000000000116a593da00000000000000011296086c))))))

/-- Magnitude block 6 of the packed heights for mid row 35,
starting at bit 57600 of the signed polynomial's absolute value. -/
private def midRow35Part6 : ℤ :=
  (((((0x0000000000000000001c66d7fffffffffffffffffff355d2ffffffffffff * 2 ^ 240 +
                    0xffffffea3880fffffffffffffffffff08b09fffffffffffffffffffb95af) *
                  2 ^ 720 +
                (0x00000000000000000006a2410000000000000000000e8d3d000000000000 * 2 ^ 480 +
                  (0x00000010e9bd0000000000000000000f609c0000000000000000000b9402 * 2 ^ 240 +
                    0x00000000000000000003f8b4fffffffffffffffffffabbdeffffffffffff))) *
              2 ^ 1200 +
            ((0xfffffff2a33effffffffffffffffffeca41dffffffffffffffffffe90666 * 2 ^ 240 +
                  0xffffffffffffffffffebc5cefffffffffffffffffff72380000000000000) *
                2 ^ 720 +
              (0x00000007c11d00000000000000000019ff9f0000000000000000002a9c27 * 2 ^ 480 +
                (0x0000000000000000003818d10000000000000000003dbdc3000000000000 * 2 ^ 240 +
                  0x0000003714aa000000000000000000254a3c0000000000000000000a8846)))) *
          2 ^ 2400 +
        (((0xffffffffffffffffffead5d0ffffffffffffffffffcbc408ffffffffffff * 2 ^ 240 +
                  0xffffffb3bbe1ffffffffffffffffffaddd76ffffffffffffffffffbeccbb) *
                2 ^ 720 +
              (0xffffffffffffffffffea682b000000000000000000323ac2000000000000 * 2 ^ 480 +
                (0x000000930d1f00000000000000000105d69d0000000000000000017ea0bb * 2 ^ 240 +
                  0x000000000000000001e72d000000000000000000022be486000000000000))) *
            2 ^ 1200 +
          ((0x000002372184000000000000000001f36671000000000000000001514400 * 2 ^ 240 +
                0x00000000000000000049d0c3fffffffffffffffffedff98cffffffffffff) *
              2 ^ 720 +
            (0xfffffd239e2cfffffffffffffffffb35d882fffffffffffffffff93eb50b * 2 ^ 480 +
              (0xfffffffffffffffff7716eb7fffffffffffffffff60d2909ffffffffffff * 2 ^ 240 +
                0xfffff55589d8fffffffffffffffff590e4a4fffffffffffffffff704aafd))))) *
      2 ^ 4800 +
    ((((0xfffffffffffffffff9efe1f0fffffffffffffffffe87a016000000000000 * 2 ^ 240 +
                  0x000004f12e2700000000000000000d45de410000000000000000179245b2) *
                2 ^ 720 +
              (0x000000000000000023d8ba1b0000000000000000320be898000000000000 * 2 ^ 480 +
                (0x0000420f22f1000000000000000053bad64f000000000000000066dd230e * 2 ^ 240 +
                  0x00000000000000007b3fc611000000000000000090a9f479000000000000))) *
            2 ^ 1200 +
          ((0x0000a6e2c6330000000000000000bdb31b3a0000000000000000d4e65fb3 * 2 ^ 240 +
                0x0000000000000000ec4afddb000000000000000103b0c0f7000000000000) *
              2 ^ 720 +
            (0x00011af1c154000000000000000131ece52a0000000000000001488bcfe2 * 2 ^ 480 +
              (0x00000000000000015ebe0085000000000000000174783be3000000000000 * 2 ^ 240 +
                0x000189b67fad00000000000000019e79531f0000000000000001b2c3c165)))) *
        2 ^ 2400 +
      (((0x0000000000000001c69a7bba0000000000000001da02e5f1000000000000 * 2 ^ 240 +
                0x0001ed035d6a0000000000000001ffa5c3c4000000000000000211eaa18b) *
              2 ^ 720 +
            (0x000000000000000223d823e10000000000000002357474ea000000000000 * 2 ^ 480 +
              (0x000246b76ccd000000000000000257a0100f000000000000000268215efb * 2 ^ 240 +
                0x000000000000000278316d01000000000000000287ca685f000000000000))) *
          2 ^ 1200 +
        ((0x000296e571e40000000000000002a57d57650000000000000002b38ebbb0 * 2 ^ 240 +
              0x0000000000000002c117a8a90000000000000002ce179054000000000000) *
            2 ^ 720 +
          (0x0002da8efe510000000000000002e67e99120000000000000002f1e6ccb1 * 2 ^ 480 +
            (0x0000000000000002fcc78e3f0000000000000003071fde47000000000000 * 2 ^ 240 +
              0x000310ed3ba100000000000000031a2bc0a2000000000000000322d6aa6a))))))

/-- The 700 mirrored heights of mid row 35 evaluated at 2^96.
Each entry combines 3 consecutive original heights. -/
private def midRow35Packed : ℤ :=
  (midRow35Part0 * 2 ^ 0 + midRow35Part1 * 2 ^ 9600 + midRow35Part2 * 2 ^ 19200 +
    midRow35Part3 * 2 ^ 28800 +
    midRow35Part4 * 2 ^ 38400 +
    midRow35Part5 * 2 ^ 48000 +
    midRow35Part6 * 2 ^ 57600)

/-- Row 35 of the mid comparisons, with stride 3, energy, drop bound
and the outward integer bound on the scaled gamma correction. -/
def midRow35 : ShortRow :=
  ⟨700, 3, midRow35Packed, 14424764998, 89997509554098099868248, 274234768940485824190, 1,
    -351338836413921535954990⟩

-- The finite sums and symmetry check visit up to 2100 entries.
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
-- Decode signed digits and check the grouped gamma contribution in the kernel.
/-- The energy, normalized knots and gamma estimate of mid row 35 follow
from checking the packed square, the height bound and the signed products. -/
theorem mid_row_35_valid : midRow35.Valid := by exact ShortRow.valid_of_check (by decide +kernel)

/-- Magnitude block 0 of the packed heights for mid row 36,
starting at bit 0 of the signed polynomial's absolute value. -/
private def midRow36Part0 : ℤ :=
  (((((0x0000000000000002de7c14450000000000000002f0e2da37000000000000 * 2 ^ 240 +
                    0x000303c39b8e00000000000000031725e85d00000000000000032b0ea35e) *
                  2 ^ 720 +
                (0x00000000000000033f7e94d30000000000000003547395ad000000000000 * 2 ^ 480 +
                  (0x000369e9d18c00000000000000037fdd6bb70000000000000003964d2eb8 * 2 ^ 240 +
                    0x0000000000000003ad3f6ebe0000000000000003c4c3690d000000000000))) *
              2 ^ 1200 +
            ((0x0003dcee7a690000000000000003f5d9e26900000000000000040f9e1848 * 2 ^ 240 +
                  0x00000000000000042a4e379c000000000000000445ee555f000000000000) *
                2 ^ 720 +
              (0x0004626b791800000000000000047f9c3db800000000000000049d3ed566 * 2 ^ 480 +
                (0x0000000000000004bafb94740000000000000004d868e2ae000000000000 * 2 ^ 240 +
                  0x0004f5106cb9000000000000000510776b1c00000000000000052a28cce4)))) *
          2 ^ 2400 +
        (((0x000000000000000541be5726000000000000000556e3c3dc000000000000 * 2 ^ 240 +
                  0x00056957b616000000000000000578ea6c520000000000000005857eb948) *
                2 ^ 720 +
              (0x00000000000000058f057c9a0000000000000005957de69e000000000000 * 2 ^ 480 +
                (0x000598f138ca00000000000000059950ba95000000000000000596b723ca * 2 ^ 240 +
                  0x00000000000000059163bdf000000000000000058940c57f000000000000))) *
            2 ^ 1200 +
          ((0x00057e3f2edc00000000000000057058e61300000000000000055f93115c * 2 ^ 240 +
                0x00000000000000054c190c02000000000000000535daa405000000000000) *
              2 ^ 720 +
            (0x00051cc60db000000000000000050107c9500000000000000004e2c0eec2 * 2 ^ 480 +
              (0x0000000000000004c2028a3c00000000000000049ed04022000000000000 * 2 ^ 240 +
                0x0004792a0d74000000000000000451164cc6000000000000000426a799a7))))) *
      2 ^ 4800 +
    ((((0x0000000000000003fa0460df0000000000000003cb66c671000000000000 * 2 ^ 240 +
                  0x00039b07e6bb0000000000000003693e95a7000000000000000335e0c154) *
                2 ^ 720 +
              (0x000000000000000300a1e8d40000000000000002c96d7a77000000000000 * 2 ^ 480 +
                (0x000290288781000000000000000254a6de02000000000000000216e95ce3 * 2 ^ 240 +
                  0x0000000000000001d7498f4c00000000000000019675f59e000000000000))) *
            2 ^ 1200 +
          ((0x00015572e9bf000000000000000115a6b8530000000000000000d8aa58bd * 2 ^ 240 +
                0x0000000000000000a016a0d000000000000000006d9e0835000000000000) *
              2 ^ 720 +
            (0x000042ceea85000000000000000020d0053b0000000000000000080fbee7 * 2 ^ 480 +
              (0xfffffffffffffffff8343f9bfffffffffffffffff0430bc8ffffffffffff * 2 ^ 240 +
                0xffffeea66f75fffffffffffffffff1542a5dfffffffffffffffff6398540)))) *
        2 ^ 2400 +
      (((0xfffffffffffffffffb884e57ffffffffffffffffffe3ef73000000000000 * 2 ^ 240 +
                0x00000297554400000000000000000390c0630000000000000000033706e4) *
              2 ^ 720 +
            (0x0000000000000000021fa0db000000000000000000dd5c04ffffffffffff * 2 ^ 480 +
              (0xffffffe76feaffffffffffffffffff753072ffffffffffffffffff8012e3 * 2 ^ 240 +
                0xffffffffffffffffffd6c6ed00000000000000000038c0ce000000000000))) *
          2 ^ 1200 +
        ((0x00000070141e0000000000000000006707cf0000000000000000002e3ccf * 2 ^ 240 +
              0xffffffffffffffffffefec8dffffffffffffffffffce1ea2ffffffffffff) *
            2 ^ 720 +
          (0xffffffd44f34fffffffffffffffffffa5d5d00000000000000000020236b * 2 ^ 480 +
            (0x0000000000000000002a488600000000000000000012eee2ffffffffffff * 2 ^ 240 +
              0xffffffead647ffffffffffffffffffd44af90000000000000000001c9994))))))

/-- Magnitude block 1 of the packed heights for mid row 36,
starting at bit 9600 of the signed polynomial's absolute value. -/
private def midRow36Part1 : ℤ :=
  (((((0x00000000000000005f93ccc8000000000000000060387ba2000000000000 * 2 ^ 240 +
                    0x000060ec8cbc000000000000000061aff792000000000000000062831b5f) *
                  2 ^ 720 +
                (0x00000000000000006366101600000000000000006458ce11000000000000 * 2 ^ 480 +
                  (0x0000655bd0050000000000000000666ef1f1000000000000000067924e1d * 2 ^ 240 +
                    0x000000000000000068c6524800000000000000006a0b357f000000000000))) *
              2 ^ 1200 +
            ((0x00006b61153100000000000000006cc80f0600000000000000006e405bca * 2 ^ 240 +
                  0x00000000000000006fca568d000000000000000071662db3000000000000) *
                2 ^ 720 +
              (0x0000731449e8000000000000000074d4c039000000000000000076a7f0b7 * 2 ^ 480 +
                (0x0000000000000000788e194100000000000000007a87821e000000000000 * 2 ^ 240 +
                  0x00007c946ba400000000000000007eb563a7000000000000000080eaaa11)))) *
          2 ^ 2400 +
        (((0x000000000000000083348f28000000000000000085935909000000000000 * 2 ^ 240 +
                  0x00008807983a00000000000000008a91925600000000000000008d31b3ee) *
                2 ^ 720 +
              (0x00000000000000008fe879c7000000000000000092b65297000000000000 * 2 ^ 480 +
                (0x0000959b97ec00000000000000009898abd300000000000000009bae3b32 * 2 ^ 240 +
                  0x00000000000000009edcbf5e0000000000000000a224c777000000000000))) *
            2 ^ 1200 +
          ((0x0000a586b5530000000000000000a90321ce0000000000000000ac9a68b2 * 2 ^ 240 +
                0x0000000000000000b04d65550000000000000000b41c9e28000000000000) *
              2 ^ 720 +
            (0x0000b808ce7f0000000000000000bc12435a0000000000000000c039dd92 * 2 ^ 480 +
              (0x0000000000000000c48034c70000000000000000c8e5ecca000000000000 * 2 ^ 240 +
                0x0000cd6bf6d40000000000000000d212d1030000000000000000d6db3692))))) *
      2 ^ 4800 +
    ((((0x0000000000000000dbc604740000000000000000e0d3e8be000000000000 * 2 ^ 240 +
                  0x0000e605d2580000000000000000eb5c96960000000000000000f0d911f2) *
                2 ^ 720 +
              (0x0000000000000000f67c18300000000000000000fc4660ce000000000000 * 2 ^ 480 +
                (0x000102392f300000000000000001085535f500000000000000010e9b7969 * 2 ^ 240 +
                  0x0000000000000001150d3b8200000000000000011bab427f000000000000))) *
            2 ^ 1200 +
          ((0x00012276ae6d000000000000000129707fab00000000000000013099d463 * 2 ^ 240 +
                0x000000000000000137f421f000000000000000013f804726000000000000) *
              2 ^ 720 +
            (0x0001473f862500000000000000014f331c220000000000000001575c3a37 * 2 ^ 480 +
              (0x00000000000000015fbc5f8d00000000000000016854d884000000000000 * 2 ^ 240 +
                0x0001712708b600000000000000017a3449bd0000000000000001837deff7)))) *
        2 ^ 2400 +
      (((0x00000000000000018d058a3a000000000000000196ccbc36000000000000 * 2 ^ 240 +
                0x0001a0d503890000000000000001ab2026430000000000000001b5af7353) *
              2 ^ 720 +
            (0x0000000000000001c084c99f0000000000000001cba20222000000000000 * 2 ^ 480 +
              (0x0001d7089d320000000000000001e2babd2c0000000000000001eeba0966 * 2 ^ 240 +
                0x0000000000000001fb0896c1000000000000000207a811c2000000000000))) *
          2 ^ 1200 +
        ((0x0002149acdf0000000000000000221e2bde700000000000000022f8212df * 2 ^ 240 +
              0x00000000000000023d8727d100000000000000024be49353000000000000) *
            2 ^ 720 +
          (0x00025a90917000000000000000026998737200000000000000027906b5a2 * 2 ^ 480 +
            (0x000000000000000288e1656100000000000000029929ef4c000000000000 * 2 ^ 240 +
              0x0002a9df56730000000000000002bafeee1d0000000000000002cc87825f))))))

/-- Magnitude block 2 of the packed heights for mid row 36,
starting at bit 19200 of the signed polynomial's absolute value. -/
private def midRow36Part2 : ℤ :=
  (((((0x0000000000000001b5af73530000000000000001ab202643000000000000 * 2 ^ 240 +
                    0x0001a0d50389000000000000000196ccbc3600000000000000018d058a3a) *
                  2 ^ 720 +
                (0x0000000000000001837deff700000000000000017a3449bd000000000000 * 2 ^ 480 +
                  (0x0001712708b600000000000000016854d88400000000000000015fbc5f8d * 2 ^ 240 +
                    0x0000000000000001575c3a3700000000000000014f331c22000000000000))) *
              2 ^ 1200 +
            ((0x0001473f862500000000000000013f804726000000000000000137f421f0 * 2 ^ 240 +
                  0x00000000000000013099d463000000000000000129707fab000000000000) *
                2 ^ 720 +
              (0x00012276ae6d00000000000000011bab427f0000000000000001150d3b82 * 2 ^ 480 +
                (0x00000000000000010e9b79690000000000000001085535f5000000000000 * 2 ^ 240 +
                  0x000102392f300000000000000000fc4660ce0000000000000000f67c1830)))) *
          2 ^ 2400 +
        (((0x0000000000000000f0d911f20000000000000000eb5c9696000000000000 * 2 ^ 240 +
                  0x0000e605d2580000000000000000e0d3e8be0000000000000000dbc60474) *
                2 ^ 720 +
              (0x0000000000000000d6db36920000000000000000d212d103000000000000 * 2 ^ 480 +
                (0x0000cd6bf6d40000000000000000c8e5ecca0000000000000000c48034c7 * 2 ^ 240 +
                  0x0000000000000000c039dd920000000000000000bc12435a000000000000))) *
            2 ^ 1200 +
          ((0x0000b808ce7f0000000000000000b41c9e280000000000000000b04d6555 * 2 ^ 240 +
                0x0000000000000000ac9a68b20000000000000000a90321ce000000000000) *
              2 ^ 720 +
            (0x0000a586b5530000000000000000a224c77700000000000000009edcbf5e * 2 ^ 480 +
              (0x00000000000000009bae3b3200000000000000009898abd3000000000000 * 2 ^ 240 +
                0x0000959b97ec000000000000000092b6529700000000000000008fe879c7))))) *
      2 ^ 4800 +
    ((((0x00000000000000008d31b3ee00000000000000008a919256000000000000 * 2 ^ 240 +
                  0x00008807983a000000000000000085935909000000000000000083348f28) *
                2 ^ 720 +
              (0x000000000000000080eaaa1100000000000000007eb563a7000000000000 * 2 ^ 480 +
                (0x00007c946ba400000000000000007a87821e0000000000000000788e1941 * 2 ^ 240 +
                  0x000000000000000076a7f0b7000000000000000074d4c039000000000000))) *
            2 ^ 1200 +
          ((0x0000731449e8000000000000000071662db300000000000000006fca568d * 2 ^ 240 +
                0x00000000000000006e405bca00000000000000006cc80f06000000000000) *
              2 ^ 720 +
            (0x00006b61153100000000000000006a0b357f000000000000000068c65248 * 2 ^ 480 +
              (0x000000000000000067924e1d0000000000000000666ef1f1000000000000 * 2 ^ 240 +
                0x0000655bd00500000000000000006458ce11000000000000000063661016)))) *
        2 ^ 2400 +
      (((0x000000000000000062831b5f000000000000000061aff792000000000000 * 2 ^ 240 +
                0x000060ec8cbc000000000000000060387ba200000000000000005f93ccc8) *
              2 ^ 720 +
            (0x00000000000000005efe541700000000000000005e7843fd000000000000 * 2 ^ 480 +
              (0x00005e0150b400000000000000005d99573200000000000000005d4060ba * 2 ^ 240 +
                0x00000000000000005cf6353000000000000000005cbaf3ac000000000000))) *
          2 ^ 1200 +
        ((0x00005c8ea25000000000000000005c71057200000000000000005c624446 * 2 ^ 240 +
              0x00000000000000005c62444600000000000000005c710572000000000000) *
            2 ^ 720 +
          (0x00005c8ea25000000000000000005cbaf3ac00000000000000005cf63530 * 2 ^ 480 +
            (0x00000000000000005d4060ba00000000000000005d995732000000000000 * 2 ^ 240 +
              0x00005e0150b400000000000000005e7843fd00000000000000005efe5417))))))

/-- Magnitude block 3 of the packed heights for mid row 36,
starting at bit 28800 of the signed polynomial's absolute value. -/
private def midRow36Part3 : ℤ :=
  (((((0x0000000000000000033706e400000000000000000390c063000000000000 * 2 ^ 240 +
                    0x000002975543ffffffffffffffffffe3ef72fffffffffffffffffb884e57) *
                  2 ^ 720 +
                (0xfffffffffffffffff6398540fffffffffffffffff1542a5dffffffffffff * 2 ^ 480 +
                  (0xffffeea66f75fffffffffffffffff0430bc8fffffffffffffffff8343f9c * 2 ^ 240 +
                    0x0000000000000000080fbee8000000000000000020d0053b000000000000))) *
              2 ^ 1200 +
            ((0x000042ceea8500000000000000006d9e08350000000000000000a016a0d0 * 2 ^ 240 +
                  0x0000000000000000d8aa58bd000000000000000115a6b853000000000000) *
                2 ^ 720 +
              (0x00015572e9bf00000000000000019675f59e0000000000000001d7498f4c * 2 ^ 480 +
                (0x000000000000000216e95ce3000000000000000254a6de02000000000000 * 2 ^ 240 +
                  0x0002902887810000000000000002c96d7a77000000000000000300a1e8d4)))) *
          2 ^ 2400 +
        (((0x000000000000000335e0c1540000000000000003693e95a7000000000000 * 2 ^ 240 +
                  0x00039b07e6bb0000000000000003cb66c6710000000000000003fa0460df) *
                2 ^ 720 +
              (0x000000000000000426a799a7000000000000000451164cc6000000000000 * 2 ^ 480 +
                (0x0004792a0d7400000000000000049ed040220000000000000004c2028a3c * 2 ^ 240 +
                  0x0000000000000004e2c0eec200000000000000050107c950000000000000))) *
            2 ^ 1200 +
          ((0x00051cc60db0000000000000000535daa40500000000000000054c190c02 * 2 ^ 240 +
                0x00000000000000055f93115c00000000000000057058e613000000000000) *
              2 ^ 720 +
            (0x00057e3f2edc00000000000000058940c57f00000000000000059163bdf0 * 2 ^ 480 +
              (0x000000000000000596b723ca00000000000000059950ba95000000000000 * 2 ^ 240 +
                0x000598f138ca0000000000000005957de69e00000000000000058f057c9a))))) *
      2 ^ 4800 +
    ((((0x0000000000000005857eb948000000000000000578ea6c52000000000000 * 2 ^ 240 +
                  0x00056957b616000000000000000556e3c3dc000000000000000541be5726) *
                2 ^ 720 +
              (0x00000000000000052a28cce4000000000000000510776b1c000000000000 * 2 ^ 480 +
                (0x0004f5106cb90000000000000004d868e2ae0000000000000004bafb9474 * 2 ^ 240 +
                  0x00000000000000049d3ed56600000000000000047f9c3db8000000000000))) *
            2 ^ 1200 +
          ((0x0004626b7918000000000000000445ee555f00000000000000042a4e379c * 2 ^ 240 +
                0x00000000000000040f9e18480000000000000003f5d9e269000000000000) *
              2 ^ 720 +
            (0x0003dcee7a690000000000000003c4c3690d0000000000000003ad3f6ebe * 2 ^ 480 +
              (0x0000000000000003964d2eb800000000000000037fdd6bb7000000000000 * 2 ^ 240 +
                0x000369e9d18c0000000000000003547395ad00000000000000033f7e94d3)))) *
        2 ^ 2400 +
      (((0x00000000000000032b0ea35e00000000000000031725e85d000000000000 * 2 ^ 240 +
                0x000303c39b8e0000000000000002f0e2da370000000000000002de7c1445) *
              2 ^ 720 +
            (0x0000000000000002cc87825f0000000000000002bafeee1d000000000000 * 2 ^ 480 +
              (0x0002a9df567300000000000000029929ef4c000000000000000288e16561 * 2 ^ 240 +
                0x00000000000000027906b5a2000000000000000269987372000000000000))) *
          2 ^ 1200 +
        ((0x00025a90917000000000000000024be4935300000000000000023d8727d1 * 2 ^ 240 +
              0x00000000000000022f8212df000000000000000221e2bde7000000000000) *
            2 ^ 720 +
          (0x0002149acdf0000000000000000207a811c20000000000000001fb0896c1 * 2 ^ 480 +
            (0x0000000000000001eeba09660000000000000001e2babd2c000000000000 * 2 ^ 240 +
              0x0001d7089d320000000000000001cba202220000000000000001c084c99f))))))

/-- Magnitude block 4 of the packed heights for mid row 36,
starting at bit 38400 of the signed polynomial's absolute value. -/
private def midRow36Part4 : ℤ :=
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
            (0x0000000000000000001c9993ffffffffffffffffffd44af8ffffffffffff * 2 ^ 480 +
              (0xffffffead64800000000000000000012eee30000000000000000002a4886 * 2 ^ 240 +
                0x00000000000000000020236afffffffffffffffffffa5d5cffffffffffff))) *
          2 ^ 1200 +
        ((0xffffffd44f34ffffffffffffffffffce1ea2ffffffffffffffffffefec8e * 2 ^ 240 +
              0x0000000000000000002e3cd00000000000000000006707cf000000000000) *
            2 ^ 720 +
          (0x00000070141e00000000000000000038c0cdffffffffffffffffffd6c6ec * 2 ^ 480 +
            (0xffffffffffffffffff8012e3ffffffffffffffffff753072ffffffffffff * 2 ^ 240 +
              0xffffffe76feb000000000000000000dd5c050000000000000000021fa0db))))))

/-- The 420 mirrored heights of mid row 36 evaluated at 2^96.
Each entry combines 5 consecutive original heights. -/
private def midRow36Packed : ℤ :=
  (midRow36Part0 * 2 ^ 0 + midRow36Part1 * 2 ^ 9600 + midRow36Part2 * 2 ^ 19200 +
    midRow36Part3 * 2 ^ 28800 +
    midRow36Part4 * 2 ^ 38400)

/-- Row 36 of the mid comparisons, with stride 5, energy, drop bound
and the outward integer bound on the scaled gamma correction. -/
def midRow36 : ShortRow :=
  ⟨420, 5, midRow36Packed, 24047041173, 249979219096844914875550, 762137222787313429082, 1,
    -975311504353535879829615⟩

-- The finite sums and symmetry check visit up to 2100 entries.
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
-- Decode signed digits and check the grouped gamma contribution in the kernel.
/-- The energy, normalized knots and gamma estimate of mid row 36 follow
from checking the packed square, the height bound and the signed products. -/
theorem mid_row_36_valid : midRow36.Valid := by exact ShortRow.valid_of_check (by decide +kernel)

/-- Magnitude block 0 of the packed heights for mid row 37,
starting at bit 0 of the signed polynomial's absolute value. -/
private def midRow37Part0 : ℤ :=
  (((((0x00000000000000033bb765df0000000000000003351303b6000000000000 * 2 ^ 240 +
                    0x00032dd34c04000000000000000325fd0ecb00000000000000031d934968) *
                  2 ^ 720 +
                (0x000000000000000314928d1700000000000000030afb4983000000000000 * 2 ^ 480 +
                  (0x000300d0941b0000000000000002f616194c0000000000000002eacf26a7 * 2 ^ 240 +
                    0x0000000000000002defe3fc50000000000000002d2a4f9f5000000000000))) *
              2 ^ 1200 +
            ((0x0002c5c435cb0000000000000002b85ca1270000000000000002aa6f4495 * 2 ^ 240 +
                  0x00000000000000029bfdc41600000000000000028d0a5f6a000000000000) *
                2 ^ 720 +
              (0x00027d987dcd00000000000000026daca93a00000000000000025d4ca7ed * 2 ^ 480 +
                (0x00000000000000024c7f435e00000000000000023b4bb5df000000000000 * 2 ^ 240 +
                  0x000229ba0d9c000000000000000217cce4090000000000000002058d9f59)))) *
          2 ^ 2400 +
        (((0x0000000000000001f2fabb790000000000000001e01130be000000000000 * 2 ^ 240 +
                  0x0001cccb80c60000000000000001b91d846b0000000000000001a504516f) *
                2 ^ 720 +
              (0x000000000000000190794a0800000000000000017b7499a3000000000000 * 2 ^ 480 +
                (0x000165f1135700000000000000014feedb3d00000000000000013974e9dd * 2 ^ 240 +
                  0x0000000000000001229194ec00000000000000010b5ac9e1000000000000))) *
            2 ^ 1200 +
          ((0x0000f3eddced0000000000000000dc6f5cf00000000000000000c50a7088 * 2 ^ 240 +
                0x0000000000000000adf39a5900000000000000009764bc50000000000000) *
              2 ^ 720 +
            (0x0000819acb7900000000000000006ccfdc120000000000000000593c624f * 2 ^ 480 +
              (0x000000000000000047169b260000000000000000368f3b05000000000000 * 2 ^ 240 +
                0x000027cf151000000000000000001af6907a000000000000000010186a55))))) *
      2 ^ 4800 +
    ((((0x00000000000000000738c5530000000000000000004e4cdeffffffffffff * 2 ^ 240 +
                  0xfffffb412a59fffffffffffffffff7eb022efffffffffffffffff6184ec2) *
                2 ^ 720 +
              (0xfffffffffffffffff58c2f8dfffffffffffffffff602e0deffffffffffff * 2 ^ 480 +
                (0xfffff736c4affffffffffffffffff8e4923dfffffffffffffffffacdfce1 * 2 ^ 240 +
                  0xfffffffffffffffffcbcd041fffffffffffffffffe824d5bffffffffffff))) *
            2 ^ 1200 +
          ((0xfffffffbac12000000000000000001154998000000000000000001ca66be * 2 ^ 240 +
                0x00000000000000000220bb7200000000000000000224e0ce000000000000) *
              2 ^ 720 +
            (0x000001e908e100000000000000000182861c00000000000000000108658a * 2 ^ 480 +
              (0x0000000000000000008fa1480000000000000000002913e5ffffffffffff * 2 ^ 240 +
                0xffffffdf9c03ffffffffffffffffffb70fc6ffffffffffffffffffad73e0)))) *
        2 ^ 2400 +
      (((0xffffffffffffffffffbc71c5ffffffffffffffffffdaf591ffffffffffff * 2 ^ 240 +
                0xffffffffe1490000000000000000002232290000000000000000003a994e) *
              2 ^ 720 +
            (0x00000000000000000044b0870000000000000000003f6918000000000000 * 2 ^ 480 +
              (0x0000002f12d800000000000000000019b52f00000000000000000004b017 * 2 ^ 240 +
                0xfffffffffffffffffff3722fffffffffffffffffffe852a3ffffffffffff))) *
          2 ^ 1200 +
        ((0xffffffe4e51affffffffffffffffffe99688fffffffffffffffffff46630 * 2 ^ 240 +
              0x00000000000000000001f6e20000000000000000000e5673000000000000) *
            2 ^ 720 +
          (0x00000015d622000000000000000000162fb80000000000000000000f339d * 2 ^ 480 +
            (0x00000000000000000002521bfffffffffffffffffff273beffffffffffff * 2 ^ 240 +
              0xffffffe726c1ffffffffffffffffffee05220000000000000000001c91bf))))))

/-- Magnitude block 1 of the packed heights for mid row 37,
starting at bit 9600 of the signed polynomial's absolute value. -/
private def midRow37Part1 : ℤ :=
  (((((0x000000000000000105395fdb0000000000000001091655fc000000000000 * 2 ^ 240 +
                    0x00010d0299fd000000000000000110fe523e00000000000000011509c1ee) *
                  2 ^ 720 +
                (0x000000000000000119252ba800000000000000011d50c3e4000000000000 * 2 ^ 480 +
                  (0x0001218cc3e8000000000000000125d974f600000000000000012a3718e0 * 2 ^ 240 +
                    0x00000000000000012ea5da5400000000000000013326110b000000000000))) *
              2 ^ 1200 +
            ((0x000137b7fe5700000000000000013c5be00600000000000000014111fc3a * 2 ^ 240 +
                  0x000000000000000145da9c5d00000000000000014ab5fdb0000000000000) *
                2 ^ 720 +
              (0x00014fa471d3000000000000000154a63c0c000000000000000159bba5dc * 2 ^ 480 +
                (0x00000000000000015ee6f5fd000000000000000164273841000000000000 * 2 ^ 240 +
                  0x0001697a111d00000000000000016ee03de60000000000000001745ab9fd)))) *
          2 ^ 2400 +
        (((0x000000000000000179ea6bb300000000000000017f901be5000000000000 * 2 ^ 240 +
                  0x0001854c81b700000000000000018b200e380000000000000001910b13c9) *
                2 ^ 720 +
              (0x0000000000000001970db88c00000000000000019d280832000000000000 * 2 ^ 480 +
                (0x0001a359fc8c0000000000000001a9a3893c0000000000000001b004b4aa * 2 ^ 240 +
                  0x0000000000000001b67dca460000000000000001bd0f40c5000000000000))) *
            2 ^ 1200 +
          ((0x0001c3b9a4e30000000000000001ca7dc5880000000000000001d15c866f * 2 ^ 240 +
                0x0000000000000001d856e08b0000000000000001df6dbaa5000000000000) *
              2 ^ 720 +
            (0x0001e6a1c2b00000000000000001edf34dfd0000000000000001f5626c00 * 2 ^ 480 +
              (0x0000000000000001fceee2d4000000000000000204984d8f000000000000 * 2 ^ 240 +
                0x00020c5e137b0000000000000002143f916200000000000000021c3c32fe))))) *
      2 ^ 4800 +
    ((((0x00000000000000022453c4be00000000000000022c86a3d3000000000000 * 2 ^ 240 +
                  0x000234d5ebcc00000000000000023d435f95000000000000000245d154d6) *
                2 ^ 720 +
              (0x00000000000000024e82a9c10000000000000002575ab038000000000000 * 2 ^ 480 +
                (0x0002605d0cc10000000000000002698d6173000000000000000272eefda2 * 2 ^ 240 +
                  0x00000000000000027c846aee0000000000000002864e9d22000000000000))) *
            2 ^ 1200 +
          ((0x0002904ce1ca00000000000000029a7cdedb0000000000000002a4da49b3 * 2 ^ 240 +
                0x0000000000000002af5ec36e0000000000000002ba01ce65000000000000) *
              2 ^ 720 +
            (0x0002c4b8e2e30000000000000002cf779a0a0000000000000002da2ff9dc * 2 ^ 480 +
              (0x0000000000000002e4d2d0c90000000000000002ef501450000000000000 * 2 ^ 240 +
                0x0002f9975a58000000000000000303984eb200000000000000030d4372b1)))) *
        2 ^ 2400 +
      (((0x0000000000000003168a408c00000000000000031f5f6725000000000000 * 2 ^ 240 +
                0x000327b6fcd600000000000000032f8682af000000000000000336c4b105) *
              2 ^ 720 +
            (0x00000000000000033d69d1190000000000000003436fde83000000000000 * 2 ^ 480 +
              (0x000348d27f7c00000000000000034d8ec199000000000000000351a2ef7f * 2 ^ 240 +
                0x0000000000000003550e64be000000000000000357d14c76000000000000))) *
          2 ^ 1200 +
        ((0x000359ec796b00000000000000035b6118b200000000000000035c306af2 * 2 ^ 240 +
              0x00000000000000035c5bb73e00000000000000035be3e7fc000000000000) *
            2 ^ 720 +
          (0x00035ac3905d00000000000000035901e5bd000000000000000356a62cf1 * 2 ^ 480 +
            (0x000000000000000353b07f090000000000000003501feb2c000000000000 * 2 ^ 240 +
              0x00034bf2c09500000000000000034727d020000000000000000341bea29a))))))

/-- Magnitude block 2 of the packed heights for mid row 37,
starting at bit 19200 of the signed polynomial's absolute value. -/
private def midRow37Part2 : ℤ :=
  (((((0x00000000000000004653c1170000000000000000470288f1000000000000 * 2 ^ 240 +
                    0x000047b566770000000000000000486c5d99000000000000000049277dfb) *
                  2 ^ 720 +
                (0x000000000000000049e6db3000000000000000004aaa7d79000000000000 * 2 ^ 480 +
                  (0x00004b726bce00000000000000004c3eaf6a00000000000000004d0f60ea * 2 ^ 240 +
                    0x00000000000000004de47b3200000000000000004ebe18b3000000000000))) *
              2 ^ 1200 +
            ((0x00004f9c44ab0000000000000000507f034b000000000000000051665f49 * 2 ^ 240 +
                  0x000000000000000052526c42000000000000000053433b60000000000000) *
                2 ^ 720 +
              (0x00005438d03d000000000000000055334236000000000000000056329d95 * 2 ^ 480 +
                (0x00000000000000005736eafd000000000000000058403551000000000000 * 2 ^ 240 +
                  0x0000594e966300000000000000005a621ecc00000000000000005b7ae359)))) *
          2 ^ 2400 +
        (((0x00000000000000005c98eebf00000000000000005dbc5405000000000000 * 2 ^ 240 +
                  0x00005ee525c4000000000000000060136cb3000000000000000061473482) *
                2 ^ 720 +
              (0x000000000000000062809b7b000000000000000063bfa659000000000000 * 2 ^ 480 +
                (0x00006504688b0000000000000000664efd970000000000000000679f7be2 * 2 ^ 240 +
                  0x000000000000000068f5effa00000000000000006a5273c5000000000000))) *
            2 ^ 1200 +
          ((0x00006bb51e0e00000000000000006d1df67e00000000000000006e8d12f8 * 2 ^ 240 +
                0x00000000000000007002955f0000000000000000717e8edd000000000000) *
              2 ^ 720 +
            (0x000073010db80000000000000000748a2ecc0000000000000000761a0418 * 2 ^ 480 +
              (0x000000000000000077b0b0db0000000000000000794e3a5c000000000000 * 2 ^ 240 +
                0x00007af2bd1500000000000000007c9e4e2b00000000000000007e511136))))) *
      2 ^ 4800 +
    ((((0x0000000000000000800b17a0000000000000000081cc7fd0000000000000 * 2 ^ 240 +
                  0x000083955e8c00000000000000008565d3b60000000000000000873e00c1) *
                2 ^ 720 +
              (0x0000000000000000891dfa1300000000000000008b05d5ff000000000000 * 2 ^ 480 +
                (0x00008cf5bca700000000000000008eedc0df000000000000000090edfb36 * 2 ^ 240 +
                  0x000000000000000092f687b2000000000000000095079020000000000000))) *
            2 ^ 1200 +
          ((0x000097212c5e0000000000000000994379c300000000000000009b6e9591 * 2 ^ 240 +
                0x00000000000000009da2a5c400000000000000009fdfc95b000000000000) *
              2 ^ 720 +
            (0x0000a2262f840000000000000000a475e9dc0000000000000000a6cf23ed * 2 ^ 480 +
              (0x0000000000000000a931f8550000000000000000ab9e87a3000000000000 * 2 ^ 240 +
                0x0000ae14f9530000000000000000b0956c060000000000000000b320101b)))) *
        2 ^ 2400 +
      (((0x0000000000000000b5b50c1a0000000000000000b8547ec9000000000000 * 2 ^ 240 +
                0x0000bafe87ee0000000000000000bdb352340000000000000000c0730e0a) *
              2 ^ 720 +
            (0x0000000000000000c33ddaf60000000000000000c613e18d000000000000 * 2 ^ 480 +
              (0x0000c8f553ab0000000000000000cbe25fc40000000000000000cedb2cb7 * 2 ^ 240 +
                0x0000000000000000d1dfe8250000000000000000d4f0bc25000000000000))) *
          2 ^ 1200 +
        ((0x0000d80dd74d0000000000000000db3762be0000000000000000de6d8e70 * 2 ^ 240 +
              0x0000000000000000e1b0806b0000000000000000e5006d6d000000000000) *
            2 ^ 720 +
          (0x0000e85d886b0000000000000000ebc809dc0000000000000000ef402246 * 2 ^ 480 +
            (0x0000000000000000f2c5ff040000000000000000f659e1b4000000000000 * 2 ^ 240 +
              0x0000f9fbf3a30000000000000000fdac68e30000000000000001016b770c))))))

/-- Magnitude block 3 of the packed heights for mid row 37,
starting at bit 28800 of the signed polynomial's absolute value. -/
private def midRow37Part3 : ℤ :=
  (((((0x000000000000000045a9043c00000000000000004502489c000000000000 * 2 ^ 240 +
                    0x0000445f8554000000000000000043c0b77800000000000000004325ccbf) *
                  2 ^ 720 +
                (0x0000000000000000428ec24c000000000000000041fb9489000000000000 * 2 ^ 480 +
                  (0x0000416c348e000000000000000040e09a3b00000000000000004058c098 * 2 ^ 240 +
                    0x00000000000000003fd49f2900000000000000003f5424cb000000000000))) *
              2 ^ 1200 +
            ((0x00003ed74c3500000000000000003e5e09ae00000000000000003de85ef9 * 2 ^ 240 +
                  0x00000000000000003d76445400000000000000003d07badf000000000000) *
                2 ^ 720 +
              (0x00003c9cb3ba00000000000000003c352f5f00000000000000003bd125ad * 2 ^ 480 +
                (0x00000000000000003b7086a100000000000000003b135224000000000000 * 2 ^ 240 +
                  0x00003ab9865800000000000000003a63276900000000000000003a10243b)))) *
          2 ^ 2400 +
        (((0x000000000000000039c07639000000000000000039741cd7000000000000 * 2 ^ 240 +
                  0x0000392b11ef000000000000000038e559e1000000000000000038a2d97b) *
                2 ^ 720 +
              (0x000000000000000038639bb1000000000000000038279cf7000000000000 * 2 ^ 480 +
                (0x000037eed52c000000000000000037b943a300000000000000003786f1b9 * 2 ^ 240 +
                  0x00000000000000003757dccd0000000000000000372bf3de000000000000))) *
            2 ^ 1200 +
          ((0x0000370340d7000000000000000036ddb40f000000000000000036bb4c99 * 2 ^ 240 +
                0x0000000000000000369c118c0000000000000000367ff776000000000000) *
              2 ^ 720 +
            (0x00003666f86d0000000000000000365121520000000000000000363e672f * 2 ^ 480 +
              (0x0000000000000000362ed1f30000000000000000362254b6000000000000 * 2 ^ 240 +
                0x00003618f5bb00000000000000003612b7830000000000000000360f9be6))))) *
      2 ^ 4800 +
    ((((0x0000000000000000360f9be600000000000000003612b783000000000000 * 2 ^ 240 +
                  0x00003618f5bb0000000000000000362254b60000000000000000362ed1f3) *
                2 ^ 720 +
              (0x0000000000000000363e672f000000000000000036512152000000000000 * 2 ^ 480 +
                (0x00003666f86d0000000000000000367ff7760000000000000000369c118c * 2 ^ 240 +
                  0x000000000000000036bb4c99000000000000000036ddb40f000000000000))) *
            2 ^ 1200 +
          ((0x0000370340d70000000000000000372bf3de00000000000000003757dccd * 2 ^ 240 +
                0x00000000000000003786f1b9000000000000000037b943a3000000000000) *
              2 ^ 720 +
            (0x000037eed52c000000000000000038279cf7000000000000000038639bb1 * 2 ^ 480 +
              (0x000000000000000038a2d97b000000000000000038e559e1000000000000 * 2 ^ 240 +
                0x0000392b11ef000000000000000039741cd7000000000000000039c07639)))) *
        2 ^ 2400 +
      (((0x00000000000000003a10243b00000000000000003a632769000000000000 * 2 ^ 240 +
                0x00003ab9865800000000000000003b13522400000000000000003b7086a1) *
              2 ^ 720 +
            (0x00000000000000003bd125ad00000000000000003c352f5f000000000000 * 2 ^ 480 +
              (0x00003c9cb3ba00000000000000003d07badf00000000000000003d764454 * 2 ^ 240 +
                0x00000000000000003de85ef900000000000000003e5e09ae000000000000))) *
          2 ^ 1200 +
        ((0x00003ed74c3500000000000000003f5424cb00000000000000003fd49f29 * 2 ^ 240 +
              0x00000000000000004058c098000000000000000040e09a3b000000000000) *
            2 ^ 720 +
          (0x0000416c348e000000000000000041fb94890000000000000000428ec24c * 2 ^ 480 +
            (0x00000000000000004325ccbf000000000000000043c0b778000000000000 * 2 ^ 240 +
              0x0000445f855400000000000000004502489c000000000000000045a9043c))))))

/-- Magnitude block 4 of the packed heights for mid row 37,
starting at bit 38400 of the signed polynomial's absolute value. -/
private def midRow37Part4 : ℤ :=
  (((((0x0000000000000001016b770c0000000000000000fdac68e3000000000000 * 2 ^ 240 +
                    0x0000f9fbf3a30000000000000000f659e1b40000000000000000f2c5ff04) *
                  2 ^ 720 +
                (0x0000000000000000ef4022460000000000000000ebc809dc000000000000 * 2 ^ 480 +
                  (0x0000e85d886b0000000000000000e5006d6d0000000000000000e1b0806b * 2 ^ 240 +
                    0x0000000000000000de6d8e700000000000000000db3762be000000000000))) *
              2 ^ 1200 +
            ((0x0000d80dd74d0000000000000000d4f0bc250000000000000000d1dfe825 * 2 ^ 240 +
                  0x0000000000000000cedb2cb70000000000000000cbe25fc4000000000000) *
                2 ^ 720 +
              (0x0000c8f553ab0000000000000000c613e18d0000000000000000c33ddaf6 * 2 ^ 480 +
                (0x0000000000000000c0730e0a0000000000000000bdb35234000000000000 * 2 ^ 240 +
                  0x0000bafe87ee0000000000000000b8547ec90000000000000000b5b50c1a)))) *
          2 ^ 2400 +
        (((0x0000000000000000b320101b0000000000000000b0956c06000000000000 * 2 ^ 240 +
                  0x0000ae14f9530000000000000000ab9e87a30000000000000000a931f855) *
                2 ^ 720 +
              (0x0000000000000000a6cf23ed0000000000000000a475e9dc000000000000 * 2 ^ 480 +
                (0x0000a2262f8400000000000000009fdfc95b00000000000000009da2a5c4 * 2 ^ 240 +
                  0x00000000000000009b6e95910000000000000000994379c3000000000000))) *
            2 ^ 1200 +
          ((0x000097212c5e000000000000000095079020000000000000000092f687b2 * 2 ^ 240 +
                0x000000000000000090edfb3600000000000000008eedc0df000000000000) *
              2 ^ 720 +
            (0x00008cf5bca700000000000000008b05d5ff0000000000000000891dfa13 * 2 ^ 480 +
              (0x0000000000000000873e00c100000000000000008565d3b6000000000000 * 2 ^ 240 +
                0x000083955e8c000000000000000081cc7fd00000000000000000800b17a0))))) *
      2 ^ 4800 +
    ((((0x00000000000000007e51113600000000000000007c9e4e2b000000000000 * 2 ^ 240 +
                  0x00007af2bd150000000000000000794e3a5c000000000000000077b0b0db) *
                2 ^ 720 +
              (0x0000000000000000761a04180000000000000000748a2ecc000000000000 * 2 ^ 480 +
                (0x000073010db80000000000000000717e8edd00000000000000007002955f * 2 ^ 240 +
                  0x00000000000000006e8d12f800000000000000006d1df67e000000000000))) *
            2 ^ 1200 +
          ((0x00006bb51e0e00000000000000006a5273c5000000000000000068f5effa * 2 ^ 240 +
                0x0000000000000000679f7be20000000000000000664efd97000000000000) *
              2 ^ 720 +
            (0x00006504688b000000000000000063bfa659000000000000000062809b7b * 2 ^ 480 +
              (0x000000000000000061473482000000000000000060136cb3000000000000 * 2 ^ 240 +
                0x00005ee525c400000000000000005dbc540500000000000000005c98eebf)))) *
        2 ^ 2400 +
      (((0x00000000000000005b7ae35900000000000000005a621ecc000000000000 * 2 ^ 240 +
                0x0000594e966300000000000000005840355100000000000000005736eafd) *
              2 ^ 720 +
            (0x000000000000000056329d95000000000000000055334236000000000000 * 2 ^ 480 +
              (0x00005438d03d000000000000000053433b60000000000000000052526c42 * 2 ^ 240 +
                0x000000000000000051665f490000000000000000507f034b000000000000))) *
          2 ^ 1200 +
        ((0x00004f9c44ab00000000000000004ebe18b300000000000000004de47b32 * 2 ^ 240 +
              0x00000000000000004d0f60ea00000000000000004c3eaf6a000000000000) *
            2 ^ 720 +
          (0x00004b726bce00000000000000004aaa7d79000000000000000049e6db30 * 2 ^ 480 +
            (0x000000000000000049277dfb0000000000000000486c5d99000000000000 * 2 ^ 240 +
              0x000047b566770000000000000000470288f100000000000000004653c117))))))

/-- Magnitude block 5 of the packed heights for mid row 37,
starting at bit 48000 of the signed polynomial's absolute value. -/
private def midRow37Part5 : ℤ :=
  (((((0x000000000000000341bea29a00000000000000034727d020000000000000 * 2 ^ 240 +
                    0x00034bf2c0950000000000000003501feb2c000000000000000353b07f09) *
                  2 ^ 720 +
                (0x000000000000000356a62cf100000000000000035901e5bd000000000000 * 2 ^ 480 +
                  (0x00035ac3905d00000000000000035be3e7fc00000000000000035c5bb73e * 2 ^ 240 +
                    0x00000000000000035c306af200000000000000035b6118b2000000000000))) *
              2 ^ 1200 +
            ((0x000359ec796b000000000000000357d14c760000000000000003550e64be * 2 ^ 240 +
                  0x000000000000000351a2ef7f00000000000000034d8ec199000000000000) *
                2 ^ 720 +
              (0x000348d27f7c0000000000000003436fde8300000000000000033d69d119 * 2 ^ 480 +
                (0x000000000000000336c4b10500000000000000032f8682af000000000000 * 2 ^ 240 +
                  0x000327b6fcd600000000000000031f5f67250000000000000003168a408c)))) *
          2 ^ 2400 +
        (((0x00000000000000030d4372b1000000000000000303984eb2000000000000 * 2 ^ 240 +
                  0x0002f9975a580000000000000002ef5014500000000000000002e4d2d0c9) *
                2 ^ 720 +
              (0x0000000000000002da2ff9dc0000000000000002cf779a0a000000000000 * 2 ^ 480 +
                (0x0002c4b8e2e30000000000000002ba01ce650000000000000002af5ec36e * 2 ^ 240 +
                  0x0000000000000002a4da49b300000000000000029a7cdedb000000000000))) *
            2 ^ 1200 +
          ((0x0002904ce1ca0000000000000002864e9d2200000000000000027c846aee * 2 ^ 240 +
                0x000000000000000272eefda20000000000000002698d6173000000000000) *
              2 ^ 720 +
            (0x0002605d0cc10000000000000002575ab03800000000000000024e82a9c1 * 2 ^ 480 +
              (0x000000000000000245d154d600000000000000023d435f95000000000000 * 2 ^ 240 +
                0x000234d5ebcc00000000000000022c86a3d300000000000000022453c4be))))) *
      2 ^ 4800 +
    ((((0x00000000000000021c3c32fe0000000000000002143f9162000000000000 * 2 ^ 240 +
                  0x00020c5e137b000000000000000204984d8f0000000000000001fceee2d4) *
                2 ^ 720 +
              (0x0000000000000001f5626c000000000000000001edf34dfd000000000000 * 2 ^ 480 +
                (0x0001e6a1c2b00000000000000001df6dbaa50000000000000001d856e08b * 2 ^ 240 +
                  0x0000000000000001d15c866f0000000000000001ca7dc588000000000000))) *
            2 ^ 1200 +
          ((0x0001c3b9a4e30000000000000001bd0f40c50000000000000001b67dca46 * 2 ^ 240 +
                0x0000000000000001b004b4aa0000000000000001a9a3893c000000000000) *
              2 ^ 720 +
            (0x0001a359fc8c00000000000000019d2808320000000000000001970db88c * 2 ^ 480 +
              (0x0000000000000001910b13c900000000000000018b200e38000000000000 * 2 ^ 240 +
                0x0001854c81b700000000000000017f901be5000000000000000179ea6bb3)))) *
        2 ^ 2400 +
      (((0x0000000000000001745ab9fd00000000000000016ee03de6000000000000 * 2 ^ 240 +
                0x0001697a111d00000000000000016427384100000000000000015ee6f5fd) *
              2 ^ 720 +
            (0x000000000000000159bba5dc000000000000000154a63c0c000000000000 * 2 ^ 480 +
              (0x00014fa471d300000000000000014ab5fdb0000000000000000145da9c5d * 2 ^ 240 +
                0x00000000000000014111fc3a00000000000000013c5be006000000000000))) *
          2 ^ 1200 +
        ((0x000137b7fe5700000000000000013326110b00000000000000012ea5da54 * 2 ^ 240 +
              0x00000000000000012a3718e0000000000000000125d974f6000000000000) *
            2 ^ 720 +
          (0x0001218cc3e800000000000000011d50c3e4000000000000000119252ba8 * 2 ^ 480 +
            (0x00000000000000011509c1ee000000000000000110fe523e000000000000 * 2 ^ 240 +
              0x00010d0299fd0000000000000001091655fc000000000000000105395fdb))))))

/-- Magnitude block 6 of the packed heights for mid row 37,
starting at bit 57600 of the signed polynomial's absolute value. -/
private def midRow37Part6 : ℤ :=
  (((((0x0000000000000000001c91beffffffffffffffffffee0521ffffffffffff * 2 ^ 240 +
                    0xffffffe726c1fffffffffffffffffff273bf00000000000000000002521c) *
                  2 ^ 720 +
                (0x0000000000000000000f339d000000000000000000162fb8000000000000 * 2 ^ 480 +
                  (0x00000015d6220000000000000000000e567300000000000000000001f6e1 * 2 ^ 240 +
                    0xfffffffffffffffffff4662fffffffffffffffffffe99688ffffffffffff))) *
              2 ^ 1200 +
            ((0xffffffe4e51affffffffffffffffffe852a3fffffffffffffffffff37230 * 2 ^ 240 +
                  0x00000000000000000004b01800000000000000000019b52f000000000000) *
                2 ^ 720 +
              (0x0000002f12d80000000000000000003f691800000000000000000044b087 * 2 ^ 480 +
                (0x0000000000000000003a994e000000000000000000223228ffffffffffff * 2 ^ 240 +
                  0xffffffffe148ffffffffffffffffffdaf591ffffffffffffffffffbc71c5)))) *
          2 ^ 2400 +
        (((0xffffffffffffffffffad73e0ffffffffffffffffffb70fc6ffffffffffff * 2 ^ 240 +
                  0xffffffdf9c040000000000000000002913e60000000000000000008fa148) *
                2 ^ 720 +
              (0x00000000000000000108658a00000000000000000182861c000000000000 * 2 ^ 480 +
                (0x000001e908e100000000000000000224e0ce00000000000000000220bb72 * 2 ^ 240 +
                  0x000000000000000001ca66be000000000000000001154997ffffffffffff))) *
            2 ^ 1200 +
          ((0xfffffffbac11fffffffffffffffffe824d5bfffffffffffffffffcbcd041 * 2 ^ 240 +
                0xfffffffffffffffffacdfce1fffffffffffffffff8e4923dffffffffffff) *
              2 ^ 720 +
            (0xfffff736c4affffffffffffffffff602e0defffffffffffffffff58c2f8d * 2 ^ 480 +
              (0xfffffffffffffffff6184ec2fffffffffffffffff7eb022effffffffffff * 2 ^ 240 +
                0xfffffb412a5a0000000000000000004e4cdf00000000000000000738c553))))) *
      2 ^ 4800 +
    ((((0x000000000000000010186a5500000000000000001af6907a000000000000 * 2 ^ 240 +
                  0x000027cf15100000000000000000368f3b05000000000000000047169b26) *
                2 ^ 720 +
              (0x0000000000000000593c624f00000000000000006ccfdc12000000000000 * 2 ^ 480 +
                (0x0000819acb7900000000000000009764bc500000000000000000adf39a59 * 2 ^ 240 +
                  0x0000000000000000c50a70880000000000000000dc6f5cf0000000000000))) *
            2 ^ 1200 +
          ((0x0000f3eddced00000000000000010b5ac9e10000000000000001229194ec * 2 ^ 240 +
                0x00000000000000013974e9dd00000000000000014feedb3d000000000000) *
              2 ^ 720 +
            (0x000165f1135700000000000000017b7499a3000000000000000190794a08 * 2 ^ 480 +
              (0x0000000000000001a504516f0000000000000001b91d846b000000000000 * 2 ^ 240 +
                0x0001cccb80c60000000000000001e01130be0000000000000001f2fabb79)))) *
        2 ^ 2400 +
      (((0x0000000000000002058d9f59000000000000000217cce409000000000000 * 2 ^ 240 +
                0x000229ba0d9c00000000000000023b4bb5df00000000000000024c7f435e) *
              2 ^ 720 +
            (0x00000000000000025d4ca7ed00000000000000026daca93a000000000000 * 2 ^ 480 +
              (0x00027d987dcd00000000000000028d0a5f6a00000000000000029bfdc416 * 2 ^ 240 +
                0x0000000000000002aa6f44950000000000000002b85ca127000000000000))) *
          2 ^ 1200 +
        ((0x0002c5c435cb0000000000000002d2a4f9f50000000000000002defe3fc5 * 2 ^ 240 +
              0x0000000000000002eacf26a70000000000000002f616194c000000000000) *
            2 ^ 720 +
          (0x000300d0941b00000000000000030afb4983000000000000000314928d17 * 2 ^ 480 +
            (0x00000000000000031d934968000000000000000325fd0ecb000000000000 * 2 ^ 240 +
              0x00032dd34c040000000000000003351303b600000000000000033bb765df))))))

/-- The 700 mirrored heights of mid row 37 evaluated at 2^96.
Each entry combines 3 consecutive original heights. -/
private def midRow37Packed : ℤ :=
  (midRow37Part0 * 2 ^ 0 + midRow37Part1 * 2 ^ 9600 + midRow37Part2 * 2 ^ 19200 +
    midRow37Part3 * 2 ^ 28800 +
    midRow37Part4 * 2 ^ 38400 +
    midRow37Part5 * 2 ^ 48000 +
    midRow37Part6 * 2 ^ 57600)

/-- Row 37 of the mid comparisons, with stride 3, energy, drop bound
and the outward integer bound on the scaled gamma correction. -/
def midRow37 : ShortRow :=
  ⟨700, 3, midRow37Packed, 14434416446, 89997504172531548574146, 274658594072945910185, 1,
    -350984340918848872080193⟩

-- The finite sums and symmetry check visit up to 2100 entries.
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
-- Decode signed digits and check the grouped gamma contribution in the kernel.
/-- The energy, normalized knots and gamma estimate of mid row 37 follow
from checking the packed square, the height bound and the signed products. -/
theorem mid_row_37_valid : midRow37.Valid := by exact ShortRow.valid_of_check (by decide +kernel)

end PseudoPrime.PrimeTestBounds.MillerRabin
