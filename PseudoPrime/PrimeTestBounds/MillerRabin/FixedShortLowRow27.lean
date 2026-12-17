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

/-- Magnitude block 0 of the packed heights for low row 27,
starting at bit 0 of the signed polynomial's absolute value. -/
private def lowRow27Part0 : ℤ :=
  (((((0xfffffffffffffffe85274e5cfffffffffffffffe91463718ffffffffffff * 2 ^ 240 +
                    0xfffe9dacfbfcfffffffffffffffea9d9fb1efffffffffffffffeb562af3f) *
                  2 ^ 720 +
                (0xfffffffffffffffebfff676dfffffffffffffffec9981c7affffffffffff * 2 ^ 480 +
                  (0xfffed2421285fffffffffffffffeda263a2bfffffffffffffffee15ce362 * 2 ^ 240 +
                    0xfffffffffffffffee7eb8ed3fffffffffffffffeedc8c15affffffffffff))) *
              2 ^ 1200 +
            ((0xfffef2f0be06fffffffffffffffef76a301ffffffffffffffffefb3d2ea7 * 2 ^ 240 +
                  0xfffffffffffffffefe6b2c60ffffffffffffffff00f2037fffffffffffff) *
                2 ^ 720 +
              (0xffff02d30421ffffffffffffffff0415e2b0ffffffffffffffff04ba672b * 2 ^ 480 +
                (0xffffffffffffffff04ba672bffffffffffffffff0415e2b0ffffffffffff * 2 ^ 240 +
                  0xffff02d30421ffffffffffffffff00f2037ffffffffffffffffefe6b2c60)))) *
          2 ^ 2400 +
        (((0xfffffffffffffffefb3d2ea7fffffffffffffffef76a301fffffffffffff * 2 ^ 240 +
                  0xfffef2f0be06fffffffffffffffeedc8c15afffffffffffffffee7eb8ed3) *
                2 ^ 720 +
              (0xfffffffffffffffee15ce362fffffffffffffffeda263a2bffffffffffff * 2 ^ 480 +
                (0xfffed2421285fffffffffffffffec9981c7afffffffffffffffebfff676d * 2 ^ 240 +
                  0xfffffffffffffffeb562af3ffffffffffffffffea9d9fb1effffffffffff))) *
            2 ^ 1200 +
          ((0xfffe9dacfbfcfffffffffffffffe91463718fffffffffffffffe85274e5c * 2 ^ 240 +
                0xfffffffffffffffe79d5a1ecfffffffffffffffe6fd0ef5bffffffffffff) *
              2 ^ 720 +
            (0xfffe677beca1fffffffffffffffe610ded53fffffffffffffffe5c902376 * 2 ^ 480 +
              (0xfffffffffffffffe59f16b0cfffffffffffffffe591ef94affffffffffff * 2 ^ 240 +
                0xfffe5a1098d9fffffffffffffffe5cc8d511fffffffffffffffe615dd06d))))) *
      2 ^ 4800 +
    ((((0xfffffffffffffffe67be5eb0fffffffffffffffe6fd9f8b5ffffffffffff * 2 ^ 240 +
                  0xfffe79ca015bfffffffffffffffe857030d1fffffffffffffffe92c28bd1) *
                2 ^ 720 +
              (0xfffffffffffffffea1b784f7fffffffffffffffeb2515090ffffffffffff * 2 ^ 480 +
                (0xfffec466621cfffffffffffffffed8097923fffffffffffffffeed4b0b03 * 2 ^ 240 +
                  0xffffffffffffffff03d5e5b5ffffffffffffffff1b45f4bfffffffffffff))) *
            2 ^ 1200 +
          ((0xffff33b5a7bbffffffffffffffff4d8f3013ffffffffffffffff6967677e * 2 ^ 240 +
                0xffffffffffffffff87579d1fffffffffffffffffa66349ebffffffffffff) *
              2 ^ 720 +
            (0xffffc42d5624ffffffffffffffffddfd18ebfffffffffffffffff1ba26ff * 2 ^ 480 +
              (0xfffffffffffffffffe5db97f000000000000000003fa74ab000000000000 * 2 ^ 240 +
                0x00000412ae41000000000000000001684a72ffffffffffffffffff295423)))) *
        2 ^ 2400 +
      (((0xfffffffffffffffffe812f71ffffffffffffffffff3dda69000000000000 * 2 ^ 240 +
                0x0000005b4e210000000000000000007dd541000000000000000000041371) *
              2 ^ 720 +
            (0xffffffffffffffffffb2a9ccfffffffffffffffffff4f5b8000000000000 * 2 ^ 480 +
              (0x000000077122000000000000000000130141fffffffffffffffffff7d014 * 2 ^ 240 +
                0xfffffffffffffffffffbdd72fffffffffffffffffffe2e66ffffffffffff))) *
          2 ^ 1200 +
        ((0xfffffff4340b00000000000000000007035700000000000000000002ae5c * 2 ^ 240 +
              0x00000000000000000006d8960000000000000000000127acffffffffffff) *
            2 ^ 720 +
          (0xfffffff77baafffffffffffffffffff2c3a7fffffffffffffffffffe9112 * 2 ^ 480 +
            (0x0000000000000000001f9524000000000000000000021c9effffffffffff * 2 ^ 240 +
              0xffffffdaab5100000000000000000010402d0000000000000000000200f4))))))

/-- Magnitude block 1 of the packed heights for low row 27,
starting at bit 9600 of the signed polynomial's absolute value. -/
private def lowRow27Part1 : ℤ :=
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
                0x0000000000000000000200f400000000000000000010402cffffffffffff) *
              2 ^ 720 +
            (0xffffffdaab51000000000000000000021c9f0000000000000000001f9523 * 2 ^ 480 +
              (0xfffffffffffffffffffe9111fffffffffffffffffff2c3a7ffffffffffff * 2 ^ 240 +
                0xfffffff77bab0000000000000000000127ad00000000000000000006d896))))) *
      2 ^ 4800 +
    ((((0x00000000000000000002ae5c000000000000000000070356ffffffffffff * 2 ^ 240 +
                  0xfffffff4340afffffffffffffffffffe2e66fffffffffffffffffffbdd72) *
                2 ^ 720 +
              (0xfffffffffffffffffff7d015000000000000000000130142000000000000 * 2 ^ 480 +
                (0x000000077121fffffffffffffffffff4f5b7ffffffffffffffffffb2a9cd * 2 ^ 240 +
                  0x0000000000000000000413720000000000000000007dd541000000000000))) *
            2 ^ 1200 +
          ((0x0000005b4e20ffffffffffffffffff3dda68fffffffffffffffffe812f71 * 2 ^ 240 +
                0xffffffffffffffffff295424000000000000000001684a73000000000000) *
              2 ^ 720 +
            (0x00000412ae41000000000000000003fa74aafffffffffffffffffe5db97e * 2 ^ 480 +
              (0xfffffffffffffffff1ba26ffffffffffffffffffddfd18ebffffffffffff * 2 ^ 240 +
                0xffffc42d5624ffffffffffffffffa66349ebffffffffffffffff87579d1f)))) *
        2 ^ 2400 +
      (((0xffffffffffffffff6967677effffffffffffffff4d8f3013ffffffffffff * 2 ^ 240 +
                0xffff33b5a7bbffffffffffffffff1b45f4bfffffffffffffffff03d5e5b5) *
              2 ^ 720 +
            (0xfffffffffffffffeed4b0b03fffffffffffffffed8097923ffffffffffff * 2 ^ 480 +
              (0xfffec466621cfffffffffffffffeb2515090fffffffffffffffea1b784f7 * 2 ^ 240 +
                0xfffffffffffffffe92c28bd1fffffffffffffffe857030d1ffffffffffff))) *
          2 ^ 1200 +
        ((0xfffe79ca015bfffffffffffffffe6fd9f8b5fffffffffffffffe67be5eb0 * 2 ^ 240 +
              0xfffffffffffffffe615dd06dfffffffffffffffe5cc8d511ffffffffffff) *
            2 ^ 720 +
          (0xfffe5a1098d9fffffffffffffffe591ef94afffffffffffffffe59f16b0c * 2 ^ 480 +
            (0xfffffffffffffffe5c902376fffffffffffffffe610ded53ffffffffffff * 2 ^ 240 +
              0xfffe677beca1fffffffffffffffe6fd0ef5bfffffffffffffffe79d5a1ec))))))

/-- The 160 mirrored heights of low row 27 evaluated at 2^96.
Each entry combines 10 consecutive original heights. -/
private def lowRow27Packed : ℤ :=
  -(lowRow27Part0 * 2 ^ 0 + lowRow27Part1 * 2 ^ 9600)

/-- Row 27 of the low comparisons, with stride 10, energy, drop bound
and the outward integer bound on the scaled gamma correction. -/
def lowRow27 : ShortRow :=
  ⟨160, 10, lowRow27Packed, 7094732469, 28015693271893388827540, 51867664084478338475, 6,
    -124222061355280432152018⟩

-- The finite sums and symmetry check visit up to 2100 entries.
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
-- Decode signed digits and check the grouped gamma contribution in the kernel.
/-- The energy, normalized knots and gamma estimate of low row 27 follow
from checking the packed square, the height bound and the signed products. -/
theorem low_row_27_valid : lowRow27.Valid := by exact ShortRow.valid_of_check (by decide +kernel)

end PseudoPrime.PrimeTestBounds.MillerRabin
