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

/-- Magnitude block 0 of the packed heights for mid row 70,
starting at bit 0 of the signed polynomial's absolute value. -/
private def midRow70Part0 : ℤ :=
  (((((0xffffffffffffffec3147d3bcffffffffffffffeb9a1919a6ffffffffffff * 2 ^ 240 +
                    0xffeafe37c438ffffffffffffffea5d7f109bffffffffffffffe9b7ca39a0) *
                  2 ^ 720 +
                (0xffffffffffffffe90cf38e3cffffffffffffffe85cd2aed9ffffffffffff * 2 ^ 480 +
                  (0xffe7a73f63f5ffffffffffffffe6ec0ffe78ffffffffffffffe62b191d76 * 2 ^ 240 +
                    0xffffffffffffffe5642edcb9ffffffffffffffe4971ea236ffffffffffff))) *
              2 ^ 1200 +
            ((0xffe3c398679effffffffffffffe2e9b007daffffffffffffffe209124611 * 2 ^ 240 +
                  0xffffffffffffffe1218eafffffffffffffffffe032ebfb14ffffffffffff) *
                2 ^ 720 +
              (0xffdf3d0393d3ffffffffffffffde3fb87289ffffffffffffffdd3ada86a9 * 2 ^ 480 +
                (0xffffffffffffffdc2e11c2fdffffffffffffffdb18e30410ffffffffffff * 2 ^ 240 +
                  0xffd9fad1273cffffffffffffffd8d393ab6effffffffffffffd7a3346815)))) *
          2 ^ 2400 +
        (((0xffffffffffffffd66a036335ffffffffffffffd5284eb4d1ffffffffffff * 2 ^ 240 +
                  0xffd3ddf645a8ffffffffffffffd28a22b714ffffffffffffffd12b2ddeab) *
                2 ^ 720 +
              (0xffffffffffffffcfbee20444ffffffffffffffce433b1660ffffffffffff * 2 ^ 480 +
                (0xffccb7629c31ffffffffffffffcb1c657579ffffffffffffffc975b79f46 * 2 ^ 240 +
                  0xffffffffffffffc7c9622cd5ffffffffffffffc61f95f598ffffffffffff))) *
            2 ^ 1200 +
          ((0xffc481c37fa3ffffffffffffffc2f990ed60ffffffffffffffc1900d7ac6 * 2 ^ 240 +
                0xffffffffffffffc04d30e02cffffffffffffffbf37407f71ffffffffffff) *
              2 ^ 720 +
            (0xffbe5285a055ffffffffffffffbda1672a4bffffffffffffffbd24d3e663 * 2 ^ 480 +
              (0xffffffffffffffbcdcd67493ffffffffffffffbcc902468bffffffffffff * 2 ^ 240 +
                0xffbce86e4e52ffffffffffffffbd3a521b27ffffffffffffffbdbd5f2cd5))))) *
      2 ^ 4800 +
    ((((0xffffffffffffffbe71943579ffffffffffffffbf56ace7a0ffffffffffff * 2 ^ 240 +
                  0xffc06c51b90effffffffffffffc1b181f187ffffffffffffffc32519c394) *
                2 ^ 720 +
              (0xffffffffffffffc4c63f418affffffffffffffc693ad1c09ffffffffffff * 2 ^ 480 +
                (0xffc88c7ba7faffffffffffffffcab00944e6ffffffffffffffccfd191b83 * 2 ^ 240 +
                  0xffffffffffffffcf7164f3c0ffffffffffffffd209781433ffffffffffff))) *
            2 ^ 1200 +
          ((0xffd4c13d9bdbffffffffffffffd795437737ffffffffffffffda83c5b2c9 * 2 ^ 240 +
                0xffffffffffffffdd8f342232ffffffffffffffe0bd55623bffffffffffff) *
              2 ^ 720 +
            (0xffe4120df754ffffffffffffffe78cca98b9ffffffffffffffeb2650a7b4 * 2 ^ 480 +
              (0xffffffffffffffeecef7b5e9fffffffffffffff26d12d3c3ffffffffffff * 2 ^ 240 +
                0xfff5deb59779fffffffffffffff8ff411d7bfffffffffffffffbae4391bc)))) *
        2 ^ 2400 +
      (((0xfffffffffffffffdd237fc91ffffffffffffffff5c42279f000000000000 * 2 ^ 240 +
                0x00004d8b0a040000000000000000b95495c50000000000000000c1027bcf) *
              2 ^ 720 +
            (0x00000000000000008c82c94a000000000000000043055562000000000000 * 2 ^ 480 +
              (0x000003c7a6e7ffffffffffffffffdf88cf36ffffffffffffffffd7db4bbf * 2 ^ 240 +
                0xffffffffffffffffe33db51afffffffffffffffff45c9399000000000000))) *
          2 ^ 1200 +
        ((0x000000a873b100000000000000000486b46b000000000000000002040ed1 * 2 ^ 240 +
              0xfffffffffffffffffe04ace1fffffffffffffffffc470a11ffffffffffff) *
            2 ^ 720 +
          (0xfffffd256676ffffffffffffffffff5d8bc2000000000000000000edcd8f * 2 ^ 480 +
            (0x000000000000000000e0cb3effffffffffffffffffd73e8affffffffffff * 2 ^ 240 +
              0xffffff1b138bffffffffffffffffffeb80a30000000000000000000d3847))))))

/-- Magnitude block 1 of the packed heights for mid row 70,
starting at bit 9600 of the signed polynomial's absolute value. -/
private def midRow70Part1 : ℤ :=
  (((((0xfffffffffffffffac7f19434fffffffffffffffae07135e1ffffffffffff * 2 ^ 240 +
                    0xfffaf7c29e4cfffffffffffffffb0deae6acfffffffffffffffb22ef7e0f) *
                  2 ^ 720 +
                (0xfffffffffffffffb36d51128fffffffffffffffb49a07e64ffffffffffff * 2 ^ 480 +
                  (0xfffb5b564355fffffffffffffffb6bfa1173fffffffffffffffb7b8fb151 * 2 ^ 240 +
                    0xfffffffffffffffb8a1b0ac2fffffffffffffffb979f0298ffffffffffff))) *
              2 ^ 1200 +
            ((0xfffba41ea3edfffffffffffffffbaf9db9b6fffffffffffffffbba1df6c1 * 2 ^ 240 +
                  0xfffffffffffffffbc3a296edfffffffffffffffbcc2d732dffffffffffff) *
                2 ^ 720 +
              (0xfffbd3c03f9efffffffffffffffbda5cbb9dfffffffffffffffbe00491ce * 2 ^ 480 +
                (0xfffffffffffffffbe4b8de5ffffffffffffffffbe87b6ad5ffffffffffff * 2 ^ 240 +
                  0xfffbeb4c9342fffffffffffffffbed2d257dfffffffffffffffbee1d448b)))) *
          2 ^ 2400 +
        (((0xfffffffffffffffbee1d448bfffffffffffffffbed2d257dffffffffffff * 2 ^ 240 +
                  0xfffbeb4c9342fffffffffffffffbe87b6ad5fffffffffffffffbe4b8de5f) *
                2 ^ 720 +
              (0xfffffffffffffffbe00491cefffffffffffffffbda5cbb9dffffffffffff * 2 ^ 480 +
                (0xfffbd3c03f9efffffffffffffffbcc2d732dfffffffffffffffbc3a296ed * 2 ^ 240 +
                  0xfffffffffffffffbba1df6c1fffffffffffffffbaf9db9b6ffffffffffff))) *
            2 ^ 1200 +
          ((0xfffba41ea3edfffffffffffffffb979f0298fffffffffffffffb8a1b0ac2 * 2 ^ 240 +
                0xfffffffffffffffb7b8fb151fffffffffffffffb6bfa1173ffffffffffff) *
              2 ^ 720 +
            (0xfffb5b564355fffffffffffffffb49a07e64fffffffffffffffb36d51128 * 2 ^ 480 +
              (0xfffffffffffffffb22ef7e0ffffffffffffffffb0deae6acffffffffffff * 2 ^ 240 +
                0xfffaf7c29e4cfffffffffffffffae07135e1fffffffffffffffac7f19434))))) *
      2 ^ 4800 +
    ((((0xfffffffffffffffaae3e1044fffffffffffffffa93511678ffffffffffff * 2 ^ 240 +
                  0xfffa77247021fffffffffffffffa59b0e19bfffffffffffffffa3af04788) *
                2 ^ 720 +
              (0xfffffffffffffffa1adb5afafffffffffffffff9f96a29beffffffffffff * 2 ^ 480 +
                (0xfff9d695e545fffffffffffffff9b2561808fffffffffffffff98ca2acf2 * 2 ^ 240 +
                  0xfffffffffffffff96572cbfdfffffffffffffff93cbda359ffffffffffff))) *
            2 ^ 1200 +
          ((0xfff9127904dafffffffffffffff8e69bd17bfffffffffffffff8b91bd2f0 * 2 ^ 240 +
                0xfffffffffffffff889ee6d8afffffffffffffff859096625ffffffffffff) *
              2 ^ 720 +
            (0xfff82660efc7fffffffffffffff7f1e96e2cfffffffffffffff7bb96c072 * 2 ^ 480 +
              (0xfffffffffffffff7835c2346fffffffffffffff7492ce2a5ffffffffffff * 2 ^ 240 +
                0xfff70cfbcd8cfffffffffffffff6cebaa5d4fffffffffffffff68e5bb4c9)))) *
        2 ^ 2400 +
      (((0xfffffffffffffff64bcf7d61fffffffffffffff607071a40ffffffffffff * 2 ^ 240 +
                0xfff5bff224abfffffffffffffff576807340fffffffffffffff52aa0ea68) *
              2 ^ 720 +
            (0xfffffffffffffff4dc430621fffffffffffffff48b53ac48ffffffffffff * 2 ^ 480 +
              (0xfff437c0f1f8fffffffffffffff3e1773e8dfffffffffffffff38862611a * 2 ^ 240 +
                0xfffffffffffffff32c6e0373fffffffffffffff2cd851428ffffffffffff))) *
          2 ^ 1200 +
        ((0xfff26b91b406fffffffffffffff2067d27cbfffffffffffffff19e30e531 * 2 ^ 240 +
              0xfffffffffffffff1329407e0fffffffffffffff0c38e050dffffffffffff) *
            2 ^ 720 +
          (0xfff051051436ffffffffffffffefdadefceaffffffffffffffef610060c1 * 2 ^ 480 +
            (0xffffffffffffffeee34d8e65ffffffffffffffee61a998a4ffffffffffff * 2 ^ 240 +
              0xffeddbf67948ffffffffffffffed5214fd5dffffffffffffffecc3e5c64d))))))

/-- Magnitude block 2 of the packed heights for mid row 70,
starting at bit 19200 of the signed polynomial's absolute value. -/
private def midRow70Part2 : ℤ :=
  (((((0xffffffffffffffbdbd5f2cd5ffffffffffffffbd3a521b27ffffffffffff * 2 ^ 240 +
                    0xffbce86e4e52ffffffffffffffbcc902468bffffffffffffffbcdcd67493) *
                  2 ^ 720 +
                (0xffffffffffffffbd24d3e663ffffffffffffffbda1672a4bffffffffffff * 2 ^ 480 +
                  (0xffbe5285a055ffffffffffffffbf37407f71ffffffffffffffc04d30e02c * 2 ^ 240 +
                    0xffffffffffffffc1900d7ac6ffffffffffffffc2f990ed60ffffffffffff))) *
              2 ^ 1200 +
            ((0xffc481c37fa3ffffffffffffffc61f95f598ffffffffffffffc7c9622cd5 * 2 ^ 240 +
                  0xffffffffffffffc975b79f46ffffffffffffffcb1c657579ffffffffffff) *
                2 ^ 720 +
              (0xffccb7629c31ffffffffffffffce433b1660ffffffffffffffcfbee20444 * 2 ^ 480 +
                (0xffffffffffffffd12b2ddeabffffffffffffffd28a22b714ffffffffffff * 2 ^ 240 +
                  0xffd3ddf645a8ffffffffffffffd5284eb4d1ffffffffffffffd66a036335)))) *
          2 ^ 2400 +
        (((0xffffffffffffffd7a3346815ffffffffffffffd8d393ab6effffffffffff * 2 ^ 240 +
                  0xffd9fad1273cffffffffffffffdb18e30410ffffffffffffffdc2e11c2fd) *
                2 ^ 720 +
              (0xffffffffffffffdd3ada86a9ffffffffffffffde3fb87289ffffffffffff * 2 ^ 480 +
                (0xffdf3d0393d3ffffffffffffffe032ebfb14ffffffffffffffe1218eafff * 2 ^ 240 +
                  0xffffffffffffffe209124611ffffffffffffffe2e9b007daffffffffffff))) *
            2 ^ 1200 +
          ((0xffe3c398679effffffffffffffe4971ea236ffffffffffffffe5642edcb9 * 2 ^ 240 +
                0xffffffffffffffe62b191d76ffffffffffffffe6ec0ffe78ffffffffffff) *
              2 ^ 720 +
            (0xffe7a73f63f5ffffffffffffffe85cd2aed9ffffffffffffffe90cf38e3c * 2 ^ 480 +
              (0xffffffffffffffe9b7ca39a0ffffffffffffffea5d7f109bffffffffffff * 2 ^ 240 +
                0xffeafe37c438ffffffffffffffeb9a1919a6ffffffffffffffec3147d3bc))))) *
      2 ^ 4800 +
    ((((0xffffffffffffffecc3e5c64dffffffffffffffed5214fd5dffffffffffff * 2 ^ 240 +
                  0xffeddbf67948ffffffffffffffee61a998a4ffffffffffffffeee34d8e65) *
                2 ^ 720 +
              (0xffffffffffffffef610060c1ffffffffffffffefdadefceaffffffffffff * 2 ^ 480 +
                (0xfff051051436fffffffffffffff0c38e050dfffffffffffffff1329407e0 * 2 ^ 240 +
                  0xfffffffffffffff19e30e531fffffffffffffff2067d27cbffffffffffff))) *
            2 ^ 1200 +
          ((0xfff26b91b406fffffffffffffff2cd851428fffffffffffffff32c6e0373 * 2 ^ 240 +
                0xfffffffffffffff38862611afffffffffffffff3e1773e8dffffffffffff) *
              2 ^ 720 +
            (0xfff437c0f1f8fffffffffffffff48b53ac48fffffffffffffff4dc430621 * 2 ^ 480 +
              (0xfffffffffffffff52aa0ea68fffffffffffffff576807340ffffffffffff * 2 ^ 240 +
                0xfff5bff224abfffffffffffffff607071a40fffffffffffffff64bcf7d61)))) *
        2 ^ 2400 +
      (((0xfffffffffffffff68e5bb4c9fffffffffffffff6cebaa5d4ffffffffffff * 2 ^ 240 +
                0xfff70cfbcd8cfffffffffffffff7492ce2a5fffffffffffffff7835c2346) *
              2 ^ 720 +
            (0xfffffffffffffff7bb96c072fffffffffffffff7f1e96e2cffffffffffff * 2 ^ 480 +
              (0xfff82660efc7fffffffffffffff859096625fffffffffffffff889ee6d8a * 2 ^ 240 +
                0xfffffffffffffff8b91bd2f0fffffffffffffff8e69bd17bffffffffffff))) *
          2 ^ 1200 +
        ((0xfff9127904dafffffffffffffff93cbda359fffffffffffffff96572cbfd * 2 ^ 240 +
              0xfffffffffffffff98ca2acf2fffffffffffffff9b2561808ffffffffffff) *
            2 ^ 720 +
          (0xfff9d695e545fffffffffffffff9f96a29befffffffffffffffa1adb5afa * 2 ^ 480 +
            (0xfffffffffffffffa3af04788fffffffffffffffa59b0e19bffffffffffff * 2 ^ 240 +
              0xfffa77247021fffffffffffffffa93511678fffffffffffffffaae3e1044))))))

/-- Magnitude block 3 of the packed heights for mid row 70,
starting at bit 28800 of the signed polynomial's absolute value. -/
private def midRow70Part3 : ℤ :=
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
    ((((0x0000000000000000000d3846ffffffffffffffffffeb80a2ffffffffffff * 2 ^ 240 +
                  0xffffff1b138bffffffffffffffffffd73e8b000000000000000000e0cb3f) *
                2 ^ 720 +
              (0x000000000000000000edcd8effffffffffffffffff5d8bc1ffffffffffff * 2 ^ 480 +
                (0xfffffd256676fffffffffffffffffc470a11fffffffffffffffffe04ace2 * 2 ^ 240 +
                  0x000000000000000002040ed200000000000000000486b46b000000000000))) *
            2 ^ 1200 +
          ((0x000000a873b0fffffffffffffffff45c9398ffffffffffffffffe33db51a * 2 ^ 240 +
                0xffffffffffffffffd7db4bbfffffffffffffffffdf88cf37000000000000) *
              2 ^ 720 +
            (0x000003c7a6e800000000000000004305556200000000000000008c82c94a * 2 ^ 480 +
              (0x0000000000000000c1027bcf0000000000000000b95495c5000000000000 * 2 ^ 240 +
                0x00004d8b0a03ffffffffffffffff5c42279efffffffffffffffdd237fc91)))) *
        2 ^ 2400 +
      (((0xfffffffffffffffbae4391bcfffffffffffffff8ff411d7bffffffffffff * 2 ^ 240 +
                0xfff5deb59779fffffffffffffff26d12d3c3ffffffffffffffeecef7b5e9) *
              2 ^ 720 +
            (0xffffffffffffffeb2650a7b4ffffffffffffffe78cca98b9ffffffffffff * 2 ^ 480 +
              (0xffe4120df754ffffffffffffffe0bd55623bffffffffffffffdd8f342232 * 2 ^ 240 +
                0xffffffffffffffda83c5b2c9ffffffffffffffd795437737ffffffffffff))) *
          2 ^ 1200 +
        ((0xffd4c13d9bdbffffffffffffffd209781433ffffffffffffffcf7164f3c0 * 2 ^ 240 +
              0xffffffffffffffccfd191b83ffffffffffffffcab00944e6ffffffffffff) *
            2 ^ 720 +
          (0xffc88c7ba7faffffffffffffffc693ad1c09ffffffffffffffc4c63f418a * 2 ^ 480 +
            (0xffffffffffffffc32519c394ffffffffffffffc1b181f187ffffffffffff * 2 ^ 240 +
              0xffc06c51b90effffffffffffffbf56ace7a0ffffffffffffffbe71943579))))))

/-- The 350 mirrored heights of mid row 70 evaluated at 2^96.
Each entry combines 6 consecutive original heights. -/
private def midRow70Packed : ℤ :=
  -(midRow70Part0 * 2 ^ 0 + midRow70Part1 * 2 ^ 9600 + midRow70Part2 * 2 ^ 19200 +
      midRow70Part3 * 2 ^ 28800)

/-- Row 70 of the mid comparisons, with stride 6, energy, drop bound
and the outward integer bound on the scaled gamma correction. -/
def midRow70 : ShortRow :=
  ⟨350, 6, midRow70Packed, 288685406580, 35986244611002848272822800, 109879547966151180338775, 1,
    -140255862350920068105346503⟩

-- The finite sums and symmetry check visit up to 2100 entries.
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
-- Decode signed digits and check the grouped gamma contribution in the kernel.
/-- The energy, normalized knots and gamma estimate of mid row 70 follow
from checking the packed square, the height bound and the signed products. -/
theorem mid_row_70_valid : midRow70.Valid := by exact ShortRow.valid_of_check (by decide +kernel)

/-- Magnitude block 0 of the packed heights for mid row 71,
starting at bit 0 of the signed polynomial's absolute value. -/
private def midRow71Part0 : ℤ :=
  (((((0xffffffffffffffecadbbd529ffffffffffffffec1a43d8ffffffffffffff * 2 ^ 240 +
                    0xffeb82360da3ffffffffffffffeae56f36f7ffffffffffffffea43cb07cc) *
                  2 ^ 720 +
                (0xffffffffffffffe99d24a9afffffffffffffffe8f15617daffffffffffff * 2 ^ 480 +
                  (0xffe8403820c4ffffffffffffffe789a1a3c1ffffffffffffffe6cd67afde * 2 ^ 240 +
                    0xffffffffffffffe60b5f3583ffffffffffffffe5435b7dbcffffffffffff))) *
              2 ^ 1200 +
            ((0xffe4752e63b4ffffffffffffffe3a0a0cde4ffffffffffffffe2c574533f * 2 ^ 240 +
                  0xffffffffffffffe1e39cdcc0ffffffffffffffe0fad7272affffffffffff) *
                2 ^ 720 +
              (0xffe00aec7468ffffffffffffffdf13b419a3ffffffffffffffde15095c24 * 2 ^ 480 +
                (0xffffffffffffffdd0eb5e8deffffffffffffffdc0062f8feffffffffffff * 2 ^ 240 +
                  0xffdae9a1930bffffffffffffffd9ca06c25bffffffffffffffd8a14cb349)))) *
          2 ^ 2400 +
        (((0xffffffffffffffd76f6f5a08ffffffffffffffd634ae5979ffffffffffff * 2 ^ 240 +
                  0xffd4f14f1e26ffffffffffffffd3a52eb9fdffffffffffffffd24f6c9c61) *
                2 ^ 720 +
              (0xffffffffffffffd0ee5aa4beffffffffffffffcf7fcd3f67ffffffffffff * 2 ^ 480 +
                (0xffce01ce7505ffffffffffffffcc739a7d98ffffffffffffffcad6868278 * 2 ^ 240 +
                  0xffffffffffffffc92e6a5e9effffffffffffffc781a1cf54ffffffffffff))) *
            2 ^ 1200 +
          ((0xffc5d89aee78ffffffffffffffc43cf890c0ffffffffffffffc2b87e5772 * 2 ^ 240 +
                0xffffffffffffffc1544be031ffffffffffffffc0182f6dfdffffffffffff) *
              2 ^ 720 +
            (0xffbf0a22ea79ffffffffffffffbe2e1028f8ffffffffffffffbd85ff55c1 * 2 ^ 480 +
              (0xffffffffffffffbd129912a7ffffffffffffffbcd3b256f2ffffffffffff * 2 ^ 240 +
                0xffbcc8770afdffffffffffffffbcefcf2923ffffffffffffffbd4926d697))))) *
      2 ^ 4800 +
    ((((0xffffffffffffffbdd43f761cffffffffffffffbe9082285bffffffffffff * 2 ^ 240 +
                  0xffbf7ddb05f0ffffffffffffffc09bd306e2ffffffffffffffc1e979de8d) *
                2 ^ 720 +
              (0xffffffffffffffc36567ac5effffffffffffffc50e691d5affffffffffff * 2 ^ 480 +
                (0xffc6e3a83b2bffffffffffffffc8e420377dffffffffffffffcb0eecabab * 2 ^ 240 +
                  0xffffffffffffffcd62b7afd1ffffffffffffffcfdd47af60ffffffffffff))) *
            2 ^ 1200 +
          ((0xffd27b35c7cdffffffffffffffd53885349cffffffffffffffd811f6824c * 2 ^ 240 +
                0xffffffffffffffdb0666a652ffffffffffffffde184ce29dffffffffffff) *
              2 ^ 720 +
            (0xffe14ca7a273ffffffffffffffe4a7420dddffffffffffffffe826eb2c6a * 2 ^ 480 +
              (0xffffffffffffffebc3fa925effffffffffffffef6d32257dffffffffffff * 2 ^ 240 +
                0xfff3072e9d8efffffffffffffff66ef5219cfffffffffffffff97fd48450)))) *
        2 ^ 2400 +
      (((0xfffffffffffffffc194be5ccfffffffffffffffe2339accfffffffffffff * 2 ^ 240 +
                0xffff91d45eb9000000000000000069ddfa040000000000000000c150ca37) *
              2 ^ 720 +
            (0x0000000000000000bb13ccf500000000000000007fb55651000000000000 * 2 ^ 480 +
              (0x000035b389e1fffffffffffffffffa236d15ffffffffffffffffdba6638d * 2 ^ 240 +
                0xffffffffffffffffd8bfacb5ffffffffffffffffe61f0513ffffffffffff))) *
          2 ^ 1200 +
        ((0xfffff6f60c480000000000000000023ee8a4000000000000000004a12e90 * 2 ^ 240 +
              0x000000000000000000f809e3fffffffffffffffffd04a71affffffffffff) *
            2 ^ 720 +
          (0xfffffc071519fffffffffffffffffdba248cffffffffffffffffffff5a65 * 2 ^ 480 +
            (0x00000000000000000127b28e000000000000000000b2c482ffffffffffff * 2 ^ 240 +
              0xffffff668d02ffffffffffffffffff380c4e000000000000000000180ae2))))))

/-- Magnitude block 1 of the packed heights for mid row 71,
starting at bit 9600 of the signed polynomial's absolute value. -/
private def midRow71Part1 : ℤ :=
  (((((0xfffffffffffffffae8bf1addfffffffffffffffb00a3ed4fffffffffffff * 2 ^ 240 +
                    0xfffb17626a93fffffffffffffffb2cffebf0fffffffffffffffb418113d3) *
                  2 ^ 720 +
                (0xfffffffffffffffb54ea2f22fffffffffffffffb673ff03fffffffffffff * 2 ^ 480 +
                  (0xfffb78865901fffffffffffffffb88c0f3a3fffffffffffffffb97f3c387 * 2 ^ 240 +
                    0xfffffffffffffffba6237362fffffffffffffffbb3534c97ffffffffffff))) *
              2 ^ 1200 +
            ((0xfffbbf858160fffffffffffffffbcabc8416fffffffffffffffbd4faab24 * 2 ^ 240 +
                  0xfffffffffffffffbde42f137fffffffffffffffbe6979a31ffffffffffff) *
                2 ^ 720 +
              (0xfffbedfa6a88fffffffffffffffbf46d691ffffffffffffffffbf9f2617e * 2 ^ 480 +
                (0xfffffffffffffffbfe8a264afffffffffffffffc023542bbffffffffffff * 2 ^ 240 +
                  0xfffc04f41784fffffffffffffffc06c80a5cfffffffffffffffc07b1e1ae)))) *
          2 ^ 2400 +
        (((0xfffffffffffffffc07b1e1aefffffffffffffffc06c80a5cffffffffffff * 2 ^ 240 +
                  0xfffc04f41784fffffffffffffffc023542bbfffffffffffffffbfe8a264a) *
                2 ^ 720 +
              (0xfffffffffffffffbf9f2617efffffffffffffffbf46d691fffffffffffff * 2 ^ 480 +
                (0xfffbedfa6a88fffffffffffffffbe6979a31fffffffffffffffbde42f137 * 2 ^ 240 +
                  0xfffffffffffffffbd4faab24fffffffffffffffbcabc8416ffffffffffff))) *
            2 ^ 1200 +
          ((0xfffbbf858160fffffffffffffffbb3534c97fffffffffffffffba6237362 * 2 ^ 240 +
                0xfffffffffffffffb97f3c387fffffffffffffffb88c0f3a3ffffffffffff) *
              2 ^ 720 +
            (0xfffb78865901fffffffffffffffb673ff03ffffffffffffffffb54ea2f22 * 2 ^ 480 +
              (0xfffffffffffffffb418113d3fffffffffffffffb2cffebf0ffffffffffff * 2 ^ 240 +
                0xfffb17626a93fffffffffffffffb00a3ed4ffffffffffffffffae8bf1add))))) *
      2 ^ 4800 +
    ((((0xfffffffffffffffacfadab95fffffffffffffffab569a162ffffffffffff * 2 ^ 240 +
                  0xfffa99ed38b3fffffffffffffffa7d3228affffffffffffffffa5f3245f1) *
                2 ^ 720 +
              (0xfffffffffffffffa3fe6d26bfffffffffffffffa1f488cbbffffffffffff * 2 ^ 480 +
                (0xfff9fd4fdb50fffffffffffffff9d9f41cf7fffffffffffffff9b52cdbd9 * 2 ^ 240 +
                  0xfffffffffffffff98ef23feafffffffffffffff9673c400effffffffffff))) *
            2 ^ 1200 +
          ((0xfff93e0185affffffffffffffff913383517fffffffffffffff8e6d6746b * 2 ^ 240 +
                0xfffffffffffffff8b8d222bdfffffffffffffff889204d15ffffffffffff) *
              2 ^ 720 +
            (0xfff857b56e86fffffffffffffff8248672d5fffffffffffffff7ef88ba07 * 2 ^ 480 +
              (0xfffffffffffffff7b8aff400fffffffffffffff77fef1bd2ffffffffffff * 2 ^ 240 +
                0xfff7453898f1fffffffffffffff7087e9a5ffffffffffffffff6c9b3934d)))) *
        2 ^ 2400 +
      (((0xfffffffffffffff688c8da37fffffffffffffff645afe853ffffffffffff * 2 ^ 240 +
                0xfff6005990abfffffffffffffff5b8b5f61dfffffffffffffff56eb426a2) *
              2 ^ 720 +
            (0xfffffffffffffff5224299bbfffffffffffffff4d34f84eaffffffffffff * 2 ^ 480 +
              (0xfff481c94a89fffffffffffffff42d9d16bbfffffffffffffff3d6b78b29 * 2 ^ 240 +
                0xfffffffffffffff37d0529d8fffffffffffffff320718874ffffffffffff))) *
          2 ^ 1200 +
        ((0xfff2c0e6515afffffffffffffff25e4ccde9fffffffffffffff1f88ecc0f * 2 ^ 240 +
              0xfffffffffffffff18f9561d2fffffffffffffff12348d0f4ffffffffffff) *
            2 ^ 720 +
          (0xfff0b38fb4a8fffffffffffffff040505664ffffffffffffffefc9701507 * 2 ^ 480 +
            (0xffffffffffffffef4ed37e97ffffffffffffffeed05dcafeffffffffffff * 2 ^ 240 +
              0xffee4df1b49affffffffffffffedc771ce64ffffffffffffffed3cbfe8e1))))))

/-- Magnitude block 2 of the packed heights for mid row 71,
starting at bit 19200 of the signed polynomial's absolute value. -/
private def midRow71Part2 : ℤ :=
  (((((0xffffffffffffffbd4926d697ffffffffffffffbcefcf2923ffffffffffff * 2 ^ 240 +
                    0xffbcc8770afdffffffffffffffbcd3b256f2ffffffffffffffbd129912a7) *
                  2 ^ 720 +
                (0xffffffffffffffbd85ff55c1ffffffffffffffbe2e1028f8ffffffffffff * 2 ^ 480 +
                  (0xffbf0a22ea79ffffffffffffffc0182f6dfdffffffffffffffc1544be031 * 2 ^ 240 +
                    0xffffffffffffffc2b87e5772ffffffffffffffc43cf890c0ffffffffffff))) *
              2 ^ 1200 +
            ((0xffc5d89aee78ffffffffffffffc781a1cf54ffffffffffffffc92e6a5e9e * 2 ^ 240 +
                  0xffffffffffffffcad6868278ffffffffffffffcc739a7d98ffffffffffff) *
                2 ^ 720 +
              (0xffce01ce7505ffffffffffffffcf7fcd3f67ffffffffffffffd0ee5aa4be * 2 ^ 480 +
                (0xffffffffffffffd24f6c9c61ffffffffffffffd3a52eb9fdffffffffffff * 2 ^ 240 +
                  0xffd4f14f1e26ffffffffffffffd634ae5979ffffffffffffffd76f6f5a08)))) *
          2 ^ 2400 +
        (((0xffffffffffffffd8a14cb349ffffffffffffffd9ca06c25bffffffffffff * 2 ^ 240 +
                  0xffdae9a1930bffffffffffffffdc0062f8feffffffffffffffdd0eb5e8de) *
                2 ^ 720 +
              (0xffffffffffffffde15095c24ffffffffffffffdf13b419a3ffffffffffff * 2 ^ 480 +
                (0xffe00aec7468ffffffffffffffe0fad7272affffffffffffffe1e39cdcc0 * 2 ^ 240 +
                  0xffffffffffffffe2c574533fffffffffffffffe3a0a0cde4ffffffffffff))) *
            2 ^ 1200 +
          ((0xffe4752e63b4ffffffffffffffe5435b7dbcffffffffffffffe60b5f3583 * 2 ^ 240 +
                0xffffffffffffffe6cd67afdeffffffffffffffe789a1a3c1ffffffffffff) *
              2 ^ 720 +
            (0xffe8403820c4ffffffffffffffe8f15617daffffffffffffffe99d24a9af * 2 ^ 480 +
              (0xffffffffffffffea43cb07ccffffffffffffffeae56f36f7ffffffffffff * 2 ^ 240 +
                0xffeb82360da3ffffffffffffffec1a43d8ffffffffffffffffecadbbd529))))) *
      2 ^ 4800 +
    ((((0xffffffffffffffed3cbfe8e1ffffffffffffffedc771ce64ffffffffffff * 2 ^ 240 +
                  0xffee4df1b49affffffffffffffeed05dcafeffffffffffffffef4ed37e97) *
                2 ^ 720 +
              (0xffffffffffffffefc9701507fffffffffffffff040505664ffffffffffff * 2 ^ 480 +
                (0xfff0b38fb4a8fffffffffffffff12348d0f4fffffffffffffff18f9561d2 * 2 ^ 240 +
                  0xfffffffffffffff1f88ecc0ffffffffffffffff25e4ccde9ffffffffffff))) *
            2 ^ 1200 +
          ((0xfff2c0e6515afffffffffffffff320718874fffffffffffffff37d0529d8 * 2 ^ 240 +
                0xfffffffffffffff3d6b78b29fffffffffffffff42d9d16bbffffffffffff) *
              2 ^ 720 +
            (0xfff481c94a89fffffffffffffff4d34f84eafffffffffffffff5224299bb * 2 ^ 480 +
              (0xfffffffffffffff56eb426a2fffffffffffffff5b8b5f61dffffffffffff * 2 ^ 240 +
                0xfff6005990abfffffffffffffff645afe853fffffffffffffff688c8da37)))) *
        2 ^ 2400 +
      (((0xfffffffffffffff6c9b3934dfffffffffffffff7087e9a5fffffffffffff * 2 ^ 240 +
                0xfff7453898f1fffffffffffffff77fef1bd2fffffffffffffff7b8aff400) *
              2 ^ 720 +
            (0xfffffffffffffff7ef88ba07fffffffffffffff8248672d5ffffffffffff * 2 ^ 480 +
              (0xfff857b56e86fffffffffffffff889204d15fffffffffffffff8b8d222bd * 2 ^ 240 +
                0xfffffffffffffff8e6d6746bfffffffffffffff913383517ffffffffffff))) *
          2 ^ 1200 +
        ((0xfff93e0185affffffffffffffff9673c400efffffffffffffff98ef23fea * 2 ^ 240 +
              0xfffffffffffffff9b52cdbd9fffffffffffffff9d9f41cf7ffffffffffff) *
            2 ^ 720 +
          (0xfff9fd4fdb50fffffffffffffffa1f488cbbfffffffffffffffa3fe6d26b * 2 ^ 480 +
            (0xfffffffffffffffa5f3245f1fffffffffffffffa7d3228afffffffffffff * 2 ^ 240 +
              0xfffa99ed38b3fffffffffffffffab569a162fffffffffffffffacfadab95))))))

/-- Magnitude block 3 of the packed heights for mid row 71,
starting at bit 28800 of the signed polynomial's absolute value. -/
private def midRow71Part3 : ℤ :=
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
    ((((0x000000000000000000180ae1ffffffffffffffffff380c4dffffffffffff * 2 ^ 240 +
                  0xffffff668d03000000000000000000b2c48300000000000000000127b28d) *
                2 ^ 720 +
              (0xffffffffffffffffffff5a64fffffffffffffffffdba248cffffffffffff * 2 ^ 480 +
                (0xfffffc071519fffffffffffffffffd04a71b000000000000000000f809e4 * 2 ^ 240 +
                  0x000000000000000004a12e900000000000000000023ee8a3ffffffffffff))) *
            2 ^ 1200 +
          ((0xfffff6f60c47ffffffffffffffffe61f0513ffffffffffffffffd8bfacb5 * 2 ^ 240 +
                0xffffffffffffffffdba6638dfffffffffffffffffa236d16000000000000) *
              2 ^ 720 +
            (0x000035b389e200000000000000007fb556510000000000000000bb13ccf5 * 2 ^ 480 +
              (0x0000000000000000c150ca37000000000000000069ddfa03ffffffffffff * 2 ^ 240 +
                0xffff91d45eb8fffffffffffffffe2339accffffffffffffffffc194be5cc)))) *
        2 ^ 2400 +
      (((0xfffffffffffffff97fd48450fffffffffffffff66ef5219cffffffffffff * 2 ^ 240 +
                0xfff3072e9d8effffffffffffffef6d32257dffffffffffffffebc3fa925e) *
              2 ^ 720 +
            (0xffffffffffffffe826eb2c6affffffffffffffe4a7420dddffffffffffff * 2 ^ 480 +
              (0xffe14ca7a273ffffffffffffffde184ce29dffffffffffffffdb0666a652 * 2 ^ 240 +
                0xffffffffffffffd811f6824cffffffffffffffd53885349cffffffffffff))) *
          2 ^ 1200 +
        ((0xffd27b35c7cdffffffffffffffcfdd47af60ffffffffffffffcd62b7afd1 * 2 ^ 240 +
              0xffffffffffffffcb0eecababffffffffffffffc8e420377dffffffffffff) *
            2 ^ 720 +
          (0xffc6e3a83b2bffffffffffffffc50e691d5affffffffffffffc36567ac5e * 2 ^ 480 +
            (0xffffffffffffffc1e979de8dffffffffffffffc09bd306e2ffffffffffff * 2 ^ 240 +
              0xffbf7ddb05f0ffffffffffffffbe9082285bffffffffffffffbdd43f761c))))))

/-- The 350 mirrored heights of mid row 71 evaluated at 2^96.
Each entry combines 6 consecutive original heights. -/
private def midRow71Packed : ℤ :=
  -(midRow71Part0 * 2 ^ 0 + midRow71Part1 * 2 ^ 9600 + midRow71Part2 * 2 ^ 19200 +
      midRow71Part3 * 2 ^ 28800)

/-- Row 71 of the mid comparisons, with stride 6, energy, drop bound
and the outward integer bound on the scaled gamma correction. -/
def midRow71 : ShortRow :=
  ⟨350, 6, midRow71Packed, 288694531330, 35986311587983910882182800, 109947676818639894516875, 1,
    -140194622017914718088516649⟩

-- The finite sums and symmetry check visit up to 2100 entries.
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
-- Decode signed digits and check the grouped gamma contribution in the kernel.
/-- The energy, normalized knots and gamma estimate of mid row 71 follow
from checking the packed square, the height bound and the signed products. -/
theorem mid_row_71_valid : midRow71.Valid := by exact ShortRow.valid_of_check (by decide +kernel)

/-- Magnitude block 0 of the packed heights for mid row 72,
starting at bit 0 of the signed polynomial's absolute value. -/
private def midRow72Part0 : ℤ :=
  (((((0x0000000000000012d8b82ab90000000000000013688f8349000000000000 * 2 ^ 240 +
                    0x0013fce07026000000000000001495cd1b7c00000000000000153378f927) *
                  2 ^ 720 +
                (0x0000000000000015d607b60100000000000000167d9daa4c000000000000 * 2 ^ 480 +
                  (0x00172a6123800000000000000017dc7a8381000000000000001894139366 * 2 ^ 240 +
                    0x0000000000000019515716ff000000000000001a14713102000000000000))) *
              2 ^ 1200 +
            ((0x001add8e2f8b000000000000001bacdb548a000000000000001c828811db * 2 ^ 240 +
                  0x000000000000001d5ec22bc3000000000000001e41c75948000000000000) *
                2 ^ 720 +
              (0x001f2bcc24e700000000000000201d24dfeb000000000000002115cfbb3e * 2 ^ 480 +
                (0x000000000000002215e3860400000000000000231d9d1fee000000000000 * 2 ^ 240 +
                  0x00242d587a2700000000000000254586d8400000000000000026669a3161)))) *
          2 ^ 2400 +
        (((0x000000000000002790e189af0000000000000028c45bb07f000000000000 * 2 ^ 240 +
                  0x002a00bbca13000000000000002b45bb2fd1000000000000002c93852fc7) *
                2 ^ 720 +
              (0x000000000000002deb0aaae6000000000000002f4e0f99ca000000000000 * 2 ^ 480 +
                (0x0030bed795d000000000000000323f57cca10000000000000033d01bc23c * 2 ^ 240 +
                  0x00000000000000356f7ab5f80000000000000037193a991d000000000000))) *
            2 ^ 1200 +
          ((0x0038c68d0ee7000000000000003a6e9a5549000000000000003c0795c7c3 * 2 ^ 240 +
                0x000000000000003d87bb9edb000000000000003ee609865f000000000000) *
              2 ^ 720 +
            (0x00401aee51ab000000000000004120d89ac10000000000000041f44e954a * 2 ^ 480 +
              (0x0000000000000042939ad4290000000000000042fe408945000000000000 * 2 ^ 240 +
                0x0043349870750000000000000043379fdf6a0000000000000043083cfd20))))) *
      2 ^ 4800 +
    ((((0x0000000000000042a6eacbc9000000000000004213fe4eda000000000000 * 2 ^ 240 +
                  0x00414f8bc438000000000000004059db014d000000000000003f33240cc1) *
                2 ^ 720 +
              (0x000000000000003ddcea4a60000000000000003c58abd233000000000000 * 2 ^ 480 +
                (0x003aa791a8ed0000000000000038cabecf0a0000000000000036c314ec87 * 2 ^ 240 +
                  0x000000000000003491c6025d0000000000000032377be15c000000000000))) *
            2 ^ 1200 +
          ((0x002fb66b932f000000000000002d124370c6000000000000002a4f262cc0 * 2 ^ 240 +
                0x000000000000002770247853000000000000002476234c14000000000000) *
              2 ^ 720 +
            (0x00215ea05085000000000000001e24dfa349000000000000001ac4292ec4 * 2 ^ 480 +
              (0x00000000000000173db3cdb100000000000000139c16fcba000000000000 * 2 ^ 240 +
                0x000ff2386d3a000000000000000c5cfabe9700000000000000090088466e)))) *
        2 ^ 2400 +
      (((0x000000000000000601bee112000000000000000380281e6d000000000000 * 2 ^ 240 +
                0x0001916f67c800000000000000003e36eb94ffffffffffffffff7e9acb75) *
              2 ^ 720 +
            (0xffffffffffffffff3a00ba2effffffffffffffff4c5276ccffffffffffff * 2 ^ 480 +
              (0xffff8d2cd426ffffffffffffffffd6fd7de500000000000000000de1682b * 2 ^ 240 +
                0x000000000000000026b8a9cc000000000000000025c77a48000000000000))) *
          2 ^ 1200 +
        ((0x000016d566990000000000000000067129b3fffffffffffffffffd2acea4 * 2 ^ 240 +
              0xfffffffffffffffffcd9c78a000000000000000000a4d571000000000000) *
            2 ^ 720 +
          (0x00000342ee1200000000000000000322293e00000000000000000155855f * 2 ^ 480 +
            (0xffffffffffffffffffaaf28affffffffffffffffff3e102b000000000000 * 2 ^ 240 +
              0x000000011c9c00000000000000000096540b0000000000000000004be858))))))

/-- Magnitude block 1 of the packed heights for mid row 72,
starting at bit 9600 of the signed polynomial's absolute value. -/
private def midRow72Part1 : ℤ :=
  (((((0x0000000000000004f739cdfc0000000000000004dfebeb58000000000000 * 2 ^ 240 +
                    0x0004c9bcfcf00000000000000004b4a76d460000000000000004a0a6b30b) *
                  2 ^ 720 +
                (0x00000000000000048db6aed100000000000000047bd41555000000000000 * 2 ^ 480 +
                  (0x00046afb005e00000000000000045b271bfe00000000000000044c54224d * 2 ^ 240 +
                    0x00000000000000043e7dcb5b000000000000000431a0bc0e000000000000))) *
              2 ^ 1200 +
            ((0x000425ba9d4700000000000000041ac9a801000000000000000410cb9abc * 2 ^ 240 +
                  0x000000000000000407be66ed0000000000000003ff9f2da3000000000000) *
                2 ^ 720 +
              (0x0003f86b22530000000000000003f22021870000000000000003ecbd575a * 2 ^ 480 +
                (0x0000000000000003e841eca90000000000000003e4adcefa000000000000 * 2 ^ 240 +
                  0x0003e20080990000000000000003e038c9150000000000000003df5533c6)))) *
          2 ^ 2400 +
        (((0x0000000000000003df5533c60000000000000003e038c915000000000000 * 2 ^ 240 +
                  0x0003e20080990000000000000003e4adcefa0000000000000003e841eca9) *
                2 ^ 720 +
              (0x0000000000000003ecbd575a0000000000000003f2202187000000000000 * 2 ^ 480 +
                (0x0003f86b22530000000000000003ff9f2da3000000000000000407be66ed * 2 ^ 240 +
                  0x000000000000000410cb9abc00000000000000041ac9a801000000000000))) *
            2 ^ 1200 +
          ((0x000425ba9d47000000000000000431a0bc0e00000000000000043e7dcb5b * 2 ^ 240 +
                0x00000000000000044c54224d00000000000000045b271bfe000000000000) *
              2 ^ 720 +
            (0x00046afb005e00000000000000047bd4155500000000000000048db6aed1 * 2 ^ 480 +
              (0x0000000000000004a0a6b30b0000000000000004b4a76d46000000000000 * 2 ^ 240 +
                0x0004c9bcfcf00000000000000004dfebeb580000000000000004f739cdfc))))) *
      2 ^ 4800 +
    ((((0x00000000000000050fad0dea0000000000000005294bd5c9000000000000 * 2 ^ 240 +
                  0x0005441c04dc00000000000000056022ebb900000000000000057d66882a) *
                2 ^ 720 +
              (0x00000000000000059becdb280000000000000005bbbd1b25000000000000 * 2 ^ 480 +
                (0x0005dcdfc27b0000000000000005ff5cf7a10000000000000006233ce6e0 * 2 ^ 240 +
                  0x000000000000000648878e7d00000000000000066f44a762000000000000))) *
            2 ^ 1200 +
          ((0x0006977c21dd0000000000000006c1379e9e0000000000000006ec814997 * 2 ^ 240 +
                0x00000000000000071963b0df000000000000000747e9f81a000000000000) *
              2 ^ 720 +
            (0x0007781e9e2d0000000000000007aa0bf4bc0000000000000007ddbc7930 * 2 ^ 480 +
              (0x0000000000000008133c21c300000000000000084a976dda000000000000 * 2 ^ 240 +
                0x000883dbd6f30000000000000008bf178fc80000000000000008fc583f9a)))) *
        2 ^ 2400 +
      (((0x00000000000000093bab3b3e00000000000000097d1e93d1000000000000 * 2 ^ 240 +
                0x0009c0c09166000000000000000a06a10b93000000000000000a4ed0766a) *
              2 ^ 720 +
            (0x000000000000000a9960eb1a000000000000000ae663636b000000000000 * 2 ^ 480 +
              (0x000b35e99289000000000000000b88050b75000000000000000bdcc7dcd7 * 2 ^ 240 +
                0x000000000000000c344555f2000000000000000c8e922ee0000000000000))) *
          2 ^ 1200 +
        ((0x000cebc413fd000000000000000d4bf107a9000000000000000daf2f64b9 * 2 ^ 240 +
              0x000000000000000e159520c2000000000000000e7f3915bf000000000000) *
            2 ^ 720 +
          (0x000eec3329a3000000000000000f5c9cb41b000000000000000fd0904121 * 2 ^ 480 +
            (0x0000000000000010482986f70000000000000010c3844c51000000000000 * 2 ^ 240 +
              0x001142bc658f0000000000000011c5ee7cd600000000000000124d381fb7))))))

/-- Magnitude block 2 of the packed heights for mid row 72,
starting at bit 19200 of the signed polynomial's absolute value. -/
private def midRow72Part2 : ℤ :=
  (((((0x0000000000000043083cfd200000000000000043379fdf6a000000000000 * 2 ^ 240 +
                    0x0043349870750000000000000042fe4089450000000000000042939ad429) *
                  2 ^ 720 +
                (0x0000000000000041f44e954a000000000000004120d89ac1000000000000 * 2 ^ 480 +
                  (0x00401aee51ab000000000000003ee609865f000000000000003d87bb9edb * 2 ^ 240 +
                    0x000000000000003c0795c7c3000000000000003a6e9a5549000000000000))) *
              2 ^ 1200 +
            ((0x0038c68d0ee70000000000000037193a991d00000000000000356f7ab5f8 * 2 ^ 240 +
                  0x0000000000000033d01bc23c00000000000000323f57cca1000000000000) *
                2 ^ 720 +
              (0x0030bed795d0000000000000002f4e0f99ca000000000000002deb0aaae6 * 2 ^ 480 +
                (0x000000000000002c93852fc7000000000000002b45bb2fd1000000000000 * 2 ^ 240 +
                  0x002a00bbca130000000000000028c45bb07f000000000000002790e189af)))) *
          2 ^ 2400 +
        (((0x0000000000000026669a316100000000000000254586d840000000000000 * 2 ^ 240 +
                  0x00242d587a2700000000000000231d9d1fee000000000000002215e38604) *
                2 ^ 720 +
              (0x000000000000002115cfbb3e00000000000000201d24dfeb000000000000 * 2 ^ 480 +
                (0x001f2bcc24e7000000000000001e41c75948000000000000001d5ec22bc3 * 2 ^ 240 +
                  0x000000000000001c828811db000000000000001bacdb548a000000000000))) *
            2 ^ 1200 +
          ((0x001add8e2f8b000000000000001a147131020000000000000019515716ff * 2 ^ 240 +
                0x0000000000000018941393660000000000000017dc7a8381000000000000) *
              2 ^ 720 +
            (0x00172a61238000000000000000167d9daa4c0000000000000015d607b601 * 2 ^ 480 +
              (0x00000000000000153378f927000000000000001495cd1b7c000000000000 * 2 ^ 240 +
                0x0013fce070260000000000000013688f83490000000000000012d8b82ab9))))) *
      2 ^ 4800 +
    ((((0x00000000000000124d381fb70000000000000011c5ee7cd6000000000000 * 2 ^ 240 +
                  0x001142bc658f0000000000000010c3844c510000000000000010482986f7) *
                2 ^ 720 +
              (0x000000000000000fd0904121000000000000000f5c9cb41b000000000000 * 2 ^ 480 +
                (0x000eec3329a3000000000000000e7f3915bf000000000000000e159520c2 * 2 ^ 240 +
                  0x000000000000000daf2f64b9000000000000000d4bf107a9000000000000))) *
            2 ^ 1200 +
          ((0x000cebc413fd000000000000000c8e922ee0000000000000000c344555f2 * 2 ^ 240 +
                0x000000000000000bdcc7dcd7000000000000000b88050b75000000000000) *
              2 ^ 720 +
            (0x000b35e99289000000000000000ae663636b000000000000000a9960eb1a * 2 ^ 480 +
              (0x000000000000000a4ed0766a000000000000000a06a10b93000000000000 * 2 ^ 240 +
                0x0009c0c0916600000000000000097d1e93d100000000000000093bab3b3e)))) *
        2 ^ 2400 +
      (((0x0000000000000008fc583f9a0000000000000008bf178fc8000000000000 * 2 ^ 240 +
                0x000883dbd6f300000000000000084a976dda0000000000000008133c21c3) *
              2 ^ 720 +
            (0x0000000000000007ddbc79300000000000000007aa0bf4bc000000000000 * 2 ^ 480 +
              (0x0007781e9e2d000000000000000747e9f81a00000000000000071963b0df * 2 ^ 240 +
                0x0000000000000006ec8149970000000000000006c1379e9e000000000000))) *
          2 ^ 1200 +
        ((0x0006977c21dd00000000000000066f44a762000000000000000648878e7d * 2 ^ 240 +
              0x0000000000000006233ce6e00000000000000005ff5cf7a1000000000000) *
            2 ^ 720 +
          (0x0005dcdfc27b0000000000000005bbbd1b2500000000000000059becdb28 * 2 ^ 480 +
            (0x00000000000000057d66882a00000000000000056022ebb9000000000000 * 2 ^ 240 +
              0x0005441c04dc0000000000000005294bd5c900000000000000050fad0dea))))))

/-- Magnitude block 3 of the packed heights for mid row 72,
starting at bit 28800 of the signed polynomial's absolute value. -/
private def midRow72Part3 : ℤ :=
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
    ((((0x0000000000000000004be85800000000000000000096540b000000000000 * 2 ^ 240 +
                  0x000000011c9bffffffffffffffffff3e102affffffffffffffffffaaf28b) *
                2 ^ 720 +
              (0x00000000000000000155856000000000000000000322293e000000000000 * 2 ^ 480 +
                (0x00000342ee12000000000000000000a4d570fffffffffffffffffcd9c789 * 2 ^ 240 +
                  0xfffffffffffffffffd2acea50000000000000000067129b4000000000000))) *
            2 ^ 1200 +
          ((0x000016d56699000000000000000025c77a48000000000000000026b8a9cc * 2 ^ 240 +
                0x00000000000000000de1682affffffffffffffffd6fd7de4ffffffffffff) *
              2 ^ 720 +
            (0xffff8d2cd426ffffffffffffffff4c5276ccffffffffffffffff3a00ba2e * 2 ^ 480 +
              (0xffffffffffffffff7e9acb7600000000000000003e36eb95000000000000 * 2 ^ 240 +
                0x0001916f67c8000000000000000380281e6d000000000000000601bee112)))) *
        2 ^ 2400 +
      (((0x00000000000000090088466e000000000000000c5cfabe97000000000000 * 2 ^ 240 +
                0x000ff2386d3a00000000000000139c16fcba00000000000000173db3cdb1) *
              2 ^ 720 +
            (0x000000000000001ac4292ec4000000000000001e24dfa349000000000000 * 2 ^ 480 +
              (0x00215ea05085000000000000002476234c14000000000000002770247853 * 2 ^ 240 +
                0x000000000000002a4f262cc0000000000000002d124370c6000000000000))) *
          2 ^ 1200 +
        ((0x002fb66b932f0000000000000032377be15c000000000000003491c6025d * 2 ^ 240 +
              0x0000000000000036c314ec870000000000000038cabecf0a000000000000) *
            2 ^ 720 +
          (0x003aa791a8ed000000000000003c58abd233000000000000003ddcea4a60 * 2 ^ 480 +
            (0x000000000000003f33240cc1000000000000004059db014d000000000000 * 2 ^ 240 +
              0x00414f8bc438000000000000004213fe4eda0000000000000042a6eacbc9))))))

/-- The 350 mirrored heights of mid row 72 evaluated at 2^96.
Each entry combines 6 consecutive original heights. -/
private def midRow72Packed : ℤ :=
  (midRow72Part0 * 2 ^ 0 + midRow72Part1 * 2 ^ 9600 + midRow72Part2 * 2 ^ 19200 +
    midRow72Part3 * 2 ^ 28800)

/-- Row 72 of the mid comparisons, with stride 6, energy, drop bound
and the outward integer bound on the scaled gamma correction. -/
def midRow72 : ShortRow :=
  ⟨350, 6, midRow72Packed, 288696033130, 35986220227176128117096100, 110016011318140675126075, 1,
    -140133178398061183535823623⟩

-- The finite sums and symmetry check visit up to 2100 entries.
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
-- Decode signed digits and check the grouped gamma contribution in the kernel.
/-- The energy, normalized knots and gamma estimate of mid row 72 follow
from checking the packed square, the height bound and the signed products. -/
theorem mid_row_72_valid : midRow72.Valid := by exact ShortRow.valid_of_check (by decide +kernel)

/-- Magnitude block 0 of the packed heights for mid row 73,
starting at bit 0 of the signed polynomial's absolute value. -/
private def midRow73Part0 : ℤ :=
  (((((0x0000000000000012620400500000000000000012ee5170fb000000000000 * 2 ^ 240 +
                    0x00137efc43f600000000000000141425b1830000000000000014adf05ec6) *
                  2 ^ 720 +
                (0x00000000000000154c7f30f80000000000000015eff59d99000000000000 * 2 ^ 480 +
                  (0x00169879099700000000000000174630b7dd0000000000000017f94553b0 * 2 ^ 240 +
                    0x0000000000000018b1e0cb250000000000000019702e1cfe000000000000))) *
              2 ^ 1200 +
            ((0x001a345868b4000000000000001afe8bbc85000000000000001bcef68904 * 2 ^ 240 +
                  0x000000000000001ca5c8f6ec000000000000001d8332f1f9000000000000) *
                2 ^ 720 +
              (0x001e6768bf52000000000000001f52bc34f7000000000000002045414550 * 2 ^ 480 +
                (0x00000000000000213f30843b0000000000000022409fc277000000000000 * 2 ^ 240 +
                  0x002349ca1d4700000000000000245b0add98000000000000002574cca9fe)))) *
          2 ^ 2400 +
        (((0x00000000000000269775a13a0000000000000027c343d6a0000000000000 * 2 ^ 240 +
                  0x0028f831396f000000000000002a35fb1a53000000000000002b7c6d548c) *
                2 ^ 720 +
              (0x000000000000002ccbd48f53000000000000002e2543a659000000000000 * 2 ^ 480 +
                (0x002f8a9355620000000000000030fe022c9d00000000000000328151756c * 2 ^ 240 +
                  0x000000000000003414bee9550000000000000035b63e152f000000000000))) *
            2 ^ 1200 +
          ((0x0037611fb89e00000000000000390e39cef1000000000000003ab494efc8 * 2 ^ 240 +
                0x000000000000003c4a62df9b000000000000003dc5e5832a000000000000) *
              2 ^ 720 +
            (0x003f1e39816000000000000000404c157ce600000000000000414a37a3b2 * 2 ^ 480 +
              (0x0000000000000042156545e90000000000000042ac11e808000000000000 * 2 ^ 240 +
                0x00430def38d200000000000000433bb2f6c300000000000000433669e3ac))))) *
      2 ^ 4800 +
    ((((0x0000000000000042fec9f806000000000000004295418f1b000000000000 * 2 ^ 240 +
                  0x0041fa126f5b00000000000000412d627e0100000000000000402f410126) *
                2 ^ 720 +
              (0x000000000000003f00a6e62e000000000000003da292b97e000000000000 * 2 ^ 480 +
                (0x003c1692215e000000000000003a5dc35f590000000000000038793e12f8 * 2 ^ 240 +
                  0x00000000000000366a1ddd96000000000000003431432636000000000000))) *
            2 ^ 1200 +
          ((0x0031d01d568f000000000000002f48f2874f000000000000002c9f75b59f * 2 ^ 240 +
                0x0000000000000029d7882fe70000000000000026f3ac4891000000000000) *
              2 ^ 720 +
            (0x0023f40cd0920000000000000020d651a2d8000000000000001d94e782ed * 2 ^ 480 +
              (0x000000000000001a2c88459100000000000000169ff4846c000000000000 * 2 ^ 240 +
                0x0012faec35ee000000000000000f525b0700000000000000000bc47b5d16)))) *
        2 ^ 2400 +
      (((0x000000000000000875da52b400000000000000058adf93c0000000000000 * 2 ^ 240 +
                0x0003217eb1b500000000000000014d16d6c40000000000000000133c9bf5) *
              2 ^ 720 +
            (0xffffffffffffffff69cc2603ffffffffffffffff36947ea7ffffffffffff * 2 ^ 480 +
              (0xffff5453ae7cffffffffffffffff9a85ab02ffffffffffffffffe3bf43fb * 2 ^ 240 +
                0x000000000000000016096c1a00000000000000002972f6ae000000000000))) *
          2 ^ 1200 +
        ((0x000023de7bfa000000000000000012cc1a110000000000000000031777b8 * 2 ^ 240 +
              0xfffffffffffffffffc42292efffffffffffffffffdf2ee6c000000000000) *
            2 ^ 720 +
          (0x00000205ea8b000000000000000003c6b1340000000000000000028e3c60 * 2 ^ 480 +
            (0x000000000000000000528f54ffffffffffffffffff3f1687ffffffffffff * 2 ^ 240 +
              0xffffffb5f8070000000000000000007d87c8000000000000000000910bea))))))

/-- Magnitude block 1 of the packed heights for mid row 73,
starting at bit 9600 of the signed polynomial's absolute value. -/
private def midRow73Part1 : ℤ :=
  (((((0x0000000000000004d7f34a7c0000000000000004c138238e000000000000 * 2 ^ 240 +
                    0x0004ab94f2730000000000000004970435e9000000000000000483817e23) *
                  2 ^ 720 +
                (0x00000000000000047108b32900000000000000045f96dffd000000000000 * 2 ^ 480 +
                  (0x00044f2809c600000000000000043fb7b81000000000000000043141dfb3 * 2 ^ 240 +
                    0x000000000000000423c2a4e400000000000000041736d7fe000000000000))) *
              2 ^ 1200 +
            ((0x00040b9bc8eb000000000000000400efbd0d0000000000000003f7306cf9 * 2 ^ 240 +
                  0x0000000000000003ee5c3db50000000000000003e6703926000000000000) *
                2 ^ 720 +
              (0x0003df69905f0000000000000003d9461a5e0000000000000003d4054100 * 2 ^ 480 +
                (0x0000000000000003cfa6273c0000000000000003cc28bbbf000000000000 * 2 ^ 240 +
                  0x0003c98c344f0000000000000003c7cf98fe0000000000000003c6f1835c)))) *
          2 ^ 2400 +
        (((0x0000000000000003c6f1835c0000000000000003c7cf98fe000000000000 * 2 ^ 240 +
                  0x0003c98c344f0000000000000003cc28bbbf0000000000000003cfa6273c) *
                2 ^ 720 +
              (0x0000000000000003d40541000000000000000003d9461a5e000000000000 * 2 ^ 480 +
                (0x0003df69905f0000000000000003e67039260000000000000003ee5c3db5 * 2 ^ 240 +
                  0x0000000000000003f7306cf9000000000000000400efbd0d000000000000))) *
            2 ^ 1200 +
          ((0x00040b9bc8eb00000000000000041736d7fe000000000000000423c2a4e4 * 2 ^ 240 +
                0x00000000000000043141dfb300000000000000043fb7b810000000000000) *
              2 ^ 720 +
            (0x00044f2809c600000000000000045f96dffd00000000000000047108b329 * 2 ^ 480 +
              (0x000000000000000483817e230000000000000004970435e9000000000000 * 2 ^ 240 +
                0x0004ab94f2730000000000000004c138238e0000000000000004d7f34a7c))))) *
      2 ^ 4800 +
    ((((0x0000000000000004efcc992d000000000000000508ca0a2d000000000000 * 2 ^ 240 +
                  0x000522f15c8000000000000000053e4795e900000000000000055ad2cb43) *
                2 ^ 720 +
              (0x00000000000000057898de38000000000000000597a0d2d1000000000000 * 2 ^ 480 +
                (0x0005b7f2f4bf0000000000000005d996e7bb0000000000000005fc94bc16 * 2 ^ 240 +
                  0x000000000000000620f45ac6000000000000000646bd8fac000000000000))) *
            2 ^ 1200 +
          ((0x00066df7d505000000000000000696ac68b70000000000000006c0e55bc0 * 2 ^ 240 +
                0x0000000000000006ecad1dc900000000000000071a0e8aaf000000000000) *
              2 ^ 720 +
            (0x00074913800d000000000000000779c6270a0000000000000007ac3101c9 * 2 ^ 480 +
              (0x0000000000000007e05fcf1b0000000000000008165e9a2f000000000000 * 2 ^ 240 +
                0x00084e3a65c800000000000000088800ee490000000000000008c3bfc74d)))) *
        2 ^ 2400 +
      (((0x00000000000000090183d8940000000000000009415b02fd000000000000 * 2 ^ 240 +
                0x00098352f8190000000000000009c77b6733000000000000000a0de423d6) *
              2 ^ 720 +
            (0x000000000000000a569f0929000000000000000aa1bc694c000000000000 * 2 ^ 480 +
              (0x000aef4dc0bb000000000000000b3f63fd45000000000000000b9210cf2d * 2 ^ 240 +
                0x000000000000000be76736b5000000000000000c3f7b8847000000000000))) *
          2 ^ 1200 +
        ((0x000c9a629ebc000000000000000cf831a894000000000000000d58fec6f7 * 2 ^ 240 +
              0x000000000000000dbcdf8553000000000000000e23ea3bdf000000000000) *
            2 ^ 720 +
          (0x000e8e35f227000000000000000efbdb6cfd000000000000000f6cf49978 * 2 ^ 480 +
            (0x000000000000000fe19cb760000000000000001059eea4fd000000000000 * 2 ^ 240 +
              0x0010d6055c80000000000000001155fcec230000000000000011d9f27250))))))

/-- Magnitude block 2 of the packed heights for mid row 73,
starting at bit 19200 of the signed polynomial's absolute value. -/
private def midRow73Part2 : ℤ :=
  (((((0x00000000000000433669e3ac00000000000000433bb2f6c3000000000000 * 2 ^ 240 +
                    0x00430def38d20000000000000042ac11e8080000000000000042156545e9) *
                  2 ^ 720 +
                (0x00000000000000414a37a3b200000000000000404c157ce6000000000000 * 2 ^ 480 +
                  (0x003f1e398160000000000000003dc5e5832a000000000000003c4a62df9b * 2 ^ 240 +
                    0x000000000000003ab494efc800000000000000390e39cef1000000000000))) *
              2 ^ 1200 +
            ((0x0037611fb89e0000000000000035b63e152f000000000000003414bee955 * 2 ^ 240 +
                  0x00000000000000328151756c0000000000000030fe022c9d000000000000) *
                2 ^ 720 +
              (0x002f8a935562000000000000002e2543a659000000000000002ccbd48f53 * 2 ^ 480 +
                (0x000000000000002b7c6d548c000000000000002a35fb1a53000000000000 * 2 ^ 240 +
                  0x0028f831396f0000000000000027c343d6a000000000000000269775a13a)))) *
          2 ^ 2400 +
        (((0x000000000000002574cca9fe00000000000000245b0add98000000000000 * 2 ^ 240 +
                  0x002349ca1d470000000000000022409fc27700000000000000213f30843b) *
                2 ^ 720 +
              (0x000000000000002045414550000000000000001f52bc34f7000000000000 * 2 ^ 480 +
                (0x001e6768bf52000000000000001d8332f1f9000000000000001ca5c8f6ec * 2 ^ 240 +
                  0x000000000000001bcef68904000000000000001afe8bbc85000000000000))) *
            2 ^ 1200 +
          ((0x001a345868b40000000000000019702e1cfe0000000000000018b1e0cb25 * 2 ^ 240 +
                0x0000000000000017f94553b000000000000000174630b7dd000000000000) *
              2 ^ 720 +
            (0x0016987909970000000000000015eff59d9900000000000000154c7f30f8 * 2 ^ 480 +
              (0x0000000000000014adf05ec600000000000000141425b183000000000000 * 2 ^ 240 +
                0x00137efc43f60000000000000012ee5170fb000000000000001262040050))))) *
      2 ^ 4800 +
    ((((0x0000000000000011d9f27250000000000000001155fcec23000000000000 * 2 ^ 240 +
                  0x0010d6055c80000000000000001059eea4fd000000000000000fe19cb760) *
                2 ^ 720 +
              (0x000000000000000f6cf49978000000000000000efbdb6cfd000000000000 * 2 ^ 480 +
                (0x000e8e35f227000000000000000e23ea3bdf000000000000000dbcdf8553 * 2 ^ 240 +
                  0x000000000000000d58fec6f7000000000000000cf831a894000000000000))) *
            2 ^ 1200 +
          ((0x000c9a629ebc000000000000000c3f7b8847000000000000000be76736b5 * 2 ^ 240 +
                0x000000000000000b9210cf2d000000000000000b3f63fd45000000000000) *
              2 ^ 720 +
            (0x000aef4dc0bb000000000000000aa1bc694c000000000000000a569f0929 * 2 ^ 480 +
              (0x000000000000000a0de423d60000000000000009c77b6733000000000000 * 2 ^ 240 +
                0x00098352f8190000000000000009415b02fd00000000000000090183d894)))) *
        2 ^ 2400 +
      (((0x0000000000000008c3bfc74d00000000000000088800ee49000000000000 * 2 ^ 240 +
                0x00084e3a65c80000000000000008165e9a2f0000000000000007e05fcf1b) *
              2 ^ 720 +
            (0x0000000000000007ac3101c9000000000000000779c6270a000000000000 * 2 ^ 480 +
              (0x00074913800d00000000000000071a0e8aaf0000000000000006ecad1dc9 * 2 ^ 240 +
                0x0000000000000006c0e55bc0000000000000000696ac68b7000000000000))) *
          2 ^ 1200 +
        ((0x00066df7d505000000000000000646bd8fac000000000000000620f45ac6 * 2 ^ 240 +
              0x0000000000000005fc94bc160000000000000005d996e7bb000000000000) *
            2 ^ 720 +
          (0x0005b7f2f4bf000000000000000597a0d2d100000000000000057898de38 * 2 ^ 480 +
            (0x00000000000000055ad2cb4300000000000000053e4795e9000000000000 * 2 ^ 240 +
              0x000522f15c80000000000000000508ca0a2d0000000000000004efcc992d))))))

/-- Magnitude block 3 of the packed heights for mid row 73,
starting at bit 28800 of the signed polynomial's absolute value. -/
private def midRow73Part3 : ℤ :=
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
    ((((0x000000000000000000910bea0000000000000000007d87c7ffffffffffff * 2 ^ 240 +
                  0xffffffb5f806ffffffffffffffffff3f1688000000000000000000528f55) *
                2 ^ 720 +
              (0x0000000000000000028e3c60000000000000000003c6b134000000000000 * 2 ^ 480 +
                (0x00000205ea8afffffffffffffffffdf2ee6bfffffffffffffffffc42292f * 2 ^ 240 +
                  0x0000000000000000031777b9000000000000000012cc1a11000000000000))) *
            2 ^ 1200 +
          ((0x000023de7bfa00000000000000002972f6ae000000000000000016096c19 * 2 ^ 240 +
                0xffffffffffffffffe3bf43faffffffffffffffff9a85ab02ffffffffffff) *
              2 ^ 720 +
            (0xffff5453ae7cffffffffffffffff36947ea7ffffffffffffffff69cc2604 * 2 ^ 480 +
              (0x0000000000000000133c9bf600000000000000014d16d6c4000000000000 * 2 ^ 240 +
                0x0003217eb1b500000000000000058adf93c0000000000000000875da52b4)))) *
        2 ^ 2400 +
      (((0x000000000000000bc47b5d16000000000000000f525b0700000000000000 * 2 ^ 240 +
                0x0012faec35ee00000000000000169ff4846c000000000000001a2c884591) *
              2 ^ 720 +
            (0x000000000000001d94e782ed0000000000000020d651a2d8000000000000 * 2 ^ 480 +
              (0x0023f40cd0920000000000000026f3ac48910000000000000029d7882fe7 * 2 ^ 240 +
                0x000000000000002c9f75b59f000000000000002f48f2874f000000000000))) *
          2 ^ 1200 +
        ((0x0031d01d568f00000000000000343143263600000000000000366a1ddd96 * 2 ^ 240 +
              0x0000000000000038793e12f8000000000000003a5dc35f59000000000000) *
            2 ^ 720 +
          (0x003c1692215e000000000000003da292b97e000000000000003f00a6e62e * 2 ^ 480 +
            (0x00000000000000402f41012600000000000000412d627e01000000000000 * 2 ^ 240 +
              0x0041fa126f5b000000000000004295418f1b0000000000000042fec9f806))))))

/-- The 350 mirrored heights of mid row 73 evaluated at 2^96.
Each entry combines 6 consecutive original heights. -/
private def midRow73Packed : ℤ :=
  (midRow73Part0 * 2 ^ 0 + midRow73Part1 * 2 ^ 9600 + midRow73Part2 * 2 ^ 19200 +
    midRow73Part3 * 2 ^ 28800)

/-- Row 73 of the mid comparisons, with stride 6, energy, drop bound
and the outward integer bound on the scaled gamma correction. -/
def midRow73 : ShortRow :=
  ⟨350, 6, midRow73Packed, 288764393155, 35986242881965807728676200, 110080849842973200462175, 1,
    -140074823104148173271340785⟩

-- The finite sums and symmetry check visit up to 2100 entries.
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
-- Decode signed digits and check the grouped gamma contribution in the kernel.
/-- The energy, normalized knots and gamma estimate of mid row 73 follow
from checking the packed square, the height bound and the signed products. -/
theorem mid_row_73_valid : midRow73.Valid := by exact ShortRow.valid_of_check (by decide +kernel)

/-- Magnitude block 0 of the packed heights for mid row 76,
starting at bit 0 of the signed polynomial's absolute value. -/
private def midRow76Part0 : ℤ :=
  (((((0xffffffffffffffeed4a5b518ffffffffffffffee93a28d9dffffffffffff * 2 ^ 240 +
                    0xffee47931d14ffffffffffffffedf030d129ffffffffffffffed8d37fbb5) *
                  2 ^ 720 +
                (0xffffffffffffffed1e43bd61ffffffffffffffeca36cb02affffffffffff * 2 ^ 480 +
                  (0xffec1c282716ffffffffffffffeb88357e5affffffffffffffeae6fe5458 * 2 ^ 240 +
                    0xffffffffffffffea3852b264ffffffffffffffe97d76d1b9ffffffffffff))) *
              2 ^ 1200 +
            ((0xffe8b41da0c7ffffffffffffffe7d81ffff2ffffffffffffffe6ecac95cb * 2 ^ 240 +
                  0xffffffffffffffe5f3ae8529ffffffffffffffe4eafdd494ffffffffffff) *
                2 ^ 720 +
              (0xffe3d00ec397ffffffffffffffe2a1d16fa8ffffffffffffffe160cd082e * 2 ^ 480 +
                (0xffffffffffffffe00c9c95efffffffffffffffdea4e22402ffffffffffff * 2 ^ 240 +
                  0xffdd27b2f633ffffffffffffffdb942d17c8ffffffffffffffd9e906e311)))) *
          2 ^ 2400 +
        (((0xffffffffffffffd8253960aeffffffffffffffd647b6276dffffffffffff * 2 ^ 240 +
                  0xffd44f9f8b47ffffffffffffffd23beb6e6affffffffffffffd00b6f93b2) *
                2 ^ 720 +
              (0xffffffffffffffcdbbff5fe4ffffffffffffffcb4c285e7fffffffffffff * 2 ^ 480 +
                (0xffc8ba118dc9ffffffffffffffc6024564baffffffffffffffc321850833 * 2 ^ 240 +
                  0xffffffffffffffc022043494ffffffffffffffbd02a44bafffffffffffff))) *
            2 ^ 1200 +
          ((0xffb9b81ba4c8ffffffffffffffb637c47dbbffffffffffffffb27b1a3de8 * 2 ^ 240 +
                0xffffffffffffffae8f82b106ffffffffffffffaa67dde471ffffffffffff) *
              2 ^ 720 +
            (0xffa603b9ec19ffffffffffffffa1880fa233ffffffffffffff9d3df34802 * 2 ^ 480 +
              (0xffffffffffffff9972227fedffffffffffffff965c907ea8ffffffffffff * 2 ^ 240 +
                0xff941aadc28bffffffffffffff92b46eef69ffffffffffffff9225112ea9))))) *
      2 ^ 4800 +
    ((((0xffffffffffffff9269fcdd56ffffffffffffff937fce417dffffffffffff * 2 ^ 240 +
                  0xff9565a3586dffffffffffffff981a3fdd62ffffffffffffff9b9cf69793) *
                2 ^ 720 +
              (0xffffffffffffff9fe74c1a4effffffffffffffa4ec532ed3ffffffffffff * 2 ^ 480 +
                (0xffaaa13bb978ffffffffffffffb0f75de2e4ffffffffffffffb7dec084b5 * 2 ^ 240 +
                  0xffffffffffffffbf51a3b1d5ffffffffffffffc74dd86d0effffffffffff))) *
            2 ^ 1200 +
          ((0xffcfcd04420dffffffffffffffd8d93228a2ffffffffffffffe25a1ecc69 * 2 ^ 240 +
                0xffffffffffffffebdba22cb9fffffffffffffff47da0c194ffffffffffff) *
              2 ^ 720 +
            (0xfffb292651eaffffffffffffffff432355540000000000000000f644673f * 2 ^ 480 +
              (0x00000000000000010cec7ea500000000000000008070aa45ffffffffffff * 2 ^ 240 +
                0xfffffb8026b2ffffffffffffffffc2de91c7ffffffffffffffffce6b8b5d)))) *
        2 ^ 2400 +
      (((0xfffffffffffffffff13a53b3000000000000000008b7a158000000000000 * 2 ^ 240 +
                0x00000a904af6ffffffffffffffffffc2def4fffffffffffffffff81d86d6) *
              2 ^ 720 +
            (0xfffffffffffffffffa4c5901000000000000000000670778000000000000 * 2 ^ 480 +
              (0x0000040002220000000000000000021a9282ffffffffffffffffff0f971d * 2 ^ 240 +
                0xfffffffffffffffffdfbc680ffffffffffffffffff44a652000000000000))) *
          2 ^ 1200 +
        ((0x000000be05ff000000000000000000a31fbeffffffffffffffffffa17e90 * 2 ^ 240 +
              0x000000000000000000448c75000000000000000000b0e70cffffffffffff) *
            2 ^ 720 +
          (0xffffffb3599dfffffffffffffffffe0a42a5ffffffffffffffffff679248 * 2 ^ 480 +
            (0x000000000000000003536c330000000000000000029f23cbffffffffffff * 2 ^ 240 +
              0xfffff98126dbfffffffffffffffffe3d6131000000000000000004496246))))))

/-- Magnitude block 1 of the packed heights for mid row 76,
starting at bit 9600 of the signed polynomial's absolute value. -/
private def midRow76Part1 : ℤ :=
  (((((0xffffffffffffffffffa17e90000000000000000000a31fbf000000000000 * 2 ^ 240 +
                    0x000000be05feffffffffffffffffff44a651fffffffffffffffffdfbc680) *
                  2 ^ 720 +
                (0xffffffffffffffffff0f971e0000000000000000021a9283000000000000 * 2 ^ 480 +
                  (0x000004000222000000000000000000670777fffffffffffffffffa4c5900 * 2 ^ 240 +
                    0xfffffffffffffffff81d86d6ffffffffffffffffffc2def5000000000000))) *
              2 ^ 1200 +
            ((0x00000a904af7000000000000000008b7a157fffffffffffffffff13a53b2 * 2 ^ 240 +
                  0xffffffffffffffffce6b8b5dffffffffffffffffc2de91c7ffffffffffff) *
                2 ^ 720 +
              (0xfffffb8026b300000000000000008070aa4600000000000000010cec7ea5 * 2 ^ 480 +
                (0x0000000000000000f644673effffffffffffffff43235553ffffffffffff * 2 ^ 240 +
                  0xfffb292651eafffffffffffffff47da0c194ffffffffffffffebdba22cb9)))) *
          2 ^ 2400 +
        (((0xffffffffffffffe25a1ecc69ffffffffffffffd8d93228a2ffffffffffff * 2 ^ 240 +
                  0xffcfcd04420dffffffffffffffc74dd86d0effffffffffffffbf51a3b1d5) *
                2 ^ 720 +
              (0xffffffffffffffb7dec084b5ffffffffffffffb0f75de2e4ffffffffffff * 2 ^ 480 +
                (0xffaaa13bb978ffffffffffffffa4ec532ed3ffffffffffffff9fe74c1a4e * 2 ^ 240 +
                  0xffffffffffffff9b9cf69793ffffffffffffff981a3fdd62ffffffffffff))) *
            2 ^ 1200 +
          ((0xff9565a3586dffffffffffffff937fce417dffffffffffffff9269fcdd56 * 2 ^ 240 +
                0xffffffffffffff9225112ea9ffffffffffffff92b46eef69ffffffffffff) *
              2 ^ 720 +
            (0xff941aadc28bffffffffffffff965c907ea8ffffffffffffff9972227fed * 2 ^ 480 +
              (0xffffffffffffff9d3df34802ffffffffffffffa1880fa233ffffffffffff * 2 ^ 240 +
                0xffa603b9ec19ffffffffffffffaa67dde471ffffffffffffffae8f82b106))))) *
      2 ^ 4800 +
    ((((0xffffffffffffffb27b1a3de8ffffffffffffffb637c47dbbffffffffffff * 2 ^ 240 +
                  0xffb9b81ba4c8ffffffffffffffbd02a44bafffffffffffffffc022043494) *
                2 ^ 720 +
              (0xffffffffffffffc321850833ffffffffffffffc6024564baffffffffffff * 2 ^ 480 +
                (0xffc8ba118dc9ffffffffffffffcb4c285e7fffffffffffffffcdbbff5fe4 * 2 ^ 240 +
                  0xffffffffffffffd00b6f93b2ffffffffffffffd23beb6e6affffffffffff))) *
            2 ^ 1200 +
          ((0xffd44f9f8b47ffffffffffffffd647b6276dffffffffffffffd8253960ae * 2 ^ 240 +
                0xffffffffffffffd9e906e311ffffffffffffffdb942d17c8ffffffffffff) *
              2 ^ 720 +
            (0xffdd27b2f633ffffffffffffffdea4e22402ffffffffffffffe00c9c95ef * 2 ^ 480 +
              (0xffffffffffffffe160cd082effffffffffffffe2a1d16fa8ffffffffffff * 2 ^ 240 +
                0xffe3d00ec397ffffffffffffffe4eafdd494ffffffffffffffe5f3ae8529)))) *
        2 ^ 2400 +
      (((0xffffffffffffffe6ecac95cbffffffffffffffe7d81ffff2ffffffffffff * 2 ^ 240 +
                0xffe8b41da0c7ffffffffffffffe97d76d1b9ffffffffffffffea3852b264) *
              2 ^ 720 +
            (0xffffffffffffffeae6fe5458ffffffffffffffeb88357e5affffffffffff * 2 ^ 480 +
              (0xffec1c282716ffffffffffffffeca36cb02affffffffffffffed1e43bd61 * 2 ^ 240 +
                0xffffffffffffffed8d37fbb5ffffffffffffffedf030d129ffffffffffff))) *
          2 ^ 1200 +
        ((0xffee47931d14ffffffffffffffee93a28d9dffffffffffffffeed4a5b518 * 2 ^ 240 +
              0xffffffffffffffef0a9c05f0ffffffffffffffef35b740d3ffffffffffff) *
            2 ^ 720 +
          (0xffef55f19cfeffffffffffffffef6ba4d2c8ffffffffffffffef768223d0 * 2 ^ 480 +
            (0xffffffffffffffef768223d0ffffffffffffffef6ba4d2c8ffffffffffff * 2 ^ 240 +
              0xffef55f19cfeffffffffffffffef35b740d3ffffffffffffffef0a9c05f0))))))

/-- Magnitude block 2 of the packed heights for mid row 76,
starting at bit 19200 of the signed polynomial's absolute value. -/
private def midRow76Part2 : ℤ :=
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
              0x000000000000000004496245fffffffffffffffffe3d6130ffffffffffff) *
            2 ^ 720 +
          (0xfffff98126dc0000000000000000029f23cc000000000000000003536c32 * 2 ^ 480 +
            (0xffffffffffffffffff679247fffffffffffffffffe0a42a5ffffffffffff * 2 ^ 240 +
              0xffffffb3599e000000000000000000b0e70d000000000000000000448c74))))))

/-- The 210 mirrored heights of mid row 76 evaluated at 2^96.
Each entry combines 10 consecutive original heights. -/
private def midRow76Packed : ℤ :=
  -(midRow76Part0 * 2 ^ 0 + midRow76Part1 * 2 ^ 9600 + midRow76Part2 * 2 ^ 19200)

/-- Row 76 of the mid comparisons, with stride 10, energy, drop bound
and the outward integer bound on the scaled gamma correction. -/
def midRow76 : ShortRow :=
  ⟨210, 10, midRow76Packed, 471824519510, 99944144835574956531976500, 287964083099605071457050, 1,
    -401751448922128881008217877⟩

-- The finite sums and symmetry check visit up to 2100 entries.
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
-- Decode signed digits and check the grouped gamma contribution in the kernel.
/-- The energy, normalized knots and gamma estimate of mid row 76 follow
from checking the packed square, the height bound and the signed products. -/
theorem mid_row_76_valid : midRow76.Valid := by exact ShortRow.valid_of_check (by decide +kernel)

/-- Magnitude block 0 of the packed heights for mid row 77,
starting at bit 0 of the signed polynomial's absolute value. -/
private def midRow77Part0 : ℤ :=
  (((((0xffffffffffffffef3f2b8494ffffffffffffffeeffbb1324ffffffffffff * 2 ^ 240 +
                    0xffeeb56008b6ffffffffffffffee600be669ffffffffffffffedff6407ab) *
                  2 ^ 720 +
                (0xffffffffffffffed93189bd4ffffffffffffffed1b375533ffffffffffff * 2 ^ 480 +
                  (0xffec97148447ffffffffffffffec069ea2c6ffffffffffffffeb694b83a9 * 2 ^ 240 +
                    0xffffffffffffffeabed70addffffffffffffffea06b8b393ffffffffffff))) *
              2 ^ 1200 +
            ((0xffe942a3792affffffffffffffe86f0ed7d5ffffffffffffffe78913d5be * 2 ^ 240 +
                  0xffffffffffffffe69401c987ffffffffffffffe590da5103ffffffffffff) *
                2 ^ 720 +
              (0xffe47d1e6f9cffffffffffffffe35705beabffffffffffffffe21debefe7 * 2 ^ 480 +
                (0xffffffffffffffe0d19953b5ffffffffffffffdf7208ac35ffffffffffff * 2 ^ 240 +
                  0xffddfdcced7dffffffffffffffdc73fd606fffffffffffffffdad3569de4)))) *
          2 ^ 2400 +
        (((0xffffffffffffffd91a7b2737ffffffffffffffd7487b43f3ffffffffffff * 2 ^ 240 +
                  0xffd55c6f51daffffffffffffffd355644e15ffffffffffffffd1322a7aa2) *
                2 ^ 720 +
              (0xffffffffffffffcef0f2f877ffffffffffffffcc90318596ffffffffffff * 2 ^ 480 +
                (0xffca0e006db4ffffffffffffffc7693224a5ffffffffffffffc49d22597c * 2 ^ 240 +
                  0xffffffffffffffc1a8273e4effffffffffffffbe962a0e59ffffffffffff))) *
            2 ^ 1200 +
          ((0xffbb6043a9ceffffffffffffffb7fea81fbdffffffffffffffb4629f48c4 * 2 ^ 240 +
                0xffffffffffffffb08b643bf1ffffffffffffffac7e5df3fbffffffffffff) *
              2 ^ 720 +
            (0xffa833965ce0ffffffffffffffa3bbb08691ffffffffffffff9f4d6dc0b2 * 2 ^ 480 +
              (0xffffffffffffff9b38074f85ffffffffffffff97c20a6392ffffffffffff * 2 ^ 240 +
                0xff951366f316ffffffffffffff933c59977bffffffffffffff923f524906))))) *
      2 ^ 4800 +
    ((((0xffffffffffffff92192f223affffffffffffff92c74a6113ffffffffffff * 2 ^ 240 +
                  0xff9447cd07b8ffffffffffffff969806a714ffffffffffffff99b5d6a9b7) *
                2 ^ 720 +
              (0xffffffffffffff9d9ec996b8ffffffffffffffa2495c86f4ffffffffffff * 2 ^ 480 +
                (0xffa7a9a329aaffffffffffffffadb267d7e7ffffffffffffffb454c82ce8 * 2 ^ 240 +
                  0xffffffffffffffbb87737afbffffffffffffffc346124b43ffffffffffff))) *
            2 ^ 1200 +
          ((0xffcb8e49b4b1ffffffffffffffd458ddc1d3ffffffffffffffddad0ac0f9 * 2 ^ 240 +
                0xffffffffffffffe7431befbafffffffffffffff07166c7ecffffffffffff) *
              2 ^ 720 +
            (0xfff82f5f5a55fffffffffffffffd95a7dfb80000000000000000678f24b7 * 2 ^ 480 +
              (0x00000000000000012c3060830000000000000000d1599fad000000000000 * 2 ^ 240 +
                0x000035c6df5affffffffffffffffd369ac48ffffffffffffffffc0ec31b7)))) *
        2 ^ 2400 +
      (((0xffffffffffffffffdec3e780000000000000000000b3ad58000000000000 * 2 ^ 240 +
                0x00000e0ca2d9000000000000000006ca12b7fffffffffffffffff9b0de67) *
              2 ^ 720 +
            (0xfffffffffffffffff634053efffffffffffffffffc1c2900000000000000 * 2 ^ 480 +
              (0x000003c928bf000000000000000004feff6b000000000000000001e10233 * 2 ^ 240 +
                0xfffffffffffffffffdd5aa77fffffffffffffffffd0fff4dffffffffffff))) *
          2 ^ 1200 +
        ((0xfffffe88f939000000000000000001579b89000000000000000001ce2e70 * 2 ^ 240 +
              0x000000000000000000f7f831ffffffffffffffffffc23ea4ffffffffffff) *
            2 ^ 720 +
          (0xfffffe1eec82fffffffffffffffffe3c18b7000000000000000000d39c99 * 2 ^ 480 +
            (0x000000000000000002e5cc460000000000000000024aac56ffffffffffff * 2 ^ 240 +
              0xfffffa14178efffffffffffffffffde29c470000000000000000043c8792))))))

/-- Magnitude block 1 of the packed heights for mid row 77,
starting at bit 9600 of the signed polynomial's absolute value. -/
private def midRow77Part1 : ℤ :=
  (((((0x000000000000000001ce2e70000000000000000001579b88ffffffffffff * 2 ^ 240 +
                    0xfffffe88f938fffffffffffffffffd0fff4dfffffffffffffffffdd5aa78) *
                  2 ^ 720 +
                (0x000000000000000001e10234000000000000000004feff6b000000000000 * 2 ^ 480 +
                  (0x000003c928befffffffffffffffffc1c28fffffffffffffffffff634053e * 2 ^ 240 +
                    0xfffffffffffffffff9b0de68000000000000000006ca12b8000000000000))) *
              2 ^ 1200 +
            ((0x00000e0ca2d9000000000000000000b3ad57ffffffffffffffffdec3e77f * 2 ^ 240 +
                  0xffffffffffffffffc0ec31b7ffffffffffffffffd369ac49000000000000) *
                2 ^ 720 +
              (0x000035c6df5b0000000000000000d1599fad00000000000000012c306083 * 2 ^ 480 +
                (0x0000000000000000678f24b6fffffffffffffffd95a7dfb7ffffffffffff * 2 ^ 240 +
                  0xfff82f5f5a55fffffffffffffff07166c7ecffffffffffffffe7431befba)))) *
          2 ^ 2400 +
        (((0xffffffffffffffddad0ac0f9ffffffffffffffd458ddc1d3ffffffffffff * 2 ^ 240 +
                  0xffcb8e49b4b1ffffffffffffffc346124b43ffffffffffffffbb87737afb) *
                2 ^ 720 +
              (0xffffffffffffffb454c82ce8ffffffffffffffadb267d7e7ffffffffffff * 2 ^ 480 +
                (0xffa7a9a329aaffffffffffffffa2495c86f4ffffffffffffff9d9ec996b8 * 2 ^ 240 +
                  0xffffffffffffff99b5d6a9b7ffffffffffffff969806a714ffffffffffff))) *
            2 ^ 1200 +
          ((0xff9447cd07b8ffffffffffffff92c74a6113ffffffffffffff92192f223a * 2 ^ 240 +
                0xffffffffffffff923f524906ffffffffffffff933c59977bffffffffffff) *
              2 ^ 720 +
            (0xff951366f316ffffffffffffff97c20a6392ffffffffffffff9b38074f85 * 2 ^ 480 +
              (0xffffffffffffff9f4d6dc0b2ffffffffffffffa3bbb08691ffffffffffff * 2 ^ 240 +
                0xffa833965ce0ffffffffffffffac7e5df3fbffffffffffffffb08b643bf1))))) *
      2 ^ 4800 +
    ((((0xffffffffffffffb4629f48c4ffffffffffffffb7fea81fbdffffffffffff * 2 ^ 240 +
                  0xffbb6043a9ceffffffffffffffbe962a0e59ffffffffffffffc1a8273e4e) *
                2 ^ 720 +
              (0xffffffffffffffc49d22597cffffffffffffffc7693224a5ffffffffffff * 2 ^ 480 +
                (0xffca0e006db4ffffffffffffffcc90318596ffffffffffffffcef0f2f877 * 2 ^ 240 +
                  0xffffffffffffffd1322a7aa2ffffffffffffffd355644e15ffffffffffff))) *
            2 ^ 1200 +
          ((0xffd55c6f51daffffffffffffffd7487b43f3ffffffffffffffd91a7b2737 * 2 ^ 240 +
                0xffffffffffffffdad3569de4ffffffffffffffdc73fd606fffffffffffff) *
              2 ^ 720 +
            (0xffddfdcced7dffffffffffffffdf7208ac35ffffffffffffffe0d19953b5 * 2 ^ 480 +
              (0xffffffffffffffe21debefe7ffffffffffffffe35705beabffffffffffff * 2 ^ 240 +
                0xffe47d1e6f9cffffffffffffffe590da5103ffffffffffffffe69401c987)))) *
        2 ^ 2400 +
      (((0xffffffffffffffe78913d5beffffffffffffffe86f0ed7d5ffffffffffff * 2 ^ 240 +
                0xffe942a3792affffffffffffffea06b8b393ffffffffffffffeabed70add) *
              2 ^ 720 +
            (0xffffffffffffffeb694b83a9ffffffffffffffec069ea2c6ffffffffffff * 2 ^ 480 +
              (0xffec97148447ffffffffffffffed1b375533ffffffffffffffed93189bd4 * 2 ^ 240 +
                0xffffffffffffffedff6407abffffffffffffffee600be669ffffffffffff))) *
          2 ^ 1200 +
        ((0xffeeb56008b6ffffffffffffffeeffbb1324ffffffffffffffef3f2b8494 * 2 ^ 240 +
              0xffffffffffffffef73d39ef7ffffffffffffffef9e059734ffffffffffff) *
            2 ^ 720 +
          (0xffefbd91e021ffffffffffffffefd2c76c8bffffffffffffffefdd5ea79f * 2 ^ 480 +
            (0xffffffffffffffefdd5ea79fffffffffffffffefd2c76c8bffffffffffff * 2 ^ 240 +
              0xffefbd91e021ffffffffffffffef9e059734ffffffffffffffef73d39ef7))))))

/-- Magnitude block 2 of the packed heights for mid row 77,
starting at bit 19200 of the signed polynomial's absolute value. -/
private def midRow77Part2 : ℤ :=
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
              0x0000000000000000043c8791fffffffffffffffffde29c46ffffffffffff) *
            2 ^ 720 +
          (0xfffffa14178f0000000000000000024aac57000000000000000002e5cc46 * 2 ^ 480 +
            (0x000000000000000000d39c98fffffffffffffffffe3c18b6ffffffffffff * 2 ^ 240 +
              0xfffffe1eec82ffffffffffffffffffc23ea5000000000000000000f7f832))))))

/-- The 210 mirrored heights of mid row 77 evaluated at 2^96.
Each entry combines 10 consecutive original heights. -/
private def midRow77Packed : ℤ :=
  -(midRow77Part0 * 2 ^ 0 + midRow77Part1 * 2 ^ 9600 + midRow77Part2 * 2 ^ 19200)

/-- Row 77 of the mid comparisons, with stride 10, energy, drop bound
and the outward integer bound on the scaled gamma correction. -/
def midRow77 : ShortRow :=
  ⟨210, 10, midRow77Packed, 472023883205, 99944295472283112363285000, 288696885039672227296625, 1,
    -401263094950918451966033006⟩

-- The finite sums and symmetry check visit up to 2100 entries.
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
-- Decode signed digits and check the grouped gamma contribution in the kernel.
/-- The energy, normalized knots and gamma estimate of mid row 77 follow
from checking the packed square, the height bound and the signed products. -/
theorem mid_row_77_valid : midRow77.Valid := by exact ShortRow.valid_of_check (by decide +kernel)

end PseudoPrime.PrimeTestBounds.MillerRabin
