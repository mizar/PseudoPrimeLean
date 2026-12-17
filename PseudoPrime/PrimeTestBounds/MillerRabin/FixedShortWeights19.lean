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
private def meshWeights19Part0 : ℤ :=
  (((((0xca8a534b34a1c818 * 2 ^ 15744 + 0x14882bcb9acde102d0000000103de1190b3e3a46b * 2 ^ 15552) +
          (0x14b97dc2f406e2a5a0000000169b0423e5f387e1d * 2 ^ 15360 +
            0x1955b86c6aa90bd9e00000000bd6ede8627e0881a * 2 ^ 15168)) +
        ((0x10748544cf9c09a1c00000001eee9657dfcc0d18b * 2 ^ 14976 +
            0x17ad5249d6c3823ea0000000159951fdc0642f280 * 2 ^ 14784) +
          (0x17f3e4f55e5f9993800000001d5eabdcb53d92ae3 * 2 ^ 14592 +
            0x177080b8aa61ef66800000001113557570a3740ce * 2 ^ 14400))) +
      (((0x15aee30549d33157c00000001793289571a558659 * 2 ^ 14208 +
            0x212a79bf61c88b5a800000000bd38115c7f3266b9 * 2 ^ 14016) +
          (0x1b056eb8e2139b1820000000176449001be787382 * 2 ^ 13824 +
            0x155c3924414ba7d4c0000000120aebeb284d7dd52 * 2 ^ 13632)) +
        ((0x15aed36f73b90f78000000001d17318758333d53d * 2 ^ 13440 +
            0x13489c3a4ff937bd700000000e8d9592e1750fa4b * 2 ^ 13248) +
          (0x160a81c80facab5e8000000017fd6e0c13e4dabb8 * 2 ^ 13056 +
            0x16e480685cc90ae1c00000001634441c8550ec734 * 2 ^ 12864)))) +
    ((((0xdb5bcb1d6e3523850000000179cc0492b3e4650e * 2 ^ 12672 +
            0x1b4d15edcba86da210000000136fdfc4d3d800320 * 2 ^ 12480) +
          (0xe2387a01c8c8a7eb000000019ce46791b56cafaa * 2 ^ 12288 +
            0x13750045a582a4c32000000017236cd811b7c021d * 2 ^ 12096)) +
        ((0x1c35294303d8921c90000000164c3af463e92ee52 * 2 ^ 11904 +
            0x198247b8e25c2c678000000020e352248dbffce97 * 2 ^ 11712) +
          (0x17fe7ec85f3783a1100000001928a90ff5c7a2cab * 2 ^ 11520 +
            0x1ab8de762302c52ec000000017b98f9c4eb51de49 * 2 ^ 11328))) +
      (((0x14bf32acf1502ef550000000118dfe15d458050ef * 2 ^ 11136 +
            0xa90a0f19a0c69db2000000015f729476cb4a390d * 2 ^ 10944) +
          (0x1b1125766c49a361800000000859a80e53185a26f * 2 ^ 10752 +
            0x8ca9a805ee890537000000011696f528f26c07f4 * 2 ^ 10560)) +
        ((0x1009b23c0e7c6453000000001d810bc3705dd172e * 2 ^ 10368 +
            0x1812d4b3ed17a500700000001555170dddea3478d * 2 ^ 10176) +
          (0x117a228040e3169f9000000017307a2544c8e2244 * 2 ^ 9984 +
            0x220e4e93ae087276f00000000b2dcb3d611da15eb * 2 ^ 9792)))))

/-- Nonzero terms of the shared mesh integer, starting at term 32. -/
private def meshWeights19Part1 : ℤ :=
  (((((0x1561aec089f9122fc0000000194fdd90a8391592c * 2 ^ 9600 +
            0x1d33fff5ee4ab7e75000000014404214294513bcb * 2 ^ 9408) +
          (0xf9f6327853ac23d90000000127c5c3ca0d3d9f9e * 2 ^ 9216 +
            0x19d9cd946e0a5d86d000000012d3f8beb57eb6502 * 2 ^ 9024)) +
        ((0x142164239e8d6742c00000000d526ce4abe96bf73 * 2 ^ 8832 +
            0x170071e523265c40f000000014744086bcc2e8ae7 * 2 ^ 8640) +
          (0x1c4795e7b86253e7b0000000145a245c294ef32ce * 2 ^ 8448 +
            0xd2b74b494c10399d000000017fe5a51b1df0e409 * 2 ^ 8256))) +
      (((0x1659668a4769bdd920000000179482884b8cf8f0f * 2 ^ 8064 +
            0x19a3ad799f5a3975d00000001ee29af1aa5f8041e * 2 ^ 7872) +
          (0x232856fd1103e38c80000000178f67642558b4519 * 2 ^ 7680 +
            0xc1a4acf13b76409800000001357bd529bcf906e5 * 2 ^ 7488)) +
        ((0x12c387d92b78d0ffa00000001a4c30e13cde8b95f * 2 ^ 7296 +
            0x130215407c9a9002000000000905f9a0283c3fd0a * 2 ^ 7104) +
          (0x14a3019f1548ad6ff000000017582601e1a069310 * 2 ^ 6912 +
            0x103a780962424d54d00000001eba4e207bc6f1a77 * 2 ^ 6720)))) +
    ((((0x1787b05c0edf2626e00000001114a37cf5df1f8d6 * 2 ^ 6528 +
            0xf61283198eb1810b0000000136768732be870c1b * 2 ^ 6336) +
          (0x18f73abbc2859fff90000000241be09196a7d4353 * 2 ^ 6144 +
            0x17ed004f2b6884ede00000001b9270cfa3b7c71a1 * 2 ^ 5952)) +
        ((0x16448d0cd039dde760000000164aa832709a8145f * 2 ^ 5760 +
            0x191c569477405567d00000001a3ebdac3c6f073ed * 2 ^ 5568) +
          (0x1a238cf1f559ca57900000001229d58815b377039 * 2 ^ 5376 +
            0x16686a6a78f9c664100000000ca63b2aa770712b0 * 2 ^ 5184))) +
      (((0x13fc92fa55621f2ae000000021b13fd8ad35f49db * 2 ^ 4992 +
            0x10e3545173d106b99000000012e42122ab1e4cacf * 2 ^ 4800) +
          (0xf9488b69b6a3c72a0000000118d5b9c09a2ebe91 * 2 ^ 4608 +
            0x1277b01f18eea96bd000000011ebadae43f716141 * 2 ^ 4416)) +
        ((0xf413129aa852323a0000000176f7551dec274c2a * 2 ^ 4224 +
            0x15e4a29868256410700000000a531764020683610 * 2 ^ 4032) +
          (0x18ff4923724f38a4500000001f56f5835c52c12f8 * 2 ^ 3840 +
            0x19360be22249a336a00000000d32997a69cddc522 * 2 ^ 3648)))))

/-- Nonzero terms of the shared mesh integer, starting at term 64. -/
private def meshWeights19Part2 : ℤ :=
  ((((0x1272a949e1231d6d100000001622c7ecc81b71c5b * 2 ^ 3456 +
          0x1a32d8ece520496a600000000f478a4942f6f8fb9 * 2 ^ 3264) +
        (0x197d3952a7feeb0100000000120957d186003ba71 * 2 ^ 3072 +
          0x13b5ac51e5fdc7ea900000000b766c9204a52a6a8 * 2 ^ 2880)) +
      ((0x12028662fe111c25e000000016810ed7a8db8f95d * 2 ^ 2688 +
          0xea9a1a0ac85a887b00000001a688e8c14dac0acc * 2 ^ 2496) +
        (0x16fe1e3d50687e02b0000000179d4d00921ef6f0e * 2 ^ 2304 +
          (0x15b5c2b6f54ffcb9800000000c8b9415a51494e08 * 2 ^ 2112 +
            0x18b16a8173396062000000000bea5b14c5fa35010 * 2 ^ 1920)))) +
    (((0x1791d6cf05c370e500000000157122bcf92a1a6ea * 2 ^ 1728 +
          0x13f32e685752110e9000000010a432c5867e4a997 * 2 ^ 1536) +
        (0x13736c891274035e800000001dbba5e84d1dfb42d * 2 ^ 1344 +
          (0x2878242a74101c2fb0000000224a6ce0c63e865ea * 2 ^ 1152 +
            0x149032359f7cc9e83000000013e36f5cabcad9ab6 * 2 ^ 960))) +
      ((0x1a4f80eee32873aee00000001632c10923498fb9e * 2 ^ 768 +
          0x12e56cdebc65f4b52000000013aea62b624d6e079 * 2 ^ 576) +
        (0xb80e32d0460cb3670000000177a016750e0c47a1 * 2 ^ 384 +
          (0xdd856914b7e5d46900000001d72867cc8da08f36 * 2 ^ 192 +
            0x199875aa56c65eaab000000000cf3b98d97285c7f * 2 ^ 0)))))

/-- Packed direct weights in radix 2^96, before restoring the mesh offset. -/
def meshWeights19 : ℤ :=
  (meshWeights19Part0 + (meshWeights19Part1 + meshWeights19Part2))

/-- Verify all 681 records of batch 19, including the weight sum,
the packed contributions, and the rounding allowance, by kernel reduction. -/
theorem mesh_weights_19 :
    slotSummary 12 77824 0 =
      shiftSummary 38277 (4072560507181091955485, meshWeights19, 469167460) := by
  have h : slotSummary 12 77824 38277 = (4072560507181091955485, meshWeights19, 469167460) := by
    decide +kernel
  rw [slot_summary_shift 12 77824 38277
      (by
        rw [h]; decide),
    h]

end PseudoPrime.PrimeTestBounds.MillerRabin
