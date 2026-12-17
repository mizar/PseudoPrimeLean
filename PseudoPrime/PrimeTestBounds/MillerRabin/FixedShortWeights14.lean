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
private def meshWeights14Part0 : ℤ :=
  (((((0x10b0a0c8c4719447 * 2 ^ 21120 + 0xeb4ce3cb39b92123000000019a1523f707d9d185 * 2 ^ 20928) +
          (0xd32c03a2f85125990000000191bf039b2684052e * 2 ^ 20736 +
            0x155cdadb489132563000000015af00e4e6c36e418 * 2 ^ 20544)) +
        ((0x12c84c98b2cee58d900000001500cc0cd4de04a88 * 2 ^ 20352 +
            0x14ea202cf3c067e37000000018fe79ee17f6d1566 * 2 ^ 20160) +
          (0x13798622dbca8f03300000001c62ee88834e79db9 * 2 ^ 19968 +
            0x19b957c7d30fe8e3000000000c422217880ea8e05 * 2 ^ 19776))) +
      (((0x1215dcc7c40810f9e00000000db3db1b440418b76 * 2 ^ 19584 +
            0x1264f0d082376f4cd000000013f1cb593254e6f8a * 2 ^ 19392) +
          (0x9a071b1f5eacae55000000012c30a54848ba7d69 * 2 ^ 19200 +
            0x13460f1d46ffd64cc00000000f71bcc7af898cc38 * 2 ^ 19008)) +
        ((0x11755eb46d69a5976000000014113c1490cae0844 * 2 ^ 18816 +
            0x1391471f66e6afc24000000011b862ce790ce1f1c * 2 ^ 18624) +
          (0x1a938747da494e9f200000001132816dfead127e0 * 2 ^ 18432 +
            0x105bb61bc37e58e640000000139386cfae57fdf27 * 2 ^ 18240)))) +
    ((((0xd866dba83d86b5e600000000f5790f3004292592 * 2 ^ 18048 +
            0xe56e5186577d32e900000001460803d72642933c * 2 ^ 17856) +
          (0xf6de29435e5726ff00000001c6bd5a9f6ff1ba6f * 2 ^ 17664 +
            0x18b35d12cc5d0b93b00000000be98ce5ad42d2ce0 * 2 ^ 17472)) +
        ((0x1a5f0b014ecd6413300000000df6496262bbbaf82 * 2 ^ 17280 +
            0x12ebcff034e64b3d9000000016414cbb3fa2fcaaa * 2 ^ 17088) +
          (0x11f3f1d493b914eaa00000001be123aedcd267fba * 2 ^ 16896 +
            0x118557c36e108510700000001031c2a047d3561ab * 2 ^ 16704))) +
      (((0xdc1f737e214671aa00000002118d365e65caf1d2 * 2 ^ 16512 +
            0x1d06d2839dc792683000000012c98142ac8b6ab9b * 2 ^ 16320) +
          (0x1a066ea11cd0fce9400000001046ea96248eda5c4 * 2 ^ 16128 +
            0x105b144cb3f6ccf66000000004ef1a0ccf823214e * 2 ^ 15936)) +
        ((0xcf29624e80efc1ac000000008c546725bd6867c4 * 2 ^ 15744 +
            0x12c30fb5fda64387d00000000a5feb69f2a0a607b * 2 ^ 15552) +
          (0x1a4fce3406af094ae0000000182a3529bca798286 * 2 ^ 15360 +
            0x1ab81a2a236d18709000000015243ce8eb1fd3de6 * 2 ^ 15168)))))

/-- Nonzero terms of the shared mesh integer, starting at term 32. -/
private def meshWeights14Part1 : ℤ :=
  (((((0x135c6b13e9cc8fc39000000018863b76ce744623b * 2 ^ 14976 +
            0xc25af2777394aae900000001d523f74dc0fe2070 * 2 ^ 14784) +
          (0x1fda27d0d941427490000000170e30ec7a4b3f2ff * 2 ^ 14592 +
            0xe76d673c08b7bccc000000006434874fd382744a * 2 ^ 14400)) +
        ((0x17b1821184a95bdf5000000011e16801880a1a805 * 2 ^ 14208 +
            0x5f46009aeef1338e000000015b3628ebeb348e03 * 2 ^ 14016) +
          (0x18f505d5d56551bb50000000123cd4985cf876e51 * 2 ^ 13824 +
            0x194d541706d187ec500000001d21e2c7681bba346 * 2 ^ 13632))) +
      (((0x191245aefe4d6ec6900000001ca055b10c3e58f38 * 2 ^ 13440 +
            0xe8af254171aa844d0000000160ba6684557f8457 * 2 ^ 13248) +
          (0x17f6f1e414da04cae0000000185fbf2820ab7d954 * 2 ^ 13056 +
            0x155c7d20b9f4d47ae000000011b6ba6d3987f52d6 * 2 ^ 12864)) +
        ((0x19c0718f5b459750c00000000fa4d3667ecd74735 * 2 ^ 12672 +
            0xa9c9aae7d9ab515b0000000061684201bff779bf * 2 ^ 12480) +
          (0x13d438c9d7828de63000000016fadbcddd03fd73f * 2 ^ 12288 +
            0xc955df5c8e86f608000000011489b06fb4a37035 * 2 ^ 12096)))) +
    ((((0xec69541b6ddf7a9f00000001072caa90abe8f278 * 2 ^ 11904 +
            0x15e413827ba7a2755000000011f60345ec95f3c30 * 2 ^ 11712) +
          (0xc84d395b2d92508300000001957b0510b0ebaa70 * 2 ^ 11520 +
            0x15fc3c8a7ec923b32000000011bf9e419fb85debb * 2 ^ 11328)) +
        ((0x1801f6d389db7a3fe0000000116e68164ac96f545 * 2 ^ 11136 +
            0xe83492399f3926cc000000015dd3dbca527c28c6 * 2 ^ 10944) +
          (0x197053f1a4f323b3400000001712509b9b8e801ca * 2 ^ 10752 +
            0x13b627824577bf0e20000000147013170a743161e * 2 ^ 10560))) +
      (((0x1e6af2b4ed61a6aba0000000171a19c355f26c51d * 2 ^ 10368 +
            0xe8a577733b5f7bf400000001aaaf7a11ad6f4068 * 2 ^ 10176) +
          (0xf5b4cce5f2d2a92500000000951126a2a97fbee9 * 2 ^ 9984 +
            0xba32dbda412b0e2500000000e73b7748ec6490e0 * 2 ^ 9792)) +
        ((0xb7896d36cb556a5200000000990096ffbff1f08a * 2 ^ 9600 +
            0x1c6e6b03e0dd5209700000000e3434e5798cbfdca * 2 ^ 9408) +
          (0x10b288d2c73f349e9000000014ddcd153df5edb07 * 2 ^ 9216 +
            0xd993d957e98bd3d80000000191ccfd47bea26ee2 * 2 ^ 9024)))))

/-- Nonzero terms of the shared mesh integer, starting at term 64. -/
private def meshWeights14Part2 : ℤ :=
  (((((0x1a3636bdccbd92ea8000000016db1b65016a497d7 * 2 ^ 8832 +
            0x48b2897a361441f100000000a8b744190671a27b * 2 ^ 8640) +
          (0x17ce7338b3740853f00000001b1efd2378129c54e * 2 ^ 8448 +
            0xed9e9a591e6d0c800000000127ef7515891482f6 * 2 ^ 8256)) +
        ((0xe5f5f7fd90098f33000000015069693a087b8345 * 2 ^ 8064 +
            0x14491b0bb5ad2a0be000000017934f8999219c9d3 * 2 ^ 7872) +
          (0x10d7a3e6b704896ac0000000136eac6bf52f85e33 * 2 ^ 7680 +
            0xfef50be7ab9d2c2f000000008a33b193860b6202 * 2 ^ 7488))) +
      (((0xf41089a65ddeb542000000013be3d6a95c473e40 * 2 ^ 7296 +
            0x18332975dddcaa0b4000000015a56f686968edf41 * 2 ^ 7104) +
          (0x5bd7a70cd36f729c00000000b1b614b5cdf4bae5 * 2 ^ 6912 +
            0x19c9895a26e856e190000000133630ac17cacc8ac * 2 ^ 6720)) +
        ((0x1227ed2f4b2226f860000000106e3d1210ac8fc5f * 2 ^ 6528 +
            0x79bfba90490de61000000001206ace68aa34146f * 2 ^ 6336) +
          (0x1840b5b8b2d24abed00000000fbc3af5f93c7aaa5 * 2 ^ 6144 +
            0x155ff10d945733ee900000000e4a54317a17cf76c * 2 ^ 5952)))) +
    ((((0x1b8113860e8704ba20000000149c764a4612f47a1 * 2 ^ 5760 +
            0x159e4a0f6369c480d00000001b69123267921e47e * 2 ^ 5568) +
          (0x16323be286d6a5eb100000001a79a27a29b2ecccc * 2 ^ 5376 +
            0x160d37989f8bb61d300000000d04d38dab1fba039 * 2 ^ 5184)) +
        ((0xa4719be3d4c3ad200000000130a332ecab779f0d * 2 ^ 4992 +
            0x1b365edf7860ebd1200000000ccd546bc3872ece1 * 2 ^ 4800) +
          (0xf4e775f98cd530800000000109379a2994fb3f42 * 2 ^ 4608 +
            0x14c4ab498bd0ddfd9000000013904180208ead21b * 2 ^ 4416))) +
      (((0xdea504af484a4fab0000000151c455b69a3bf822 * 2 ^ 4224 +
            0x15285e218dc7caabd000000016b51fa1c91cf3dcb * 2 ^ 4032) +
          (0xc8c31a13bc4700670000000155736e416896cf89 * 2 ^ 3840 +
            0x9c27d1aabeafd1b9000000019a383e8a9387e9bf * 2 ^ 3648)) +
        ((0x11fb28352b151a51c0000000163c77297b36cd551 * 2 ^ 3456 +
            0x1b460d912dff4670b000000011a26b03dab696de2 * 2 ^ 3264) +
          (0xd35ec822bb9a42eb0000000153dda4c994acf7f7 * 2 ^ 3072 +
            0x14e6071377b494c0300000000bf3632b807621eab * 2 ^ 2880)))))

/-- Nonzero terms of the shared mesh integer, starting at term 96. -/
private def meshWeights14Part3 : ℤ :=
  (((0x1321b3d78739c82bd000000015ca3b660f80b4920 * 2 ^ 2688 +
        (0xba2099cbb50d2098000000005c8c3ca154e12861 * 2 ^ 2496 +
          0xa8bac32ad0ba8ada00000001ac73e8d7524918bb * 2 ^ 2304)) +
      ((0xf0e0b19089d6276900000001644a14e8b51f5592 * 2 ^ 2112 +
          0x1288ce12de4265f1100000001137d866c858a8f85 * 2 ^ 1920) +
        (0x152011d8d1b9d3e97000000007ef0f1c01c805354 * 2 ^ 1728 +
          0x150f718a334aae5ef000000011977ded5be653f2f * 2 ^ 1536))) +
    (((0xd32696780891ee02000000015d0eb98a41289838 * 2 ^ 1344 +
          0x116472f1babe8247c000000017fbe41fb93045a6b * 2 ^ 1152) +
        (0x7e3d7b11d4aacb8c00000000ea4443e43ae9a07f * 2 ^ 960 +
          0x12eb6a68708c58a0f00000000c96cb0fe6932eef4 * 2 ^ 768)) +
      ((0x1024b57da779b4d30000000025d79598b85631377 * 2 ^ 576 +
          0x1dc3a6a4a7cde8166000000019c3708d98909fccf * 2 ^ 384) +
        (0x26fe0b212e8d2c67a000000016e4448b7524608a8 * 2 ^ 192 +
          0x6b54ca953b9fed8800000000109e81d1c309283f * 2 ^ 0))))

/-- Packed direct weights in radix 2^96, before restoring the mesh offset. -/
def meshWeights14 : ℤ :=
  ((meshWeights14Part0 + meshWeights14Part1) + (meshWeights14Part2 + meshWeights14Part3))

/-- Verify all 711 records of batch 14, including the weight sum,
the packed contributions, and the rounding allowance, by kernel reduction. -/
theorem mesh_weights_14 :
    slotSummary 12 57344 0 =
      shiftSummary 37307 (4804965618647071731101, meshWeights14, 522789729) := by
  have h : slotSummary 12 57344 37307 = (4804965618647071731101, meshWeights14, 522789729) := by
    decide +kernel
  rw [slot_summary_shift 12 57344 37307
      (by
        rw [h]; decide),
    h]

end PseudoPrime.PrimeTestBounds.MillerRabin
