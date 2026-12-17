/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortBandTrack
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortBandPhaseRows
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortBandBox25
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortLowRow25

/-! # Correction samples and cell bounds for row 25 -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Signed correction samples at knots 0 to 1210 on row 25.
The lowest 27 bits encode the origin. Each digit has bias 2^26
and represents a multiple of one hundred-millionth. -/
def bandSamples25 : ℤ :=
  (((((((0x0000000000000000010000002000000400000080000010000002000000400000 * 2 ^ 256 +
                            0x0800000100000020000004000000800000100000020000004000000800000100) *
                          2 ^ 512 +
                        (0x0000200000040000008000001000000200000040000008000001000000200000 *
                            2 ^ 256 +
                          0x0400000080000010000002000000400000080000010000002000000400000080)) *
                      2 ^ 1024 +
                    ((0x0000100000020000004000000800000100000020000004000000800000100000 * 2 ^ 256 +
                          0x0200000040000008000001000000200000040000008000001000000200000040) *
                        2 ^ 512 +
                      (0x0000080000010000002000000400000080000010000002000000400000080000 *
                          2 ^ 256 +
                        0x0100000020000004000000800000100000020000004000000800000100000020))) *
                  2 ^ 2048 +
                (((0x0000040000008000001000000200000040000008000001000000200000040000 * 2 ^ 256 +
                          0x0080000010000002000000400000080000010000002000000400000080000010) *
                        2 ^ 512 +
                      (0x0000020000004000000800000100000020000004000000800000100000020000 *
                          2 ^ 256 +
                        0x0040000008000001000000200000040000008000001000000200000040000008)) *
                    2 ^ 1024 +
                  ((0x0000010000002000000400000080000010000002000000400000080000010000 * 2 ^ 256 +
                        0x0020000004000000800000100000020000003ffffff7fffffeffffffdffffffb) *
                      2 ^ 512 +
                    (0xffffff7fffffeffffffdffffffbffffff7fffffeffffffdffffffbffffff7fff * 2 ^ 256 +
                      0xffeffffffdffffffbffffff7fffffeffffff9ffffff3fffffe7fffffcffffff9)))) *
              2 ^ 4096 +
            ((((0xffffff3fffffe7fffffcffffff9ffffff3fffffe7fffffcffffff9ffffff3fff * 2 ^ 256 +
                          0xffe7fffffcffffff5fffffebfffffd7fffffaffffff5fffffebfffffd7fffffa) *
                        2 ^ 512 +
                      (0xffffff5fffffebfffffc7fffff8ffffff1fffffe3fffffc7fffff8fffffedfff *
                          2 ^ 256 +
                        0xffdbfffffb7fffff6fffffe9fffffd3fffffa7fffff2fffffe5fffffc3fffff8)) *
                    2 ^ 1024 +
                  ((0x7ffffeefffffddfffffb3fffff57ffffeafffffd1fffff9bfffff37ffffe4fff * 2 ^ 256 +
                        0xffc5fffff83ffffef7ffffdcfffffb5fffff63ffffeb7ffffd4fffffa5fffff4) *
                      2 ^ 512 +
                    (0x3ffffe77ffffccfffff95fffff23ffffe37ffffc4fffff85fffff03ffffdf7ff * 2 ^ 256 +
                      0xffbcfffff75ffffee3ffffdb7ffffb6fffff69ffffecbffffd97ffffb0fffff6))) *
                2 ^ 2048 +
              (((0x1ffffec3ffffd77ffffaefffff5dffffebbffffd77ffffb0fffff61ffffecbff * 2 ^ 256 +
                        0xffd97ffffb4fffff69ffffedbffffdc7ffffbafffff79ffffefbffffe07ffffc) *
                      2 ^ 512 +
                    (0x0fffff85fffff13ffffe37ffffc6fffff91fffff23ffffe47ffffc8fffff8dff * 2 ^ 256 +
                      0xfff13ffffe07ffffbcfffff71ffffecbffffd57ffffa0fffff29ffffe1bffffb)) *
                  2 ^ 1024 +
                ((0xc7ffff66ffffea1ffffcebffff8f7ffff00ffffdc1ffffaebffff487fffe62ff * 2 ^ 256 +
                      0xffc61ffff7dbfffedd7fffd76ffffa59ffff36bfffe417fffc22ffff779fffed) *
                    2 ^ 512 +
                  (0x2bfffd697fffa4effff385fffe4abfffc447fff7d8fffee39fffd953fffabf7f * 2 ^ 256 +
                    0xff49afffe74dfffca8bfff8c77fff06afffde65fffb7a3fff6447ffeb16fffd3))))) *
          2 ^ 8192 +
        (((((0x1dfff9fbbfff31c7ffe46afffc505fff8203ffef327ffdc2afffb3a9fff5d7bf * 2 ^ 256 +
                          0xfea657ffd214fff9e7dfff310bffe4927ffc5e0fff84edffefb8bffdd937ffb7) *
                        2 ^ 512 +
                      (0x3efff6659ffebbb3ffd53e7ffa5dcfff4215ffe7013ffcb657ff915afff1765f *
                          2 ^ 256 +
                        0xfe1743ffbfd97ff7958ffee57dffdaf9bffb2657ff5d6affeab8dffd376bffa2)) *
                    2 ^ 1024 +
                  ((0xd27ff3d24ffe68adffcacebff90e67ff180affe1bedffc0e23ff7c617feeda2f * 2 ^ 256 +
                        0xfdc449ffb591bff65047febd64ffd60b9ffa8bb3ff4a887fe86c8ffcf021ff9a) *
                      2 ^ 512 +
                    (0x3a3ff2ca57fe4938ffc7159ff89e9bff0b117fe041cffbe32dff77a2bfee57b7 * 2 ^ 256 +
                      0xfdb6d8ffb4459ff633c3febb927fd60c2ffa9391ff4c8cbfe8d017fd0130ff9c))) *
                2 ^ 2048 +
              (((0xf79ff3368bfe596f7fc9770ff8f6a9ff17a1bfe20837fc22ccff807b5fef90ab * 2 ^ 256 +
                        0xfde1dd7fba288ff7011dfed7733fd9d1e7fb15deff5e159feb2a9bfd51e37fa7) *
                      2 ^ 512 +
                    (0xc0aff4a6ddfe8a7c3fcffc67f9d440ff3500dfe5eb73fca6607f91daeff1db45 * 2 ^ 256 +
                      0xfe2f26bfc45497f85784ff046e1fdfb94bfbdc137f780e8fee912dfdc3cb3fb6)) *
                  2 ^ 1024 +
                ((0xa537f69902fecb875fd87933faef9b7f59ef2feabafdfd46b53fa6b7a7f491da * 2 ^ 256 +
                      0xfe89701fd00f93f9dd817f370d8fe64ac1fcb6263f9453f7f23b0afe3d479fc6) *
                    2 ^ 512 +
                  (0x6043f8a2417f0ef8cfe13261fc10593f7f4157ef8d7cfde62adfbb4ed3f73a4a * 2 ^ 256 +
                    0x7ee13f4fdb6399fb53873f6746f7ec8210fd83361faebee3f5a2127ead6f2fd4)))) *
            2 ^ 4096 +
          ((((0xd041fa7de9bf4c2c37e911b8fd13879fa09433f3d6127e73184fcd6a51f98dc2 * 2 ^ 256 +
                        0xbf2db947e5357efc96415f90b323f1d2da7e31cccfc52419f8815cbf0bb7c7e0) *
                      2 ^ 512 +
                    (0xe69efc0a8c1f7f00e3ef95137de9226fbbf069f75713bee5f397dc1e9afb6f98 * 2 ^ 256 +
                      0xdf6b63c3ed198c7d98b3afb1c2a9f60d583ebc3af7d6d74afac4a49f55c393ea)) *
                  2 ^ 1024 +
                ((0x5d467d40218fa68f09f4a2b3be8e5fb7d10af4fa08f99f3e09dbe75d7a7cdf14 * 2 ^ 256 +
                      0x0f9a4ab5f315d03e5c3767cab460f93bf31f242253e417a77c753c6f8cebf5f1) *
                    2 ^ 512 +
                  (0x657abe259c87c3ceecf85cffdf07fb0be0899c7c0255cf7e6a5def90ab3dea6e * 2 ^ 256 +
                    0xa7bc56a6f76ba3dee984fbdcb1817b8626cf6ebeeded9688bdaa9377b4485af6))) *
              2 ^ 2048 +
            (((0x677c5ec8b42bd88de77b0082cf5de44deb766ebd65f747aba1aef550419ea580 * 2 ^ 256 +
                      0x13d41dc97a714b8f4bd6e9e92ff23d1c8da7a26134f425c99e7fe3f3cf60a179) *
                    2 ^ 512 +
                  (0xd871ef389525e6c2e7bcce5227988680f2e80ade57df1bca56697935f78f241f * 2 ^ 256 +
                    0x75e42f66bc7b48c78e1234f1971e5e2d7543c4ffa97889ef8f0e7889e175cdbc)) *
                2 ^ 1024 +
              ((0x237e97830618f033415e00aeabbf5d7d77d47fcef7a565de96c7bbc70a177765 * 2 ^ 256 +
                    0x22eebcd7ddd19863b9719b7715e18edfad85db934dbb660bb76b3386ed346d5d) *
                  2 ^ 512 +
                (0xa0448bb33e5b764e624ec69ae9d86ca9bb00adf75e76c2eb9ab65d6cca5bacc6 * 2 ^ 256 +
                  0xb7757e642eac7a25d52478ba9725d751359ce9f0919d37463ba60e5474a65dee)))))) *
      2 ^ 16384 +
    ((((((0x915a6dd1bcacba29b2c743782ce83706dcffd9e39f197c73c6dbee754d95ce37 * 2 ^ 256 +
                          0x89b9b89ea73547dce66f489cc6ac4397ed2372e07eee586815ca97a939443e07) *
                        2 ^ 512 +
                      (0x26af64e49ab31c8be983908ee271f3fcce3ac0f9c6dff6b8ccef8717bac2e2ba *
                          2 ^ 256 +
                        0xcb1c4fc2eb8904f771021fae1c71cdc313aeb8531bf7087738e0d13e1c126eb3)) *
                    2 ^ 1024 +
                  ((0x81563b700bc54dfd96a1bf365c37d735e6f8f33cdedfdf1bd427e3798a236f11 * 2 ^ 256 +
                        0xde8dde4dd1bb4bd3b759b916e93e6cdce8a6db952e1b71a8b46e156e4dbeb801) *
                      2 ^ 512 +
                    (0xb75832b6db2a36d96980daedb01b55c53b69ba7b6d17880d9ef7e9b35fd7b65c * 2 ^ 256 +
                      0x1626c98634d8f1365b16353361c8856c194f6d7f3235af675fb5dd1186b9a734))) *
                2 ^ 2048 +
              (((0xd6f5931ad6c99b59dc536b1bf64d5f8d51ab73a0355eb796a9e00ad4fd3a5a97 * 2 ^ 256 +
                        0xd15351ffce6a20bb2d403149a7899e34e1a9e69a44fad30ab75a599e2b4a3d39) *
                      2 ^ 512 +
                    (0x6928e80d214779a3ae8c34668f568aeaf2d120aa9a1c846b429f286835d00d02 * 2 ^ 256 +
                      0xfa6d9fe7bfb3ee12f67be768cf41c419e0da5b3b306a6748ce4ce575a59c3aaa)) *
                  2 ^ 1024 +
                ((0x3378e3966d503acd70c199a6f7d333fbff6663432cc8e53998acd23307b2165f * 2 ^ 256 +
                      0x3b94cbb069596f35b32d0d05658692ccad75c19543cbb29b311651bfc8ca0385) *
                    2 ^ 512 +
                  (0x9939ed5b266eaa64b4230c9353ed92052cb234136644f330c86ce19907782320 * 2 ^ 256 +
                    0x2c1863ed58ec7aac5d8ef68731d30b1638ec0cc6ef4458d82ecb1a5063633396)))) *
            2 ^ 4096 +
          ((((0x8c63ab458c1d60b178c8862dc058c58d6c98ac690314e67a628838ec4e7c2d89 * 2 ^ 256 +
                        0x7f263125f8e62385b0c44a0b98847cb30ff91461ec95ec3b49a9872125b0db45) *
                      2 ^ 512 +
                    (0x761a5128c327c15860bd8b0b929c6161f96c2a3d0d850884b0995226123724c2 * 2 ^ 256 +
                      0x2917d8417c6b07bd2060e9a3ec1b7e31833a373060bc860b4b3ec1507dd82706)) *
                  2 ^ 1024 +
                ((0xb30482406084c72c0f331581baf4b0321a9605a014c0a043d811a5f301eb1a60 * 2 ^ 256 +
                      0x3484ec057fa5808f32b00df9e6014732c01a9658019f1b00003a5ff9ec4bfe85) *
                    2 ^ 512 +
                  (0x797fbb19aff4de45fe50eabfc17a57f73222fec98a5fd5f7abfa63857f427daf * 2 ^ 256 +
                    0xe740c5fccc30bf96c897f29972fe4e3f5fc98aebf935e97f28d52fe58eb5fcc6))) *
              2 ^ 2048 +
            (((0x7ebf9c2a57f40962fe94cb5fd5710bfb15997f71332ff028d5fe4bb6bfd31517 * 2 ^ 256 +
                      0xfbafd2ffa2cf5ffa5aac001839801e3eb0076236016604c03cc71809b3a3017d) *
                    2 ^ 512 +
                  (0x0a6038dc0c084fe581322ab02b7f66061dbcc0da43d81e344304274c60916b8c * 2 ^ 256 +
                    0x13cae582aeb2305cb5e60c7950c1ac509839497b07a46e6104600c2293998495)) *
                2 ^ 1024 +
              ((0x10309b2ae6147d24c2b373185b02db0bf6406191ef6c34b03586e5fab0e6f336 * 2 ^ 256 +
                    0x1e2b8ec3efec58836783111d85623a2dcc4a22b189a19eb14012162984b0c561) *
                  2 ^ 512 +
                (0xb858b275d31719e462fd0b8c62e8898cc79ab1a67936368678c7088b98e8233b * 2 ^ 256 +
                  0x1de9e663da552c7efabd9056fbb21a07e6452c84c8e3d059245bd3258aeb64d1))))) *
        2 ^ 8192 +
      (((((0xb22c9e4da9944e39b29a8ab655701ecaf2a7196702832df92865e2a44cc0d0e9 * 2 ^ 256 +
                        0x98ab36b327bba6674838cd33e419aff0a3372fa4670c878ce66f699d6b3cb3c1) *
                      2 ^ 512 +
                    (0x41767aa95ecfa60fd9fef60b412833684e91ed0f0f51a28afdb466b0168f85c6 * 2 ^ 256 +
                      0xd24766da53d92b4bdb7c69a7d3ad3a920da8069435178896a5cd40d515da5aae)) *
                  2 ^ 1024 +
                ((0x56f35740fb6b17376d68d45dadd98635d33946bd6d52d80f11db0e233b634f04 * 2 ^ 256 +
                      0x6c9b830d99ae75b3fec7b6991e76d6513cdb306c1b72e8b36ffaca6e3358cdcc) *
                    2 ^ 512 +
                  (0xf40dba70be37688296f0620ade77025bdc49737d386f6fdd386e027491c12946 * 2 ^ 256 +
                    0xb8409f570b86aae1dfaa1c49df2b8afb067197808e39fb59c821bbb9209df727))) *
              2 ^ 2048 +
            (((0xa40ae566f91cbb3b9b9934ab7360708e734fd9cf52fdba079897449d34e90949 * 2 ^ 256 +
                      0x5d2fe913a7d68a75362aaeae35e9d6b578baf49b2762536cecc2bc9da76b0bb6) *
                    2 ^ 512 +
                  (0xd0f87716b60eea6e01de41303be6a47780a65af08f425e213e93c61381790001 * 2 ^ 256 +
                    0x6f27b5a1e5edc83cdca7a79f7438f46a9b9e9cdb3bd58cff7aefe56f65c78ded)) *
                2 ^ 1024 +
              ((0xb28f3dd58d37be99f2f850619f19b393e52bb27ce427efa45c39f5868bbed034 * 2 ^ 256 +
                    0xf7ddf35efc3c0b1f9735e3f4dd587eda7e8fe32a25fd6085bfcb7737fd5b6b00) *
                  2 ^ 512 +
                (0x28f2a014cd3c048f4280d0927021e63e05371740c626581cac5704125da091e1 * 2 ^ 256 +
                  0xe4142e7582c402d060445a0d00b5c1bf10c83bbfdd07f382610dda9423a7c084)))) *
          2 ^ 4096 +
        ((((0xb269309df79214b3c3c2b502885a6f7d0bc78fe1881d0c32e7db86995c70dab2 * 2 ^ 256 +
                      0xc21c469c43a6c7187894a30f89b422000f2441db83887674711628f223afa1c4) *
                    2 ^ 512 +
                  (0x932af89608ef133524a27517ac506f978a474e11500dd62ae54f4578fe18b2a6 * 2 ^ 256 +
                    0x6916c523e2e69f4c5e91388c098e5188164231de43c65714f8ce47bf1a350b63)) *
                2 ^ 1024 +
              ((0x54118c6c2de28dbae6d1bdf89a389154472c4b38e8c87f1d8050e3bcddb47933 * 2 ^ 256 +
                    0x8f8f5918f1f16d563ef597c7f784e902055520a28e642077a48590d390e1f992) *
                  2 ^ 512 +
                (0x222f66450278c8b7b0b919dc4323978aa47e58ec9134f5925374f24ffcba4aaf * 2 ^ 256 +
                  0xc0c96bc989302cdb265b3e24d601849c101093ab92127a96a24ff5a8ca12d859))) *
            2 ^ 2048 +
          (((0x44d87928e9dbe526f8c4a6132f94e875d2a1c23e54cce5caabf5a957c2712b3f * 2 ^ 256 +
                    0xd72570ce14af306396086732c548f6592eb54b364b9968d04d2d59eaa5b319fc) *
                  2 ^ 512 +
                (0xb75ae09709d112e4f8c65d14eacbb1170977e9f92f351d65ed7ea4be871697eb * 2 ^ 256 +
                  0x46b300a4b66079fccc1ba94984f9f530cec9e61fa8bcc4aac498ab8593182526)) *
              2 ^ 1024 +
            ((0x63590ccc7569698fed7f3224a3a649500cc9bd13994978732b582e65adf54cbd * 2 ^ 256 +
                  0xd5b998b4bb3334bb266a3834cdb6a899c439f33a21e6677551ccf484b99f42e1) *
                2 ^ 512 +
              (0x33fd83e6823134d091b39a1b16b3446caa68ac884d192669a38e55347dd72691 * 2 ^ 256 +
                0x17dcd24a049a4d8f134a295a6951cecd2b84b9a590c534b4f82696d634d2dd12)))))))

-- The kernel follows 1210 checks plus the terminal 390-step suffix.
set_option maxRecDepth 16000 in
private theorem track_check : bandBox25.track lowRow25 bandPhase25 bandSamples25 0 1210 := by
  decide +kernel

/-- All knots of the direct prefix on row 25 have error at most
10^(-8) and the curvature between consecutive knots is at most 1/8. -/
theorem band_track_25 {a : ℝ} (ha : a ∈ Set.Icc (bandLeft25 : ℝ) (bandRight25 : ℝ)) :
    BandTrack lowRow25 a bandSamples25 0 := by
  exact (band_box_25 ha).track_all low_row_25_valid (by decide +kernel) band_phase_25 ha track_check

end PseudoPrime.PrimeTestBounds.MillerRabin
