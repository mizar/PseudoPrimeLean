/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortBandTrack
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortBandPhaseRows
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortBandBox34
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortLowRow34

/-! # Correction samples and cell bounds for row 34 -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Signed correction samples at knots 0 to 1210 on row 34.
The lowest 27 bits encode the origin. Each digit has bias 2^26
and represents a multiple of one hundred-millionth. -/
def bandSamples34 : ℤ :=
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
                      (0x00000200000040000008000001000000200000040000008000000ffffffdffff *
                          2 ^ 256 +
                        0xffbffffff7fffffeffffffdffffffbffffff7fffffeffffffdffffffbffffff7)) *
                    2 ^ 1024 +
                  ((0xfffffeffffffdffffffbffffff7fffffeffffffdffffffbffffff7fffffeffff * 2 ^ 256 +
                        0xffdffffffbffffff7fffffeffffffdffffffbffffff7fffffeffffffdffffffb) *
                      2 ^ 512 +
                    (0xffffff7fffffeffffffdffffffbfffffe7fffffcffffff9ffffff3fffffe7fff * 2 ^ 256 +
                      0xffcffffff9fffffebfffffd7fffffaffffff5fffffe3fffffc7fffff8ffffff1)))) *
              2 ^ 4096 +
            ((((0xfffffdbfffffb7fffff4fffffe9fffffcbfffff97fffff2fffffe1fffffbbfff * 2 ^ 256 +
                          0xff77ffffecfffffd9fffffabfffff47ffffe8fffffcdfffff93fffff27ffffe2) *
                        2 ^ 512 +
                      (0xfffffc1fffff83ffffef7ffffdcfffffb9fffff6bffffec7ffffd8fffffadfff *
                          2 ^ 256 +
                        0xff5bffffea7ffffd4fffffa5fffff4bffffe87ffffd0fffffa1fffff43ffffe8)) *
                    2 ^ 1024 +
                  ((0x7ffffd0fffffa1fffff43ffffe87ffffd2fffffa5fffff4bffffea7ffffd4fff * 2 ^ 256 +
                        0xffadfffff63ffffec7ffffdafffffb9fffff73ffffef7ffffe0fffffc5fffff8) *
                      2 ^ 512 +
                    (0xbfffff27ffffe4fffffc9fffff93fffff27ffffe4fffffc5fffff83ffffef7ff * 2 ^ 256 +
                      0xffdafffffadfffff43ffffe47ffffc0fffff6dffffeb3ffffcf7ffff90ffffef))) *
                2 ^ 2048 +
              (((0xdffffdabffffaa7ffff3cffffe41ffffc03ffff6f7fffeb8ffffd1dffff983ff * 2 ^ 256 +
                        0xff167fffdf6ffffb71ffff5dbfffe977fffce0ffff919ffff0c3fffde67fffb6) *
                      2 ^ 512 +
                    (0x2ffff5e1fffe9d3fffcf87fff962ffff195fffe0a3fffbbd7fff6c2fffebf9ff * 2 ^ 256 +
                      0xfd4abfffa267fff35efffe4c9fffc563fff81f7ffef14fffdbb1fffb22bfff59)) *
                  2 ^ 1024 +
                ((0x57ffe9b8fffd061fff9a53fff2717ffe31afffc275fff7d13ffee997ffdb08ff * 2 ^ 256 +
                      0xfb189fff598bffe9f27ffd14afff9d21fff2ee3ffe45f7ffc5a2fff84c9ffefc) *
                    2 ^ 512 +
                  (0x0bffddbd7ffb7cefff67f5ffebffbffd5ec7ffa786fff4615ffe7983ffccc47f * 2 ^ 256 +
                    0xf9480fff1e8dffe276bffc21e7ff7e66ffef0b9ffdc863ffb5ce7ff64e6ffebb))))) *
          2 ^ 8192 +
        (((((0xe5ffd5b0bffa7a97ff47a0ffe7f5dffcdddbff977c7ff2636ffe3a51ffc4f4bf * 2 ^ 256 +
                          0xf85177ff003cffdebf9ffbadabff70437fed54cffd9379ffaf753ff58c87fea4) *
                        2 ^ 512 +
                      (0xf2ffd2fe9ffa2a63ff3e6d7fe6eb8ffcc061ff94503ff20f37fe3222ffc43e1f *
                          2 ^ 256 +
                        0xf8453bff001d7fdeeb2ffbb969ff728fbfedba77fda3e0ffb1fedff5ee2bfeb3)) *
                    2 ^ 1024 +
                  ((0x4d7fd5126ffa7659ff4929bfe86ca7fcf5f6ff9bb8dff3140bfe55d57fc91baf * 2 ^ 256 +
                        0xf8ee61ff1702bfe20237fc23e0ff80dadfefa49bfde5677fbabccff71835feda) *
                      2 ^ 512 +
                    (0xeebfda5547fb28e0ff60cc1feb8c9bfd5f987fa9a7aff4ea09fe93b23fd13e37 * 2 ^ 256 +
                      0xf9fffaff3aec1fe6b7ebfcc1e07f958b4ff259a1fe4004bfc693c7f8a400ff0e))) *
                2 ^ 2048 +
              (((0x94dfe111a3fc09a27f7e134fef5c75fdde93bfba2b97f70fa2fedb1b5fda845b * 2 ^ 256 +
                        0xfb342c7f62e98febe7b1fd6e04bfabda17f53d6afe9fd09fd2fa3bfa3ec27f43) *
                      2 ^ 512 +
                    (0xb64fe7f059fcecf6bf9b7347f327d6fe5c041fca5d13f9269f7f2020efe36b5d * 2 ^ 256 +
                      0xfc5a073f88cac7f0c95afe0f049fc096cbf7e9007ef7d0efde4dadfbb3d5bf73)) *
                  2 ^ 1024 +
                ((0xb467ee1c76fdb8221fb5916bf683267eca6eafd88c59faf9043f5c04b7eb1bba * 2 ^ 256 +
                      0xfd56af5fa9374bf4f2617e97a44fd21cb1fa283ebf419147e7c1e0fcea03df9b) *
                    2 ^ 512 +
                  (0x738bf334137e5f1ecfcaf45df9403b3f243117e409ccfc717d9f8c31fbf145bf * 2 ^ 256 +
                    0x7e208eafc30985f83fc0bf03bd37dfeeb0fbec839f7b5f9bef25087ddba92fba)))) *
            2 ^ 4096 +
          ((((0x52e1f725a93ee01177db6c0afb5a871f68eadbeccfc07d90296fb0c7edf5f0e7 * 2 ^ 256 +
                        0xbeb90c67d67dbefabb065f54c3a3ea43ee7d3dd0efa660fdf4a089be8e9047d1) *
                      2 ^ 512 +
                    (0x2022fa0d8e5f3edbdbe77fd67ce4696f9b1761f333bebe608397cb5016f951bc * 2 ^ 256 +
                      0xdf27278be482037c83c54f8ee591f1a9d93e2ed137c50b0ef887431f0d9d23e1)) *
                  2 ^ 1024 +
                ((0x494c7c1bc0cf81c745f002563df96977be4f24f7ade75ef235c3ddd4e27bac43 * 2 ^ 256 +
                      0x6f73b98dee3cddbdc04217b71b2cf6c5869ed4ed73da24507b35402f64bb05ec) *
                    2 ^ 512 +
                  (0x5948bd835707af6ebef5ce175eb5c35bd6378a7ab6b72f54cbe5ea57a53d42aa * 2 ^ 256 +
                    0xc7a74a42f4c7aa1e94ba0bd20eee7a30b5cf43ee0de83836bcfe46c79eaf02f3))) *
              2 ^ 2048 +
            (((0xb26b5e71d783cdab4c79a3580f322539e5fb7b3cb63b97959f32f28ea55e4d25 * 2 ^ 256 +
                      0x7bc90de9790ec84f1f76ede3a22bbc6aa1678c1df0f15cc01e26b173c4388378) *
                    2 ^ 512 +
                  (0x73404f0beaa9e12d3ebc1b97d7822f56f01d425dfe8cb3bf2d5777d1094ef789 * 2 ^ 256 +
                    0xcdde9de93bc946a777d876eed0d21dd4cc8bb9ef1a77287c6ee25fb9dbf59ebb)) *
                2 ^ 1024 +
              ((0x73dd276d1f5ced78351da98a2bb48103767a022ecc79c1d936113b1b9297620b * 2 ^ 256 +
                    0x10ec14501d7ce2a3aee6c575c612ceb5e729d661313ac0a61756a392eaa6271d) *
                  2 ^ 512 +
                (0x4ef6eba9248e750d364e9eb92dd3792dba635e574af1d8e92edcdd1febdba33f * 2 ^ 256 +
                  0x077450034e8702ddd08070ba0409a73effcae7afb11cefe9db9d3b4d738f1f8e)))))) *
      2 ^ 16384 +
    ((((((0x6ed92dcd799eb9a2fd6732d82ee62a015cbf1d13971ef172cb3eae5652c9ca67 * 2 ^ 256 +
                          0x95394096072686b2e49f45dc8db4eb90efef720521ee3d8809c74d6538dd36a7) *
                        2 ^ 512 +
                      (0x1a17d0e311111c5be4238ab4aa713d974e2492ddc42e53387948870d98c6e181 *
                          2 ^ 256 +
                        0x0e5c29e0738473e6707578ae0b8eb5c10dd1b8153aa701178edff0ff1bf7e26b)) *
                    2 ^ 1024 +
                  ((0x7e34bf6fadaaadf2984dbdef7eb7b18156f4a2c4de62b95bc6252377fea16ee7 * 2 ^ 256 +
                        0x1c4dd9cda5bad71d374e95b6e8499cdcd8261b94e5e371d93f6e22c4adc14dc5) *
                      2 ^ 512 +
                    (0xb7c89436ecf4e6dc1bcedb533d9b64640b6bcc8b6d61a2eda938b1b4c7e6368d * 2 ^ 256 +
                      0x1fb6d0297cd9d6065b34e08365e0a86ca4bc8d91af21b1d92d362f99c6c48328))) *
                2 ^ 2048 +
              (((0xd862915b069da3601de56bed1b8d7ad279af009735d4e916b93996d6faf85ad9 * 2 ^ 256 +
                        0xdeb35a8caf6b3bce0d64c479ac425e357d94f6ae5db8d5a1599aaee78b553583) *
                      2 ^ 512 +
                    (0x6a91e3ed4fa725a9a2c3b52a25b6a40096d457d69a85fc6b5020e869f06ded3b * 2 ^ 256 +
                      0x9c9da7260a34db23969a3338d320905a5f61534b575e69587c0d28c6d1a4d06f)) *
                  2 ^ 1024 +
                ((0xb4911646910690d1fda3da3b59eb46e15668cb1bed17476da2a627344c83e688 * 2 ^ 256 +
                      0x8b5ad0f1281a1a28db42c7226849572d073f91a0ab53b40df06680d20acffd2a) *
                    2 ^ 512 +
                  (0x19fc0f9b3f10ea67d4322cf8cfb19ee3ff33d5dcc679eab2cf23aa99e14e0b3b * 2 ^ 256 +
                    0xc6a3676caa8cec175d9d5418b3a4c64673e4eace6699d9ca21f338effe6713b5)))) *
            2 ^ 4096 +
          ((((0x2ce135159bff6a337b25a66ecfb4cdc7d619b6c6c336945d66ca3d4cd846099a * 2 ^ 256 +
                        0xe99533596e566ab96acd492799a7752334baca6691224cd166059a160cb3400d) *
                      2 ^ 512 +
                    (0xd667afa2ccec3e199c62a33369ea6669374cccaf2999880db32f6b1665bf1ecc * 2 ^ 256 +
                      0xb2ad9995c15b32a7f0665340ecca39d199429c3327e58664f3aacc9dec5993bf)) *
                  2 ^ 1024 +
                ((0x83327a95664ff40cca1c5999487c3329d486655814ccaf4fd996874b32e70c66 * 2 ^ 256 +
                      0x5ff50ccc6b05999c2c333586f666f612cce80a199e3e6333f1f96683d62cd137) *
                    2 ^ 512 +
                  (0xd19a3fe2b34b426669d630cd492799ab05c3359f6866bc162cd8924d9b3587b3 * 2 ^ 256 +
                    0x6b42866dffbecdd38d59bcf96337f2c467091fece287799c7eb13395b8d67378))) *
              2 ^ 2048 +
            (((0xbece87f699d42ff33aeecc676b48ccef21ad9e1c9f33cacbe67a45d8cf66f259 * 2 ^ 256 +
                      0xf0bab33e959367e2d00cfe687da01037b40a9716826a4ad070e2da12a52b42e8) *
                    2 ^ 512 +
                  (0x71686fde0d10608da25a0434552a168be7dad1a5fb1a39f4f347e8026912832d * 2 ^ 256 +
                    0x250b89a4fa2eb4aa88a696beced3063d5a66a99b4d942069cab78d3c6819a7f0)) *
                2 ^ 1024 +
              ((0x7eb50aaa16a2ede0d4917ada98bc7b53ebdc6a985a2d5671b1ab3c56b5757936 * 2 ^ 256 +
                    0xb07238d64751dad020935aed7c6b7b30ad7320a5aedcb435ead406bf4760d827) *
                  2 ^ 512 +
                (0x2d5b0cc27362967a6c72e6cd926a01b2d02bb66a8b86cf6742da30445b4e882b * 2 ^ 256 +
                  0x6ae37b6d7f0e0db43f8db714e8b6f46376e0ca26dc6198db95512373d0536e9f))))) *
        2 ^ 8192 +
      (((((0x1dcdd88fc9bba8adb7881286f366acdeb9f85be0f6337d58036fd2728dff45dd * 2 ^ 256 +
                        0xc088d3b82542270731c8e137fadc3149938774b771184eae2849a5c5b24838cb) *
                      2 ^ 512 +
                    (0x8e671c1ecee3da03dc8616db921fc7726fd9ee537fb9cb2190b97a8657321f68 * 2 ^ 256 +
                      0xe69e429cdf23239d51bd73d8220e80c969d0d2cb3a31ac074923a4e982b25d3c)) *
                  2 ^ 1024 +
                ((0x2d03a9025375501b6eb004d9d6c1af3af074d7611a00ec851c9d9cecebb5287c * 2 ^ 256 +
                      0x76d6a14ee10d0ddce990bbb649e779ef6cefa3191e01150bc1ba69786a76cf13) *
                    2 ^ 512 +
                  (0xba09e34564bc828847938f5ef2da109e6851d3cead8f7a0a478f47e0f1e9cfc4 * 2 ^ 256 +
                    0xbd5481c7ade3def6273f9ed24a0bdbf6b37bb4a9cf7d542df082f2be2b7d47c8))) *
              2 ^ 2048 +
            (((0xd5a8f987b75f3e9f53e989f47d681e8fb3e395f758dfbf06b7d7e44c2efcf862 * 2 ^ 256 +
                      0x1facee4bf75ad37f2313efeb5c9dfe4b323fe564f8002dc5007605a01ccf2405) *
                    2 ^ 512 +
                  (0x5c4580e3e650238a9605534b40c6aff81c5fb103fd46e08dd6041380c182a8e2 * 2 ^ 256 +
                    0xd05c36e20c6a5041a9bc7838c64d078aada0ff937c21ba4a8470481095292a13)) *
                2 ^ 1024 +
              ((0x8930428da7b85545290b1aa9217195142ffa88863849d0ce27b61aa8aec37189 * 2 ^ 256 +
                    0x8871bf2b0ea99361e365c43e32d087ff11b106f79a21c16b445475388e16af12) *
                  2 ^ 512 +
                (0x33b6a2548eac4c543f89c2c2513f5d1a28cbe9c5357b28aa2db715b551e2c497 * 2 ^ 256 +
                  0x6c5a4fc78b8179b1771bde2fc09f4613a9a8c5e607192a9ce333070c6816458d)))) *
          2 ^ 4096 +
        ((((0x395331adf7563697f8c6ee0e58e121571c8fcea39f645c7598978ee86ab1e3b3 * 2 ^ 256 +
                      0x023d4a6747c3b788fbc1711fe121a40936cc82c7ac908cded21812c243d06948) *
                    2 ^ 512 +
                  (0x93b56915a867231ad8e47006fc8f949e9224d3724adb324a2296495d1b392eb8 * 2 ^ 256 +
                    0xb5263946a4d35f5c9bf0c793ae74d27bd20a5039a94a1f011946d5712938cfe5)) *
                2 ^ 1024 +
              ((0x32ccfca7cdd29527fa12aabe4e560e8acad884e95de26f2c15f2a58de00cb31d * 2 ^ 256 +
                    0xd4968fa7b2d768d65b9a5bcb88cba973c4752ecd4c25e42ca4bdd36297e3d253) *
                  2 ^ 512 +
                (0x019c7a60d6804c2f033988615f315b9be6354b6cc7e1a39922e15329267665bc * 2 ^ 256 +
                  0xabccca63099ba04933bdcb6680da2cd13c669a4b51934dd6c26a46e6cd5a2dd9))) *
            2 ^ 2048 +
          (((0xad69b935f0f0e6c67c7cd9d8389b5bb7736f804e6e6f9ccdddb2a9bda7c337f2 * 2 ^ 256 +
                    0x55e705dc54e1aa739c52c1f38df9627231a54e544e19cc463139bf7ae73eaaac) *
                  2 ^ 512 +
                (0xe8a9529d2f3bd3a91bda758849cebd6b49d932a93b561ba770a004eecc059df0 * 2 ^ 256 +
                  0x0f33c0c56a786f524f188529e45cc53cb434679b7cdcf40abd9e944673d4d7ee)) *
              2 ^ 1024 +
            ((0x7ae3094f652759edb6433dd804e7bf0a4cf85ebf9f1b0e93e539967ce047cfa2 * 2 ^ 256 +
                  0xef19f533113ec01467db1a5cfbc2749f83b933f1d5267e6479cfd18c39fac973) *
                2 ^ 512 +
              (0x3f6b3527ef888cfe31709fcdbdd3fa9a2e7f6da34ff0c1d9fe721f3fd88727fc * 2 ^ 256 +
                0x3a1cffa8839ff8bb73ff7d2a7ffa68d00066fa00284540077b28011e5d0025c0)))))))

-- The kernel follows 1210 checks plus the terminal 390-step suffix.
set_option maxRecDepth 16000 in
private theorem track_check : bandBox34.track lowRow34 bandPhase34 bandSamples34 0 1210 := by
  decide +kernel

/-- All knots of the direct prefix on row 34 have error at most
10^(-8) and the curvature between consecutive knots is at most 1/8. -/
theorem band_track_34 {a : ℝ} (ha : a ∈ Set.Icc (bandLeft34 : ℝ) (bandRight34 : ℝ)) :
    BandTrack lowRow34 a bandSamples34 0 := by
  exact (band_box_34 ha).track_all low_row_34_valid (by decide +kernel) band_phase_34 ha track_check

end PseudoPrime.PrimeTestBounds.MillerRabin
