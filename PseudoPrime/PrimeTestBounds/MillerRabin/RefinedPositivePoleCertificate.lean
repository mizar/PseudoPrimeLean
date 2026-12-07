/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedPoleCubicCheck
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedPoleCubicBlock0
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedPoleCubicBlock22528
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedPoleCubicBlock45056
import Mathlib.Tactic.NormNum

/-! # The certified cubic contribution to the positive pole -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The checked endpoints enclose the weighted sum on `[0, 2048)`. -/
private theorem cubic_block_0 :
    RefinedPoleCubicBlock 0 2048
      ⟨24372626422266465862649952221658965537589, 24372626422266477291396688791815493904242⟩
      ⟨26935917850591797805382924180091166642192, 26935917850591810987722109957974761868757⟩ :=
  refined_pole_cubic_checked (by decide) checked_cubic_0

/-- The checked endpoints enclose the weighted sum on `[2048, 4096)`. -/
private theorem cubic_block_2048 :
    RefinedPoleCubicBlock 2048 2048
      ⟨22053264349787359742225264336958011839305, 22053264349787369631754152747640053126608⟩
      ⟨24372626422266465862649952221658965537589, 24372626422266477291396688791815493904242⟩ :=
  refined_pole_cubic_checked (by decide) checked_cubic_2048

/-- The checked endpoints enclose the weighted sum on `[4096, 6144)`. -/
private theorem cubic_block_4096 :
    RefinedPoleCubicBlock 4096 2048
      ⟨19954618571629982606195644577772024196665, 19954618571629991145960792515489643296658⟩
      ⟨22053264349787359742225264336958011839305, 22053264349787369631754152747640053126608⟩ :=
  refined_pole_cubic_checked (by decide) checked_cubic_4096

/-- The checked endpoints enclose the weighted sum on `[6144, 8192)`. -/
private theorem cubic_block_6144 :
    RefinedPoleCubicBlock 6144 2048
      ⟨18055684876532320539202696468026680634758, 18055684876532327896539359938822199088462⟩
      ⟨19954618571629982606195644577772024196665, 19954618571629991145960792515489643296658⟩ :=
  refined_pole_cubic_checked (by decide) checked_cubic_6144

/-- The checked endpoints enclose the weighted sum on `[8192, 10240)`. -/
private theorem cubic_block_8192 :
    RefinedPoleCubicBlock 8192 2048
      ⟨16337456812448104678123300748745156319689, 16337456812448111000741991681855324184234⟩
      ⟨18055684876532320539202696468026680634758, 18055684876532327896539359938822199088462⟩ :=
  refined_pole_cubic_checked (by decide) checked_cubic_8192

/-- The checked endpoints enclose the weighted sum on `[10240, 12288)`. -/
private theorem cubic_block_10240 :
    RefinedPoleCubicBlock 10240 2048
      ⟨14782732702626822434529118664017589260522, 14782732702626827852735367665390524125756⟩
      ⟨16337456812448104678123300748745156319689, 16337456812448111000741991681855324184234⟩ :=
  refined_pole_cubic_checked (by decide) checked_cubic_10240

/-- The checked endpoints enclose the weighted sum on `[12288, 14336)`. -/
private theorem cubic_block_12288 :
    RefinedPoleCubicBlock 12288 2048
      ⟨13375962282234210990834650347993591379814, 13375962282234215619504142621397295074780⟩
      ⟨14782732702626822434529118664017589260522, 14782732702626827852735367665390524125756⟩ :=
  refined_pole_cubic_checked (by decide) checked_cubic_12288

/-- The checked endpoints enclose the weighted sum on `[14336, 16384)`. -/
private theorem cubic_block_14336 :
    RefinedPoleCubicBlock 14336 2048
      ⟨12102821914348241090383081193170991088072, 12102821914348245030719039796254637449851⟩
      ⟨13375962282234210990834650347993591379814, 13375962282234215619504142621397295074780⟩ :=
  refined_pole_cubic_checked (by decide) checked_cubic_14336

/-- The checked endpoints enclose the weighted sum on `[16384, 18432)`. -/
private theorem cubic_block_16384 :
    RefinedPoleCubicBlock 16384 2048
      ⟨10951321449175884682284447455632543201698, 10951321449175888023381915051382080167560⟩
      ⟨12102821914348241090383081193170991088072, 12102821914348245030719039796254637449851⟩ :=
  refined_pole_cubic_checked (by decide) checked_cubic_16384

/-- The checked endpoints enclose the weighted sum on `[18432, 20480)`. -/
private theorem cubic_block_18432 :
    RefinedPoleCubicBlock 18432 2048
      ⟨9911176849370910630554278354048300823226, 9911176849370913450753137946180271775775⟩
      ⟨10951321449175884682284447455632543201698, 10951321449175888023381915051382080167560⟩ :=
  refined_pole_cubic_checked (by decide) checked_cubic_18432

/-- The checked endpoints enclose the weighted sum on `[20480, 22528)`. -/
private theorem cubic_block_20480 :
    RefinedPoleCubicBlock 20480 2048
      ⟨8961484263617791098787347452946218347331, 8961484263617793466989104721743645827241⟩
      ⟨9911176849370910630554278354048300823226, 9911176849370913450753137946180271775775⟩ :=
  refined_pole_cubic_checked (by decide) checked_cubic_20480

/-- The checked endpoints enclose the weighted sum on `[22528, 24576)`. -/
private theorem cubic_block_22528 :
    RefinedPoleCubicBlock 22528 2048
      ⟨8076314988467907684877582741127674082950, 8076314988467909661927469642654234950132⟩
      ⟨8961484263617791098787347452946218347331, 8961484263617793466989104721743645827241⟩ :=
  refined_pole_cubic_checked (by decide) checked_cubic_22528

/-- The checked endpoints enclose the weighted sum on `[24576, 26624)`. -/
private theorem cubic_block_24576 :
    RefinedPoleCubicBlock 24576 2048
      ⟨7240657624740697230936925224769692601955, 7240657624740698870806665996083907424123⟩
      ⟨8076314988467907684877582741127674082950, 8076314988467909661927469642654234950132⟩ :=
  refined_pole_cubic_checked (by decide) checked_cubic_24576

/-- The checked endpoints enclose the weighted sum on `[26624, 28672)`. -/
private theorem cubic_block_26624 :
    RefinedPoleCubicBlock 26624 2048
      ⟨6451915553823598079811273430863322361087, 6451915553823599430408744994188261433140⟩
      ⟨7240657624740697230936925224769692601955, 7240657624740698870806665996083907424123⟩ :=
  refined_pole_cubic_checked (by decide) checked_cubic_26624

/-- The checked endpoints enclose the weighted sum on `[28672, 30720)`. -/
private theorem cubic_block_28672 :
    RefinedPoleCubicBlock 28672 2048
      ⟨5709746678691295573043043797978672096022, 5709746678691296676805010145401245824155⟩
      ⟨6451915553823598079811273430863322361087, 6451915553823599430408744994188261433140⟩ :=
  refined_pole_cubic_checked (by decide) checked_cubic_28672

/-- The checked endpoints enclose the weighted sum on `[30720, 32768)`. -/
private theorem cubic_block_30720 :
    RefinedPoleCubicBlock 30720 2048
      ⟨5013808499650196430193323514780109903996, 5013808499650197324615429849162591591662⟩
      ⟨5709746678691295573043043797978672096022, 5709746678691296676805010145401245824155⟩ :=
  refined_pole_cubic_checked (by decide) checked_cubic_30720

/-- The checked endpoints enclose the weighted sum on `[32768, 34816)`. -/
private theorem cubic_block_32768 :
    RefinedPoleCubicBlock 32768 2048
      ⟨4364746641281418567876189258697909767880, 4364746641281419285979741800921260475930⟩
      ⟨5013808499650196430193323514780109903996, 5013808499650197324615429849162591591662⟩ :=
  refined_pole_cubic_checked (by decide) checked_cubic_32768

/-- The checked endpoints enclose the weighted sum on `[34816, 36864)`. -/
private theorem cubic_block_34816 :
    RefinedPoleCubicBlock 34816 2048
      ⟨3763784984078836405276089442119874407898, 3763784984078836976015061973143011671945⟩
      ⟨4364746641281418567876189258697909767880, 4364746641281419285979741800921260475930⟩ :=
  refined_pole_cubic_checked (by decide) checked_cubic_34816

/-- The checked endpoints enclose the weighted sum on `[36864, 38912)`. -/
private theorem cubic_block_36864 :
    RefinedPoleCubicBlock 36864 2048
      ⟨3212485016582384841632297406007731982934, 3212485016582385290252760414205266487256⟩
      ⟨3763784984078836405276089442119874407898, 3763784984078836976015061973143011671945⟩ :=
  refined_pole_cubic_checked (by decide) checked_cubic_36864

/-- The checked endpoints enclose the weighted sum on `[38912, 40960)`. -/
private theorem cubic_block_38912 :
    RefinedPoleCubicBlock 38912 2048
      ⟨2712492449009100510601420407937383481028, 2712492449009100858962820409847585050329⟩
      ⟨3212485016582384841632297406007731982934, 3212485016582385290252760414205266487256⟩ :=
  refined_pole_cubic_checked (by decide) checked_cubic_38912

/-- The checked endpoints enclose the weighted sum on `[40960, 43008)`. -/
private theorem cubic_block_40960 :
    RefinedPoleCubicBlock 40960 2048
      ⟨2265496606291016325793069935988182339749, 2265496606291016592658051399289890421339⟩
      ⟨2712492449009100510601420407937383481028, 2712492449009100858962820409847585050329⟩ :=
  refined_pole_cubic_checked (by decide) checked_cubic_40960

/-- The checked endpoints enclose the weighted sum on `[43008, 45056)`. -/
private theorem cubic_block_43008 :
    RefinedPoleCubicBlock 43008 2048
      ⟨1872694100492783338707933245537477098033, 1872694100492783540006787726790058085040⟩
      ⟨2265496606291016325793069935988182339749, 2265496606291016592658051399289890421339⟩ :=
  refined_pole_cubic_checked (by decide) checked_cubic_43008

/-- The checked endpoints enclose the weighted sum on `[45056, 47104)`. -/
private theorem cubic_block_45056 :
    RefinedPoleCubicBlock 45056 2048
      ⟨1532778081935571585782481560463113016140, 1532778081935571734880568707881893020385⟩
      ⟨1872694100492783338707933245537477098033, 1872694100492783540006787726790058085040⟩ :=
  refined_pole_cubic_checked (by decide) checked_cubic_45056

/-- The checked endpoints enclose the weighted sum on `[47104, 49152)`. -/
private theorem cubic_block_47104 :
    RefinedPoleCubicBlock 47104 2048
      ⟨1240912585911458212341786387765206638141, 1240912585911458320344929008561092485049⟩
      ⟨1532778081935571585782481560463113016140, 1532778081935571734880568707881893020385⟩ :=
  refined_pole_cubic_checked (by decide) checked_cubic_47104

/-- The checked endpoints enclose the weighted sum on `[49152, 51200)`. -/
private theorem cubic_block_49152 :
    RefinedPoleCubicBlock 49152 2048
      ⟨990775519362385246503197468727022823945, 990775519362385322586786163055675352036⟩
      ⟨1240912585911458212341786387765206638141, 1240912585911458320344929008561092485049⟩ :=
  refined_pole_cubic_checked (by decide) checked_cubic_49152

/-- The checked endpoints enclose the weighted sum on `[51200, 53248)`. -/
private theorem cubic_block_51200 :
    RefinedPoleCubicBlock 51200 2048
      ⟨776963731678377095350897191185346687215, 776963731678377147059431979359580597535⟩
      ⟨990775519362385246503197468727022823945, 990775519362385322586786163055675352036⟩ :=
  refined_pole_cubic_checked (by decide) checked_cubic_51200

/-- The checked endpoints enclose the weighted sum on `[53248, 55296)`. -/
private theorem cubic_block_53248 :
    RefinedPoleCubicBlock 53248 2048
      ⟨594870519558612719755742893145947190492, 594870519558612753254281584468134432744⟩
      ⟨776963731678377095350897191185346687215, 776963731678377147059431979359580597535⟩ :=
  refined_pole_cubic_checked (by decide) checked_cubic_53248

/-- The checked endpoints enclose the weighted sum on `[55296, 57344)`. -/
private theorem cubic_block_55296 :
    RefinedPoleCubicBlock 55296 2048
      ⟨440395958591545270625147451350085195181, 440395958591545290915407209354040349137⟩
      ⟨594870519558612719755742893145947190492, 594870519558612753254281584468134432744⟩ :=
  refined_pole_cubic_checked (by decide) checked_cubic_55296

/-- The checked endpoints enclose the weighted sum on `[57344, 59392)`. -/
private theorem cubic_block_57344 :
    RefinedPoleCubicBlock 57344 2048
      ⟨309934230356767858084244542937599023252, 309934230356767869190196583741636633421⟩
      ⟨440395958591545270625147451350085195181, 440395958591545290915407209354040349137⟩ :=
  refined_pole_cubic_checked (by decide) checked_cubic_57344

/-- The checked endpoints enclose the weighted sum on `[59392, 61440)`. -/
private theorem cubic_block_59392 :
    RefinedPoleCubicBlock 59392 2048
      ⟨200314368796630284164766354289022274411, 200314368796630289291562619041996330814⟩
      ⟨309934230356767858084244542937599023252, 309934230356767869190196583741636633421⟩ :=
  refined_pole_cubic_checked (by decide) checked_cubic_59392

/-- The checked endpoints enclose the weighted sum on `[61440, 63488)`. -/
private theorem cubic_block_61440 :
    RefinedPoleCubicBlock 61440 2048
      ⟨108751166268543516571117957835008481334, 108751166268543518240910798318320943079⟩
      ⟨200314368796630284164766354289022274411, 200314368796630289291562619041996330814⟩ :=
  refined_pole_cubic_checked (by decide) checked_cubic_61440

/-- The checked endpoints enclose the weighted sum on `[63488, 65536)`. -/
private theorem cubic_block_63488 :
    RefinedPoleCubicBlock 63488 2048
      ⟨32800717912693169196862305643853985000, 32800717912693169364629840663413970140⟩
      ⟨108751166268543516571117957835008481334, 108751166268543518240910798318320943079⟩ :=
  refined_pole_cubic_checked (by decide) checked_cubic_63488

/-- The checked endpoints enclose the weighted sum on `[65536, 66560)`. -/
private theorem cubic_block_65536 :
    RefinedPoleCubicBlock 65536 1024
      ⟨0, 0⟩
      ⟨32800717912693169196862305643853985000, 32800717912693169364629840663413970140⟩ :=
  refined_pole_cubic_checked (by decide) checked_cubic_65536

/-- The packed prefix supplies the required lower bound on the cubic moment. -/
public theorem refined_positive_cubic_moment_certified :
    5.1794 ≤ refinedPositiveCubicMoment :=
  refined_pole_cubic_finish
    (refined_pole_cubic_append (start := 0) (m := 32768) (n := 33792)
      (refined_pole_cubic_append (start := 0) (m := 16384) (n := 16384)
        (refined_pole_cubic_append (start := 0) (m := 8192) (n := 8192)
          (refined_pole_cubic_append (start := 0) (m := 4096) (n := 4096)
            (refined_pole_cubic_append (start := 0) (m := 2048) (n := 2048)
              cubic_block_0
              cubic_block_2048)
            (refined_pole_cubic_append (start := 4096) (m := 2048) (n := 2048)
              cubic_block_4096
              cubic_block_6144))
          (refined_pole_cubic_append (start := 8192) (m := 4096) (n := 4096)
            (refined_pole_cubic_append (start := 8192) (m := 2048) (n := 2048)
              cubic_block_8192
              cubic_block_10240)
            (refined_pole_cubic_append (start := 12288) (m := 2048) (n := 2048)
              cubic_block_12288
              cubic_block_14336)))
        (refined_pole_cubic_append (start := 16384) (m := 8192) (n := 8192)
          (refined_pole_cubic_append (start := 16384) (m := 4096) (n := 4096)
            (refined_pole_cubic_append (start := 16384) (m := 2048) (n := 2048)
              cubic_block_16384
              cubic_block_18432)
            (refined_pole_cubic_append (start := 20480) (m := 2048) (n := 2048)
              cubic_block_20480
              cubic_block_22528))
          (refined_pole_cubic_append (start := 24576) (m := 4096) (n := 4096)
            (refined_pole_cubic_append (start := 24576) (m := 2048) (n := 2048)
              cubic_block_24576
              cubic_block_26624)
            (refined_pole_cubic_append (start := 28672) (m := 2048) (n := 2048)
              cubic_block_28672
              cubic_block_30720))))
      (refined_pole_cubic_append (start := 32768) (m := 16384) (n := 17408)
        (refined_pole_cubic_append (start := 32768) (m := 8192) (n := 8192)
          (refined_pole_cubic_append (start := 32768) (m := 4096) (n := 4096)
            (refined_pole_cubic_append (start := 32768) (m := 2048) (n := 2048)
              cubic_block_32768
              cubic_block_34816)
            (refined_pole_cubic_append (start := 36864) (m := 2048) (n := 2048)
              cubic_block_36864
              cubic_block_38912))
          (refined_pole_cubic_append (start := 40960) (m := 4096) (n := 4096)
            (refined_pole_cubic_append (start := 40960) (m := 2048) (n := 2048)
              cubic_block_40960
              cubic_block_43008)
            (refined_pole_cubic_append (start := 45056) (m := 2048) (n := 2048)
              cubic_block_45056
              cubic_block_47104)))
        (refined_pole_cubic_append (start := 49152) (m := 8192) (n := 9216)
          (refined_pole_cubic_append (start := 49152) (m := 4096) (n := 4096)
            (refined_pole_cubic_append (start := 49152) (m := 2048) (n := 2048)
              cubic_block_49152
              cubic_block_51200)
            (refined_pole_cubic_append (start := 53248) (m := 2048) (n := 2048)
              cubic_block_53248
              cubic_block_55296))
          (refined_pole_cubic_append (start := 57344) (m := 4096) (n := 5120)
            (refined_pole_cubic_append (start := 57344) (m := 2048) (n := 2048)
              cubic_block_57344
              cubic_block_59392)
            (refined_pole_cubic_append (start := 61440) (m := 2048) (n := 3072)
              cubic_block_61440
              (refined_pole_cubic_append (start := 63488) (m := 2048) (n := 1024)
                cubic_block_63488
                cubic_block_65536))))))
    (by norm_num only [refinedPoleScale, Int.cast_pow, Int.cast_ofNat])

/-- The full positive pole moment includes the analytically bounded decay tail. -/
public theorem refined_positive_pole_certified :
    38.83625 ≤ refinedSplineExpSum (1 / 2) :=
  refined_positive_pole_of_cubic refined_positive_cubic_moment_certified

end PseudoPrime.PrimeTestBounds.MillerRabin
