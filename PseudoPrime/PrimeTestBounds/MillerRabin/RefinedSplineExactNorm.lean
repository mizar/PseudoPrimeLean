/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedSplineNorm
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedSplineNorm
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedSplineSamples
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedSplineDecayEnergy
import PseudoPrime.PrimeTestBounds.MillerRabin.NormCert.Cubic000
import PseudoPrime.PrimeTestBounds.MillerRabin.NormCert.Cubic008
import PseudoPrime.PrimeTestBounds.MillerRabin.NormCert.Cubic016
import PseudoPrime.PrimeTestBounds.MillerRabin.NormCert.Cubic024
import PseudoPrime.PrimeTestBounds.MillerRabin.NormCert.Cubic032
import PseudoPrime.PrimeTestBounds.MillerRabin.NormCert.Cubic040
import PseudoPrime.PrimeTestBounds.MillerRabin.NormCert.Cubic048
import PseudoPrime.PrimeTestBounds.MillerRabin.NormCert.Cubic056
import PseudoPrime.PrimeTestBounds.MillerRabin.NormCert.Cubic064
import PseudoPrime.PrimeTestBounds.MillerRabin.NormCert.Cubic072
import PseudoPrime.PrimeTestBounds.MillerRabin.NormCert.Cubic080
import PseudoPrime.PrimeTestBounds.MillerRabin.NormCert.Cubic088
import PseudoPrime.PrimeTestBounds.MillerRabin.NormCert.Cubic096
import PseudoPrime.PrimeTestBounds.MillerRabin.NormCert.Cubic104
import PseudoPrime.PrimeTestBounds.MillerRabin.NormCert.Cubic112
import PseudoPrime.PrimeTestBounds.MillerRabin.NormCert.Cubic120
import PseudoPrime.PrimeTestBounds.MillerRabin.NormCert.Cubic128
import PseudoPrime.PrimeTestBounds.MillerRabin.NormCert.Cubic136
import PseudoPrime.PrimeTestBounds.MillerRabin.NormCert.Cubic144
import PseudoPrime.PrimeTestBounds.MillerRabin.NormCert.Cubic152
import PseudoPrime.PrimeTestBounds.MillerRabin.NormCert.Cubic160
import PseudoPrime.PrimeTestBounds.MillerRabin.NormCert.Cubic168
import PseudoPrime.PrimeTestBounds.MillerRabin.NormCert.Cubic176
import PseudoPrime.PrimeTestBounds.MillerRabin.NormCert.Cubic184
import PseudoPrime.PrimeTestBounds.MillerRabin.NormCert.Cubic192
import PseudoPrime.PrimeTestBounds.MillerRabin.NormCert.Cubic200
import PseudoPrime.PrimeTestBounds.MillerRabin.NormCert.Cubic208
import PseudoPrime.PrimeTestBounds.MillerRabin.NormCert.Cubic216
import PseudoPrime.PrimeTestBounds.MillerRabin.NormCert.Cubic224
import PseudoPrime.PrimeTestBounds.MillerRabin.NormCert.Cubic232
import PseudoPrime.PrimeTestBounds.MillerRabin.NormCert.Cubic240
import PseudoPrime.PrimeTestBounds.MillerRabin.NormCert.Cubic248
import PseudoPrime.PrimeTestBounds.MillerRabin.NormCert.Cubic256
import PseudoPrime.PrimeTestBounds.MillerRabin.NormCert.Cubic264
import PseudoPrime.PrimeTestBounds.MillerRabin.NormCert.Cubic272
import PseudoPrime.PrimeTestBounds.MillerRabin.NormCert.Cubic280
import PseudoPrime.PrimeTestBounds.MillerRabin.NormCert.Cubic288
import PseudoPrime.PrimeTestBounds.MillerRabin.NormCert.Cubic296
import PseudoPrime.PrimeTestBounds.MillerRabin.NormCert.Cubic304
import PseudoPrime.PrimeTestBounds.MillerRabin.NormCert.Cubic312
import PseudoPrime.PrimeTestBounds.MillerRabin.NormCert.Cubic320
import PseudoPrime.PrimeTestBounds.MillerRabin.NormCert.Cubic328
import PseudoPrime.PrimeTestBounds.MillerRabin.NormCert.Cubic336
import PseudoPrime.PrimeTestBounds.MillerRabin.NormCert.Cubic344
import PseudoPrime.PrimeTestBounds.MillerRabin.NormCert.Cubic352
import PseudoPrime.PrimeTestBounds.MillerRabin.NormCert.Cubic360
import PseudoPrime.PrimeTestBounds.MillerRabin.NormCert.Cubic368
import PseudoPrime.PrimeTestBounds.MillerRabin.NormCert.Cubic376
import PseudoPrime.PrimeTestBounds.MillerRabin.NormCert.Cubic384
import PseudoPrime.PrimeTestBounds.MillerRabin.NormCert.Cubic392
import PseudoPrime.PrimeTestBounds.MillerRabin.NormCert.Cubic400
import PseudoPrime.PrimeTestBounds.MillerRabin.NormCert.Cubic408
import PseudoPrime.PrimeTestBounds.MillerRabin.NormCert.Cubic416
import PseudoPrime.PrimeTestBounds.MillerRabin.NormCert.Cubic424
import PseudoPrime.PrimeTestBounds.MillerRabin.NormCert.Cubic432
import PseudoPrime.PrimeTestBounds.MillerRabin.NormCert.Cubic440
import PseudoPrime.PrimeTestBounds.MillerRabin.NormCert.Cubic448
import PseudoPrime.PrimeTestBounds.MillerRabin.NormCert.Cubic456
import PseudoPrime.PrimeTestBounds.MillerRabin.NormCert.Cubic464
import PseudoPrime.PrimeTestBounds.MillerRabin.NormCert.Cubic472
import PseudoPrime.PrimeTestBounds.MillerRabin.NormCert.Cubic480
import PseudoPrime.PrimeTestBounds.MillerRabin.NormCert.Cubic488
import PseudoPrime.PrimeTestBounds.MillerRabin.NormCert.Cubic496
import PseudoPrime.PrimeTestBounds.MillerRabin.NormCert.Cubic504
import PseudoPrime.PrimeTestBounds.MillerRabin.NormCert.Cubic512
import PseudoPrime.PrimeTestBounds.MillerRabin.NormCert.Decay000
import PseudoPrime.PrimeTestBounds.MillerRabin.NormCert.Decay001
import PseudoPrime.PrimeTestBounds.MillerRabin.NormCert.Decay002
import PseudoPrime.PrimeTestBounds.MillerRabin.NormCert.Decay003
import PseudoPrime.PrimeTestBounds.MillerRabin.NormCert.Decay004
import PseudoPrime.PrimeTestBounds.MillerRabin.NormCert.Decay005
import PseudoPrime.PrimeTestBounds.MillerRabin.NormCert.Decay006
import PseudoPrime.PrimeTestBounds.MillerRabin.NormCert.Decay007
import PseudoPrime.PrimeTestBounds.MillerRabin.NormCert.Decay008
import PseudoPrime.PrimeTestBounds.MillerRabin.NormCert.Decay009
import PseudoPrime.PrimeTestBounds.MillerRabin.NormCert.Decay010
import PseudoPrime.PrimeTestBounds.MillerRabin.NormCert.Decay011
import PseudoPrime.PrimeTestBounds.MillerRabin.NormCert.Decay012
import PseudoPrime.PrimeTestBounds.MillerRabin.NormCert.Decay013
import PseudoPrime.PrimeTestBounds.MillerRabin.NormCert.Decay014
import PseudoPrime.PrimeTestBounds.MillerRabin.NormCert.Decay015
import PseudoPrime.PrimeTestBounds.MillerRabin.NormCert.Decay016
import PseudoPrime.PrimeTestBounds.MillerRabin.NormCert.Decay017
import PseudoPrime.PrimeTestBounds.MillerRabin.NormCert.Decay018
import PseudoPrime.PrimeTestBounds.MillerRabin.NormCert.Decay019
import PseudoPrime.PrimeTestBounds.MillerRabin.NormCert.Decay020
import PseudoPrime.PrimeTestBounds.MillerRabin.NormCert.Decay021
import PseudoPrime.PrimeTestBounds.MillerRabin.NormCert.Decay022
import PseudoPrime.PrimeTestBounds.MillerRabin.NormCert.Decay023
import PseudoPrime.PrimeTestBounds.MillerRabin.NormCert.Decay024
import PseudoPrime.PrimeTestBounds.MillerRabin.NormCert.Decay025
import PseudoPrime.PrimeTestBounds.MillerRabin.NormCert.Decay026
import PseudoPrime.PrimeTestBounds.MillerRabin.NormCert.Decay027
import PseudoPrime.PrimeTestBounds.MillerRabin.NormCert.Decay028
import PseudoPrime.PrimeTestBounds.MillerRabin.NormCert.Decay029
import PseudoPrime.PrimeTestBounds.MillerRabin.NormCert.Decay030
import PseudoPrime.PrimeTestBounds.MillerRabin.NormCert.Decay031
import PseudoPrime.PrimeTestBounds.MillerRabin.NormCert.Decay032
import PseudoPrime.PrimeTestBounds.MillerRabin.NormCert.Decay033
import PseudoPrime.PrimeTestBounds.MillerRabin.NormCert.Decay034
import PseudoPrime.PrimeTestBounds.MillerRabin.NormCert.Decay035
import PseudoPrime.PrimeTestBounds.MillerRabin.NormCert.Decay036
import PseudoPrime.PrimeTestBounds.MillerRabin.NormCert.Decay037
import PseudoPrime.PrimeTestBounds.MillerRabin.NormCert.Decay038
import PseudoPrime.PrimeTestBounds.MillerRabin.NormCert.Decay039
import PseudoPrime.PrimeTestBounds.MillerRabin.NormCert.Decay040
import PseudoPrime.PrimeTestBounds.MillerRabin.NormCert.Decay041
import PseudoPrime.PrimeTestBounds.MillerRabin.NormCert.Decay042
import PseudoPrime.PrimeTestBounds.MillerRabin.NormCert.Decay043
import PseudoPrime.PrimeTestBounds.MillerRabin.NormCert.Decay044
import PseudoPrime.PrimeTestBounds.MillerRabin.NormCert.Decay045
import PseudoPrime.PrimeTestBounds.MillerRabin.NormCert.Decay046
import PseudoPrime.PrimeTestBounds.MillerRabin.NormCert.Decay047
import PseudoPrime.PrimeTestBounds.MillerRabin.NormCert.Decay048
import PseudoPrime.PrimeTestBounds.MillerRabin.NormCert.Decay049
import PseudoPrime.PrimeTestBounds.MillerRabin.NormCert.Decay050
import PseudoPrime.PrimeTestBounds.MillerRabin.NormCert.Decay051
import PseudoPrime.PrimeTestBounds.MillerRabin.NormCert.Decay052
import PseudoPrime.PrimeTestBounds.MillerRabin.NormCert.Decay053
import PseudoPrime.PrimeTestBounds.MillerRabin.NormCert.Decay054

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.NormNum

/-! # Exact squared norm of the refined spline -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Exact energy over a consecutive range in the physical grid. -/
private def energyRange (start len : ℕ) : ℤ :=
  ∑ j ∈ Finset.range len, (2 * refinedSplineSample (start + j) ^ 2 +
    refinedSplineSample (start + j) * refinedSplineSample (start + j + 1))

/-- Checked sums concatenate without repeating any sample evaluations. -/
private theorem energy_range_join {i m n : ℕ} {x y : ℤ}
    (hl : energyRange i m = x) (hr : energyRange (i + m) n = y) :
    energyRange i (m + n) = x + y := by
  unfold energyRange at hl hr ⊢
  rw [Finset.sum_range_add]
  simp only [← Nat.add_assoc]
  rw [hl, hr]

/-- Checked energy of all samples before the bridge. -/
private theorem cubic_prefix : energyRange 1 33920 = 11540159860967848556338537295523995 := by
  have h0 : energyRange 1 1152 = 24343373389964203419144 := NormCert.refined_cubic_certificate_0
  have b8 : energyRange 1153 1024 = 5887662461898804461056 :=
    NormCert.refined_cubic_certificate_8
  have h8 : energyRange 1 2176 = 30231035851863007880200 :=
    energy_range_join (i := 1) (m := 1152) (n := 1024) h0 b8
  have b16 : energyRange 2177 1024 = 4038609084871211552749 :=
    NormCert.refined_cubic_certificate_16
  have h16 : energyRange 1 3200 = 34269644936734219432949 :=
    energy_range_join (i := 1) (m := 2176) (n := 1024) h8 b16
  have b24 : energyRange 3201 1024 = 7662318744043391232426 :=
    NormCert.refined_cubic_certificate_24
  have h24 : energyRange 1 4224 = 41931963680777610665375 :=
    energy_range_join (i := 1) (m := 3200) (n := 1024) h16 b24
  have b32 : energyRange 4225 1024 = 16140458019445995546909 :=
    NormCert.refined_cubic_certificate_32
  have h32 : energyRange 1 5248 = 58072421700223606212284 :=
    energy_range_join (i := 1) (m := 4224) (n := 1024) h24 b32
  have b40 : energyRange 5249 1024 = 18238088031776138868170 :=
    NormCert.refined_cubic_certificate_40
  have h40 : energyRange 1 6272 = 76310509731999745080454 :=
    energy_range_join (i := 1) (m := 5248) (n := 1024) h32 b40
  have b48 : energyRange 6273 1024 = 16133717023784768737994 :=
    NormCert.refined_cubic_certificate_48
  have h48 : energyRange 1 7296 = 92444226755784513818448 :=
    energy_range_join (i := 1) (m := 6272) (n := 1024) h40 b48
  have b56 : energyRange 7297 1024 = 224524628055763813706382 :=
    NormCert.refined_cubic_certificate_56
  have h56 : energyRange 1 8320 = 316968854811548327524830 :=
    energy_range_join (i := 1) (m := 7296) (n := 1024) h48 b56
  have b64 : energyRange 8321 1024 = 26879906339905666293246 :=
    NormCert.refined_cubic_certificate_64
  have h64 : energyRange 1 9344 = 343848761151453993818076 :=
    energy_range_join (i := 1) (m := 8320) (n := 1024) h56 b64
  have b72 : energyRange 9345 1024 = 2719178786509497388253664 :=
    NormCert.refined_cubic_certificate_72
  have h72 : energyRange 1 10368 = 3063027547660951382071740 :=
    energy_range_join (i := 1) (m := 9344) (n := 1024) h64 b72
  have b80 : energyRange 10369 1024 = 1052823206869123786084368 :=
    NormCert.refined_cubic_certificate_80
  have h80 : energyRange 1 11392 = 4115850754530075168156108 :=
    energy_range_join (i := 1) (m := 10368) (n := 1024) h72 b80
  have b88 : energyRange 11393 1024 = 35076048342399513213156207 :=
    NormCert.refined_cubic_certificate_88
  have h88 : energyRange 1 12416 = 39191899096929588381312315 :=
    energy_range_join (i := 1) (m := 11392) (n := 1024) h80 b88
  have b96 : energyRange 12417 1024 = 75109852505337122772820546 :=
    NormCert.refined_cubic_certificate_96
  have h96 : energyRange 1 13440 = 114301751602266711154132861 :=
    energy_range_join (i := 1) (m := 12416) (n := 1024) h88 b96
  have b104 : energyRange 13441 1024 = 39231228517841019199908414 :=
    NormCert.refined_cubic_certificate_104
  have h104 : energyRange 1 14464 = 153532980120107730354041275 :=
    energy_range_join (i := 1) (m := 13440) (n := 1024) h96 b104
  have b112 : energyRange 14465 1024 = 1604843864597443311869374253 :=
    NormCert.refined_cubic_certificate_112
  have h112 : energyRange 1 15488 = 1758376844717551042223415528 :=
    energy_range_join (i := 1) (m := 14464) (n := 1024) h104 b112
  have b120 : energyRange 15489 1024 = 16508852362494062703624103259 :=
    NormCert.refined_cubic_certificate_120
  have h120 : energyRange 1 16512 = 18267229207211613745847518787 :=
    energy_range_join (i := 1) (m := 15488) (n := 1024) h112 b120
  have b128 : energyRange 16513 1024 = 8721065434696522431133270556 :=
    NormCert.refined_cubic_certificate_128
  have h128 : energyRange 1 17536 = 26988294641908136176980789343 :=
    energy_range_join (i := 1) (m := 16512) (n := 1024) h120 b128
  have b136 : energyRange 17537 1024 = 89866777374999422418170480180 :=
    NormCert.refined_cubic_certificate_136
  have h136 : energyRange 1 18560 = 116855072016907558595151269523 :=
    energy_range_join (i := 1) (m := 17536) (n := 1024) h128 b136
  have b144 : energyRange 18561 1024 = 414324183396475107079843879434 :=
    NormCert.refined_cubic_certificate_144
  have h144 : energyRange 1 19584 = 531179255413382665674995148957 :=
    energy_range_join (i := 1) (m := 18560) (n := 1024) h136 b144
  have b152 : energyRange 19585 1024 = 250848941310238403132746233587 :=
    NormCert.refined_cubic_certificate_152
  have h152 : energyRange 1 20608 = 782028196723621068807741382544 :=
    energy_range_join (i := 1) (m := 19584) (n := 1024) h144 b152
  have b160 : energyRange 20609 1024 = 980712362620553019575263074776 :=
    NormCert.refined_cubic_certificate_160
  have h160 : energyRange 1 21632 = 1762740559344174088383004457320 :=
    energy_range_join (i := 1) (m := 20608) (n := 1024) h152 b160
  have b168 : energyRange 21633 1024 = 12798521591193551755967740218346 :=
    NormCert.refined_cubic_certificate_168
  have h168 : energyRange 1 22656 = 14561262150537725844350744675666 :=
    energy_range_join (i := 1) (m := 21632) (n := 1024) h160 b168
  have b176 : energyRange 22657 1024 = 55449168592920390605142000631846 :=
    NormCert.refined_cubic_certificate_176
  have h176 : energyRange 1 23680 = 70010430743458116449492745307512 :=
    energy_range_join (i := 1) (m := 22656) (n := 1024) h168 b176
  have b184 : energyRange 23681 1024 = 148223747424535631486142357106606 :=
    NormCert.refined_cubic_certificate_184
  have h184 : energyRange 1 24704 = 218234178167993747935635102414118 :=
    energy_range_join (i := 1) (m := 23680) (n := 1024) h176 b184
  have b192 : energyRange 24705 1024 = 296340621694790560262204216626540 :=
    NormCert.refined_cubic_certificate_192
  have h192 : energyRange 1 25728 = 514574799862784308197839319040658 :=
    energy_range_join (i := 1) (m := 24704) (n := 1024) h184 b192
  have b200 : energyRange 25729 1024 = 489353560715195810905145381662005 :=
    NormCert.refined_cubic_certificate_200
  have h200 : energyRange 1 26752 = 1003928360577980119102984700702663 :=
    energy_range_join (i := 1) (m := 25728) (n := 1024) h192 b200
  have b208 : energyRange 26753 1024 = 713427734338377897866263936826859 :=
    NormCert.refined_cubic_certificate_208
  have h208 : energyRange 1 27776 = 1717356094916358016969248637529522 :=
    energy_range_join (i := 1) (m := 26752) (n := 1024) h200 b208
  have b216 : energyRange 27777 1024 = 960286564364529334477741103112868 :=
    NormCert.refined_cubic_certificate_216
  have h216 : energyRange 1 28800 = 2677642659280887351446989740642390 :=
    energy_range_join (i := 1) (m := 27776) (n := 1024) h208 b216
  have b224 : energyRange 28801 1024 = 1225342180800488139216077112272988 :=
    NormCert.refined_cubic_certificate_224
  have h224 : energyRange 1 29824 = 3902984840081375490663066852915378 :=
    energy_range_join (i := 1) (m := 28800) (n := 1024) h216 b224
  have b232 : energyRange 29825 1024 = 1502107105778945650385584649750548 :=
    NormCert.refined_cubic_certificate_232
  have h232 : energyRange 1 30848 = 5405091945860321141048651502665926 :=
    energy_range_join (i := 1) (m := 29824) (n := 1024) h224 b232
  have b240 : energyRange 30849 1024 = 1780598741405289604311429016130502 :=
    NormCert.refined_cubic_certificate_240
  have h240 : energyRange 1 31872 = 7185690687265610745360080518796428 :=
    energy_range_join (i := 1) (m := 30848) (n := 1024) h232 b240
  have b248 : energyRange 31873 1024 = 2050682306310182621664033391480710 :=
    NormCert.refined_cubic_certificate_248
  have h248 : energyRange 1 32896 = 9236372993575793367024113910277138 :=
    energy_range_join (i := 1) (m := 31872) (n := 1024) h240 b248
  have b256 : energyRange 32897 1024 = 2303786867392055189314423385246857 :=
    NormCert.refined_cubic_certificate_256
  have h256 : energyRange 1 33920 = 11540159860967848556338537295523995 :=
    energy_range_join (i := 1) (m := 32896) (n := 1024) h248 b256
  exact h256

/-- Extend the checked cubic prefix through the final interpolation piece. -/
private theorem cubic_total : energyRange 1 66560 = 62771354839147177575774085210870482 := by
  have h256 := cubic_prefix
  have b264 : energyRange 33921 1024 = 2531538670598036905484720745401899 :=
    NormCert.refined_cubic_certificate_264
  have h264 : energyRange 1 34944 = 14071698531565885461823258040925894 :=
    energy_range_join (i := 1) (m := 33920) (n := 1024) h256 b264
  have b272 : energyRange 34945 1024 = 2726324240584005881189480901816662 :=
    NormCert.refined_cubic_certificate_272
  have h272 : energyRange 1 35968 = 16798022772149891343012738942742556 :=
    energy_range_join (i := 1) (m := 34944) (n := 1024) h264 b272
  have b280 : energyRange 35969 1024 = 2881707295410223502547087282954571 :=
    NormCert.refined_cubic_certificate_280
  have h280 : energyRange 1 36992 = 19679730067560114845559826225697127 :=
    energy_range_join (i := 1) (m := 35968) (n := 1024) h272 b280
  have b288 : energyRange 36993 1024 = 2992549279078673929817846485799042 :=
    NormCert.refined_cubic_certificate_288
  have h288 : energyRange 1 38016 = 22672279346638788775377672711496169 :=
    energy_range_join (i := 1) (m := 36992) (n := 1024) h280 b288
  have b296 : energyRange 38017 1024 = 3055443187287108628145977188373436 :=
    NormCert.refined_cubic_certificate_296
  have h296 : energyRange 1 39040 = 25727722533925897403523649899869605 :=
    energy_range_join (i := 1) (m := 38016) (n := 1024) h288 b296
  have b304 : energyRange 39041 1024 = 3068327549968832047306693907817117 :=
    NormCert.refined_cubic_certificate_304
  have h304 : energyRange 1 40064 = 28796050083894729450830343807686722 :=
    energy_range_join (i := 1) (m := 39040) (n := 1024) h296 b304
  have b312 : energyRange 40065 1024 = 3029982287382815143473320671830003 :=
    NormCert.refined_cubic_certificate_312
  have h312 : energyRange 1 41088 = 31826032371277544594303664479516725 :=
    energy_range_join (i := 1) (m := 40064) (n := 1024) h304 b312
  have b320 : energyRange 41089 1024 = 2940222436348463429050939917542621 :=
    NormCert.refined_cubic_certificate_320
  have h320 : energyRange 1 42112 = 34766254807626008023354604397059346 :=
    energy_range_join (i := 1) (m := 41088) (n := 1024) h312 b320
  have b328 : energyRange 42113 1024 = 2801724722714872181275041258243617 :=
    NormCert.refined_cubic_certificate_328
  have h328 : energyRange 1 43136 = 37567979530340880204629645655302963 :=
    energy_range_join (i := 1) (m := 42112) (n := 1024) h320 b328
  have b336 : energyRange 43137 1024 = 2622447310523265897635801842409348 :=
    NormCert.refined_cubic_certificate_336
  have h336 : energyRange 1 44160 = 40190426840864146102265447497712311 :=
    energy_range_join (i := 1) (m := 43136) (n := 1024) h328 b336
  have b344 : energyRange 44161 1024 = 2416108742537414024955374001488288 :=
    NormCert.refined_cubic_certificate_344
  have h344 : energyRange 1 45184 = 42606535583401560127220821499200599 :=
    energy_range_join (i := 1) (m := 44160) (n := 1024) h336 b344
  have b352 : energyRange 45185 1024 = 2199472284797369613433543276070415 :=
    NormCert.refined_cubic_certificate_352
  have h352 : energyRange 1 46208 = 44806007868198929740654364775271014 :=
    energy_range_join (i := 1) (m := 45184) (n := 1024) h344 b352
  have b360 : energyRange 46209 1024 = 1988244978211909835642979499812958 :=
    NormCert.refined_cubic_certificate_360
  have h360 : energyRange 1 47232 = 46794252846410839576297344275083972 :=
    energy_range_join (i := 1) (m := 46208) (n := 1024) h352 b360
  have b368 : energyRange 47233 1024 = 1793515081845712774740735041054809 :=
    NormCert.refined_cubic_certificate_368
  have h368 : energyRange 1 48256 = 48587767928256552351038079316138781 :=
    energy_range_join (i := 1) (m := 47232) (n := 1024) h360 b368
  have b376 : energyRange 48257 1024 = 1619763234081711786930026815869593 :=
    NormCert.refined_cubic_certificate_376
  have h376 : energyRange 1 49280 = 50207531162338264137968106132008374 :=
    energy_range_join (i := 1) (m := 48256) (n := 1024) h368 b376
  have b384 : energyRange 49281 1024 = 1465601294528697593756535316678555 :=
    NormCert.refined_cubic_certificate_384
  have h384 : energyRange 1 50304 = 51673132456866961731724641448686929 :=
    energy_range_join (i := 1) (m := 49280) (n := 1024) h376 b384
  have b392 : energyRange 50305 1024 = 1327071612812793062237600168838934 :=
    NormCert.refined_cubic_certificate_392
  have h392 : energyRange 1 51328 = 53000204069679754793962241617525863 :=
    energy_range_join (i := 1) (m := 50304) (n := 1024) h384 b392
  have b400 : energyRange 51329 1024 = 1201178762977939376374372290947347 :=
    NormCert.refined_cubic_certificate_400
  have h400 : energyRange 1 52352 = 54201382832657694170336613908473210 :=
    energy_range_join (i := 1) (m := 51328) (n := 1024) h392 b400
  have b408 : energyRange 52353 1024 = 1086864553435376685697867506314660 :=
    NormCert.refined_cubic_certificate_408
  have h408 : energyRange 1 53376 = 55288247386093070856034481414787870 :=
    energy_range_join (i := 1) (m := 52352) (n := 1024) h400 b408
  have b416 : energyRange 53377 1024 = 983466784331595278137513891517080 :=
    NormCert.refined_cubic_certificate_416
  have h416 : energyRange 1 54400 = 56271714170424666134171995306304950 :=
    energy_range_join (i := 1) (m := 53376) (n := 1024) h408 b416
  have b424 : energyRange 54401 1024 = 889919704741672900667234509845123 :=
    NormCert.refined_cubic_certificate_424
  have h424 : energyRange 1 55424 = 57161633875166339034839229816150073 :=
    energy_range_join (i := 1) (m := 54400) (n := 1024) h416 b424
  have b432 : energyRange 55425 1024 = 805241141214551032531205956670295 :=
    NormCert.refined_cubic_certificate_432
  have h432 : energyRange 1 56448 = 57966875016380890067370435772820368 :=
    energy_range_join (i := 1) (m := 55424) (n := 1024) h424 b432
  have b440 : energyRange 56449 1024 = 728620586753521962662915077005120 :=
    NormCert.refined_cubic_certificate_440
  have h440 : energyRange 1 57472 = 58695495603134412030033350849825488 :=
    energy_range_join (i := 1) (m := 56448) (n := 1024) h432 b440
  have b448 : energyRange 57473 1024 = 659284771652814581255674633569498 :=
    NormCert.refined_cubic_certificate_448
  have h448 : energyRange 1 58496 = 59354780374787226611289025483394986 :=
    energy_range_join (i := 1) (m := 57472) (n := 1024) h440 b448
  have b456 : energyRange 58497 1024 = 596547426905847245496135187559402 :=
    NormCert.refined_cubic_certificate_456
  have h456 : energyRange 1 59520 = 59951327801693073856785160670954388 :=
    energy_range_join (i := 1) (m := 58496) (n := 1024) h448 b456
  have b464 : energyRange 59521 1024 = 539778649781037896573170380699147 :=
    NormCert.refined_cubic_certificate_464
  have h464 : energyRange 1 60544 = 60491106451474111753358331051653535 :=
    energy_range_join (i := 1) (m := 59520) (n := 1024) h456 b464
  have b472 : energyRange 60545 1024 = 488412105775305631989674188869797 :=
    NormCert.refined_cubic_certificate_472
  have h472 : energyRange 1 61568 = 60979518557249417385348005240523332 :=
    energy_range_join (i := 1) (m := 60544) (n := 1024) h464 b472
  have b480 : energyRange 61569 1024 = 441933747545932998878796632510596 :=
    NormCert.refined_cubic_certificate_480
  have h480 : energyRange 1 62592 = 61421452304795350384226801873033928 :=
    energy_range_join (i := 1) (m := 61568) (n := 1024) h472 b480
  have b488 : energyRange 62593 1024 = 399878084755034383140875272684199 :=
    NormCert.refined_cubic_certificate_488
  have h488 : energyRange 1 63616 = 61821330389550384767367677145718127 :=
    energy_range_join (i := 1) (m := 62592) (n := 1024) h480 b488
  have b496 : energyRange 63617 1024 = 361824684760832531210438553572261 :=
    NormCert.refined_cubic_certificate_496
  have h496 : energyRange 1 64640 = 62183155074311217298578115699290388 :=
    energy_range_join (i := 1) (m := 63616) (n := 1024) h488 b496
  have b504 : energyRange 64641 1024 = 327392492217353595650473376588515 :=
    NormCert.refined_cubic_certificate_504
  have h504 : energyRange 1 65664 = 62510547566528570894228589075878903 :=
    energy_range_join (i := 1) (m := 64640) (n := 1024) h496 b504
  have b512 : energyRange 65665 896 = 260807272618606681545496134991579 :=
    NormCert.refined_cubic_certificate_512
  have h512 : energyRange 1 66560 = 62771354839147177575774085210870482 :=
    energy_range_join (i := 1) (m := 65664) (n := 896) h504 b512
  exact h512

/-- Checked recurrence energy from the bridge to the last interior height. -/
private theorem decay_prefix :
    refinedDecayEnergyBlock 66561 304696347018533 114688 =
      (2852094458389061617361385745341641, 1126725564904) := by
  have h0 := NormCert.refined_decay_certificate_0
  have h1 : refinedDecayEnergyBlock 66561 304696347018533 8192 =
      (1570587286559089396384568320034765, 204244069344093) :=
    refined_decay_energy_join (i := 66561) (m := 4096) (n := 4096)
      (a := 304696347018533) (b := 249464269644671) (c := 204244069344093)
      (x := 940291227622477222699131918101482) (y := 630296058936612173685436401933283)
      h0 NormCert.refined_decay_certificate_1
  have h2 : refinedDecayEnergyBlock 66561 304696347018533 12288 =
      (1993087369767955463797625331741014, 167220900699152) :=
    refined_decay_energy_join (i := 66561) (m := 8192) (n := 4096)
      (a := 304696347018533) (b := 204244069344093) (c := 167220900699152)
      (x := 1570587286559089396384568320034765) (y := 422500083208866067413057011706249)
      h1 NormCert.refined_decay_certificate_2
  have h3 : refinedDecayEnergyBlock 66561 304696347018533 16384 =
      (2276297644972002224697569017558147, 136908893954344) :=
    refined_decay_energy_join (i := 66561) (m := 12288) (n := 4096)
      (a := 304696347018533) (b := 167220900699152) (c := 136908893954344)
      (x := 1993087369767955463797625331741014) (y := 283210275204046760899943685817133)
      h2 NormCert.refined_decay_certificate_3
  have h4 : refinedDecayEnergyBlock 66561 304696347018533 20480 =
      (2466139169669500401439649780236268, 112091521845897) :=
    refined_decay_energy_join (i := 66561) (m := 16384) (n := 4096)
      (a := 304696347018533) (b := 136908893954344) (c := 112091521845897)
      (x := 2276297644972002224697569017558147) (y := 189841524697498176742080762678121)
      h3 NormCert.refined_decay_certificate_4
  have h5 : refinedDecayEnergyBlock 66561 304696347018533 24576 =
      (2593393749234146125137940183111933, 91772776090873) :=
    refined_decay_energy_join (i := 66561) (m := 20480) (n := 4096)
      (a := 304696347018533) (b := 112091521845897) (c := 91772776090873)
      (x := 2466139169669500401439649780236268) (y := 127254579564645723698290402875665)
      h4 NormCert.refined_decay_certificate_5
  have h6 : refinedDecayEnergyBlock 66561 304696347018533 28672 =
      (2678695044859329013009194537376473, 75137194077927) :=
    refined_decay_energy_join (i := 66561) (m := 24576) (n := 4096)
      (a := 304696347018533) (b := 91772776090873) (c := 75137194077927)
      (x := 2593393749234146125137940183111933) (y := 85301295625182887871254354264540)
      h5 NormCert.refined_decay_certificate_6
  have h7 : refinedDecayEnergyBlock 66561 304696347018533 32768 =
      (2735874213265099158384468478544652, 61517131489120) :=
    refined_decay_energy_join (i := 66561) (m := 28672) (n := 4096)
      (a := 304696347018533) (b := 75137194077927) (c := 61517131489120)
      (x := 2678695044859329013009194537376473) (y := 57179168405770145375273941168179)
      h6 NormCert.refined_decay_certificate_7
  have h8 : refinedDecayEnergyBlock 66561 304696347018533 36864 =
      (2774202556060076561798769465729447, 50365967389286) :=
    refined_decay_energy_join (i := 66561) (m := 32768) (n := 4096)
      (a := 304696347018533) (b := 61517131489120) (c := 50365967389286)
      (x := 2735874213265099158384468478544652) (y := 38328342794977403414300987184795)
      h7 NormCert.refined_decay_certificate_8
  have h9 : refinedDecayEnergyBlock 66561 304696347018533 40960 =
      (2799894812564854637659103031629845, 41236166408522) :=
    refined_decay_energy_join (i := 66561) (m := 36864) (n := 4096)
      (a := 304696347018533) (b := 50365967389286) (c := 41236166408522)
      (x := 2774202556060076561798769465729447) (y := 25692256504778075860333565900398)
      h8 NormCert.refined_decay_certificate_9
  have h10 : refinedDecayEnergyBlock 66561 304696347018533 45056 =
      (2817116847126529541860302263017268, 33761317576336) :=
    refined_decay_energy_join (i := 66561) (m := 40960) (n := 4096)
      (a := 304696347018533) (b := 41236166408522) (c := 33761317576336)
      (x := 2799894812564854637659103031629845) (y := 17222034561674904201199231387423)
      h9 NormCert.refined_decay_certificate_10
  have h11 : refinedDecayEnergyBlock 66561 304696347018533 49152 =
      (2828661122125804658477336934492804, 27641428963045) :=
    refined_decay_energy_join (i := 66561) (m := 45056) (n := 4096)
      (a := 304696347018533) (b := 33761317576336) (c := 27641428963045)
      (x := 2817116847126529541860302263017268) (y := 11544274999275116617034671475536)
      h10 NormCert.refined_decay_certificate_11
  have h12 : refinedDecayEnergyBlock 66561 304696347018533 53248 =
      (2836399481074130531148182621330978, 22630887950154) :=
    refined_decay_energy_join (i := 66561) (m := 49152) (n := 4096)
      (a := 304696347018533) (b := 27641428963045) (c := 22630887950154)
      (x := 2828661122125804658477336934492804) (y := 7738358948325872670845686838174)
      h11 NormCert.refined_decay_certificate_12
  have h13 : refinedDecayEnergyBlock 66561 304696347018533 57344 =
      (2841586658200200745722584541598960, 18528603933517) :=
    refined_decay_energy_join (i := 66561) (m := 53248) (n := 4096)
      (a := 304696347018533) (b := 22630887950154) (c := 18528603933517)
      (x := 2836399481074130531148182621330978) (y := 5187177126070214574401920267982)
      h12 NormCert.refined_decay_certificate_13
  have h14 : refinedDecayEnergyBlock 66561 304696347018533 61440 =
      (2845063727009867638345553042664561, 15169937851378) :=
    refined_decay_energy_join (i := 66561) (m := 57344) (n := 4096)
      (a := 304696347018533) (b := 18528603933517) (c := 15169937851378)
      (x := 2841586658200200745722584541598960) (y := 3477068809666892622968501065601)
      h13 NormCert.refined_decay_certificate_14
  have h15 : refinedDecayEnergyBlock 66561 304696347018533 65536 =
      (2847394475934251056403997971964518, 12420094640711) :=
    refined_decay_energy_join (i := 66561) (m := 61440) (n := 4096)
      (a := 304696347018533) (b := 15169937851378) (c := 12420094640711)
      (x := 2845063727009867638345553042664561) (y := 2330748924383418058444929299957)
      h14 NormCert.refined_decay_certificate_15
  have h16 : refinedDecayEnergyBlock 66561 304696347018533 69632 =
      (2848956823660417426226918382383907, 10168713438092) :=
    refined_decay_energy_join (i := 66561) (m := 65536) (n := 4096)
      (a := 304696347018533) (b := 12420094640711) (c := 10168713438092)
      (x := 2847394475934251056403997971964518) (y := 1562347726166369822920410419389)
      h15 NormCert.refined_decay_certificate_16
  have h17 : refinedDecayEnergyBlock 66561 304696347018533 73728 =
      (2850004096660063418266938951576642, 8325438410677) :=
    refined_decay_energy_join (i := 66561) (m := 69632) (n := 4096)
      (a := 304696347018533) (b := 10168713438092) (c := 8325438410677)
      (x := 2848956823660417426226918382383907) (y := 1047272999645992040020569192735)
      h16 NormCert.refined_decay_certificate_17
  have h18 : refinedDecayEnergyBlock 66561 304696347018533 77824 =
      (2850706104745341103284780121518235, 6816292459387) :=
    refined_decay_energy_join (i := 66561) (m := 73728) (n := 4096)
      (a := 304696347018533) (b := 8325438410677) (c := 6816292459387)
      (x := 2850004096660063418266938951576642) (y := 702008085277685017841169941593)
      h17 NormCert.refined_decay_certificate_18
  have h19 : refinedDecayEnergyBlock 66561 304696347018533 81920 =
      (2851176674837342551569460911121030, 5580708258247) :=
    refined_decay_energy_join (i := 66561) (m := 77824) (n := 4096)
      (a := 304696347018533) (b := 6816292459387) (c := 5580708258247)
      (x := 2850706104745341103284780121518235) (y := 470570092001448284680789602795)
      h18 NormCert.refined_decay_certificate_19
  have h20 : refinedDecayEnergyBlock 66561 304696347018533 86016 =
      (2851492107403048745722729596218965, 4569097474785) :=
    refined_decay_energy_join (i := 66561) (m := 81920) (n := 4096)
      (a := 304696347018533) (b := 5580708258247) (c := 4569097474785)
      (x := 2851176674837342551569460911121030) (y := 315432565706194153268685097935)
      h19 NormCert.refined_decay_certificate_20
  have h21 : refinedDecayEnergyBlock 66561 304696347018533 90112 =
      (2851703548174996406679776570942941, 3740860616275) :=
    refined_decay_energy_join (i := 66561) (m := 86016) (n := 4096)
      (a := 304696347018533) (b := 4569097474785) (c := 3740860616275)
      (x := 2851492107403048745722729596218965) (y := 211440771947660957046974723976)
      h20 NormCert.refined_decay_certificate_21
  have h22 : refinedDecayEnergyBlock 66561 304696347018533 94208 =
      (2851845281162971059640870351054262, 3062757629383) :=
    refined_decay_energy_join (i := 66561) (m := 90112) (n := 4096)
      (a := 304696347018533) (b := 3740860616275) (c := 3062757629383)
      (x := 2851703548174996406679776570942941) (y := 141732987974652961093780111321)
      h21 NormCert.refined_decay_certificate_22
  have h23 : refinedDecayEnergyBlock 66561 304696347018533 98304 =
      (2851940287625987094127371312170968, 2507573860310) :=
    refined_decay_energy_join (i := 66561) (m := 94208) (n := 4096)
      (a := 304696347018533) (b := 3062757629383) (c := 2507573860310)
      (x := 2851845281162971059640870351054262) (y := 95006463016034486500961116706)
      h22 NormCert.refined_decay_certificate_23
  have h24 : refinedDecayEnergyBlock 66561 304696347018533 102400 =
      (2852003972362645075835335911581546, 2053027834976) :=
    refined_decay_energy_join (i := 66561) (m := 98304) (n := 4096)
      (a := 304696347018533) (b := 2507573860310) (c := 2053027834976)
      (x := 2851940287625987094127371312170968) (y := 63684736657981707964599410578)
      h23 NormCert.refined_decay_certificate_24
  have h25 : refinedDecayEnergyBlock 66561 304696347018533 106496 =
      (2852046661518249996751576251472256, 1680877025348) :=
    refined_decay_energy_join (i := 66561) (m := 102400) (n := 4096)
      (a := 304696347018533) (b := 2053027834976) (c := 1680877025348)
      (x := 2852003972362645075835335911581546) (y := 42689155604920916240339890710)
      h24 NormCert.refined_decay_certificate_25
  have h26 : refinedDecayEnergyBlock 66561 304696347018533 110592 =
      (2852075276914997995291440597167109, 1376185712735) :=
    refined_decay_energy_join (i := 66561) (m := 106496) (n := 4096)
      (a := 304696347018533) (b := 1680877025348) (c := 1376185712735)
      (x := 2852046661518249996751576251472256) (y := 28615396747998539864345694853)
      h25 NormCert.refined_decay_certificate_26
  have h27 : refinedDecayEnergyBlock 66561 304696347018533 114688 =
      (2852094458389061617361385745341641, 1126725564904) :=
    refined_decay_energy_join (i := 66561) (m := 110592) (n := 4096)
      (a := 304696347018533) (b := 1376185712735) (c := 1126725564904)
      (x := 2852075276914997995291440597167109) (y := 19181474063622069945148174532)
      h26 NormCert.refined_decay_certificate_27
  exact h27

/-- Extend the checked decay prefix through the declared zero endpoint. -/
private theorem decay_before_final :
    refinedDecayEnergyBlock 66561 304696347018533 221184 =
      (2852133457834209589501119083491484, 6215654177) := by
  have h27 := decay_prefix
  have h28 : refinedDecayEnergyBlock 66561 304696347018533 118784 =
      (2852107316115637649934286099605151, 922484870228) :=
    refined_decay_energy_join (i := 66561) (m := 114688) (n := 4096)
      (a := 304696347018533) (b := 1126725564904) (c := 922484870228)
      (x := 2852094458389061617361385745341641) (y := 12857726576032572900354263510)
      h27 NormCert.refined_decay_certificate_28
  have h29 : refinedDecayEnergyBlock 66561 304696347018533 122880 =
      (2852115934907507106973067662088139, 755266732449) :=
    refined_decay_energy_join (i := 66561) (m := 118784) (n := 4096)
      (a := 304696347018533) (b := 922484870228) (c := 755266732449)
      (x := 2852107316115637649934286099605151) (y := 8618791869457038781562482988)
      h28 NormCert.refined_decay_certificate_29
  have h30 : refinedDecayEnergyBlock 66561 304696347018533 126976 =
      (2852121712256469358384524228904418, 618360100619) :=
    refined_decay_energy_join (i := 66561) (m := 122880) (n := 4096)
      (a := 304696347018533) (b := 755266732449) (c := 618360100619)
      (x := 2852115934907507106973067662088139) (y := 5777348962251411456566816279)
      h29 NormCert.refined_decay_certificate_30
  have h31 : refinedDecayEnergyBlock 66561 304696347018533 131072 =
      (2852125584929291232316775056141944, 506270430830) :=
    refined_decay_energy_join (i := 66561) (m := 126976) (n := 4096)
      (a := 304696347018533) (b := 618360100619) (c := 506270430830)
      (x := 2852121712256469358384524228904418) (y := 3872672821873932250827237526)
      h30 NormCert.refined_decay_certificate_31
  have h32 : refinedDecayEnergyBlock 66561 304696347018533 135168 =
      (2852128180859515426477284429916934, 414499171077) :=
    refined_decay_energy_join (i := 66561) (m := 131072) (n := 4096)
      (a := 304696347018533) (b := 506270430830) (c := 414499171077)
      (x := 2852125584929291232316775056141944) (y := 2595930224194160509373774990)
      h31 NormCert.refined_decay_certificate_32
  have h33 : refinedDecayEnergyBlock 66561 304696347018533 139264 =
      (2852129920963582648317042235324670, 339363218489) :=
    refined_decay_energy_join (i := 66561) (m := 135168) (n := 4096)
      (a := 304696347018533) (b := 414499171077) (c := 339363218489)
      (x := 2852128180859515426477284429916934) (y := 1740104067221839757805407736)
      h32 NormCert.refined_decay_certificate_33
  have h34 : refinedDecayEnergyBlock 66561 304696347018533 143360 =
      (2852131087390221024406294073067627, 277847103404) :=
    refined_decay_energy_join (i := 66561) (m := 139264) (n := 4096)
      (a := 304696347018533) (b := 339363218489) (c := 277847103404)
      (x := 2852129920963582648317042235324670) (y := 1166426638376089251837742957)
      h33 NormCert.refined_decay_certificate_34
  have h35 : refinedDecayEnergyBlock 66561 304696347018533 147456 =
      (2852131869269378797143615130564041, 227481968218) :=
    refined_decay_energy_join (i := 66561) (m := 143360) (n := 4096)
      (a := 304696347018533) (b := 277847103404) (c := 227481968218)
      (x := 2852131087390221024406294073067627) (y := 781879157772737321057496414)
      h34 NormCert.refined_decay_certificate_35
  have h36 : refinedDecayEnergyBlock 66561 304696347018533 151552 =
      (2852132393378651858783955917434802, 186246483132) :=
    refined_decay_energy_join (i := 66561) (m := 147456) (n := 4096)
      (a := 304696347018533) (b := 227481968218) (c := 186246483132)
      (x := 2852131869269378797143615130564041) (y := 524109273061640340786870761)
      h35 NormCert.refined_decay_certificate_36
  have h37 : refinedDecayEnergyBlock 66561 304696347018533 155648 =
      (2852132744699603743352333186471516, 152485723357) :=
    refined_decay_energy_join (i := 66561) (m := 151552) (n := 4096)
      (a := 304696347018533) (b := 186246483132) (c := 152485723357)
      (x := 2852132393378651858783955917434802) (y := 351320951884568377269036714)
      h36 NormCert.refined_decay_certificate_37
  have h38 : refinedDecayEnergyBlock 66561 304696347018533 159744 =
      (2852132980197080359185347057525755, 124844751122) :=
    refined_decay_energy_join (i := 66561) (m := 155648) (n := 4096)
      (a := 304696347018533) (b := 152485723357) (c := 124844751122)
      (x := 2852132744699603743352333186471516) (y := 235497476615833013871054239)
      h37 NormCert.refined_decay_certificate_38
  have h39 : refinedDecayEnergyBlock 66561 304696347018533 163840 =
      (2852133138055759718259506142271839, 102214237088) :=
    refined_decay_energy_join (i := 66561) (m := 159744) (n := 4096)
      (a := 304696347018533) (b := 124844751122) (c := 102214237088)
      (x := 2852132980197080359185347057525755) (y := 157858679359074159084746084)
      h38 NormCert.refined_decay_certificate_39
  have h40 : refinedDecayEnergyBlock 66561 304696347018533 167936 =
      (2852133243871596869856980472649912, 83685939297) :=
    refined_decay_energy_join (i := 66561) (m := 163840) (n := 4096)
      (a := 304696347018533) (b := 102214237088) (c := 83685939297)
      (x := 2852133138055759718259506142271839) (y := 105815837151597474330378073)
      h39 NormCert.refined_decay_certificate_40
  have h41 : refinedDecayEnergyBlock 66561 304696347018533 172032 =
      (2852133314802073711726631925532003, 68516252112) :=
    refined_decay_energy_join (i := 66561) (m := 167936) (n := 4096)
      (a := 304696347018533) (b := 83685939297) (c := 68516252112)
      (x := 2852133243871596869856980472649912) (y := 70930476841869651452882091)
      h40 NormCert.refined_decay_certificate_41
  have h42 : refinedDecayEnergyBlock 66561 304696347018533 176128 =
      (2852133362348194226146660799562735, 56096362690) :=
    refined_decay_energy_join (i := 66561) (m := 172032) (n := 4096)
      (a := 304696347018533) (b := 68516252112) (c := 56096362690)
      (x := 2852133314802073711726631925532003) (y := 47546120514420028874030732)
      h41 NormCert.refined_decay_certificate_42
  have h43 : refinedDecayEnergyBlock 66561 304696347018533 180224 =
      (2852133394219311916790142236436812, 45927817277) :=
    refined_decay_energy_join (i := 66561) (m := 176128) (n := 4096)
      (a := 304696347018533) (b := 56096362690) (c := 45927817277)
      (x := 2852133362348194226146660799562735) (y := 31871117690643481436874077)
      h42 NormCert.refined_decay_certificate_43
  have h44 : refinedDecayEnergyBlock 66561 304696347018533 184320 =
      (2852133415583160988485834082958714, 37602516389) :=
    refined_decay_energy_join (i := 66561) (m := 180224) (n := 4096)
      (a := 304696347018533) (b := 45927817277) (c := 37602516389)
      (x := 2852133394219311916790142236436812) (y := 21363849071695691846521902)
      h43 NormCert.refined_decay_certificate_44
  have h45 : refinedDecayEnergyBlock 66561 304696347018533 188416 =
      (2852133429903777268934010218219921, 30786336582) :=
    refined_decay_energy_join (i := 66561) (m := 184320) (n := 4096)
      (a := 304696347018533) (b := 37602516389) (c := 30786336582)
      (x := 2852133415583160988485834082958714) (y := 14320616280448176135261207)
      h44 NormCert.refined_decay_certificate_45
  have h46 : refinedDecayEnergyBlock 66561 304696347018533 192512 =
      (2852133439503173441540087284693719, 25205720539) :=
    refined_decay_energy_join (i := 66561) (m := 188416) (n := 4096)
      (a := 304696347018533) (b := 30786336582) (c := 25205720539)
      (x := 2852133429903777268934010218219921) (y := 9599396172606077066473798)
      h45 NormCert.refined_decay_certificate_46
  have h47 : refinedDecayEnergyBlock 66561 304696347018533 196608 =
      (2852133445937841130250938657432805, 20636698568) :=
    refined_decay_energy_join (i := 66561) (m := 192512) (n := 4096)
      (a := 304696347018533) (b := 25205720539) (c := 20636698568)
      (x := 2852133439503173441540087284693719) (y := 6434667688710851372739086)
      h46 NormCert.refined_decay_certificate_47
  have h48 : refinedDecayEnergyBlock 66561 304696347018533 200704 =
      (2852133450251127878515133526968375, 16895899776) :=
    refined_decay_energy_join (i := 66561) (m := 196608) (n := 4096)
      (a := 304696347018533) (b := 20636698568) (c := 16895899776)
      (x := 2852133445937841130250938657432805) (y := 4313286748264194869535570)
      h47 NormCert.refined_decay_certificate_48
  have h49 : refinedDecayEnergyBlock 66561 304696347018533 204800 =
      (2852133453142410447358196913888771, 13833192732) :=
    refined_decay_energy_join (i := 66561) (m := 200704) (n := 4096)
      (a := 304696347018533) (b := 16895899776) (c := 13833192732)
      (x := 2852133450251127878515133526968375) (y := 2891282568843063386920396)
      h48 NormCert.refined_decay_certificate_49
  have h50 : refinedDecayEnergyBlock 66561 304696347018533 208896 =
      (2852133455080495116526725849968540, 11325660344) :=
    refined_decay_energy_join (i := 66561) (m := 204800) (n := 4096)
      (a := 304696347018533) (b := 13833192732) (c := 11325660344)
      (x := 2852133453142410447358196913888771) (y := 1938084669168528936079769)
      h49 NormCert.refined_decay_certificate_50
  have h51 : refinedDecayEnergyBlock 66561 304696347018533 212992 =
      (2852133456379632126162249100514595, 9272666408) :=
    refined_decay_energy_join (i := 66561) (m := 208896) (n := 4096)
      (a := 304696347018533) (b := 11325660344) (c := 9272666408)
      (x := 2852133455080495116526725849968540) (y := 1299137009635523250546055)
      h50 NormCert.refined_decay_certificate_51
  have h52 : refinedDecayEnergyBlock 66561 304696347018533 217088 =
      (2852133457250469703104409368758192, 7591817158) :=
    refined_decay_energy_join (i := 66561) (m := 212992) (n := 4096)
      (a := 304696347018533) (b := 9272666408) (c := 7591817158)
      (x := 2852133456379632126162249100514595) (y := 870837576942160268243597)
      h51 NormCert.refined_decay_certificate_52
  have h53 : refinedDecayEnergyBlock 66561 304696347018533 221184 =
      (2852133457834209589501119083491484, 6215654177) :=
    refined_decay_energy_join (i := 66561) (m := 217088) (n := 4096)
      (a := 304696347018533) (b := 7591817158) (c := 6215654177)
      (x := 2852133457250469703104409368758192) (y := 583739886396709714733292)
      h52 NormCert.refined_decay_certificate_53
  exact h53

/-- Add the final decay block, which ends at the declared zero sample. -/
private theorem decay_total :
    refinedDecayEnergyBlock 66561 304696347018533 222719 =
      (2852133457999400328060390660011604, 0) := by
  have h54 : refinedDecayEnergyBlock 66561 304696347018533 222719 =
      (2852133457999400328060390660011604, 0) :=
    refined_decay_energy_join (i := 66561) (m := 221184) (n := 1535)
      (a := 304696347018533) (b := 6215654177) (c := 0)
      (x := 2852133457834209589501119083491484) (y := 165190738559271576520120)
      decay_before_final NormCert.refined_decay_certificate_54
  exact h54

public section

/-- The checked decay prefix identifies the initial height of the final
decay block without reevaluating the preceding recurrence. -/
theorem refined_last_decay_start : refinedSplineSample 287745 = 6215654177 := by
  have hd := decay_before_final
  unfold refinedDecayEnergyBlock at hd
  have h := refined_energy_block_eq 66561 221184
  rw [refined_decay_energy_start, hd] at h
  simpa only [Nat.reduceAdd] using (congrArg Prod.snd h).symm

/-- Exact squared norm from the certified cubic samples and certified
rounded decay recurrence. -/
theorem refined_spline_norm_exact :
    (∫ u : ℝ, refinedSplineLinear u ^ 2) =
      10937248049524429650639079311813681 / 5120000000000000000000000000000000 := by
  have h := refined_decay_energy_eq 66561 222719
  rw [refined_decay_energy_start, decay_total] at h
  have hd : energyRange 66561 222719 = 2852133457999400328060390660011604 := h.symm
  have he : refinedSplineEnergy = 65623488297146577903834475870882086 := by
    have hu := energy_range_join (i := 1) (m := 66560) (n := 222719) cubic_total hd
    have hsum : refinedSplineEnergy = energyRange 1 289279 := by
      unfold refinedSplineEnergy energyRange
      refine Finset.sum_congr rfl (fun i _ ↦ ?_)
      simp only [Nat.add_comm 1 i, Nat.add_assoc, Nat.reduceAdd]
    rw [hsum]
    exact hu
  rw [refined_spline_norm_energy, he]
  norm_num only [Int.cast_ofNat]

end
end PseudoPrime.PrimeTestBounds.MillerRabin
