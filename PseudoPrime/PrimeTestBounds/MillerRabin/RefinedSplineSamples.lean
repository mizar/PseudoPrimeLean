/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import Mathlib.Data.Int.Basic
public import Mathlib.Algebra.Order.Group.Unbundled.Abs
public import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Rat.Floor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Fixed samples for the refined Miller–Rabin spline -/

public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The 521 integer controls of the refined spline, spaced 128 grid steps apart. -/
private def refinedKnots : Array ℤ :=
  #[831170, -5651703, 1261814, 2156901, 3081401, 2906517, 2047150, 948539, -182125, -1129653,
    -1760787, -1999362, -1872413, -1549528, -1093844, -520248, -233, 478101, 859934, 1109372,
    1306812, 1441328, 1419990, 1231203, 923723, 615128, 178658, -321189, -888351, -1503953,
    -1993984, -2219053, -2286872, -2187750, -1775306, -993308, 39641, 1152509, 2185606, 3010981,
    3604595, 3869920, 3766404, 3224730, 2330107, 1215695, 16044, -1100696, -2015444, -2607441,
    -2818283, -2651968, -2123553, -1233052, -103905, 1243901, 2726091, 4369018, 5694255, 7231492,
    8927774, 9827682, 10883463, 9773183, 8961625, 5479974, 328553, -1886040, -1422885, -2579567,
    -4203693, -1687255, 2069376, 7974688, 14938385, 21773800, 27751343, 32759859, 36082241,
    37192265, 35724505, 32113428, 27257187, 21798035, 16408937, 12082309, 9760347, 10234804,
    14314841, 22309237, 34514143, 50965581, 70814897, 93062775, 116364465, 139143109, 159728105,
    176364251, 187354238, 191167069, 186664747, 173183776, 150206716, 117848564, 77522576, 31453106,
    -17476228, -65343481, -107853856, -140091660, -156714197, -152692467, -123525248, -65468003,
    24121786, 146627734, 302083804, 488939567, 704023651, 942484645, 1197792824, 1461995593,
    1725739757, 1978643453, 2209494309, 2406685202, 2558501319, 2653735782, 2681715783, 2632732548,
    2498580530, 2273242952, 1951936606, 1533513669, 1018715916, 408774257, -291513883, -1075385516,
    -1934196622, -2857103434, -3831203059, -4842142934, -5873491989, -6907075656, -7922877650,
    -8899922555, -9816471538, -10649364942, -11374656996, -11968228669, -12406015276, -12664317082,
    -12720048882, -12550780171, -12134921519, -11451750631, -10481689292, -9206616826, -7609887434,
    -5676307674, -3392227464, -745715227, 2273612681, 5674257674, 9462128099, 13641478891,
    18215666675, 23186699574, 28554092144, 34315574720, 40467885565, 47006063384, 53924572074,
    61216941496, 68874370522, 76886331636, 85241652682, 93928071880, 102931615954, 112237204348,
    121828523340, 131688165978, 141797636572, 152137532821, 162687836383, 173427961949,
    184336864896, 195393251855, 206575727305, 217863112616, 229234607099, 240669725931,
    252148685740, 263652759076, 275164392776, 286667103828, 298145576672, 309586101270,
    320976659619, 332306670367, 343567084398, 354750020268, 365848172813, 376856322395,
    387771132228, 398589722535, 409309524595, 419929241672, 430448320305, 440867646482,
    451188929902, 461413493479, 471543220808, 481580700204, 491528723169, 501389796160,
    511166549574, 520861348689, 530476443577, 540013978096, 549475910093, 558864027461,
    568179892988, 577424742206, 586599407750, 595704334503, 604739598289, 613704885199,
    622599523646, 631422517511, 640172555419, 648848291847, 657448003456, 665969674017,
    674411333344, 682770842024, 691046052839, 699234772603, 707334860105, 715344099053,
    723260467753, 731082421190, 738808343593, 746436831003, 753966627936, 761396696772,
    768726213035, 775954445094, 783080611490, 790104104733, 797024518713, 803841411123,
    810554384896, 817163047368, 823666361763, 830063472531, 836354050573, 842537473396,
    848612581143, 854578287938, 860433620191, 866177559094, 871809255305, 877327854143,
    882732598983, 888022742683, 893197557022, 898256337610, 903198435065, 908023381279,
    912730484217, 917319204049, 921789126623, 926139740707, 930370502468, 934480913699,
    938470450262, 942338533867, 946084648906, 949708088448, 953208181737, 956584266457,
    959836218351, 962963727210, 965966037934, 968842645788, 971593474678, 974218377488,
    976717141744, 979089606694, 981335527709, 983454713985, 985446942712, 987312043194,
    989049884140, 990660329639, 992143264396, 993498577321, 994726152348, 995825864438,
    996797573780, 997641127331, 998356353183, 998943060537, 999401033615, 999730028044,
    999929780516, 1000000000000, 999940366308, 999750526811, 999430084772, 998978617004,
    998395689166, 997680842822, 996833589424, 995853436092, 994739900469, 993492525714,
    992110914973, 990594704904, 988943589630, 987157468685, 985236198414, 983179738547,
    980988259449, 978662026085, 976201477418, 973607236639, 970880137136, 968021222145,
    965031755600, 961913239179, 958667430796, 955296348685, 951802264608, 948187713403,
    944455492567, 940608654644, 936650505547, 932584592716, 928414695152, 924144817222,
    919779175407, 915322181076, 910778424422, 906152661160, 901449777582, 896674791536,
    891832821635, 886928984082, 881968600714, 876957025221, 871899567807, 866801599105,
    861668488679, 856505592929, 851318217677, 846111597940, 840890887489, 835661146744,
    830427316614, 825194183490, 819966358802, 814748260152, 809544088322, 804357810620,
    799193148042, 794053557311, 788942212607, 783861993811, 778815478535, 773804935303,
    768832317587, 763899257466, 759007064715, 754156726348, 749348916160, 744584016754,
    739862128368, 735183074958, 730546433099, 725951557425, 721397607408, 716883571872,
    712408291820, 707970494062, 703568814612, 699201819226, 694868059562, 690566091547,
    686294458356, 682051747194, 677836629873, 673647879704, 669484400751, 665345242353,
    661229600260, 657136821699, 653066408812, 649018015392, 644991438291, 640986602166,
    637003542112, 633042384004, 629103324586, 625186609608, 621292512857, 617421316876,
    613573296187, 609748703498, 605947751478, 602170592554, 598417307489, 594687900385,
    590982305219, 587300401880, 583642023090, 580006963317, 576394989512, 572805845786,
    569239275008, 565695033590, 562172883693, 558672592326, 555193940566, 551736729284,
    548300780643, 544885939511, 541492074466, 538119077204, 534766857906, 531435344091,
    528124466567, 524834145814, 521564298907, 518314836806, 515085658729, 511876653465,
    508687700210, 505518676128, 502369457740, 499239907603, 496129865896, 493039170753,
    489967677254, 486915262350, 483881787774, 480867091940, 477871061655, 474893634161,
    471934728805, 468994307407, 466072287021, 463168430131, 460282625621, 457414886930,
    454565125833, 451733138637, 448918780998, 446121922846, 443342443557, 440580244733,
    437835223473, 435107295636, 432396360905, 429702311789, 427025045363, 424364457694,
    421720444797, 419092904280, 416481735324, 413886837091, 411308109358, 408745453757,
    406198771749, 403667964551, 401152932906, 398653576736, 396169795093, 393701486043,
    391248549856, 388810889914, 386388410639, 383981016694, 381588614061, 379211110446,
    376848415161, 374500439624, 372167095696, 369848293378, 367543942034, 365253953293,
    362978238449, 360716705644, 358469263482, 356235824153, 354016299495, 351810602347,
    349618646130, 347440343888, 345275610618, 343124362981, 340986518879, 338861995436,
    336750709272, 334652578759, 332567521772, 330495456290, 328436301366, 326389976164,
    324356401414, 322335498921, 320327190308, 318331394710, 316348043994, 314377003932,
    312418410379, 310471856888, 308536763955, 306616268365, 304703785985]

/-- Round an integer quotient to nearest, resolving ties toward an even integer. -/
def refinedRoundQuotient (n : ℤ) (d : ℕ) : ℤ :=
  let a := n / d
  let r := n % d
  if 2 * r < d then a else if (d : ℤ) < 2 * r then a + 1 else a + a % 2

/-- The integer implementation of rounding agrees with rational
ties-to-even rounding for every positive denominator. -/
private theorem round_quotient_eq (n : ℤ) {d : ℕ} (hd : 0 < d) :
    refinedRoundQuotient n d =
      let x := (n : ℚ) / d
      let a := ⌊x⌋
      let r := x - a
      if r < 1 / 2 then a else if 1 / 2 < r then a + 1 else a + a % 2 := by
  have hqd : (0 : ℚ) < d := Nat.cast_pos.mpr hd
  have hfloor : ⌊(n : ℚ) / d⌋ = n / d := Rat.floor_intCast_div_natCast n d
  have hmod : ((n % (d : ℤ) : ℤ) : ℚ) = (n : ℚ) - (d : ℚ) * ((n / (d : ℤ) : ℤ) : ℚ) := by
    exact_mod_cast Int.emod_def n (d : ℤ)
  have hf : (n : ℚ) / d - ((n / (d : ℤ) : ℤ) : ℚ) = ((n % (d : ℤ) : ℤ) : ℚ) / d := by
    rw [hmod, sub_div, mul_comm (d : ℚ), mul_div_cancel_right₀ _ hqd.ne']
  have hleft : (((n % (d : ℤ) : ℤ) : ℚ) / d < 1 / 2) ↔ 2 * (n % (d : ℤ)) < d := by
    rw [div_lt_iff₀ hqd]
    have he : (1 / 2 : ℚ) * d = (d : ℚ) / 2 := by ring
    rw [he, lt_div_iff₀ (by norm_num only : (0 : ℚ) < 2), mul_comm]
    exact_mod_cast (Iff.rfl : 2 * (n % (d : ℤ)) < d ↔ 2 * (n % (d : ℤ)) < d)
  have hright : (1 / 2 < ((n % (d : ℤ) : ℤ) : ℚ) / d) ↔ (d : ℤ) < 2 * (n % (d : ℤ)) := by
    rw [lt_div_iff₀ hqd]
    have he : (1 / 2 : ℚ) * d = (d : ℚ) / 2 := by ring
    rw [he, div_lt_iff₀ (by norm_num only : (0 : ℚ) < 2), mul_comm]
    exact_mod_cast (Iff.rfl : (d : ℤ) < 2 * (n % (d : ℤ)) ↔ (d : ℤ) < 2 * (n % (d : ℤ)))
  simp only [refinedRoundQuotient, hfloor, hf, hleft, hright]

/-- Rounding the quotient of an integer by a positive natural denominator
changes its rational value by at most one half, including ties. -/
theorem refined_round_error_le (n : ℤ) {d : ℕ} (hd : 0 < d) :
    |(refinedRoundQuotient n d : ℚ) - (n : ℚ) / d| ≤ 1 / 2 := by
  let x : ℚ := (n : ℚ) / d
  let a : ℤ := ⌊x⌋
  have hle : (a : ℚ) ≤ x := Int.floor_le x
  have hlt : x < (a : ℚ) + 1 := Int.lt_floor_add_one x
  rw [round_quotient_eq n hd]
  change
    |(↑(if x - (a : ℚ) < 1 / 2 then a else if 1 / 2 < x - (a : ℚ) then a + 1 else a + a % 2) : ℚ) -
          x| ≤
      1 / 2
  split
  · rename_i h
    exact abs_le.mpr ⟨by linarith only [h], by linarith only [hle]⟩
  · rename_i h
    split
    · rename_i h'
      rw [Int.cast_add, Int.cast_one]
      exact abs_le.mpr ⟨by linarith only [hlt], by linarith only [h']⟩
    · rename_i h'
      have hzero : (0 : ℚ) ≤ ((a % 2 : ℤ) : ℚ) :=
        Int.cast_le.mpr (show (0 : ℤ) ≤ a % 2 from Int.emod_nonneg a (by decide))
      have hone : ((a % 2 : ℤ) : ℚ) ≤ 1 :=
        Int.cast_le.mpr (Int.le_of_lt_add_one (Int.emod_lt_of_pos a (by decide)))
      rw [Int.cast_add]
      exact
        abs_le.mpr ⟨by linarith only [not_lt.mp h', hzero], by linarith only [not_lt.mp h, hone]⟩

/-- Interpolate the four controls selected by the half-step shifted knot
coordinate. Here `t / 256` is the local coordinate in the Appendix A cubic. -/
private def refinedCubicNumerator (i : ℕ) : ℤ :=
  let k := min ((i + 127) / 128 - 2) (refinedKnots.size - 4)
  let t : ℤ := 2 * (i : ℤ) - 1 - 256 * (k : ℤ)
  let a := refinedKnots[k]?.getD 0
  let b := refinedKnots[k + 1]?.getD 0
  let c := refinedKnots[k + 2]?.getD 0
  let d := refinedKnots[k + 3]?.getD 0
  1000 *
    (-a * (t - 256) * (t - 512) * (t - 768) + 3 * b * t * (t - 512) * (t - 768) -
        3 * c * t * (t - 256) * (t - 768) +
      d * t * (t - 256) * (t - 512))

/-- Round the cubic numerator at the common denominator of the interpolation. -/
private def refinedCubicSample (i : ℕ) : ℤ :=
  refinedRoundQuotient (refinedCubicNumerator i) (6 * 256 ^ 3)

/-- The rational height before rounding in the cubic region, expressed in
units of the integer sample scale. -/
def refinedCubicValue (i : ℕ) : ℚ :=
  (refinedCubicNumerator i : ℚ) / ((6 * 256 ^ 3 : ℕ) : ℚ)

/-- The cubic piece selected by the half-grid shift at a sample index. -/
def refinedCubicPieceIndex (i : ℕ) : ℕ :=
  min ((i + 127) / 128 - 2) (refinedKnots.size - 4)

/-- The cubic prefix used in the norm certificate does not reach the cap
on the piece index. -/
theorem refined_cubic_index_of_prefix {i : ℕ} (hi : i ≤ 65536) :
    refinedCubicPieceIndex i = (i + 127) / 128 - 2 := by
  apply min_eq_left
  exact
    (Nat.sub_le_sub_right
          (Nat.div_le_div_right (Nat.add_le_add_right hi 127) :
            (i + 127) / 128 ≤ (65536 + 127) / 128)
          2).trans
      (by decide +kernel)

/-- Evaluate a cubic piece at a rational local coordinate in knot units.
The ordinates are in the same height units as the integer samples. -/
def refinedCubicPiece (k : ℕ) (x : ℚ) : ℚ :=
  let a := (refinedKnots[k]?.getD 0 : ℚ)
  let b := (refinedKnots[k + 1]?.getD 0 : ℚ)
  let c := (refinedKnots[k + 2]?.getD 0 : ℚ)
  let d := (refinedKnots[k + 3]?.getD 0 : ℚ)
  1000 *
      (-a * (x - 1) * (x - 2) * (x - 3) + 3 * b * x * (x - 2) * (x - 3) -
          3 * c * x * (x - 1) * (x - 3) +
        d * x * (x - 1) * (x - 2)) /
    6

/-- The half-grid shifted sample uses the value of its cubic piece at the
corresponding rational coordinate. The integer numerator uses scale 256. -/
theorem refined_cubic_value_eq_piece (i : ℕ) :
    refinedCubicValue i =
      refinedCubicPiece (refinedCubicPieceIndex i)
        ((2 * (i : ℚ) - 1) / 256 - refinedCubicPieceIndex i) := by
  unfold refinedCubicValue refinedCubicNumerator refinedCubicPiece refinedCubicPieceIndex
  push_cast only [Int.cast_mul, Int.cast_sub, Int.cast_add, Int.cast_neg, Int.cast_ofNat,
    Int.cast_natCast, Int.cast_one, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  ring

/-- The second and third Bernstein controls can be reconstructed from the
values at the two internal trisection points and the two endpoints. -/
def refinedCubicControls (k : ℕ) (u v : ℚ) : ℚ × ℚ × ℚ × ℚ :=
  let a := refinedCubicPiece k u
  let b := refinedCubicPiece k (u + (v - u) / 3)
  let c := refinedCubicPiece k (u + 2 * (v - u) / 3)
  let d := refinedCubicPiece k v
  ⟨a, (18 * b - 9 * c - 5 * a + 2 * d) / 6, (18 * c - 9 * b + 2 * a - 5 * d) / 6, d⟩

/-- Rational cubic Bernstein evaluation for interval certificates on the
unrounded sample ordinates. -/
private def cubicRationalBlend (r : ℚ × ℚ × ℚ × ℚ) (t : ℚ) : ℚ :=
  (1 - t) ^ 3 * r.1 + 3 * t * (1 - t) ^ 2 * r.2.1 + 3 * t ^ 2 * (1 - t) * r.2.2.1 + t ^ 3 * r.2.2.2

/-- Interpolating the four reconstructed controls equals evaluation at the
corresponding point of the original cubic piece. -/
private theorem refined_cubic_controls_eq (k : ℕ) (u v t : ℚ) :
    cubicRationalBlend (refinedCubicControls k u v) t = refinedCubicPiece k (u + t * (v - u)) := by
  unfold cubicRationalBlend refinedCubicControls refinedCubicPiece
  ring

/-- On the unit interval each of the four Bernstein weights is nonnegative,
so comparing the controls compares their evaluations. -/
private theorem rational_blend_mono {r s : ℚ × ℚ × ℚ × ℚ} {t : ℚ} (h₀ : 0 ≤ t) (h₁ : t ≤ 1)
    (ha : r.1 ≤ s.1) (hb : r.2.1 ≤ s.2.1) (hc : r.2.2.1 ≤ s.2.2.1) (hd : r.2.2.2 ≤ s.2.2.2) :
    cubicRationalBlend r t ≤ cubicRationalBlend s t := by
  have h := sub_nonneg.mpr h₁
  apply
    add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left ha (pow_nonneg h _)) ?_) ?_)
      (mul_le_mul_of_nonneg_left hd (pow_nonneg h₀ _))
  · exact mul_le_mul_of_nonneg_left hb (mul_nonneg (mul_nonneg (by norm_num only) h₀) (sq_nonneg _))
  · exact mul_le_mul_of_nonneg_left hc (mul_nonneg (mul_nonneg (by norm_num only) (sq_nonneg _)) h)

/-- Evaluating four equal Bernstein controls returns their common value. -/
private theorem rational_blend_const (z t : ℚ) : cubicRationalBlend (z, z, z, z) t = z := by
  unfold cubicRationalBlend
  ring

/-- For any point between distinct rational endpoints, the four reconstructed
controls supply a simultaneous lower and upper bound for the cubic piece. -/
theorem refined_cubic_piece_bounds {k : ℕ} {u v x lo hi : ℚ} (huv : u < v) (hx₀ : u ≤ x)
    (hx₁ : x ≤ v)
    (h :
      let r := refinedCubicControls k u v
      (lo ≤ r.1 ∧ lo ≤ r.2.1 ∧ lo ≤ r.2.2.1 ∧ lo ≤ r.2.2.2) ∧
        (r.1 ≤ hi ∧ r.2.1 ≤ hi ∧ r.2.2.1 ≤ hi ∧ r.2.2.2 ≤ hi)) :
    lo ≤ refinedCubicPiece k x ∧ refinedCubicPiece k x ≤ hi := by
  let t := (x - u) / (v - u)
  have hp := sub_pos.mpr huv
  have ht₀ : 0 ≤ t := div_nonneg (sub_nonneg.mpr hx₀) hp.le
  have ht₁ : t ≤ 1 := (div_le_one hp).mpr (sub_le_sub_right hx₁ _)
  have he : u + t * (v - u) = x := by
    dsimp only [t]
    rw [div_mul_cancel₀ _ hp.ne', add_comm u, sub_add_cancel]
  rw [← he, ← refined_cubic_controls_eq]
  have hl := rational_blend_mono (r := (lo, lo, lo, lo)) ht₀ ht₁ h.1.1 h.1.2.1 h.1.2.2.1 h.1.2.2.2
  have hh := rational_blend_mono (s := (hi, hi, hi, hi)) ht₀ ht₁ h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2
  exact ⟨(rational_blend_const lo t) ▸ hl, (rational_blend_const hi t) ▸ hh⟩

/-- The first height after the knot region uses its half-cell offset
from the last control, rounded on the same integer scale. -/
private def refinedBridgeSample : ℤ :=
  refinedRoundQuotient (1000 * refinedKnots[520]?.getD 0 * 81919) 81921

/-- One rounded rational decay step on the refined grid. -/
private def refinedDecaySample (a : ℤ) : ℤ :=
  refinedRoundQuotient (40959 * a) 40961

/-- The integer numerator of the Appendix A piecewise linear spline
at grid index `i`. The grid starts at `-13/4`, has step `1/10240`,
and divides the integer numerator by `10^15`. Both endpoints are zero. -/
def refinedSplineSample (i : ℕ) : ℤ :=
  if i = 0 ∨ 289280 ≤ i then 0
  else
    if i ≤ 66560 then refinedCubicSample i else (refinedDecaySample^[i - 66561]) refinedBridgeSample

/-- At each positive index in the cubic region, the integer sample differs
from the exact cubic interpolation by at most half a height unit. -/
theorem refined_sample_cubic_error_le {i : ℕ} (hi : 0 < i) (hmax : i ≤ 66560) :
    |(refinedSplineSample i : ℚ) - refinedCubicValue i| ≤ 1 / 2 := by
  have hend : ¬289280 ≤ i := not_le.mpr (hmax.trans_lt (by decide))
  simp only [refinedSplineSample, hi.ne', hend, or_self, ite_false, hmax, ite_true,
    refinedCubicSample, refinedCubicValue]
  exact refined_round_error_le _ (by decide)

/-- Past the bridge cell, successive refined heights are related by the
rounded decay step. This permits generating the grid in a single pass. -/
theorem refined_spline_sample_decay {i : ℕ} (hi : 66561 ≤ i) (hj : i + 1 < 289280) :
    refinedSplineSample (i + 1) = refinedRoundQuotient (40959 * refinedSplineSample i) 40961 := by
  have hi₀ : i ≠ 0 := ((by decide : 0 < 66561).trans_le hi).ne'
  have hnext : ¬i + 1 ≤ 66560 := fun h ↦
    (Nat.not_succ_le_self 66560) (hi.trans ((Nat.le_succ i).trans h))
  have hcur : ¬i ≤ 66560 := fun h ↦ (Nat.not_succ_le_self 66560) (hi.trans h)
  simp only [refinedSplineSample, hi₀, Nat.succ_ne_zero, hj.not_ge, (Nat.lt_of_succ_lt hj).not_ge,
    hnext, hcur, or_false, ite_false, Nat.sub_add_comm hi, Function.iterate_succ_apply']
  rfl

/-- The first interior sample evaluates the half-step shifted cubic. -/
theorem refined_spline_first_sample : refinedSplineSample 1 = 754651876 := by decide +kernel

/-- The left endpoint has zero height. -/
theorem refined_spline_start_zero : refinedSplineSample 0 = 0 := by decide +kernel

/-- The right endpoint has zero height. -/
theorem refined_spline_end_zero : refinedSplineSample 289280 = 0 := by decide +kernel

/-- The final sample evaluated by the four-control interpolation branch. -/
theorem refined_spline_last_cubic : refinedSplineSample 66560 = 304711249552554 := by decide +kernel

/-- The first sample after the last control uses the rational bridge. -/
theorem refined_spline_bridge : refinedSplineSample 66561 = 304696347018533 := by decide +kernel

/-- The first recurrence sample follows the bridge immediately. -/
theorem refined_spline_first_decay : refinedSplineSample 66562 = 304681469630431 := by
  decide +kernel

/-- Clearing the denominator of the four Lagrange basis polynomials
gives the integer numerator used for each interpolated height. -/
private theorem refined_cubic_num_eq (a b c d t : ℤ) :
    let z : ℚ := (t : ℚ) / 256
    ((1000 *
              (-a * (t - 256) * (t - 512) * (t - 768) + 3 * b * t * (t - 512) * (t - 768) -
                  3 * c * t * (t - 256) * (t - 768) +
                d * t * (t - 256) * (t - 512)) :
            ℤ) :
          ℚ) /
        (6 * 256 ^ 3) =
      1000 *
        (-(a : ℚ) * (z - 1) * (z - 2) * (z - 3) / 6 + (b : ℚ) * z * (z - 2) * (z - 3) / 2 -
            (c : ℚ) * z * (z - 1) * (z - 3) / 2 +
          (d : ℚ) * z * (z - 1) * (z - 2) / 6) := by
  simp only [Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_neg, Int.cast_ofNat]
  ring

/-- In the interior before the bridge, the executable sample equals the
four-point rational interpolant rounded to nearest with ties to even. -/
private theorem refined_spline_cubic_spec {i : ℕ} (hi : 0 < i) (hj : i ≤ 66560) :
    let k := min ((i + 127) / 128 - 2) (refinedKnots.size - 4)
    let z : ℚ := ((i : ℚ) - 1 / 2 - 128 * (k : ℚ)) / 128
    let a := (refinedKnots[k]?.getD 0 : ℚ)
    let b := (refinedKnots[k + 1]?.getD 0 : ℚ)
    let c := (refinedKnots[k + 2]?.getD 0 : ℚ)
    let d := (refinedKnots[k + 3]?.getD 0 : ℚ)
    let v :=
      1000 *
        (-a * (z - 1) * (z - 2) * (z - 3) / 6 + b * z * (z - 2) * (z - 3) / 2 -
            c * z * (z - 1) * (z - 3) / 2 +
          d * z * (z - 1) * (z - 2) / 6)
    refinedSplineSample i =
      let q := ⌊v⌋
      let r := v - q
      if r < 1 / 2 then q else if 1 / 2 < r then q + 1 else q + q % 2 := by
  have hlast : ¬289280 ≤ i := (hj.trans_lt (by decide : 66560 < 289280)).not_ge
  simp only [refinedSplineSample, hi.ne', hlast, or_false, ite_false, hj, ite_true]
  unfold refinedCubicSample refinedCubicNumerator
  rw [round_quotient_eq _ (by decide : 0 < 6 * 256 ^ 3)]
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  rw [refined_cubic_num_eq]
  simp only [Int.cast_sub, Int.cast_mul, Int.cast_ofNat, Int.cast_one, Int.cast_natCast]
  have he (k : ℕ) :
    (2 * (i : ℚ) - 1 - 256 * (k : ℚ)) / 256 = ((i : ℚ) - 1 / 2 - 128 * (k : ℚ)) / 128 := by ring
  rw [he]

/-- Integer convolution of the interior refined samples, indexed from zero.
The endpoints have height zero, so they contribute no terms. -/
@[expose]
def refinedSplineConvCoeff (k : ℕ) : ℤ :=
  ∑ i ∈ Finset.Icc (k - 289278) (min k 289278),
    refinedSplineSample (i + 1) * refinedSplineSample (k - i + 1)

/-- Coefficients on the convolution grid have three leading zeros before
the first interior coefficient. The finite convolution supplies trailing zeros. -/
private def refinedPaddedCoeff (j : ℕ) : ℤ :=
  if j < 3 then 0 else refinedSplineConvCoeff (j - 3)

/-- The four Bernstein controls of cell `j`, in units of
`1 / (6 * 10240 * (10^15)^2)`. They are ordered from left to right. -/
def refinedSplineControls (j : ℕ) : ℤ × ℤ × ℤ × ℤ :=
  let u := refinedPaddedCoeff j
  let v := refinedPaddedCoeff (j + 1)
  let w := refinedPaddedCoeff (j + 2)
  let z := refinedPaddedCoeff (j + 3)
  (u + 4 * v + w, 4 * v + 2 * w, 2 * v + 4 * w, v + 4 * w + z)

/-- The first convolution cell has a single nonzero control, given by
the square of the first interior sample. -/
theorem refined_spline_first_controls : refinedSplineControls 0 = (0, 0, 0, 754651876 ^ 2) := by
  decide +kernel

/-- An integer numerator between `-H*d` and `(H-1)*d` rounds
within the symmetric height bound `H`. -/
private theorem refined_round_abs_le {n H : ℤ} {d : ℕ} (hd : 0 < d) (hlo : -H * (d : ℤ) ≤ n)
    (hhi : n ≤ (H - 1) * (d : ℤ)) : |refinedRoundQuotient n d| ≤ H := by
  have hd' : (0 : ℤ) < d := Int.natCast_pos.mpr hd
  have hl := (Int.le_ediv_iff_mul_le hd').mpr hlo
  have hu : n / (d : ℤ) < H :=
    (Int.ediv_lt_iff_lt_mul hd').mpr
      (hhi.trans_lt (mul_lt_mul_of_pos_right (sub_lt_self H zero_lt_one) hd'))
  have hup := Int.add_one_le_iff.mpr hu
  have he := Int.emod_two_eq_zero_or_one (n / (d : ℤ))
  dsimp only [refinedRoundQuotient]
  split_ifs
  · exact abs_le.mpr ⟨hl, hu.le⟩
  · exact abs_le.mpr ⟨hl.trans (le_add_of_nonneg_right zero_le_one), hup⟩
  · rcases he with h | h
    · rw [h, add_zero]
      exact abs_le.mpr ⟨hl, hu.le⟩
    · rw [h]
      exact abs_le.mpr ⟨hl.trans (le_add_of_nonneg_right zero_le_one), hup⟩

/-- All of the stored cubic controls have absolute value at most `10^12`. -/
private theorem refined_knot_abs_le (i : ℕ) : |refinedKnots[i]?.getD 0| ≤ 10 ^ 12 := by
  have hall : refinedKnots.toList.all (fun a ↦ decide (|a| ≤ 10 ^ 12)) = true := by decide +kernel
  by_cases hi : i < refinedKnots.size
  · rw [getElem?_pos refinedKnots i hi]
    exact
      of_decide_eq_true
        (List.all_eq_true.mp hall _
          (by
            simp only [Option.getD_some, Array.mem_toList_iff]
            exact Array.mem_iff_getElem.mpr ⟨i, hi, rfl⟩))
  · rw [getElem?_neg refinedKnots i hi, Option.getD_none, abs_zero]
    norm_num only

/-- Multiply a bound for a control by the uniform bounds for three
integer factors in its Lagrange basis polynomial. -/
private theorem refined_knot_term_le {a x y z : ℤ} (ha : |a| ≤ 10 ^ 12) (hx : |x| ≤ 200000)
    (hy : |y| ≤ 200000) (hz : |z| ≤ 200000) : |a * x * y * z| ≤ 10 ^ 28 := by
  rw [abs_mul, abs_mul, abs_mul]
  have h :=
    mul_le_mul
      (mul_le_mul (mul_le_mul ha hx (abs_nonneg _) (by norm_num only)) hy (abs_nonneg _)
        (by norm_num only))
      hz (abs_nonneg _) (by norm_num only)
  exact h.trans (by norm_num only)

/-- The full cubic numerator is uniformly small enough for the
fixed packing base, including the signed controls near the left edge. -/
private theorem refined_cubic_abs_le {i : ℕ} (hi : i ≤ 66560) :
    |refinedCubicSample i| ≤ 10 ^ 27 := by
  let k := min ((i + 127) / 128 - 2) (refinedKnots.size - 4)
  let t : ℤ := 2 * (i : ℤ) - 1 - 256 * (k : ℤ)
  have hsize : refinedKnots.size = 521 := by decide +kernel
  have hk : k ≤ 517 := (min_le_right _ _).trans_eq (congrArg (fun n : ℕ ↦ n - 4) hsize)
  have hi' : (i : ℤ) ≤ 66560 := Int.ofNat_le.mpr hi
  have hk' : (k : ℤ) ≤ 517 := Int.ofNat_le.mpr hk
  have ht (s : ℤ) (hs₀ : 0 ≤ s) (hs₁ : s ≤ 768) : |t - s| ≤ 200000 := by
    apply abs_le.mpr
    dsimp only [t]
    constructor <;> linarith only [hi', hk', Int.natCast_nonneg i, Int.natCast_nonneg k, hs₀, hs₁]
  have ht₀ : |t| ≤ 200000 := by simpa only [sub_zero] using ht 0 le_rfl (by norm_num only)
  have h₁ := ht 256 (by norm_num only) (by norm_num only)
  have h₂ := ht 512 (by norm_num only) (by norm_num only)
  have h₃ := ht 768 (by norm_num only) le_rfl
  have ha := refined_knot_term_le (refined_knot_abs_le k) h₁ h₂ h₃
  have hb := refined_knot_term_le (refined_knot_abs_le (k + 1)) ht₀ h₂ h₃
  have hc := refined_knot_term_le (refined_knot_abs_le (k + 2)) ht₀ h₁ h₃
  have hd := refined_knot_term_le (refined_knot_abs_le (k + 3)) ht₀ h₁ h₂
  unfold refinedCubicSample refinedCubicNumerator
  apply refined_round_abs_le (by decide : 0 < 6 * 256 ^ 3)
  all_goals
    norm_num only at ⊢
    linarith only [(abs_le.mp ha).1, (abs_le.mp ha).2, (abs_le.mp hb).1, (abs_le.mp hb).2,
      (abs_le.mp hc).1, (abs_le.mp hc).2, (abs_le.mp hd).1, (abs_le.mp hd).2]

/-- The rounded decay map preserves the symmetric height bound. -/
private theorem refined_decay_abs_le {a : ℤ} (ha : |a| ≤ 10 ^ 27) :
    |refinedDecaySample a| ≤ 10 ^ 27 := by
  unfold refinedDecaySample
  apply refined_round_abs_le (by decide : 0 < 40961)
  all_goals
    norm_num only at ⊢
    linarith only [(abs_le.mp ha).1, (abs_le.mp ha).2]

/-- Every refined sample fits the same signed integer bound. This gives
a common positive offset for the packed convolution. -/
theorem refined_spline_sample_abs_le (i : ℕ) : |refinedSplineSample i| ≤ 10 ^ 27 := by
  have hbridge : |refinedBridgeSample| ≤ 10 ^ 27 := by decide +kernel
  have hiter (n : ℕ) : |(refinedDecaySample^[n]) refinedBridgeSample| ≤ 10 ^ 27 := by
    induction n with
    | zero => simpa only [Function.iterate_zero_apply] using hbridge
    | succ n ih =>
      rw [Function.iterate_succ_apply']; exact refined_decay_abs_le ih
  unfold refinedSplineSample
  split_ifs with _ hi
  · norm_num only
  · exact refined_cubic_abs_le hi
  · exact hiter _

/-- Extend the interior sample cache. After the bridge, the last
stored height supplies the next value of the rounded recurrence. -/
private def pushRefinedSample (xs : Array ℤ) (i : ℕ) : Array ℤ :=
  xs.push
    (if i < 66561 then refinedSplineSample (i + 1) else refinedDecaySample (xs[i - 1]?.getD 0))

/-- Generate the first `n` interior heights with one traversal of the grid. -/
private def refinedSamplePrefix (n : ℕ) : Array ℤ :=
  (List.range n).foldl pushRefinedSample #[]

/-- Extending the requested prefix processes exactly one more grid index. -/
private theorem refined_sample_prefix_succ (n : ℕ) :
    refinedSamplePrefix (n + 1) = pushRefinedSample (refinedSamplePrefix n) n := by
  rw [refinedSamplePrefix, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
  rfl

/-- The interior sample prefix contains one entry per index processed. -/
private theorem refined_sample_prefix_size (n : ℕ) : (refinedSamplePrefix n).size = n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [refined_sample_prefix_succ, pushRefinedSample, Array.size_push, ih]

/-- At every valid index the cached height equals the specification
using an iterated decay map. Cache indices are zero-based. -/
private theorem refined_sample_prefix_get {n i : ℕ} (hn : n ≤ 289279) (hi : i < n) :
    (refinedSamplePrefix n)[i]? = some (refinedSplineSample (i + 1)) := by
  induction n generalizing i with
  | zero => exact (Nat.not_lt_zero _ hi).elim
  | succ n ih =>
    have hn' : n ≤ 289279 := (Nat.le_succ n).trans hn
    rw [refined_sample_prefix_succ, pushRefinedSample, Array.getElem?_push,
      refined_sample_prefix_size]
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hlt | rfl
    · rw [ite_eq_right hlt.ne, ih hn' hlt]
    · rw [ite_eq_left rfl]
      by_cases h : i < 66561
      · rw [ite_eq_left h]
      · have hdec : 66561 ≤ i := Nat.le_of_not_gt h
        have hi₀ := (by decide : 0 < 66561).trans_le hdec
        have hlt : i - 1 < i := Nat.sub_lt hi₀ Nat.one_pos
        have hs : i - 1 + 1 = i := Nat.sub_add_cancel hi₀
        rw [ite_eq_right h, ih hn' hlt, Option.getD_some, hs]
        have hj : i + 1 < 289280 := Nat.lt_succ_of_le hn
        rw [refined_spline_sample_decay hdec hj, refinedDecaySample]

/-- Return the cached height at interior index `i` starting at zero.
Out-of-range indices return zero. -/
def refinedSplineCachedSample (i : ℕ) : ℤ :=
  (refinedSamplePrefix 289279)[i]?.getD 0

/-- The cached evaluation is exact throughout the entire interior grid. -/
theorem refined_spline_cached_sample_eq {i : ℕ} (hi : i < 289279) :
    refinedSplineCachedSample i = refinedSplineSample (i + 1) := by
  rw [refinedSplineCachedSample, refined_sample_prefix_get le_rfl hi, Option.getD_some]

/-- The Bernstein controls are obtained from four successive entries of
the convolution, with three zero entries before its first coefficient. -/
theorem refined_spline_controls_eq (j : ℕ) :
    let coeff (i : ℕ) := if i < 3 then 0 else refinedSplineConvCoeff (i - 3)
    let u := coeff j
    let v := coeff (j + 1)
    let w := coeff (j + 2)
    let z := coeff (j + 3)
    refinedSplineControls j = (u + 4 * v + w, 4 * v + 2 * w, 2 * v + 4 * w, v + 4 * w + z) := by
  rfl

/-- In the interior, obtain the next height from the interpolation
specification until the bridge, then advance the rounded decay. -/
private def refinedEnergyNext (i : ℕ) (a : ℤ) : ℤ :=
  if i < 66561 ∨ 289279 ≤ i then refinedSplineSample (i + 1) else refinedDecaySample a

/-- The interpolation and decay branches advance the declared heights
by one grid point. -/
private theorem refined_energy_next_eq (i : ℕ) :
    refinedEnergyNext i (refinedSplineSample i) = refinedSplineSample (i + 1) := by
  unfold refinedEnergyNext
  split_ifs with h
  · rfl
  · have hc := not_or.mp h
    exact
      (refined_spline_sample_decay (Nat.le_of_not_gt hc.1)
          (Nat.succ_lt_succ (Nat.lt_of_not_ge hc.2))).symm

/-- An energy block processes `n` heights starting at index `i`.
The returned pair contains the partial energy and the next height. -/
private def refinedEnergyBlock (i : ℕ) (a : ℤ) : ℕ → ℤ × ℤ
  | 0 => (0, a)
  | n + 1 =>
    let b := refinedEnergyNext i a
    let tail := refinedEnergyBlock (i + 1) b n
    (2 * a ^ 2 + a * b + tail.1, tail.2)

/-- The block energy equals the sum of the adjacent products and twice
the squared heights, and the returned height starts the next block. -/
private theorem refined_energy_block_eq (i n : ℕ) :
    refinedEnergyBlock i (refinedSplineSample i) n =
      ((∑ j ∈ Finset.range n,
          (2 * refinedSplineSample (i + j) ^ 2 +
            refinedSplineSample (i + j) * refinedSplineSample (i + j + 1))),
        refinedSplineSample (i + n)) := by
  induction n generalizing i with
  | zero => simp only [refinedEnergyBlock, Finset.sum_range_zero, Nat.add_zero]
  | succ n ih =>
    rw [refinedEnergyBlock, refined_energy_next_eq]
    dsimp only
    rw [ih, Finset.sum_range_succ']
    simp only [Nat.add_zero, Nat.add_right_comm i 1, Nat.add_assoc, add_comm]
    congr 1
    ac_rfl

/-- Concatenating adjacent energy blocks adds their energies and carries
forward the final height. -/
private theorem refined_energy_block_append (i m n : ℕ) (a : ℤ) :
    refinedEnergyBlock i a (m + n) =
      let p := refinedEnergyBlock i a m
      let q := refinedEnergyBlock (i + m) p.2 n
      (p.1 + q.1, q.2) := by
  induction m generalizing i a with
  | zero => simp only [zero_add, Nat.add_zero, refinedEnergyBlock]
  | succ m ih =>
    rw [Nat.succ_add, refinedEnergyBlock]
    dsimp only
    rw [ih]
    simp only [refinedEnergyBlock, Nat.add_right_comm i 1, add_assoc]

/-- A certificate row supplies a block length, its energy, and the next height. -/
private abbrev RefinedEnergyRow :=
  ℕ × ℤ × ℤ

/-- Verify each block independently against its stated energy and next height. -/
private def checkRefinedEnergy (i : ℕ) (a : ℤ) : List RefinedEnergyRow → Bool
  | [] => true
  | (n, e, b) :: rest =>
    decide (refinedEnergyBlock i a n = (e, b)) && checkRefinedEnergy (i + n) b rest

/-- The total length, energy, and final height recorded by the rows. -/
private def refinedEnergySummary (a : ℤ) : List RefinedEnergyRow → RefinedEnergyRow
  | [] => (0, 0, a)
  | (n, e, b) :: rest =>
    let (m, f, c) := refinedEnergySummary b rest
    (n + m, e + f, c)

/-- Checked block rows compose to a single exact energy and final height. -/
private theorem check_refined_energy_sound (rows : List RefinedEnergyRow) (i : ℕ) (a : ℤ)
    (h : checkRefinedEnergy i a rows = true) :
    let (n, e, b) := refinedEnergySummary a rows
    refinedEnergyBlock i a n = (e, b) := by
  induction rows generalizing i a with
  | nil => rfl
  | cons row rest ih =>
    rcases row with ⟨m, e, b⟩
    simp only [checkRefinedEnergy, Bool.and_eq_true, decide_eq_true_eq] at h
    have ht := ih (i + m) b h.2
    rcases hsum : refinedEnergySummary b rest with ⟨n, f, c⟩
    rw [hsum] at ht
    simp only [refinedEnergySummary, hsum, refined_energy_block_append, h.1, ht]

/-- The first two checked blocks give the exact energy prefix through the
1024th interior sample, including its product with the next sample. -/
theorem refined_spline_energy_prefix :
    (∑ i ∈ Finset.range 1024,
        (2 * refinedSplineSample (i + 1) ^ 2 +
          refinedSplineSample (i + 1) * refinedSplineSample (i + 2))) =
      24138012175468993883457 := by
  have hc : refinedEnergyBlock 1 754651876 1024 = (24138012175468993883457, -186269327) :=
    check_refined_energy_sound
      [(512, 17063315382261879502764, 3082586592), (512, 7074696793207114380693, -186269327)] 1
      754651876 (by decide +kernel)
  have h := congrArg Prod.fst (refined_energy_block_eq 1 1024)
  rw [refined_spline_first_sample, hc] at h
  simpa only [Nat.add_comm 1, Nat.add_assoc] using h.symm

end PseudoPrime.PrimeTestBounds.MillerRabin
