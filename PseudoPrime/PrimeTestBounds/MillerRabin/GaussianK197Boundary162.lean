/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.GaussianK197Boundary161
import all PseudoPrime.AnalyticNumberTheory.JointChebyshev.LowerPsiWalk

/-! # Signed Chebyshev bounds for compressed cell 162 -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

private def events1340593 : List (ℕ × ℕ × ℕ) :=
  ([1340617, 1340627, 1340639, 1340653, 1340681, 1340687, 1340701]).map (fun v ↦ (v, v, 1))

private theorem check_1340593 :
    AnalyticNumberTheory.JointChebyshev.lowerPsiEvents (-1000000000000000) 1340702 1340593
        1340584585181758755 events1340593 =
      true := by
  decide +kernel

private theorem psi_ticks_1340702 :
    (1340683345851347799 : ℝ) ≤
      AnalyticNumberTheory.JointChebyshev.scale * Chebyshev.psi (1340702 : ℕ) := by
  have h :=
    AnalyticNumberTheory.JointChebyshev.lower_psi_events_exit events1340593 (by decide)
      psi_ticks_1340593 check_1340593
  have ht :
    events1340593.foldl
        (fun total row ↦ total + (AnalyticNumberTheory.JointChebyshev.certifiedTicks row.2.1).1)
        1340584585181758755 =
      1340683345851347799 := by
    decide +kernel
  rw [ht] at h
  exact h

private def events1340702 : List (ℕ × ℕ × ℕ) :=
  ([1340707, 1340723, 1340743, 1340747, 1340749, 1340753, 1340761, 1340767, 1340777, 1340789,
        1340797, 1340803, 1340827, 1340837, 1340861, 1340879, 1340891, 1340897, 1340903, 1340929,
        1340947, 1340959, 1340981, 1341007, 1341017, 1341019, 1341023, 1341071, 1341073, 1341089,
        1341097, 1341101, 1341103, 1341121, 1341143, 1341167, 1341173, 1341187, 1341203, 1341209,
        1341217, 1341257, 1341259, 1341293, 1341313, 1341323, 1341359, 1341371, 1341409, 1341433,
        1341437, 1341443, 1341449, 1341467, 1341469, 1341481, 1341491, 1341493, 1341523, 1341539,
        1341547, 1341551, 1341553, 1341559, 1341577, 1341581, 1341611, 1341617, 1341619, 1341677,
        1341689, 1341701, 1341707, 1341713, 1341733, 1341737, 1341757, 1341779, 1341787, 1341839,
        1341841, 1341863, 1341869, 1341871, 1341877, 1341881, 1341883, 1341911, 1341919, 1341931,
        1341947, 1341983, 1342001, 1342007, 1342049, 1342051, 1342063, 1342067, 1342069, 1342079,
        1342087, 1342093, 1342109, 1342111, 1342139, 1342153, 1342163, 1342177, 1342181, 1342199,
        1342213, 1342219, 1342223, 1342241, 1342247, 1342259, 1342261, 1342267, 1342277, 1342279,
        1342283, 1342291, 1342333, 1342339, 1342343, 1342361, 1342379, 1342403, 1342409, 1342423,
        1342433, 1342489, 1342493, 1342499, 1342501, 1342519, 1342531, 1342547, 1342567, 1342571,
        1342573, 1342591, 1342633, 1342651, 1342657, 1342661, 1342667, 1342669, 1342697, 1342699,
        1342723, 1342727, 1342739, 1342741, 1342751, 1342753, 1342799, 1342801, 1342829, 1342849,
        1342871, 1342877, 1342883, 1342897, 1342907, 1342909, 1342963, 1342969, 1342973, 1342987,
        1343003, 1343009, 1343029, 1343033, 1343047, 1343057, 1343059, 1343071, 1343081, 1343113,
        1343161, 1343183, 1343197, 1343203, 1343219, 1343233, 1343257, 1343263, 1343299, 1343311,
        1343317, 1343327, 1343333, 1343341, 1343351, 1343369, 1343383, 1343387, 1343389, 1343413,
        1343423, 1343431, 1343467, 1343477, 1343479, 1343491, 1343501, 1343519, 1343549, 1343567,
        1343569, 1343579, 1343593, 1343597, 1343627, 1343651, 1343653, 1343669, 1343677, 1343681,
        1343689, 1343717, 1343723, 1343743, 1343747, 1343759, 1343767, 1343789, 1343791, 1343801,
        1343863, 1343873, 1343887, 1343893, 1343899, 1343911, 1343917, 1343941, 1343957, 1343963,
        1343971, 1343983, 1343987, 1344011, 1344017, 1344029, 1344043, 1344053, 1344073, 1344113,
        1344127, 1344151, 1344157, 1344163, 1344169, 1344181, 1344199, 1344227, 1344271, 1344283,
        1344311, 1344319, 1344337, 1344347, 1344359, 1344389, 1344401, 1344403, 1344407, 1344457,
        1344461, 1344463, 1344487, 1344491, 1344503, 1344509, 1344559, 1344569, 1344583, 1344589,
        1344593, 1344599, 1344601, 1344641, 1344647, 1344667, 1344671, 1344709, 1344727, 1344743,
        1344767, 1344779, 1344781, 1344793, 1344797, 1344799, 1344821, 1344823, 1344829, 1344857,
        1344859, 1344869, 1344899, 1344901, 1344907, 1344943, 1344947, 1344949, 1344979, 1345009,
        1345013, 1345027, 1345033, 1345037, 1345051, 1345079, 1345117, 1345129, 1345139, 1345153,
        1345177, 1345207, 1345229, 1345231, 1345241, 1345243, 1345271, 1345273, 1345277, 1345297,
        1345301, 1345303, 1345343, 1345349, 1345361, 1345423, 1345441, 1345451, 1345453, 1345457,
        1345471, 1345481, 1345507, 1345537, 1345541, 1345549, 1345559, 1345577, 1345583]).map
    (fun v ↦ (v, v, 1))

private theorem check_1340702 :
    AnalyticNumberTheory.JointChebyshev.lowerPsiEvents (-273000000000000) 1345593 1340702
        1340683345851347799 events1340702 =
      true := by
  decide +kernel

private theorem floor_1340702 {x : ℝ} (hx : 1340702 ≤ x) (hy : x ≤ 1345593) :
    -273 ≤ Chebyshev.psi x - x := by
  have h :=
    AnalyticNumberTheory.JointChebyshev.lower_psi_events_sound events1340702 psi_ticks_1340702
      check_1340702 hx hy
  norm_num only [AnalyticNumberTheory.JointChebyshev.scale, Int.cast_neg, Int.cast_ofNat] at h
  exact h

private theorem psi_ticks_1345593 :
    (1345607905140297036 : ℝ) ≤
      AnalyticNumberTheory.JointChebyshev.scale * Chebyshev.psi (1345593 : ℕ) := by
  have h :=
    AnalyticNumberTheory.JointChebyshev.lower_psi_events_exit events1340702 (by decide)
      psi_ticks_1340702 check_1340702
  have ht :
    events1340702.foldl
        (fun total row ↦ total + (AnalyticNumberTheory.JointChebyshev.certifiedTicks row.2.1).1)
        1340683345851347799 =
      1345607905140297036 := by
    decide +kernel
  rw [ht] at h
  exact h

private def events1345593 : List (ℕ × ℕ × ℕ) :=
  ([1345621, 1345627, 1345633, 1345649, 1345651, 1345667, 1345691, 1345693, 1345699, 1345711,
        1345733, 1345759, 1345777, 1345781, 1345783, 1345787, 1345811, 1345859, 1345879, 1345889,
        1345913, 1345921, 1345931, 1345933, 1345951, 1345957, 1345973, 1345987, 1345997, 1346003,
        1346021, 1346039, 1346063, 1346083, 1346117, 1346119, 1346123, 1346129, 1346143, 1346159,
        1346161, 1346173, 1346183, 1346243, 1346249, 1346273, 1346309, 1346311, 1346333, 1346341,
        1346353, 1346357, 1346363, 1346369, 1346377, 1346419, 1346437, 1346447, 1346461, 1346479,
        1346483, 1346491, 1346533, 1346537, 1346539, 1346567, 1346591, 1346593, 1346603, 1346623,
        1346629, 1346641, 1346647, 1346669, 1346693, 1346711, 1346729, 1346743, 1346747, 1346753,
        1346773, 1346827, 1346831, 1346843, 1346861, 1346881, 1346899, 1346909, 1346951, 1346953,
        1346957, 1346971, 1346977, 1346987, 1346993, 1346999, 1347001, 1347013, 1347019, 1347053,
        1347077, 1347091, 1347103, 1347113, 1347127, 1347149, 1347191, 1347209, 1347211, 1347221,
        1347223, 1347263, 1347277, 1347287, 1347289, 1347293, 1347329, 1347331, 1347337, 1347341,
        1347377, 1347389, 1347391, 1347397, 1347413, 1347433, 1347457, 1347469, 1347473, 1347481,
        1347487, 1347527, 1347553, 1347557, 1347569, 1347587, 1347611, 1347617, 1347623, 1347637,
        1347667, 1347679, 1347707, 1347713, 1347733, 1347739, 1347757, 1347763, 1347767, 1347769,
        1347781, 1347791, 1347817, 1347877, 1347881, 1347893, 1347901, 1347919, 1347937, 1347953,
        1347967, 1347971, 1347989, 1348001, 1348013, 1348027, 1348033, 1348051, 1348063, 1348073,
        1348111, 1348129, 1348133, 1348157, 1348177, 1348211, 1348223, 1348231, 1348247, 1348271,
        1348309, 1348313, 1348331, 1348357, 1348363, 1348379, 1348381, 1348387, 1348393, 1348409,
        1348427, 1348441, 1348483, 1348489, 1348493, 1348507, 1348511, 1348517, 1348537, 1348541,
        1348547, 1348549, 1348553, 1348561, 1348573, 1348577, 1348583, 1348597, 1348619, 1348621,
        1348637, 1348673, 1348727, 1348733, 1348747, 1348757, 1348769, 1348793, 1348843, 1348847,
        1348849, 1348871, 1348873, 1348889, 1348891, 1348901, 1348913, 1348931, 1348937, 1348939,
        1348951, 1348957, 1348961, 1348987, 1349003, 1349017, 1349053, 1349059, 1349063, 1349077,
        1349087, 1349119, 1349129, 1349143, 1349147, 1349149, 1349177, 1349189, 1349207, 1349219,
        1349233, 1349251, 1349281, 1349287, 1349317, 1349339, 1349357, 1349363, 1349371, 1349393,
        1349401, 1349407, 1349423, 1349471, 1349473, 1349531, 1349533]).map
    (fun v ↦ (v, v, 1))

private theorem check_1345593 :
    AnalyticNumberTheory.JointChebyshev.lowerPsiEvents (-273000000000000) 1349648 1345593
        1345607905140297036 events1345593 =
      true := by
  decide +kernel

private theorem floor_1345593 {x : ℝ} (hx : 1345593 ≤ x) (hy : x ≤ 1349648) :
    -273 ≤ Chebyshev.psi x - x := by
  have h :=
    AnalyticNumberTheory.JointChebyshev.lower_psi_events_sound events1345593 psi_ticks_1345593
      check_1345593 hx hy
  norm_num only [AnalyticNumberTheory.JointChebyshev.scale, Int.cast_neg, Int.cast_ofNat] at h
  exact h

private theorem psi_ticks_1349648 :
    (1349376290699149123 : ℝ) ≤
      AnalyticNumberTheory.JointChebyshev.scale * Chebyshev.psi (1349648 : ℕ) := by
  have h :=
    AnalyticNumberTheory.JointChebyshev.lower_psi_events_exit events1345593 (by decide)
      psi_ticks_1345593 check_1345593
  have ht :
    events1345593.foldl
        (fun total row ↦ total + (AnalyticNumberTheory.JointChebyshev.certifiedTicks row.2.1).1)
        1345607905140297036 =
      1349376290699149123 := by
    decide +kernel
  rw [ht] at h
  exact h

private def events1349648 : List (ℕ × ℕ × ℕ) :=
  []

private theorem check_1349648 :
    AnalyticNumberTheory.JointChebyshev.lowerPsiEvents (-273000000000000) 1349649 1349648
        1349376290699149123 events1349648 =
      true := by
  decide +kernel

private theorem floor_1349648 {x : ℝ} (hx : 1349648 ≤ x) (hy : x ≤ 1349649) :
    -273 ≤ Chebyshev.psi x - x := by
  have h :=
    AnalyticNumberTheory.JointChebyshev.lower_psi_events_sound events1349648 psi_ticks_1349648
      check_1349648 hx hy
  norm_num only [AnalyticNumberTheory.JointChebyshev.scale, Int.cast_neg, Int.cast_ofNat] at h
  exact h

private theorem psi_ticks_1349649 :
    (1349376290699149123 : ℝ) ≤
      AnalyticNumberTheory.JointChebyshev.scale * Chebyshev.psi (1349649 : ℕ) := by
  have h :=
    AnalyticNumberTheory.JointChebyshev.lower_psi_events_exit events1349648 (by decide)
      psi_ticks_1349648 check_1349648
  have ht :
    events1349648.foldl
        (fun total row ↦ total + (AnalyticNumberTheory.JointChebyshev.certifiedTicks row.2.1).1)
        1349376290699149123 =
      1349376290699149123 := by
    decide +kernel
  rw [ht] at h
  exact h

private def events1349649 : List (ℕ × ℕ × ℕ) :=
  ([1349651, 1349669, 1349671, 1349683, 1349687, 1349701, 1349707, 1349713, 1349737, 1349753,
        1349773, 1349807, 1349809, 1349827, 1349867, 1349891, 1349897, 1349903, 1349917, 1349927,
        1349941, 1349947, 1349977, 1349993, 1350001, 1350017, 1350023, 1350029, 1350047, 1350049,
        1350053, 1350059, 1350061, 1350073, 1350101, 1350119, 1350127, 1350133, 1350187, 1350203,
        1350229, 1350247]).map
    (fun v ↦ (v, v, 1))

private theorem check_1349649 :
    AnalyticNumberTheory.JointChebyshev.lowerPsiEvents (-303000000000000) 1350247 1349649
        1349376290699149123 events1349649 =
      true := by
  decide +kernel

private theorem floor_1349649 {x : ℝ} (hx : 1349649 ≤ x) (hy : x ≤ 1350247) :
    -303 ≤ Chebyshev.psi x - x := by
  have h :=
    AnalyticNumberTheory.JointChebyshev.lower_psi_events_sound events1349649 psi_ticks_1349649
      check_1349649 hx hy
  norm_num only [AnalyticNumberTheory.JointChebyshev.scale, Int.cast_neg, Int.cast_ofNat] at h
  exact h

/-- The verified lower prefix at the end of compressed cell 162. -/
public theorem psi_ticks_1350247 :
    (1349969144463903044 : ℝ) ≤
      AnalyticNumberTheory.JointChebyshev.scale * Chebyshev.psi (1350247 : ℕ) := by
  have h :=
    AnalyticNumberTheory.JointChebyshev.lower_psi_events_exit events1349649 (by decide)
      psi_ticks_1349649 check_1349649
  have ht :
    events1349649.foldl
        (fun total row ↦ total + (AnalyticNumberTheory.JointChebyshev.certifiedTicks row.2.1).1)
        1349376290699149123 =
      1349969144463903044 := by
    decide +kernel
  rw [ht] at h
  exact h

/-- The signed Chebyshev bound on this part of compressed cell 162. -/
public theorem psi_gaussian_part162_0 {x : ℝ} (hl : 1340702 ≤ x) (hu : x ≤ 1349649) :
    -273 ≤ Chebyshev.psi x - x := by
  by_cases h1345593 : x ≤ 1345593
  · exact floor_1340702 hl h1345593
  by_cases h1349648 : x ≤ 1349648
  · exact floor_1345593 (le_of_not_ge h1345593) h1349648
  exact floor_1349648 (le_of_not_ge h1349648) hu

/-- The signed Chebyshev bound on this part of compressed cell 162. -/
public theorem psi_gaussian_part162_1 {x : ℝ} (hl : 1349648 ≤ x) (hu : x ≤ 1350247) :
    -303 ≤ Chebyshev.psi x - x := by
  by_cases h1349649 : x ≤ 1349649
  · exact (by norm_num only : (-303 : ℝ) ≤ -273).trans (floor_1349648 hl h1349649)
  exact floor_1349649 (le_of_not_ge h1349649) hu

end PseudoPrime.PrimeTestBounds.MillerRabin
