/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.TriangleWindow

/-! # Rational centers for the 300 triangular phase boxes -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- Proposed ordinates in units of one billionth. Only the scalar
lookup function is needed outside this file. -/
private def centerTable : Array ℕ :=
  #[14134725142, 21022039639, 25010857580, 30424876126, 32935061588, 37586178159, 40918719012,
    43327073281, 48005150881, 49773832478, 52970321478, 56446247697, 59347044003, 60831778525,
    65112544048, 67079810530, 69546401711, 72067157674, 75704690699, 77144840069, 79337375020,
    82910380854, 84735492981, 87425274613, 88809111208, 92491899271, 94651344041, 95870634228,
    98831194218, 101317851006, 103725538040, 105446623052, 107168611184, 111029535543, 111874659177,
    114320220915, 116226680321, 118790782866, 121370125002, 122946829294, 124256818554,
    127516683880, 129578704200, 131087688531, 133497737203, 134756509753, 138116042054,
    139736208952, 141123707404, 143111845808, 146000982487, 147422765343, 150053520421,
    150925257612, 153024693811, 156112909294, 157597591818, 158849988171, 161188964138,
    163030709687, 165537069188, 167184439978, 169094515416, 169911976479, 173411536520,
    174754191523, 176441434298, 178377407776, 179916484020, 182207078484, 184874467848,
    185598783678, 187228922583, 189416158656, 192026656361, 193079726604, 195265396680,
    196876481841, 198015309676, 201264751944, 202493594514, 204189671803, 205394697202,
    207906258888, 209576509717, 211690862595, 213347919360, 214547044784, 216169538508,
    219067596349, 220714918839, 221430705555, 224007000255, 224983324670, 227421444280,
    229337413306, 231250188701, 231987235253, 233693404179, 236524229666, 237769820481,
    239555477573, 241049157796, 242823271934, 244070898497, 247136990075, 248101990060,
    249573689645, 251014947795, 253069986748, 255306256455, 256380713694, 258610439492,
    259874406990, 260805084505, 263573893905, 265557851839, 266614973781, 267921915083,
    269970449024, 271494055642, 273459609188, 275587492649, 276452049503, 278250743530,
    279229250928, 282465114765, 283211185733, 284835963981, 286667445363, 287911920501,
    289579854929, 291846291329, 293558434139, 294965369619, 295573254879, 297979277062,
    299840326054, 301649325462, 302696749590, 304864371341, 305728912602, 307219496128,
    310109463147, 311165141530, 312427801181, 313985285731, 315475616089, 317734805942,
    318853104256, 321160134309, 322144558672, 323466969558, 324862866052, 327443901262,
    329033071681, 329953239728, 331474467583, 333645378525, 334211354833, 336841850428,
    338339992851, 339858216725, 341042261111, 342054877510, 344661702940, 346347870566,
    347272677584, 349316260871, 350408419349, 351878649025, 353488900489, 356017574977,
    357151302252, 357952685102, 359743754953, 361289361696, 363331330579, 364736024114,
    366212710288, 367993575482, 368968438096, 370050919212, 373061928372, 373864873911,
    375825912767, 376324092231, 378436680250, 379872975346, 381484468617, 383443529450,
    384956116815, 385861300846, 387222890222, 388846128354, 391456083564, 392245083340,
    393427743844, 395582870011, 396381854223, 397918736210, 399985119876, 401839228600,
    402861917764, 404236441800, 405134387460, 407581460387, 408947245502, 410513869193,
    411972267804, 413262736070, 415018809755, 415455214996, 418387705790, 419861364818,
    420643827625, 422076710059, 423716579627, 425069882494, 427208825084, 428127914077,
    430328745431, 431301306931, 432138641735, 433889218481, 436161006433, 437581698168,
    438621738656, 439918442214, 441683199201, 442904546303, 444319336278, 446860622696,
    447441704194, 449148545685, 450126945780, 451403308445, 453986737807, 454974683769,
    456328426689, 457903893064, 459513415281, 460087944422, 462065367275, 464057286911,
    465671539211, 466570286931, 467439046210, 469536004559, 470773655478, 472799174662,
    473835232345, 475600339369, 476769015237, 478075263767, 478942181535, 481830339376,
    482834782791, 483851427212, 485539148129, 486528718262, 488380567090, 489661761578,
    491398821594, 493314441582, 493957997805, 495358828822, 496429696216, 498580782430,
    500309084942, 501604446965, 502276270327, 504499773313, 505415231742, 506464152710,
    508800700336, 510264227944, 511562289700, 512623144531, 513668985555, 515435057167,
    517589668572, 518234223148, 520106310412, 521525193450, 522456696178, 523960530892,
    525077385687, 527903641601, 528406213852, 529806226319, 530866917884, 532688183028,
    533779630754, 535664314076, 537069759083, 538428526176, 540213166376, 540631390247,
    541847437121]

/-- Exact rational center of the i-th proposed box. The table only
supplies candidates and carries no assertion of zeta vanishing. -/
def triangleCenter (i : Fin 300) : ℚ :=
  (centerTable[i.val]?.getD 0 : ℕ) / (1000000000 : ℚ)

/-- Every chosen center exceeds 14, so the lower endpoints are positive. -/
private theorem centers_pos : ∀ i : Fin 300, 14 < triangleCenter i := by decide +kernel

/-- The upper endpoints supply the curvature bound for interpolation. -/
private theorem centers_sum : (∑ i : Fin 300, 2 * (triangleCenter i + 1 / 1000000)) ≤ 186000 := by
  decide +kernel

/-- Upper endpoints give a lower bound for the selected reciprocal mass. -/
private theorem centers_recip :
    (313 / 100 : ℚ) ≤ (∑ i : Fin 300, 2 / (triangleCenter i + 1 / 1000000)) := by decide +kernel

/-- Lower endpoints control the total phase perturbation. -/
private theorem centers_upper :
    (∑ i : Fin 300, 2 / (triangleCenter i - 1 / 1000000)) ≤ 314 / 100 := by decide +kernel

/-- The inverse squares bound the cost of replacing complex denominators. -/
private theorem centers_sq :
    (∑ i : Fin 300, 1 / (triangleCenter i - 1 / 1000000) ^ 2) ≤ 24 / 1000 := by decide +kernel

/-- Adjacent boxes are disjoint by exact comparison of their endpoints. -/
private theorem centers_gap :
    ∀ i : Fin 299,
      triangleCenter i.castSucc + 1 / 1000000 < triangleCenter i.succ - 1 / 1000000 := by
  decide +kernel

/-- Consecutive gaps imply separation of every pair of boxes.
The argument uses strict monotonicity of the rational centers. -/
private theorem centers_sep (i j : Fin 300) (hij : i < j) :
    triangleCenter i + 1 / 1000000 < triangleCenter j - 1 / 1000000 := by
  have hm : StrictMono triangleCenter := by
    apply Fin.strictMono_iff_lt_succ.mpr
    intro k
    linarith only [centers_gap k]
  have hi : i.val < 299 :=
    Nat.lt_of_succ_lt_succ (lt_of_le_of_lt (show i.val + 1 ≤ j.val from hij) j.isLt)
  let k : Fin 299 := ⟨i.val, hi⟩
  have hk : k.succ ≤ j := hij
  exact (centers_gap k).trans_le (by linarith only [hm.monotone hk])

/-- The analytic part still needed at each proposed box is a critical
zero within one millionth of its center. -/
@[expose]
def TriangleRoots : Prop :=
  ∀ i : Fin 300,
    ∃ y ∈ Set.Icc ((triangleCenter i : ℝ) - 1 / 1000000) ((triangleCenter i : ℝ) + 1 / 1000000),
      riemannZeta (((1 / 2 : ℝ) : ℂ) + (y : ℂ) * Complex.I) = 0

/-- The sine test at the 382977 nodes uses the exact rational centers.
The allowance includes the arithmetic error in a fixed-point recurrence. -/
@[expose]
def TriangleSineGrid : Prop :=
  ∀ j : ℕ,
    6656 ≤ j →
      j ≤ 389632 →
      |∑ i : Fin 300,
            2 * Real.sin ((triangleCenter i : ℝ) * (j / 512 : ℝ)) / (triangleCenter i : ℝ)| ≤
        0.885 + 0.00000001

/-- All numerical mass and separation requirements have been checked
in the kernel, leaving just zero existence and the finite sine test. -/
theorem triangle_boxes (hz : TriangleRoots) (hg : TriangleSineGrid) :
    TriangleBoxes (fun i ↦ (triangleCenter i : ℝ) - 1 / 1000000) (fun i ↦ (triangleCenter i : ℝ))
      (fun i ↦ (triangleCenter i : ℝ) + 1 / 1000000) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, hz, ?_, ?_, ?_, ?_, hg⟩
  · intro i
    have h : (14 : ℝ) < triangleCenter i := by exact_mod_cast centers_pos i
    linarith only [h]
  · intro i
    linarith only
  · intro i
    linarith only
  · intro i
    linarith only
  · intro i j hij
    simpa only [Rat.cast_add, Rat.cast_sub, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using
      (Rat.cast_lt (K := ℝ)).mpr (centers_sep i j hij)
  · rw [show (3.13 : ℝ) = 313 / 100 by norm_num only]
    simpa only [Rat.cast_sum, Rat.cast_add, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using
      (Rat.cast_le (K := ℝ)).mpr centers_recip
  · simpa only [Rat.cast_sum, Rat.cast_mul, Rat.cast_add, Rat.cast_div, Rat.cast_one,
      Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).mpr centers_sum
  · rw [show (3.14 : ℝ) = 314 / 100 by norm_num only]
    simpa only [Rat.cast_sum, Rat.cast_sub, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using
      (Rat.cast_le (K := ℝ)).mpr centers_upper
  · rw [show (0.024 : ℝ) = 24 / 1000 by norm_num only]
    simpa only [Rat.cast_sum, Rat.cast_sub, Rat.cast_pow, Rat.cast_div, Rat.cast_one,
      Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).mpr centers_sq

/-- Under RH, the 300 root brackets and the finite sine test suffice
for the stronger minimum everywhere from 101 onward. -/
theorem psi_6649_of_grid (hRH : RiemannHypothesis) {x : ℝ} (hx : 101 ≤ x) (hz : TriangleRoots)
    (hg : TriangleSineGrid) :
    |Chebyshev.psi x - x| / Real.sqrt x ≤
      min (leeNosalPsiLog (Real.log x) - psiOptimalMargin) (sincLogBound 6.649 (Real.log x)) := by
  exact psi_6649_of_certificate hRH hx (triangle_boxes hz hg)

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
