/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module
public import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedSplineMassHorner
import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedSplineExactNorm
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedSplineDecayEnergy
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedSplineSamples
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedSplinePackedTable
import Mathlib.Tactic.IntervalCases
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedSplineMassHorner
import all PseudoPrime.Analysis.IntegerIntervalComputed
import all PseudoPrime.Analysis.IntegerIntervals

/-! # Exact final Horner block for the refined mass -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

private theorem sample_at_of_decay_block {i n : ℕ} {a b : ℤ} (ha : refinedSplineSample i = a)
    (hb : (refinedDecayEnergyBlock i a n).2 = b) : refinedSplineSample (i + n) = b := by
  have h := refined_energy_block_eq i n
  exact (congrArg Prod.snd h).symm.trans (ha ▸ hb)

set_option maxRecDepth 4096 in
set_option cbv.maxSteps 250000 in
private theorem tail_sample_288257 : refinedSplineSample 288257 = 6062189123 :=
  sample_at_of_decay_block (n := 512) refined_last_decay_start (by decide_cbv)

set_option maxRecDepth 4096 in
set_option cbv.maxSteps 250000 in
private theorem tail_sample_288769 : refinedSplineSample 288769 = 5912513135 :=
  sample_at_of_decay_block (n := 512) tail_sample_288257 (by decide_cbv)

set_option maxRecDepth 4096 in
set_option cbv.maxSteps 250000 in
/-- The last sixteen interior heights begin at this certified sample. -/
private theorem refined_mass_tail_first_height : refinedSplineSample 289264 = 5771321332 :=
  sample_at_of_decay_block (n := 495) tail_sample_288769 (by decide_cbv)

/-- Enclosures of the moment-weighted controls for the final sixteen cells. -/
private def tailRows : Array Analysis.IntegerInterval :=
  #[⟨86862285315196239486349249633673739435940429544672698972033584,
      86862285315196239486349249633673739435975175297312893985266690⟩,
    ⟨80867844244725233147139687425485813095928881469309979689534248,
      80867844244725233147139687425485813095961229386982998814059590⟩,
    ⟨74873988347015562581810319798716647886978496233576482601430948,
      74873988347015562581810319798716647887008446550357144925749766⟩,
    ⟨68880717579663550903830594557914659265181870930907271094272416,
      68880717579663550903830594557914659265209423880853433823890294⟩,
    ⟨62888031900266903660315850401092554396124871298758753381007768,
      62888031900266903660315850401092554396150027115911312387704610⟩,
    ⟨56895931265559695108558726261191277284924393649113283039446848,
      56895931265559695108558726261191277284947152567495827401678666⟩,
    ⟨50904415632277412282146199401534115725566843245124281023656522,
      50904415632277412282146199401534115725587205498743093592693473⟩,
    ⟨44913484958021955130343946151219840744556966753553988004169240,
      44913484958021955130343946151219840744574932576398391979074605⟩,
    ⟨38923139200396605899904357555669316890531668948309077135538544,
      38923139200396605899904357555669316890547238574351436612384239⟩,
    ⟨32933378316141015411672947180025563337563188439685555400957788,
      32933378316141015411672947180025563337576362102880929913171717⟩,
    ⟨26944202261996247126705389424329058995463039340148379448039554,
      26944202261996247126705389424329058995473817274434524532489211⟩,
    ⟨20955610995569777285576882382897961073301606315374680936137960,
      20955610995569777285576882382897961073309988754672394708054943⟩,
    ⟨14967604474470464290190162689230322114920321601309111666248924,
      14967604474470464290190162689230322114926308779522235368389981⟩,
    ⟨8980182655443534980456911781340267075500254532149045731787260,
      8980182655443534980456911781340267075503846683164118274727207⟩,
    ⟨3242756851704175852795954064822346647752697374682560871162784,
      3242756851704175852795954064822346647753994500808532206740184⟩,
    ⟨249443022064099798639928217868393110780650330660463533626416,
      249443022064099798639928217868393110780750108843677564393148⟩]

private theorem horner_tail_interval :
    refinedMassBlock refinedMassScale refinedMassRatio (fun j ↦ tailRows[j - 578544]?.getD ⟨0, 0⟩)
        578544 16 ⟨0, 0⟩ =
      ⟨674134296245088165258395411865804686212051115851926322296991876,
        674134296245088165258395411865804686212625316803496945854322640⟩ := by
  have h : ∀ a b : Analysis.IntegerInterval, (a.lower, a.upper) = (b.lower, b.upper) → a = b :=
    fun ⟨a, b⟩ ⟨c, d⟩ h ↦ by
    cases h; rfl
  apply h
  decide_cbv

private theorem tail_height_289265 : refinedSplineSample 289265 = 5771039536 := by
  rw [show (289265 : ℕ) = 289264 + 1 from rfl, refined_spline_sample_decay (by decide) (by decide),
    refined_mass_tail_first_height]
  decide_cbv

private theorem tail_height_289266 : refinedSplineSample 289266 = 5770757754 := by
  rw [show (289266 : ℕ) = 289265 + 1 from rfl, refined_spline_sample_decay (by decide) (by decide),
    tail_height_289265]
  decide_cbv

private theorem tail_height_289267 : refinedSplineSample 289267 = 5770475986 := by
  rw [show (289267 : ℕ) = 289266 + 1 from rfl, refined_spline_sample_decay (by decide) (by decide),
    tail_height_289266]
  decide_cbv

private theorem tail_height_289268 : refinedSplineSample 289268 = 5770194231 := by
  rw [show (289268 : ℕ) = 289267 + 1 from rfl, refined_spline_sample_decay (by decide) (by decide),
    tail_height_289267]
  decide_cbv

private theorem tail_height_289269 : refinedSplineSample 289269 = 5769912490 := by
  rw [show (289269 : ℕ) = 289268 + 1 from rfl, refined_spline_sample_decay (by decide) (by decide),
    tail_height_289268]
  decide_cbv

private theorem tail_height_289270 : refinedSplineSample 289270 = 5769630763 := by
  rw [show (289270 : ℕ) = 289269 + 1 from rfl, refined_spline_sample_decay (by decide) (by decide),
    tail_height_289269]
  decide_cbv

private theorem tail_height_289271 : refinedSplineSample 289271 = 5769349050 := by
  rw [show (289271 : ℕ) = 289270 + 1 from rfl, refined_spline_sample_decay (by decide) (by decide),
    tail_height_289270]
  decide_cbv

private theorem tail_height_289272 : refinedSplineSample 289272 = 5769067350 := by
  rw [show (289272 : ℕ) = 289271 + 1 from rfl, refined_spline_sample_decay (by decide) (by decide),
    tail_height_289271]
  decide_cbv

private theorem tail_height_289273 : refinedSplineSample 289273 = 5768785664 := by
  rw [show (289273 : ℕ) = 289272 + 1 from rfl, refined_spline_sample_decay (by decide) (by decide),
    tail_height_289272]
  decide_cbv

private theorem tail_height_289274 : refinedSplineSample 289274 = 5768503992 := by
  rw [show (289274 : ℕ) = 289273 + 1 from rfl, refined_spline_sample_decay (by decide) (by decide),
    tail_height_289273]
  decide_cbv

private theorem tail_height_289275 : refinedSplineSample 289275 = 5768222334 := by
  rw [show (289275 : ℕ) = 289274 + 1 from rfl, refined_spline_sample_decay (by decide) (by decide),
    tail_height_289274]
  decide_cbv

private theorem tail_height_289276 : refinedSplineSample 289276 = 5767940689 := by
  rw [show (289276 : ℕ) = 289275 + 1 from rfl, refined_spline_sample_decay (by decide) (by decide),
    tail_height_289275]
  decide_cbv

private theorem tail_height_289277 : refinedSplineSample 289277 = 5767659058 := by
  rw [show (289277 : ℕ) = 289276 + 1 from rfl, refined_spline_sample_decay (by decide) (by decide),
    tail_height_289276]
  decide_cbv

private theorem tail_height_289278 : refinedSplineSample 289278 = 5767377441 := by
  rw [show (289278 : ℕ) = 289277 + 1 from rfl, refined_spline_sample_decay (by decide) (by decide),
    tail_height_289277]
  decide_cbv

private theorem tail_height_289279 : refinedSplineSample 289279 = 5767095838 := by
  rw [show (289279 : ℕ) = 289278 + 1 from rfl, refined_spline_sample_decay (by decide) (by decide),
    tail_height_289278]
  decide_cbv

private theorem tail_coeff_578541 : refinedSplineConvCoeff 578541 = 532540211729232136088 := by
  unfold refinedSplineConvCoeff
  rw [show (578541 - 289278 : ℕ) = 289263 from rfl, min_eq_right (by decide)]
  change
    ((List.range' 289263 16).map
          (fun i ↦ refinedSplineSample (i + 1) * refinedSplineSample (578541 - i + 1))).sum =
      532540211729232136088
  norm_num only [List.range'_succ, List.range'_zero, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, Nat.reduceAdd, Nat.reduceSub, refined_mass_tail_first_height, tail_height_289265,
    tail_height_289266, tail_height_289267, tail_height_289268, tail_height_289269,
    tail_height_289270, tail_height_289271, tail_height_289272, tail_height_289273,
    tail_height_289274, tail_height_289275, tail_height_289276, tail_height_289277,
    tail_height_289278, tail_height_289279]

private theorem tail_coeff_578542 : refinedSplineConvCoeff 578542 = 499232071336763826070 := by
  unfold refinedSplineConvCoeff
  rw [show (578542 - 289278 : ℕ) = 289264 from rfl, min_eq_right (by decide)]
  change
    ((List.range' 289264 15).map
          (fun i ↦ refinedSplineSample (i + 1) * refinedSplineSample (578542 - i + 1))).sum =
      499232071336763826070
  norm_num only [List.range'_succ, List.range'_zero, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, Nat.reduceAdd, Nat.reduceSub, refined_mass_tail_first_height, tail_height_289265,
    tail_height_289266, tail_height_289267, tail_height_289268, tail_height_289269,
    tail_height_289270, tail_height_289271, tail_height_289272, tail_height_289273,
    tail_height_289274, tail_height_289275, tail_height_289276, tail_height_289277,
    tail_height_289278, tail_height_289279]

private theorem tail_coeff_578543 : refinedSplineConvCoeff 578543 = 465927182344283997056 := by
  unfold refinedSplineConvCoeff
  rw [show (578543 - 289278 : ℕ) = 289265 from rfl, min_eq_right (by decide)]
  change
    ((List.range' 289265 14).map
          (fun i ↦ refinedSplineSample (i + 1) * refinedSplineSample (578543 - i + 1))).sum =
      465927182344283997056
  norm_num only [List.range'_succ, List.range'_zero, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, Nat.reduceAdd, Nat.reduceSub, refined_mass_tail_first_height, tail_height_289265,
    tail_height_289266, tail_height_289267, tail_height_289268, tail_height_289269,
    tail_height_289270, tail_height_289271, tail_height_289272, tail_height_289273,
    tail_height_289274, tail_height_289275, tail_height_289276, tail_height_289277,
    tail_height_289278, tail_height_289279]

private theorem tail_coeff_578544 : refinedSplineConvCoeff 578544 = 432625544510912887228 := by
  unfold refinedSplineConvCoeff
  rw [show (578544 - 289278 : ℕ) = 289266 from rfl, min_eq_right (by decide)]
  change
    ((List.range' 289266 13).map
          (fun i ↦ refinedSplineSample (i + 1) * refinedSplineSample (578544 - i + 1))).sum =
      432625544510912887228
  norm_num only [List.range'_succ, List.range'_zero, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, Nat.reduceAdd, Nat.reduceSub, refined_mass_tail_first_height, tail_height_289265,
    tail_height_289266, tail_height_289267, tail_height_289268, tail_height_289269,
    tail_height_289270, tail_height_289271, tail_height_289272, tail_height_289273,
    tail_height_289274, tail_height_289275, tail_height_289276, tail_height_289277,
    tail_height_289278, tail_height_289279]

private theorem tail_coeff_578545 : refinedSplineConvCoeff 578545 = 399327157595778621920 := by
  unfold refinedSplineConvCoeff
  rw [show (578545 - 289278 : ℕ) = 289267 from rfl, min_eq_right (by decide)]
  change
    ((List.range' 289267 12).map
          (fun i ↦ refinedSplineSample (i + 1) * refinedSplineSample (578545 - i + 1))).sum =
      399327157595778621920
  norm_num only [List.range'_succ, List.range'_zero, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, Nat.reduceAdd, Nat.reduceSub, refined_mass_tail_first_height, tail_height_289265,
    tail_height_289266, tail_height_289267, tail_height_289268, tail_height_289269,
    tail_height_289270, tail_height_289271, tail_height_289272, tail_height_289273,
    tail_height_289274, tail_height_289275, tail_height_289276, tail_height_289277,
    tail_height_289278, tail_height_289279]

private theorem tail_coeff_578546 : refinedSplineConvCoeff 578546 = 366032021369550841922 := by
  unfold refinedSplineConvCoeff
  rw [show (578546 - 289278 : ℕ) = 289268 from rfl, min_eq_right (by decide)]
  change
    ((List.range' 289268 11).map
          (fun i ↦ refinedSplineSample (i + 1) * refinedSplineSample (578546 - i + 1))).sum =
      366032021369550841922
  norm_num only [List.range'_succ, List.range'_zero, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, Nat.reduceAdd, Nat.reduceSub, refined_mass_tail_first_height, tail_height_289265,
    tail_height_289266, tail_height_289267, tail_height_289268, tail_height_289269,
    tail_height_289270, tail_height_289271, tail_height_289272, tail_height_289273,
    tail_height_289274, tail_height_289275, tail_height_289276, tail_height_289277,
    tail_height_289278, tail_height_289279]

private theorem tail_coeff_578547 : refinedSplineConvCoeff 578547 = 332740135591372883136 := by
  unfold refinedSplineConvCoeff
  rw [show (578547 - 289278 : ℕ) = 289269 from rfl, min_eq_right (by decide)]
  change
    ((List.range' 289269 10).map
          (fun i ↦ refinedSplineSample (i + 1) * refinedSplineSample (578547 - i + 1))).sum =
      332740135591372883136
  norm_num only [List.range'_succ, List.range'_zero, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, Nat.reduceAdd, Nat.reduceSub, refined_mass_tail_first_height, tail_height_289265,
    tail_height_289266, tail_height_289267, tail_height_289268, tail_height_289269,
    tail_height_289270, tail_height_289271, tail_height_289272, tail_height_289273,
    tail_height_289274, tail_height_289275, tail_height_289276, tail_height_289277,
    tail_height_289278, tail_height_289279]

private theorem tail_coeff_578548 : refinedSplineConvCoeff 578548 = 299451500020395968056 := by
  unfold refinedSplineConvCoeff
  rw [show (578548 - 289278 : ℕ) = 289270 from rfl, min_eq_right (by decide)]
  change
    ((List.range' 289270 9).map
          (fun i ↦ refinedSplineSample (i + 1) * refinedSplineSample (578548 - i + 1))).sum =
      299451500020395968056
  norm_num only [List.range'_succ, List.range'_zero, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, Nat.reduceAdd, Nat.reduceSub, refined_mass_tail_first_height, tail_height_289265,
    tail_height_289266, tail_height_289267, tail_height_289268, tail_height_289269,
    tail_height_289270, tail_height_289271, tail_height_289272, tail_height_289273,
    tail_height_289274, tail_height_289275, tail_height_289276, tail_height_289277,
    tail_height_289278, tail_height_289279]

private theorem tail_coeff_578549 : refinedSplineConvCoeff 578549 = 266166114415779205572 := by
  unfold refinedSplineConvCoeff
  rw [show (578549 - 289278 : ℕ) = 289271 from rfl, min_eq_right (by decide)]
  change
    ((List.range' 289271 8).map
          (fun i ↦ refinedSplineSample (i + 1) * refinedSplineSample (578549 - i + 1))).sum =
      266166114415779205572
  norm_num only [List.range'_succ, List.range'_zero, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, Nat.reduceAdd, Nat.reduceSub, refined_mass_tail_first_height, tail_height_289265,
    tail_height_289266, tail_height_289267, tail_height_289268, tail_height_289269,
    tail_height_289270, tail_height_289271, tail_height_289272, tail_height_289273,
    tail_height_289274, tail_height_289275, tail_height_289276, tail_height_289277,
    tail_height_289278, tail_height_289279]

private theorem tail_coeff_578550 : refinedSplineConvCoeff 578550 = 232883978548223219273 := by
  unfold refinedSplineConvCoeff
  rw [show (578550 - 289278 : ℕ) = 289272 from rfl, min_eq_right (by decide)]
  change
    ((List.range' 289272 7).map
          (fun i ↦ refinedSplineSample (i + 1) * refinedSplineSample (578550 - i + 1))).sum =
      232883978548223219273
  norm_num only [List.range'_succ, List.range'_zero, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, Nat.reduceAdd, Nat.reduceSub, refined_mass_tail_first_height, tail_height_289265,
    tail_height_289266, tail_height_289267, tail_height_289268, tail_height_289269,
    tail_height_289270, tail_height_289271, tail_height_289272, tail_height_289273,
    tail_height_289274, tail_height_289275, tail_height_289276, tail_height_289277,
    tail_height_289278, tail_height_289279]

private theorem tail_coeff_578551 : refinedSplineConvCoeff 578551 = 199605092176902327104 := by
  unfold refinedSplineConvCoeff
  rw [show (578551 - 289278 : ℕ) = 289273 from rfl, min_eq_right (by decide)]
  change
    ((List.range' 289273 6).map
          (fun i ↦ refinedSplineSample (i + 1) * refinedSplineSample (578551 - i + 1))).sum =
      199605092176902327104
  norm_num only [List.range'_succ, List.range'_zero, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, Nat.reduceAdd, Nat.reduceSub, refined_mass_tail_first_height, tail_height_289265,
    tail_height_289266, tail_height_289267, tail_height_289268, tail_height_289269,
    tail_height_289270, tail_height_289271, tail_height_289272, tail_height_289273,
    tail_height_289274, tail_height_289275, tail_height_289276, tail_height_289277,
    tail_height_289278, tail_height_289279]

private theorem tail_coeff_578552 : refinedSplineConvCoeff 578552 = 166329455060998732846 := by
  unfold refinedSplineConvCoeff
  rw [show (578552 - 289278 : ℕ) = 289274 from rfl, min_eq_right (by decide)]
  change
    ((List.range' 289274 5).map
          (fun i ↦ refinedSplineSample (i + 1) * refinedSplineSample (578552 - i + 1))).sum =
      166329455060998732846
  norm_num only [List.range'_succ, List.range'_zero, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, Nat.reduceAdd, Nat.reduceSub, refined_mass_tail_first_height, tail_height_289265,
    tail_height_289266, tail_height_289267, tail_height_289268, tail_height_289269,
    tail_height_289270, tail_height_289271, tail_height_289272, tail_height_289273,
    tail_height_289274, tail_height_289275, tail_height_289276, tail_height_289277,
    tail_height_289278, tail_height_289279]

private theorem tail_coeff_578553 : refinedSplineConvCoeff 578553 = 133057066959702525920 := by
  unfold refinedSplineConvCoeff
  rw [show (578553 - 289278 : ℕ) = 289275 from rfl, min_eq_right (by decide)]
  change
    ((List.range' 289275 4).map
          (fun i ↦ refinedSplineSample (i + 1) * refinedSplineSample (578553 - i + 1))).sum =
      133057066959702525920
  norm_num only [List.range'_succ, List.range'_zero, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, Nat.reduceAdd, Nat.reduceSub, refined_mass_tail_first_height, tail_height_289265,
    tail_height_289266, tail_height_289267, tail_height_289268, tail_height_289269,
    tail_height_289270, tail_height_289271, tail_height_289272, tail_height_289273,
    tail_height_289274, tail_height_289275, tail_height_289276, tail_height_289277,
    tail_height_289278, tail_height_289279]

private theorem tail_coeff_578554 : refinedSplineConvCoeff 578554 = 99787927643745309689 := by
  unfold refinedSplineConvCoeff
  rw [show (578554 - 289278 : ℕ) = 289276 from rfl, min_eq_right (by decide)]
  change
    ((List.range' 289276 3).map
          (fun i ↦ refinedSplineSample (i + 1) * refinedSplineSample (578554 - i + 1))).sum =
      99787927643745309689
  norm_num only [List.range'_succ, List.range'_zero, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, Nat.reduceAdd, Nat.reduceSub, refined_mass_tail_first_height, tail_height_289265,
    tail_height_289266, tail_height_289267, tail_height_289268, tail_height_289269,
    tail_height_289270, tail_height_289271, tail_height_289272, tail_height_289273,
    tail_height_289274, tail_height_289275, tail_height_289276, tail_height_289277,
    tail_height_289278, tail_height_289279]

private theorem tail_coeff_578555 : refinedSplineConvCoeff 578555 = 66522036872332381116 := by
  unfold refinedSplineConvCoeff
  rw [show (578555 - 289278 : ℕ) = 289277 from rfl, min_eq_right (by decide)]
  change
    ((List.range' 289277 2).map
          (fun i ↦ refinedSplineSample (i + 1) * refinedSplineSample (578555 - i + 1))).sum =
      66522036872332381116
  norm_num only [List.range'_succ, List.range'_zero, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, Nat.reduceAdd, Nat.reduceSub, refined_mass_tail_first_height, tail_height_289265,
    tail_height_289266, tail_height_289267, tail_height_289268, tail_height_289269,
    tail_height_289270, tail_height_289271, tail_height_289272, tail_height_289273,
    tail_height_289274, tail_height_289275, tail_height_289276, tail_height_289277,
    tail_height_289278, tail_height_289279]

private theorem tail_coeff_578556 : refinedSplineConvCoeff 578556 = 33259394404676922244 := by
  unfold refinedSplineConvCoeff
  rw [show (578556 - 289278 : ℕ) = 289278 from rfl, min_eq_right (by decide)]
  change
    ((List.range' 289278 1).map
          (fun i ↦ refinedSplineSample (i + 1) * refinedSplineSample (578556 - i + 1))).sum =
      33259394404676922244
  norm_num only [List.range'_succ, List.range'_zero, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, Nat.reduceAdd, Nat.reduceSub, refined_mass_tail_first_height, tail_height_289265,
    tail_height_289266, tail_height_289267, tail_height_289268, tail_height_289269,
    tail_height_289270, tail_height_289271, tail_height_289272, tail_height_289273,
    tail_height_289274, tail_height_289275, tail_height_289276, tail_height_289277,
    tail_height_289278, tail_height_289279]

private theorem tail_coeff_578557 : refinedSplineConvCoeff 578557 = 0 := by
  unfold refinedSplineConvCoeff
  rw [show (578557 - 289278 : ℕ) = 289279 from rfl, min_eq_right (by decide)]
  change
    ((List.range' 289279 0).map
          (fun i ↦ refinedSplineSample (i + 1) * refinedSplineSample (578557 - i + 1))).sum =
      0
  norm_num only [List.range'_succ, List.range'_zero, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, Nat.reduceAdd, Nat.reduceSub, refined_mass_tail_first_height, tail_height_289265,
    tail_height_289266, tail_height_289267, tail_height_289268, tail_height_289269,
    tail_height_289270, tail_height_289271, tail_height_289272, tail_height_289273,
    tail_height_289274, tail_height_289275, tail_height_289276, tail_height_289277,
    tail_height_289278, tail_height_289279]

private theorem tail_coeff_578558 : refinedSplineConvCoeff 578558 = 0 := by
  unfold refinedSplineConvCoeff
  rw [show (578558 - 289278 : ℕ) = 289280 from rfl, min_eq_right (by decide)]
  change
    ((List.range' 289280 0).map
          (fun i ↦ refinedSplineSample (i + 1) * refinedSplineSample (578558 - i + 1))).sum =
      0
  norm_num only [List.range'_succ, List.range'_zero, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, Nat.reduceAdd, Nat.reduceSub, refined_mass_tail_first_height, tail_height_289265,
    tail_height_289266, tail_height_289267, tail_height_289268, tail_height_289269,
    tail_height_289270, tail_height_289271, tail_height_289272, tail_height_289273,
    tail_height_289274, tail_height_289275, tail_height_289276, tail_height_289277,
    tail_height_289278, tail_height_289279]

private theorem tail_coeff_578559 : refinedSplineConvCoeff 578559 = 0 := by
  unfold refinedSplineConvCoeff
  rw [show (578559 - 289278 : ℕ) = 289281 from rfl, min_eq_right (by decide)]
  change
    ((List.range' 289281 0).map
          (fun i ↦ refinedSplineSample (i + 1) * refinedSplineSample (578559 - i + 1))).sum =
      0
  norm_num only [List.range'_succ, List.range'_zero, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, Nat.reduceAdd, Nat.reduceSub, refined_mass_tail_first_height, tail_height_289265,
    tail_height_289266, tail_height_289267, tail_height_289268, tail_height_289269,
    tail_height_289270, tail_height_289271, tail_height_289272, tail_height_289273,
    tail_height_289274, tail_height_289275, tail_height_289276, tail_height_289277,
    tail_height_289278, tail_height_289279]

private theorem tail_row_eq (j : ℕ) (hlo : 578544 ≤ j) (hhi : j < 578544 + 16) :
    refinedMassRow refinedMassMomentA refinedMassMomentB refinedMassMomentC refinedMassMomentD j =
      tailRows[j - 578544]?.getD ⟨0, 0⟩ := by
  have h : ∀ a b : Analysis.IntegerInterval, (a.lower, a.upper) = (b.lower, b.upper) → a = b :=
    fun ⟨a, b⟩ ⟨c, d⟩ h ↦ by
    cases h; rfl
  interval_cases j <;> apply h <;>
    simp only [refinedMassRow, refined_spline_table_controls_eq, refined_spline_controls_eq,
      Nat.reduceAdd, Nat.reduceLT, ite_false, Nat.reduceSub, tail_coeff_578541, tail_coeff_578542,
      tail_coeff_578543, tail_coeff_578544, tail_coeff_578545, tail_coeff_578546, tail_coeff_578547,
      tail_coeff_578548, tail_coeff_578549, tail_coeff_578550, tail_coeff_578551, tail_coeff_578552,
      tail_coeff_578553, tail_coeff_578554, tail_coeff_578555, tail_coeff_578556, tail_coeff_578557,
      tail_coeff_578558, tail_coeff_578559] <;>
    decide_cbv

public section

/-- The last sixteen Horner cells evaluate to the checked interval for the actual convolution. -/
theorem refined_horner_tail_exact :
    refinedMassGridBlock 578544 16 ⟨0, 0⟩ =
      ⟨674134296245088165258395411865804686212051115851926322296991876,
        674134296245088165258395411865804686212625316803496945854322640⟩ :=
  (refined_mass_block_congr refinedMassScale refinedMassRatio tail_row_eq ⟨0, 0⟩).trans
    horner_tail_interval

/-- Substitute the certified suffix interval into the remaining Horner
prefix, so the final sixteen rows need not be evaluated again. -/
theorem refined_horner_grid_reduce_to_prefix :
    refinedMassGridBlock 0 578560 ⟨0, 0⟩ =
      refinedMassGridBlock 0 578544
        ⟨674134296245088165258395411865804686212051115851926322296991876,
          674134296245088165258395411865804686212625316803496945854322640⟩ := by
  rw [show (578560 : ℕ) = 578544 + 16 from rfl, refined_mass_grid_block_append, Nat.zero_add,
    refined_horner_tail_exact]

end

end PseudoPrime.PrimeTestBounds.MillerRabin
