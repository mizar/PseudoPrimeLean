/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.Finite027CoarseCorrelation
import all PseudoPrime.PrimeTestBounds.MillerRabin.Finite027CoarseCorrelation
import all PseudoPrime.PrimeTestBounds.MillerRabin.Finite027Staircase

/-! # Error certificates for eight-sample staircase means -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The sum of the eight heights, the largest absolute prefix error
scaled by eight, and the sum of squared errors scaled by sixty-four. -/
private structure MeanCell where
  total : ℤ
  prefixError : ℕ
  squareError : ℕ

/-- Compute the three statistics of one cell from its eight raw heights. -/
private def meanCell (c : ℕ → ℤ) : MeanCell :=
  let s := ∑ i ∈ Finset.range 8, c i
  ⟨s, (Finset.range 8).sup (fun r ↦ (8 * (∑ i ∈ Finset.range r, c i) - (r : ℤ) * s).natAbs),
    ∑ i ∈ Finset.range 8, (8 * c i - s).natAbs ^ 2⟩

private def tailNext (z : ℕ) : ℕ :=
  (5119 * z + 2560) / 5121

private def tailAdvance (z : ℕ) : ℕ → ℕ
  | 0 => z
  | n + 1 => tailNext (tailAdvance z n)

private theorem tail_advance_eq (a n : ℕ) :
    tailAdvance (staircaseTail a) n = staircaseTail (a + n) := by
  induction n with
  | zero => rw [tailAdvance, Nat.add_zero]
  | succ n ih =>
    rw [tailAdvance, ih]; rfl

/-- Select the cubic cell before index 1040 and use a running tail seed
thereafter. Only the eight small offsets are recomputed within a tail cell. -/
private def runningMeanCell (j z : ℕ) : MeanCell :=
  if j < 1040 then meanCell (fun i ↦ staircaseCubic (8 * j + i))
  else meanCell (fun i ↦ tailAdvance z i)

private def declaredMeanCell (j : ℕ) : MeanCell :=
  meanCell (fun i ↦ finite027StairSample (8 * j + i))

private theorem mean_cell_congr {a b : ℕ → ℤ} (h : ∀ i < 8, a i = b i) :
    meanCell a = meanCell b := by
  have hs : (∑ i ∈ Finset.range 8, a i) = ∑ i ∈ Finset.range 8, b i :=
    Finset.sum_congr rfl (fun i hi ↦ h i (Finset.mem_range.mp hi))
  unfold meanCell
  simp only [hs]
  congr 1
  · apply Finset.sup_congr rfl
    intro r hr
    have hr' := (Finset.mem_range.mp hr).le
    rw [Finset.sum_congr rfl (fun i hi ↦ h i ((Finset.mem_range.mp hi).trans_le hr'))]
  · exact Finset.sum_congr rfl fun i hi ↦ by rw [h i (Finset.mem_range.mp hi)]

private theorem running_mean_cell_eq (j : ℕ) :
    runningMeanCell j (staircaseTail (8 * (j - 1040))) = declaredMeanCell j := by
  unfold runningMeanCell declaredMeanCell
  split
  · rename_i hj
    apply mean_cell_congr
    intro i hi
    have hu := Nat.mul_le_mul_left 8 (Nat.le_of_lt_succ hj)
    have hv := Nat.add_le_add hu (Nat.le_of_lt_succ hi)
    rw [finite027StairSample, ite_eq_left (hv.trans_lt (by decide))]
  · rename_i hj
    have hh := Nat.mul_le_mul_left 8 (le_of_not_gt hj)
    apply mean_cell_congr
    intro i hi
    have hix := hh.trans (Nat.le_add_right (8 * j) i)
    rw [finite027StairSample, ite_eq_right (not_lt_of_ge hix), tail_advance_eq]
    have he : 8 * (j - 1040) + i = 8 * j + i - 8320 := by rw [Nat.mul_sub, ← Nat.sub_add_comm hh]
    rw [he]

private def meanLeftTotal (j : ℕ) : ℤ :=
  if j = 0 then 0 else (declaredMeanCell (j - 1)).total

private def runningLeftTotal (j : ℕ) : ℤ :=
  if j = 0 then 0 else (runningMeanCell (j - 1) (staircaseTail (8 * (j - 1 - 1040)))).total

private theorem running_left_total_eq (j : ℕ) : runningLeftTotal j = meanLeftTotal j := by
  simp only [runningLeftTotal, meanLeftTotal, running_mean_cell_eq]

private def meanVariationTick (j : ℕ) : ℕ :=
  ((declaredMeanCell j).total - meanLeftTotal j).natAbs

/-- Incremental state for a slice. The next tail seed and the previous
cell total let the scan share the rounded recurrence and the variation
increments across neighboring cells. -/
private structure MeanScan where
  nextTail : ℕ
  previous : ℤ
  prefixError : ℕ
  squareError : ℕ
  variation : ℕ

private def meanScan (a : ℕ) : ℕ → MeanScan
  | 0 => ⟨staircaseTail (8 * (a - 1040)), runningLeftTotal a, 0, 0, 0⟩
  | n + 1 =>
    let s := meanScan a n
    let j := a + n
    let c := runningMeanCell j s.nextTail
    ⟨if j < 1040 then s.nextTail else tailAdvance s.nextTail 8, c.total,
      max s.prefixError c.prefixError, s.squareError + c.squareError,
      s.variation + (c.total - s.previous).natAbs⟩

private theorem mean_left_succ (j : ℕ) : meanLeftTotal (j + 1) = (declaredMeanCell j).total := by
  simp only [meanLeftTotal, Nat.add_one_ne_zero, ite_false, Nat.add_sub_cancel]

private theorem mean_tail_next (j : ℕ) :
    (if j < 1040 then staircaseTail (8 * (j - 1040))
      else tailAdvance (staircaseTail (8 * (j - 1040))) 8) =
      staircaseTail (8 * (j + 1 - 1040)) := by
  split
  · rename_i hj
    rw [Nat.sub_eq_zero_of_le hj.le, Nat.sub_eq_zero_of_le hj]
  · rename_i hj
    rw [tail_advance_eq]
    have he : j + 1 - 1040 = j - 1040 + 1 := Nat.sub_add_comm (le_of_not_gt hj)
    rw [he, Nat.mul_add, Nat.mul_one]

private theorem mean_scan_eq (a n : ℕ) :
    meanScan a n =
      ⟨staircaseTail (8 * (a + n - 1040)), meanLeftTotal (a + n),
        (Finset.range n).sup (fun j ↦ (declaredMeanCell (a + j)).prefixError),
        ∑ j ∈ Finset.range n, (declaredMeanCell (a + j)).squareError,
        ∑ j ∈ Finset.range n, meanVariationTick (a + j)⟩ := by
  induction n with
  | zero =>
    simp only [meanScan, Nat.add_zero, running_left_total_eq, Finset.range_zero, Finset.sup_empty,
      bot_eq_zero, Finset.sum_empty]
  | succ n ih =>
    rw [meanScan, ih]
    simp only [running_mean_cell_eq, mean_tail_next]
    rw [← Nat.add_assoc, mean_left_succ, Finset.sum_range_succ, Finset.sum_range_succ]
    have hp :
      (Finset.range (n + 1)).sup (fun j ↦ (declaredMeanCell (a + j)).prefixError) =
        max ((Finset.range n).sup (fun j ↦ (declaredMeanCell (a + j)).prefixError))
          (declaredMeanCell (a + n)).prefixError := by
      rw [Finset.range_add_one, Finset.sup_insert, max_comm]
    rw [hp]
    rfl

/-- Each of the first 26 slices covers 40 cubic cells; the remaining
29 slices each cover 120 exponential-tail cells. -/
private def meanGroupStart (j : ℕ) : ℕ :=
  if j < 26 then 40 * j else 1040 + 120 * (j - 26)

private def meanGroupLength (j : ℕ) : ℕ :=
  if j < 26 then 40 else 120

/-- Squared-error and variation totals for each slice. -/
private def meanGroupData (j : ℕ) : ℕ × ℕ :=
  (#[(179156978206235919880, 66720661623), (290369364442439754880, 106469262209),
          (2809292852728871502392, 242775080322), (50924506201633856893248, 1425477758306),
          (66768506759571298183920, 1513935710933), (5419319238858793545223384, 12562615270997),
          (104259321406551657510276192, 62612313036624),
          (477254165716869872005437848, 143321826272703),
          (18403019515119934060058323016, 987067261469727),
          (51700454122884642367683551344, 1770320494391357),
          (44642433218208220828369807072, 1650939305777587),
          (31798510134471101075796747128, 1393497518539796),
          (19908800384393348446370908712, 1101567340935056),
          (9234819839668076716145846144, 747000419123538),
          (2220086183672237901530008416, 353841989679197),
          (305531356525106721214354632, 112445257531984),
          (4069224581889804799304050832, 479070827478270),
          (10115934469741996835307915856, 781661438298828),
          (10489851157218753643235679800, 800241367082520),
          (7699664420588170837564690688, 685721285728517),
          (6033030379820906421485869208, 606944736685059),
          (4701944209841561235456787256, 535834581145261),
          (3663714178812057564899561232, 472990063845461),
          (2853577552092939147919955096, 417432895212891),
          (2222364897730238136163485816, 368382934197266),
          (1730782484894302410989713680, 325097037594481),
          (3215268616419880451064924888, 763518521210975),
          (1518785337989653970860508016, 524758057783954),
          (717423387618219072432283760, 360660585354386),
          (338886809233079891076176768, 247878152414496),
          (160078792320209137084351160, 170363995788700),
          (75615866574282091608445784, 117089347239334),
          (35718405885483484729709720, 80474252634412),
          (16872180096603250058653936, 55309090790552), (7969853473482892399681416, 38013344938850),
          (3764692175185788299127648, 26126164302819), (1778314647981722505800152, 17956232535687),
          (840016351938884327158392, 12341126050384), (396795624617534516141176, 8481923582056),
          (187432979567517151675688, 5829535113860), (88537069577477829028352, 4006576964857),
          (41821949948272271901176, 2753677379481), (19755290139554530852888, 1892572931245),
          (9331738211461665623824, 1300745078661), (4408000968331801124240, 893988142828),
          (2082192202784491579048, 614428463100), (983557942800697089704, 422290093089),
          (464599870597819921304, 290235452156), (219461437294617113272, 199475713703),
          (103666241422279832848, 137097518575), (48968464654615952264, 94225654291),
          (23131064717474624872, 64760281795), (10926341193149799192, 44509047115),
          (5161238042780315984, 30590590663), (2437996199910887448, 21024584887)])[j]?.getD
    (0, 0)

/-- The expected slice totals and the common bound on the prefix error. -/
private def meanMatches (j : ℕ) : Prop :=
  let s := meanScan (meanGroupStart j) (meanGroupLength j)
  s.prefixError ≤ 48000000000000 ∧ (s.squareError, s.variation) = meanGroupData j

private instance (j : ℕ) : Decidable (meanMatches j) :=
  inferInstanceAs (Decidable (_ ≤ _ ∧ _ = _))

private theorem mean_check_0 : meanMatches 0 := by decide +kernel

private theorem mean_check_1 : meanMatches 1 := by decide +kernel

private theorem mean_check_2 : meanMatches 2 := by decide +kernel

private theorem mean_check_3 : meanMatches 3 := by decide +kernel

private theorem mean_check_4 : meanMatches 4 := by decide +kernel

private theorem mean_check_5 : meanMatches 5 := by decide +kernel

private theorem mean_check_6 : meanMatches 6 := by decide +kernel

private theorem mean_check_7 : meanMatches 7 := by decide +kernel

private theorem mean_check_8 : meanMatches 8 := by decide +kernel

private theorem mean_check_9 : meanMatches 9 := by decide +kernel

private theorem mean_check_10 : meanMatches 10 := by decide +kernel

private theorem mean_check_11 : meanMatches 11 := by decide +kernel

private theorem mean_check_12 : meanMatches 12 := by decide +kernel

private theorem mean_check_13 : meanMatches 13 := by decide +kernel

private theorem mean_check_14 : meanMatches 14 := by decide +kernel

private theorem mean_check_15 : meanMatches 15 := by decide +kernel

private theorem mean_check_16 : meanMatches 16 := by decide +kernel

private theorem mean_check_17 : meanMatches 17 := by decide +kernel

private theorem mean_check_18 : meanMatches 18 := by decide +kernel

private theorem mean_check_19 : meanMatches 19 := by decide +kernel

private theorem mean_check_20 : meanMatches 20 := by decide +kernel

private theorem mean_check_21 : meanMatches 21 := by decide +kernel

private theorem mean_check_22 : meanMatches 22 := by decide +kernel

private theorem mean_check_23 : meanMatches 23 := by decide +kernel

private theorem mean_check_24 : meanMatches 24 := by decide +kernel

private theorem mean_check_25 : meanMatches 25 := by decide +kernel

private theorem mean_check_26 : meanMatches 26 := by decide +kernel

private theorem mean_check_27 : meanMatches 27 := by decide +kernel

private theorem mean_check_28 : meanMatches 28 := by decide +kernel

private theorem mean_check_29 : meanMatches 29 := by decide +kernel

private theorem mean_check_30 : meanMatches 30 := by decide +kernel

private theorem mean_check_31 : meanMatches 31 := by decide +kernel

private theorem mean_check_32 : meanMatches 32 := by decide +kernel

private theorem mean_check_33 : meanMatches 33 := by decide +kernel

private theorem mean_check_34 : meanMatches 34 := by decide +kernel

private theorem mean_check_35 : meanMatches 35 := by decide +kernel

private theorem mean_check_36 : meanMatches 36 := by decide +kernel

private theorem mean_check_37 : meanMatches 37 := by decide +kernel

private theorem mean_check_38 : meanMatches 38 := by decide +kernel

private theorem mean_check_39 : meanMatches 39 := by decide +kernel

private theorem mean_check_40 : meanMatches 40 := by decide +kernel

private theorem mean_check_41 : meanMatches 41 := by decide +kernel

private theorem mean_check_42 : meanMatches 42 := by decide +kernel

private theorem mean_check_43 : meanMatches 43 := by decide +kernel

private theorem mean_check_44 : meanMatches 44 := by decide +kernel

private theorem mean_check_45 : meanMatches 45 := by decide +kernel

private theorem mean_check_46 : meanMatches 46 := by decide +kernel

private theorem mean_check_47 : meanMatches 47 := by decide +kernel

private theorem mean_check_48 : meanMatches 48 := by decide +kernel

private theorem mean_check_49 : meanMatches 49 := by decide +kernel

private theorem mean_check_50 : meanMatches 50 := by decide +kernel

private theorem mean_check_51 : meanMatches 51 := by decide +kernel

private theorem mean_check_52 : meanMatches 52 := by decide +kernel

private theorem mean_check_53 : meanMatches 53 := by decide +kernel

private theorem mean_check_54 : meanMatches 54 := by decide +kernel

private theorem mean_matches (j : Fin 55) : meanMatches j := by
  fin_cases j
  · exact mean_check_0
  · exact mean_check_1
  · exact mean_check_2
  · exact mean_check_3
  · exact mean_check_4
  · exact mean_check_5
  · exact mean_check_6
  · exact mean_check_7
  · exact mean_check_8
  · exact mean_check_9
  · exact mean_check_10
  · exact mean_check_11
  · exact mean_check_12
  · exact mean_check_13
  · exact mean_check_14
  · exact mean_check_15
  · exact mean_check_16
  · exact mean_check_17
  · exact mean_check_18
  · exact mean_check_19
  · exact mean_check_20
  · exact mean_check_21
  · exact mean_check_22
  · exact mean_check_23
  · exact mean_check_24
  · exact mean_check_25
  · exact mean_check_26
  · exact mean_check_27
  · exact mean_check_28
  · exact mean_check_29
  · exact mean_check_30
  · exact mean_check_31
  · exact mean_check_32
  · exact mean_check_33
  · exact mean_check_34
  · exact mean_check_35
  · exact mean_check_36
  · exact mean_check_37
  · exact mean_check_38
  · exact mean_check_39
  · exact mean_check_40
  · exact mean_check_41
  · exact mean_check_42
  · exact mean_check_43
  · exact mean_check_44
  · exact mean_check_45
  · exact mean_check_46
  · exact mean_check_47
  · exact mean_check_48
  · exact mean_check_49
  · exact mean_check_50
  · exact mean_check_51
  · exact mean_check_52
  · exact mean_check_53
  · exact mean_check_54

private theorem mean_groups_sum {α : Type*} [AddCommMonoid α] (f : ℕ → α) (a width n : ℕ) :
    ∑ i ∈ Finset.range (width * n), f (a + i) =
      ∑ j ∈ Finset.range n, ∑ i ∈ Finset.range width, f (a + width * j + i) := by
  induction n with
  | zero => simp only [Nat.mul_zero, Finset.sum_range_zero]
  | succ n
    ih =>
    rw [Nat.mul_succ, Finset.sum_range_add,
      Finset.sum_range_succ (f := fun j ↦ ∑ i ∈ Finset.range width, f (a + width * j + i)) n, ih]
    simp only [Nat.add_assoc]

private theorem mean_sum_all {α : Type*} [AddCommMonoid α] (f : ℕ → α) :
    ∑ i ∈ Finset.range 4520, f i =
      ∑ j ∈ Finset.range 55, ∑ i ∈ Finset.range (meanGroupLength j), f (meanGroupStart j + i) := by
  rw [show (4520 : ℕ) = 1040 + 3480 by decide, Finset.sum_range_add,
    show (55 : ℕ) = 26 + 29 by decide, Finset.sum_range_add]
  have h₁ := mean_groups_sum f 0 40 26
  simp only [Nat.zero_add] at h₁
  have h₂ := mean_groups_sum f 1040 120 29
  change (∑ i ∈ Finset.range (40 * 26), f i) + (∑ i ∈ Finset.range (120 * 29), f (1040 + i)) = _
  rw [h₁, h₂]
  congr 1

private theorem mean_group_prefix {j k : ℕ} (hj : j < 55) (hk : k < meanGroupLength j) :
    (declaredMeanCell (meanGroupStart j + k)).prefixError ≤ 48000000000000 := by
  have h := (mean_matches ⟨j, hj⟩).1
  change (meanScan (meanGroupStart j) (meanGroupLength j)).prefixError ≤ _ at h
  rw [mean_scan_eq] at h
  exact
    (Finset.le_sup (f := fun i ↦ (declaredMeanCell (meanGroupStart j + i)).prefixError)
          (Finset.mem_range.mpr hk)).trans
      h

private theorem mean_prefix_bound {i : ℕ} (hi : i < 4520) :
    (declaredMeanCell i).prefixError ≤ 48000000000000 := by
  by_cases h : i < 1040
  · let j := i / 40
    have hj : j < 26 := (Nat.div_lt_iff_lt_mul (by decide : 0 < 40)).mpr h
    have hb :=
      mean_group_prefix (j := j) (k := i % 40) (hj.trans (by decide))
        (by
          rw [meanGroupLength, ite_eq_left hj]; exact Nat.mod_lt _ (by decide))
    rw [meanGroupStart, ite_eq_left hj] at hb
    dsimp only [j] at hb
    rw [Nat.div_add_mod] at hb
    exact hb
  · let k := i - 1040
    let j := k / 120
    have hk : k < 3480 := (Nat.sub_lt_iff_lt_add (le_of_not_gt h)).mpr hi
    have hj : j < 29 := (Nat.div_lt_iff_lt_mul (by decide : 0 < 120)).mpr hk
    have hJ : 26 + j < 55 := Nat.add_lt_add_left hj 26
    have hnot : ¬26 + j < 26 := not_lt_of_ge (Nat.le_add_right _ _)
    have hb :=
      mean_group_prefix (j := 26 + j) (k := k % 120) hJ
        (by
          rw [meanGroupLength, ite_eq_right hnot]; exact Nat.mod_lt _ (by decide))
    rw [meanGroupStart, ite_eq_right hnot, Nat.add_sub_cancel_left, Nat.add_assoc] at hb
    dsimp only [j] at hb
    rw [Nat.div_add_mod] at hb
    dsimp only [k] at hb
    rw [Nat.add_sub_of_le (le_of_not_gt h)] at hb
    exact hb

private theorem mean_square_total :
    (∑ j ∈ Finset.range 4520, (declaredMeanCell j).squareError) =
      238474551165309666549310732592 := by
  rw [mean_sum_all]
  have he :
    (∑ j ∈ Finset.range 55,
        ∑ i ∈ Finset.range (meanGroupLength j),
          (declaredMeanCell (meanGroupStart j + i)).squareError) =
      ∑ j ∈ Finset.range 55, (meanGroupData j).1 := by
    apply Finset.sum_congr rfl
    intro j hj
    let s := meanScan (meanGroupStart j) (meanGroupLength j)
    have h : (s.squareError, s.variation) = meanGroupData j :=
      (mean_matches ⟨j, Finset.mem_range.mp hj⟩).2
    have hp := congrArg (fun p : ℕ × ℕ ↦ p.1) h
    change s.squareError = (meanGroupData j).1 at hp
    have he := congrArg MeanScan.squareError (mean_scan_eq (meanGroupStart j) (meanGroupLength j))
    exact he.symm.trans hp
  rw [he]
  decide +kernel

private theorem mean_variation_total :
    (∑ j ∈ Finset.range 4520, meanVariationTick j) = 16253475415407424 := by
  rw [mean_sum_all]
  have he :
    (∑ j ∈ Finset.range 55,
        ∑ i ∈ Finset.range (meanGroupLength j), meanVariationTick (meanGroupStart j + i)) =
      ∑ j ∈ Finset.range 55, (meanGroupData j).2 := by
    apply Finset.sum_congr rfl
    intro j hj
    let s := meanScan (meanGroupStart j) (meanGroupLength j)
    have h : (s.squareError, s.variation) = meanGroupData j :=
      (mean_matches ⟨j, Finset.mem_range.mp hj⟩).2
    have hp := congrArg (fun p : ℕ × ℕ ↦ p.2) h
    change s.variation = (meanGroupData j).2 at hp
    have he := congrArg MeanScan.variation (mean_scan_eq (meanGroupStart j) (meanGroupLength j))
    exact he.symm.trans hp
  rw [he]
  decide +kernel

private theorem mean_total_last : (declaredMeanCell 4519).total = 46208750296 := by
  have h : (runningMeanCell 4519 (staircaseTail (8 * (4519 - 1040)))).total = 46208750296 := by
    decide +kernel
  rw [running_mean_cell_eq] at h
  exact h

/-- The eight-scaled cumulative error inside every complete cell
has absolute value at most 48000000000000. -/
public theorem finite027_mean_prefix_ticks {j i : ℕ} (hj : j < 4520) (hi : i < 8) :
    (8 * (∑ r ∈ Finset.range i, finite027StairSample (8 * j + r)) -
          (i : ℤ) * ∑ r ∈ Finset.range 8, finite027StairSample (8 * j + r)).natAbs ≤
      48000000000000 :=
  (Finset.le_sup (f := fun i ↦
        (8 * (∑ r ∈ Finset.range i, finite027StairSample (8 * j + r)) -
            (i : ℤ) * ∑ r ∈ Finset.range 8, finite027StairSample (8 * j + r)).natAbs)
        (Finset.mem_range.mpr hi)).trans
    (mean_prefix_bound hj)

end PseudoPrime.PrimeTestBounds.MillerRabin
