/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.QuarterPrincipalUpperRows
public import PseudoPrime.PrimeTestBounds.MillerRabin.PrincipalUpperCertificate
public import PseudoPrime.PrimeTestBounds.MillerRabin.QuadraticEulerCutoffRows
public import PseudoPrime.PrimeTestBounds.MillerRabin.QuadraticEulerRowArithmetic

/-! # Principal upper bounds from the existing prime-power rows -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- A checked Euler row and an aligned upper-weight row bound the principal
summand. The prime-power identity and logarithm endpoint are reused from the
existing Euler certificate rather than checked again. -/
theorem quarter_principal_euler_row_upper {X : ℝ} (hX : 0 < X) (r : EulerCenterRow)
    (hc : eulerCenterRowCheck r = true) (w : UpperRow 1000 1000000) (hw : w.check = true)
    (hi : w.index = r.p ^ (r.k + 1)) (hcut : (w.cut : ℝ) = X) :
    (refinedSixPoleKernel.summand (1 : DirichletCharacter ℂ 1) X (r.p ^ (r.k + 1))).re ≤
      ((r.hi * ((w.weight : ℚ) / 1000000) : ℚ) : ℝ) := by
  have hp := (eulerCenterRowCheck_sound hc).1
  have hn : r.p ^ (r.k + 1) ≠ 0 := pow_ne_zero _ hp.ne_zero
  rw [refined_principal_summand_eq hX hn, checked_row_mangoldt_eq_log hc]
  have hl := (checked_row_log_bounds hc).2
  have hlog0 : 0 ≤ Real.log r.p := Real.log_natCast_nonneg r.p
  have hw0 : 0 ≤ (w.weight : ℝ) / 1000000 := div_nonneg (Nat.cast_nonneg _) (by norm_num only)
  have hweight := UpperRow.sound w hw
  rw [hcut, hi] at hweight
  have h := (mul_le_mul_of_nonneg_left hweight hlog0).trans (mul_le_mul_of_nonneg_right hl hw0)
  simpa only [Rat.cast_mul, Rat.cast_div, Rat.cast_natCast, Rat.cast_ofNat, Nat.cast_ofNat] using h

/-- Aligned independently certified Euler and weight lists bound their
summed principal contributions by a rational row sum. -/
theorem quarter_principal_euler_rows_upper {X : ℝ} (hX : 0 < X) {rows : List EulerCenterRow}
    {weights : List (UpperRow 1000 1000000)} (hc : rows.all eulerCenterRowCheck = true)
    (hw : weights.all UpperRow.check = true)
    (ha : List.Forall₂ (fun r w ↦ w.index = r.p ^ (r.k + 1) ∧ (w.cut : ℝ) = X) rows weights) :
    (rows.map
          (fun r ↦
            (refinedSixPoleKernel.summand (1 : DirichletCharacter ℂ 1) X
                (r.p ^ (r.k + 1))).re)).sum ≤
      (((List.zipWith (fun r w ↦ r.hi * ((w.weight : ℚ) / 1000000)) rows weights).sum : ℚ) :
        ℝ) := by
  induction ha with
  | nil => simp only [List.zipWith_nil_left, List.sum_nil, Rat.cast_zero, List.map_nil, le_refl]
  | @cons r w rows weights hrow htail
    ih =>
    have hc' := Bool.and_eq_true_iff.mp hc
    have hw' := Bool.and_eq_true_iff.mp hw
    have h := quarter_principal_euler_row_upper hX r hc'.1 w hw'.1 hrow.1 hrow.2
    simpa only [List.zipWith_cons_cons, List.sum_cons, Rat.cast_add, List.map_cons] using
      add_le_add h (ih hc'.2 hw'.2)

/-- Check that each upper-weight row has the common cutoff and the same
prime-power index as the corresponding existing Euler row. -/
def quarterUpperAlignmentCheck (cut : ℕ) : List EulerCenterRow → List (UpperRow 1000 1000000) → Bool
  | [], [] => true
  | r :: rows, w :: weights =>
    decide (w.index = r.p ^ (r.k + 1) ∧ w.cut = cut) && quarterUpperAlignmentCheck cut rows weights
  | _, _ => false

/-- A successful alignment check connects each Euler row to its weight row
without rechecking either row's numerical certificate. -/
theorem quarter_upper_alignment_sound {cut : ℕ} {rows : List EulerCenterRow}
    {weights : List (UpperRow 1000 1000000)}
    (hc : quarterUpperAlignmentCheck cut rows weights = true) :
    List.Forall₂ (fun r w ↦ w.index = r.p ^ (r.k + 1) ∧ (w.cut : ℝ) = (cut : ℝ)) rows weights := by
  induction rows generalizing weights with
  | nil =>
    cases weights with
    | nil => exact List.Forall₂.nil
    | cons w weights => simp only [quarterUpperAlignmentCheck, Bool.false_eq_true] at hc
  | cons r rows ih =>
    cases weights with
    | nil => simp only [quarterUpperAlignmentCheck, Bool.false_eq_true] at hc
    | cons w weights =>
      have h := Bool.and_eq_true_iff.mp hc
      have ha := of_decide_eq_true h.1
      exact List.Forall₂.cons ⟨ha.1, congrArg (fun n : ℕ ↦ (n : ℝ)) ha.2⟩ (ih h.2)

/-- Filtering the first 500 rows suffices for every endpoint through 2576. -/
private theorem center_prefix_eq {b : ℕ} (hb : b ≤ 2576)
    (ht : (centerRows50000.drop 500).all (fun r ↦ 2576 < r.p ^ (r.k + 1)) = true) :
    centerRowsBelow b = (centerRows50000.take 500).filter (fun r ↦ r.p ^ (r.k + 1) ≤ b) := by
  have hz : (centerRows50000.drop 500).filter (fun r ↦ r.p ^ (r.k + 1) ≤ b) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro r hr hle
    exact
      (not_le_of_gt (lt_of_le_of_lt hb (of_decide_eq_true (List.all_eq_true.mp ht r hr))))
        (of_decide_eq_true hle)
  unfold centerRowsBelow
  conv =>
    lhs
    rw [← List.take_append_drop 500 centerRows50000]
  rw [List.filter_append, hz, List.append_nil]

-- Computing the unused suffix of the 50000 table needs the same depth as the original alignment.
set_option maxRecDepth 30000 in
/-- Every row after the first 500 exceeds the largest required endpoint 14 × 184.
Check this once so each segment need only evaluate the first 500 rows. -/
private theorem beyond_largest_cutoff :
    (centerRows50000.drop 500).all (fun r ↦ 2576 < r.p ^ (r.k + 1)) = true := by decide +kernel

/-- Euler rows in (a,b] from the first 500 entries. This short list gives every
required prime power for b ≤ 2576 and keeps the alignment and sum checks local. -/
noncomputable def quarterEulerSlice (a b : ℕ) : List EulerCenterRow :=
  ((centerRows50000.take 500).filter (fun r ↦ r.p ^ (r.k + 1) ≤ b)).filter
    (fun r ↦ a < r.p ^ (r.k + 1))

/-- Restrict the certified Euler prefix through b to the interval (a,b]. -/
private noncomputable def centerInterval (a b : ℕ) : List EulerCenterRow :=
  (centerRowsBelow b).filter (fun r ↦ a < r.p ^ (r.k + 1))

/-- Filtering the prefix preserves its row certificates by membership. -/
private theorem centerInterval_checked (a b : ℕ) :
    (centerInterval a b).all eulerCenterRowCheck = true := by
  apply List.all_eq_true.mpr
  intro r hr
  exact List.all_eq_true.mp (centerRowsBelow_check b) r (List.mem_filter.mp hr).1

/-- For b ≤ 50000 and a function vanishing off prime powers, evaluating the filtered
Euler rows gives the exact sum over (a,b]. Apply the prefix identity to an indicator. -/
private theorem sum_centerInterval (f : ℕ → ℝ) (hf : ∀ n, ¬IsPrimePow n → f n = 0) {a b : ℕ}
    (hb : b ≤ 50000) :
    (∑ n ∈ Finset.Ioc a b, f n) = ((centerInterval a b).map (fun r ↦ f (r.p ^ (r.k + 1)))).sum := by
  have hioc : (Finset.Ioc 0 b).filter (fun n ↦ a < n) = Finset.Ioc a b := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_Ioc]
    exact ⟨fun h ↦ ⟨h.2, h.1.2⟩, fun h ↦ ⟨⟨Nat.zero_lt_of_lt h.1, h.2⟩, h.1⟩⟩
  have hz : ∀ n, ¬IsPrimePow n → (if a < n then f n else 0) = 0 := by
    intro n hn
    simp only [hf n hn, ite_self]
  rw [← hioc, Finset.sum_filter, centerRowsBelow_sum _ hz hb]
  simp only [centerInterval, List.sum_map_ite, List.map_const', List.sum_replicate, smul_zero,
    add_zero]

/-- For a positive cutoff and b ≤ 2576, use aligned weight and Euler certificates
to bound the principal sum on (a,b]. Each local rational sum yields a scalar bound. -/
theorem principalSegment_euler_le {X a b : ℕ} {F : ℚ} (hX : 0 < X) (hB : b ≤ 2576)
    (rows : List (UpperRow 1000 1000000)) (hc : rows.all UpperRow.check = true)
    (hr : quarterUpperAlignmentCheck X (quarterEulerSlice a b) rows = true)
    (hu :
      (List.zipWith (fun r w ↦ r.hi * ((w.weight : ℚ) / 1000000)) (quarterEulerSlice a b)
            rows).sum ≤
        F) :
    principalSegment X a b ≤ (F : ℝ) := by
  have hx : (0 : ℝ) < X := Nat.cast_pos.mpr hX
  have hz :
    ∀ n,
      ¬IsPrimePow n → (refinedSixPoleKernel.summand (1 : DirichletCharacter ℂ 1) X n).re = 0 := by
    intro n hn
    by_cases hn0 : n = 0
    · subst n
      simp only [LLS.PaperStatements.MellinKernel.summand, ite_true, Complex.zero_re]
    · rw [refined_principal_summand_eq hx hn0, ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hn,
        zero_mul]
  have he : quarterEulerSlice a b = centerInterval a b := by
    rw [centerInterval, center_prefix_eq hB beyond_largest_cutoff, quarterEulerSlice]
  rw [he] at hr hu
  rw [principalSegment, sum_centerInterval _ hz (hB.trans (by decide))]
  exact
    (quarter_principal_euler_rows_upper hx (centerInterval_checked a b) hc
          (quarter_upper_alignment_sound hr)).trans
      (Rat.cast_le.mpr hu)

end PseudoPrime.PrimeTestBounds.MillerRabin
