/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module
public import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedSplineFourierBounds
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedSplineFourierBounds

public import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedAbsBlock
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedAbsBlock
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedSplineSamples

/-! # Interpreting the numerical Fourier certificate -/

public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- A nonnegative height stays nonnegative and decreases under the rounded decay step.
The drop controls twice the endpoint height sum, up to one rounding allowance. -/
private theorem rounded_decay_step {a : ℤ} (ha : 0 ≤ a) :
    let b := refinedRoundQuotient (40959 * a) 40961
    0 ≤ b ∧ b ≤ a ∧ 2 * (a + b) ≤ 81922 * (a - b) + 40961 := by
  dsimp only
  let b := refinedRoundQuotient (40959 * a) 40961
  have he := abs_le.mp (refined_round_error_le (40959 * a) (d := 40961) (by decide))
  simp only [Int.cast_mul, Int.cast_ofNat, Nat.cast_ofNat] at he
  have haQ : (0 : ℚ) ≤ (a : ℚ) := by exact_mod_cast ha
  have h₁ : (-1 : ℚ) < (b : ℚ) := by linarith only [he.1, haQ]
  have h₂ : (b : ℚ) < (a : ℚ) + 1 := by linarith only [he.2, haQ]
  have h₁Z : (-1 : ℤ) < b := by exact_mod_cast h₁
  have h₂Z : b < a + 1 := by exact_mod_cast h₂
  refine ⟨Int.add_one_le_iff.mpr h₁Z, Int.lt_add_one_iff.mp h₂Z, ?_⟩
  have hbQ : (b : ℚ) ≤ (a : ℚ) := Int.cast_le.mpr (Int.lt_add_one_iff.mp h₂Z)
  have h₃ : 2 * ((a : ℚ) + (b : ℚ)) ≤ 81922 * ((a : ℚ) - (b : ℚ)) + 40961 := by
    linarith only [he.2, hbQ]
  exact_mod_cast h₃

/-- Apply the rounded decay inequalities to an interior cell or to the final drop to zero. -/
private theorem spline_decay_step {i : ℕ} (hi : 66561 ≤ i) (hend : i + 1 ≤ 289280)
    (ha : 0 ≤ refinedSplineSample i) :
    0 ≤ refinedSplineSample (i + 1) ∧
      refinedSplineSample (i + 1) ≤ refinedSplineSample i ∧
      2 * (refinedSplineSample i + refinedSplineSample (i + 1)) ≤
        81922 * (refinedSplineSample i - refinedSplineSample (i + 1)) + 40961 := by
  rcases lt_or_eq_of_le hend with h | h
  · rw [refined_spline_sample_decay hi h]
    exact rounded_decay_step ha
  · rw [h, refined_spline_end_zero]
    exact ⟨le_rfl, ha, by linarith only [ha]⟩

/-- Sum the decay inequalities over consecutive cells starting at a nonnegative height.
The height drops telescope in both the variation identity and the absolute height bound. -/
private theorem refined_abs_decay_bounds {i n : ℕ} (hi : 66561 ≤ i) (hend : i + n ≤ 289280)
    (ha : 0 ≤ refinedSplineSample i) :
    let p := refinedAbsBlock i (refinedSplineSample i) n
    p.1 = refinedSplineSample i - refinedSplineSample (i + n) ∧
      2 * p.2.1 ≤
        81922 * (refinedSplineSample i - refinedSplineSample (i + n)) + 40961 * (n : ℤ) := by
  dsimp only
  induction n generalizing i with
  | zero =>
    simp only [refinedAbsBlock, sub_self, Nat.cast_zero, mul_zero, add_zero, le_rfl, and_self]
  | succ n ih =>
    have hend' : i + 1 + n ≤ 289280 := (Nat.add_right_comm i 1 n).symm ▸ hend
    obtain ⟨hb, hab, hs⟩ := spline_decay_step hi ((Nat.le_add_right _ _).trans hend') ha
    obtain ⟨hv, hm⟩ := ih (hi.trans (Nat.le_succ i)) hend' hb
    rw [refinedAbsBlock, refined_abs_next_eq]
    dsimp only
    rw [abs_of_nonpos (sub_nonpos.mpr hab), abs_of_nonneg ha, abs_of_nonneg hb, hv,
      Nat.add_right_comm i 1 n, Nat.cast_succ]
    rw [Nat.add_right_comm i 1 n] at hm
    have hc : refinedSplineSample (i + (n + 1)) = refinedSplineSample (i + n + 1) :=
      congrArg refinedSplineSample (Nat.add_assoc i n 1).symm
    rw [hc]
    constructor
    · rw [neg_sub]
      exact
        sub_add_sub_cancel (refinedSplineSample i) (refinedSplineSample (i + 1))
          (refinedSplineSample (i + n + 1))
    · linarith only [hs, hm]

/-- Evaluate the terminal drop and the rounding allowance on the entire decay region. -/
private theorem refined_abs_tail_bounds :
    (refinedAbsBlock 66561 304696347018533 222719).1 = 304696347018533 ∧
      2 * (refinedAbsBlock 66561 304696347018533 222719).2.1 ≤ 24961334149575053385 := by
  have hstart : 0 ≤ refinedSplineSample 66561 :=
    refined_spline_bridge.symm ▸ (by decide : (0 : ℤ) ≤ 304696347018533)
  have h := refined_abs_decay_bounds (i := 66561) (n := 222719) le_rfl (by decide) hstart
  change _ ∧ _ at h
  rw [show 66561 + 222719 = 289280 by decide, refined_spline_bridge, refined_spline_end_zero] at h
  exact h

/-- Bound the variation and the absolute heights of the whole grid from the checked prefix
and the telescoping bounds for the remaining cells. -/
private theorem refined_fourier_totals_of_prefix
    (hv : (refinedAbsBlock 0 0 66561).1 ≤ 1735303652981467)
    (hs : (refinedAbsBlock 0 0 66561).2.1 ≤ 56946532925212473307) :
    refinedSplineVariation ≤ 2040000000000000 ∧ refinedSplineAbsHeights ≤ 69427200000000000000 := by
  have hp : (refinedAbsBlock 0 0 66561).2.2 = 304696347018533 := by
    have he := congrArg (fun p : ℤ × ℤ × ℤ ↦ p.2.2) (refined_abs_block_eq 0 66561)
    simpa only [refined_spline_start_zero, Nat.zero_add, refined_spline_bridge] using he
  have hjoin := refined_abs_block_append 0 66561 222719 0
  dsimp only at hjoin
  rw [Nat.zero_add, hp] at hjoin
  have hwhole := refined_abs_block_eq 0 289280
  rw [refined_spline_start_zero] at hwhole
  have hV := congrArg (fun p : ℤ × ℤ × ℤ ↦ p.1) hwhole
  have hA := congrArg (fun p : ℤ × ℤ × ℤ ↦ p.2.1) hwhole
  simp only [Nat.zero_add] at hV hA
  change (refinedAbsBlock 0 0 289280).1 = refinedSplineVariation at hV
  change (refinedAbsBlock 0 0 289280).2.1 = refinedSplineAbsHeights at hA
  rw [hjoin] at hV hA
  dsimp only at hV hA
  rw [refined_abs_tail_bounds.1] at hV
  have hV' : refinedSplineVariation ≤ 2040000000000000 := by
    rw [← hV]
    linarith only [hv]
  have hA' : refinedSplineAbsHeights ≤ 69427200000000000000 := by
    rw [← hA]
    linarith only [hs, refined_abs_tail_bounds.2]
  exact ⟨hV', hA'⟩

/-- The prefix totals bound the frequency-weighted Fourier transform of
the spline using the certified variation of its cells. -/
theorem refined_fourier_variation_of_prefix (hv : (refinedAbsBlock 0 0 66561).1 ≤ 1735303652981467)
    (hs : (refinedAbsBlock 0 0 66561).2.1 ≤ 56946532925212473307) (t : ℝ) :
    |t| * ‖splineAngularFourier refinedSplineLinear t‖ ≤ 2.04 := by
  have hV := (refined_fourier_totals_of_prefix hv hs).1
  refine (refined_fourier_le_variation t).trans ?_
  have h : (refinedSplineVariation : ℝ) ≤ 2040000000000000 := by exact_mod_cast hV
  linarith only [h]

/-- Given upper bounds on both absolute totals through the bridge, obtain Fourier
decay with coefficient 7.44 at every real frequency by bounding the remaining cells
analytically. The numerical certificate can stop at the bridge. -/
theorem refined_correlation_decay_of_prefix (hv : (refinedAbsBlock 0 0 66561).1 ≤ 1735303652981467)
    (hs : (refinedAbsBlock 0 0 66561).2.1 ≤ 56946532925212473307) :
    ∀ t : ℝ, ‖splineAngularFourier refinedSplineCorrelation t‖ ≤ 7.44 / (1 / 4 + t ^ 2) := by
  have hA' := (refined_fourier_totals_of_prefix hv hs).2
  apply refined_correlation_decay_of_bounds
  · intro t
    refine (refined_fourier_le_abs_heights t).trans ?_
    have h : (refinedSplineAbsHeights : ℝ) ≤ 69427200000000000000 := by exact_mod_cast hA'
    linarith only [h]
  · exact refined_fourier_variation_of_prefix hv hs

/-- Telescope the differences of a nondecreasing integer sequence over a grid interval.
The absolute height sum is bounded by twice the number of cells times the larger endpoint norm. -/
private theorem cell_abs_of_mono {f : ℕ → ℤ} {i n : ℕ} (h : MonotoneOn f (Set.Icc i (i + n))) :
    (∑ j ∈ Finset.range n, |f (i + j + 1) - f (i + j)|) = |f (i + n) - f i| ∧
      (∑ j ∈ Finset.range n, (|f (i + j)| + |f (i + j + 1)|)) ≤
        2 * (n : ℤ) * max |f i| |f (i + n)| := by
  constructor
  · have he (j : ℕ) (hj : j ∈ Finset.range n) :
      |f (i + j + 1) - f (i + j)| = f (i + j + 1) - f (i + j) := by
      have h₁ := Nat.le_add_right i j
      have h₂ := Nat.add_le_add_left (Nat.succ_le_of_lt (Finset.mem_range.mp hj)) i
      exact
        abs_of_nonneg
          (sub_nonneg.mpr
            (h ⟨h₁, (Nat.le_succ _).trans h₂⟩ ⟨h₁.trans (Nat.le_succ _), h₂⟩ (Nat.le_succ _)))
    rw [Finset.sum_congr rfl he]
    rw [abs_of_nonneg
        (sub_nonneg.mpr
          (h ⟨le_rfl, Nat.le_add_right _ _⟩ ⟨Nat.le_add_right _ _, le_rfl⟩ (Nat.le_add_right _ _)))]
    simpa only [Nat.add_assoc, Nat.add_zero] using Finset.sum_range_sub (fun j ↦ f (i + j)) n
  · have hb (j : ℕ) (hj : j ≤ n) : |f (i + j)| ≤ max |f i| |f (i + n)| :=
      abs_le_max_abs_abs
        (h ⟨le_rfl, Nat.le_add_right _ _⟩ ⟨Nat.le_add_right _ _, Nat.add_le_add_left hj _⟩
          (Nat.le_add_right _ _))
        (h ⟨Nat.le_add_right _ _, Nat.add_le_add_left hj _⟩ ⟨Nat.le_add_right _ _, le_rfl⟩
          (Nat.add_le_add_left hj _))
    let M := max |f i| |f (i + n)|
    calc
      _ ≤ ∑ _ ∈ Finset.range n, (M + M) := by
        apply Finset.sum_le_sum
        intro j hj
        have hj' := Nat.succ_le_of_lt (Finset.mem_range.mp hj)
        exact add_le_add (hb j ((Nat.le_succ _).trans hj')) (hb (j + 1) hj')
      _ = 2 * (n : ℤ) * M := by
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        ring

/-- On a monotone or antitone interval, the variation is the absolute endpoint change.
The same two endpoint heights also bound the sum of all absolute heights in the block. -/
theorem refined_abs_block_of_ordered {i n : ℕ}
    (h :
      MonotoneOn refinedSplineSample (Set.Icc i (i + n)) ∨
        AntitoneOn refinedSplineSample (Set.Icc i (i + n))) :
    let p := refinedAbsBlock i (refinedSplineSample i) n
    p.1 = |refinedSplineSample (i + n) - refinedSplineSample i| ∧
      p.2.1 ≤ 2 * (n : ℤ) * max |refinedSplineSample i| |refinedSplineSample (i + n)| := by
  rw [refined_abs_block_eq]
  dsimp only
  rcases h with h | h
  · exact cell_abs_of_mono h
  · have hn : MonotoneOn (fun j ↦ -refinedSplineSample j) (Set.Icc i (i + n)) := h.neg
    have he (a b : ℤ) : -a - -b = -(a - b) := by ring
    simpa only [he, abs_neg] using cell_abs_of_mono hn

/-- Rounding to within half a unit preserves order for a fixed positive denominator.
If an integer pair reversed the order, the two error bounds would force the inputs to agree. -/
private theorem rounded_quotient_mono {d : ℕ} (hd : 0 < d) :
    Monotone (fun n : ℤ ↦ refinedRoundQuotient n d) := by
  intro a b hab
  have hdQ : (0 : ℚ) < d := Nat.cast_pos.mpr hd
  have h : (a : ℚ) / d ≤ (b : ℚ) / d := div_le_div_of_nonneg_right (Int.cast_le.mpr hab) hdQ.le
  change refinedRoundQuotient a d ≤ refinedRoundQuotient b d
  by_contra! hbad
  have he := (abs_le.mp (refined_round_error_le a hd)).2
  have hf := (abs_le.mp (refined_round_error_le b hd)).1
  have hg : (refinedRoundQuotient b d : ℚ) + 1 ≤ (refinedRoundQuotient a d : ℚ) := by
    exact_mod_cast Int.add_one_le_iff.mpr hbad
  have heq : (a : ℚ) / d = (b : ℚ) / d := le_antisymm h (by linarith only [he, hf, hg])
  have hab' : a = b := by
    have hc := congrArg (· * (d : ℚ)) heq
    rw [div_mul_cancel₀ _ hdQ.ne', div_mul_cancel₀ _ hdQ.ne'] at hc
    exact_mod_cast hc
  exact hbad.ne (congrArg (fun n : ℤ ↦ refinedRoundQuotient n d) hab'.symm)

/-- Comparing unrounded values at two interior cubic indices compares their rounded samples. -/
private theorem refined_cubic_sample_le {i j : ℕ} (hi : 0 < i) (hj : 0 < j) (hi' : i ≤ 66560)
    (hj' : j ≤ 66560) (h : refinedCubicValue i ≤ refinedCubicValue j) :
    refinedSplineSample i ≤ refinedSplineSample j := by
  have hN : refinedCubicNumerator i ≤ refinedCubicNumerator j := by
    unfold refinedCubicValue at h
    have hd : (0 : ℚ) < ((6 * 256 ^ 3 : ℕ) : ℚ) := Nat.cast_pos.mpr (by decide)
    exact_mod_cast (div_le_div_iff_of_pos_right hd).mp h
  have hSi : ¬289280 ≤ i := not_le.mpr (hi'.trans_lt (by decide))
  have hSj : ¬289280 ≤ j := not_le.mpr (hj'.trans_lt (by decide))
  simp only [refinedSplineSample, hi.ne', hj.ne', hSi, hSj, or_self, ite_false, hi', hj', ite_true,
    refinedCubicSample]
  exact rounded_quotient_mono (by decide) hN

/-- The middle cumulative cubic Bernstein weight is nondecreasing on the unit interval. -/
private theorem cubic_middle_weight_mono {s t : ℚ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ 1) :
    3 * s ^ 2 - 2 * s ^ 3 ≤ 3 * t ^ 2 - 2 * t ^ 3 := by
  have ht₀ := hs.trans hst
  have hs₁ := hst.trans ht
  have h : 0 ≤ 3 * (s + t) - 2 * (s ^ 2 + s * t + t ^ 2) := by
    nlinarith only [mul_nonneg hs (sub_nonneg.mpr hs₁), mul_nonneg ht₀ (sub_nonneg.mpr ht),
      mul_nonneg hs (sub_nonneg.mpr ht), mul_nonneg ht₀ (sub_nonneg.mpr hs₁)]
  nlinarith only [mul_nonneg (sub_nonneg.mpr hst) h]

/-- Increasing Bernstein controls give an increasing blend by the cumulative weight formula. -/
private theorem cubic_blend_ordered {r : ℚ × ℚ × ℚ × ℚ} {s t : ℚ}
    (hr : r.1 ≤ r.2.1 ∧ r.2.1 ≤ r.2.2.1 ∧ r.2.2.1 ≤ r.2.2.2) (hs : 0 ≤ s) (hst : s ≤ t)
    (ht : t ≤ 1) : cubicRationalBlend r s ≤ cubicRationalBlend r t := by
  have decomp (x : ℚ) :
    cubicRationalBlend r x =
      r.1 + (r.2.1 - r.1) * (1 - (1 - x) ^ 3) + (r.2.2.1 - r.2.1) * (3 * x ^ 2 - 2 * x ^ 3) +
        (r.2.2.2 - r.2.2.1) * x ^ 3 := by
    unfold cubicRationalBlend
    ring
  rw [decomp s, decomp t]
  have hfirst :=
    sub_le_sub_left (pow_le_pow_left₀ (sub_nonneg.mpr ht) (sub_le_sub_left hst 1) 3) (1 : ℚ)
  exact
    add_le_add
      (add_le_add
        (add_le_add (le_refl r.1) (mul_le_mul_of_nonneg_left hfirst (sub_nonneg.mpr hr.1)))
        (mul_le_mul_of_nonneg_left (cubic_middle_weight_mono hs hst ht) (sub_nonneg.mpr hr.2.1)))
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs hst 3) (sub_nonneg.mpr hr.2.2))

/-- Negate the controls to obtain a decreasing blend from decreasing controls. -/
private theorem cubic_blend_ordered_rev {r : ℚ × ℚ × ℚ × ℚ} {s t : ℚ}
    (hr : r.2.1 ≤ r.1 ∧ r.2.2.1 ≤ r.2.1 ∧ r.2.2.2 ≤ r.2.2.1) (hs : 0 ≤ s) (hst : s ≤ t)
    (ht : t ≤ 1) : cubicRationalBlend r t ≤ cubicRationalBlend r s := by
  let r' := (-r.1, -r.2.1, -r.2.2.1, -r.2.2.2)
  have h : cubicRationalBlend r' s ≤ cubicRationalBlend r' t :=
    cubic_blend_ordered ⟨neg_le_neg hr.1, neg_le_neg hr.2.1, neg_le_neg hr.2.2⟩ hs hst ht
  have he (x : ℚ) : cubicRationalBlend r' x = -cubicRationalBlend r x := by
    unfold cubicRationalBlend r'
    dsimp only
    ring
  rw [he s, he t] at h
  exact neg_le_neg_iff.mp h

/-- Ordered Bernstein controls determine the direction of monotonicity of their cubic piece. -/
private theorem refined_cubic_piece_ordered {k : ℕ} {u v : ℚ} (huv : u < v)
    (h :
      let r := refinedCubicControls k u v
      (r.1 ≤ r.2.1 ∧ r.2.1 ≤ r.2.2.1 ∧ r.2.2.1 ≤ r.2.2.2) ∨
        (r.2.1 ≤ r.1 ∧ r.2.2.1 ≤ r.2.1 ∧ r.2.2.2 ≤ r.2.2.1)) :
    MonotoneOn (refinedCubicPiece k) (Set.Icc u v) ∨
      AntitoneOn (refinedCubicPiece k) (Set.Icc u v) := by
  let q (x : ℚ) := (x - u) / (v - u)
  have hp := sub_pos.mpr huv
  have he (x : ℚ) :
    cubicRationalBlend (refinedCubicControls k u v) (q x) = refinedCubicPiece k x := by
    rw [refined_cubic_controls_eq]
    dsimp only [q]
    rw [div_mul_cancel₀ _ hp.ne', add_comm u, sub_add_cancel]
  have h0 {x : ℚ} (hx : x ∈ Set.Icc u v) : 0 ≤ q x := div_nonneg (sub_nonneg.mpr hx.1) hp.le
  have h1 {x : ℚ} (hx : x ∈ Set.Icc u v) : q x ≤ 1 := (div_le_one hp).mpr (sub_le_sub_right hx.2 _)
  have hm : Monotone q := fun _ _ hxy ↦ div_le_div_of_nonneg_right (sub_le_sub_right hxy _) hp.le
  rcases h with h | h
  · exact Or.inl (fun x hx y hy hxy ↦ he x ▸ he y ▸ cubic_blend_ordered h (h0 hx) (hm hxy) (h1 hy))
  · exact
      Or.inr (fun x hx y hy hxy ↦ he x ▸ he y ▸ cubic_blend_ordered_rev h (h0 hx) (hm hxy) (h1 hy))

/-- The half-grid coordinate of sample index `i` measured in knot units of piece `k`. -/
private def cubicCoord (k i : ℕ) : ℚ :=
  (2 * (i : ℚ) - 1) / 256 - k

/-- Increasing the integer index increases the local coordinate for any fixed piece. -/
private theorem cubic_coord_strictMono (k : ℕ) : StrictMono (cubicCoord k) := by
  intro i j hij
  have h : (i : ℚ) < (j : ℚ) := Nat.cast_lt.mpr hij
  unfold cubicCoord
  linarith only [h]

/-- The selected spline piece index is nondecreasing along the grid and then remains capped. -/
private theorem cubic_piece_index_mono : Monotone refinedCubicPieceIndex := by
  intro i j h
  unfold refinedCubicPieceIndex
  exact min_le_min (Nat.sub_le_sub_right (Nat.div_le_div_right (Nat.add_le_add_right h _)) _) le_rfl

/-- If both endpoints select the same cubic piece and its Bernstein controls are ordered,
then the rounded samples are monotone or antitone throughout the index interval. -/
private theorem refined_cubic_samples_ordered {i n k : ℕ} (hi : 0 < i) (hn : 0 < n)
    (hend : i + n ≤ 66560) (hleft : refinedCubicPieceIndex i = k)
    (hright : refinedCubicPieceIndex (i + n) = k)
    (h :
      let r := refinedCubicControls k (cubicCoord k i) (cubicCoord k (i + n))
      (r.1 ≤ r.2.1 ∧ r.2.1 ≤ r.2.2.1 ∧ r.2.2.1 ≤ r.2.2.2) ∨
        (r.2.1 ≤ r.1 ∧ r.2.2.1 ≤ r.2.1 ∧ r.2.2.2 ≤ r.2.2.1)) :
    MonotoneOn refinedSplineSample (Set.Icc i (i + n)) ∨
      AntitoneOn refinedSplineSample (Set.Icc i (i + n)) := by
  have hm := (cubic_coord_strictMono k).monotone
  have hmap {j : ℕ} (hj : j ∈ Set.Icc i (i + n)) :
    cubicCoord k j ∈ Set.Icc (cubicCoord k i) (cubicCoord k (i + n)) := ⟨hm hj.1, hm hj.2⟩
  have he {j : ℕ} (hj : j ∈ Set.Icc i (i + n)) :
    refinedCubicValue j = refinedCubicPiece k (cubicCoord k j) := by
    have hidx :=
      le_antisymm ((cubic_piece_index_mono hj.2).trans_eq hright)
        (hleft.symm.trans_le (cubic_piece_index_mono hj.1))
    rw [refined_cubic_value_eq_piece, hidx]
    rfl
  have hle {j l : ℕ} (hj : j ∈ Set.Icc i (i + n)) (hl : l ∈ Set.Icc i (i + n))
    (hc : refinedCubicPiece k (cubicCoord k j) ≤ refinedCubicPiece k (cubicCoord k l)) :
    refinedSplineSample j ≤ refinedSplineSample l :=
    refined_cubic_sample_le (hi.trans_le hj.1) (hi.trans_le hl.1) (hj.2.trans hend)
      (hl.2.trans hend) ((he hj).trans_le (hc.trans_eq (he hl).symm))
  rcases
    refined_cubic_piece_ordered ((cubic_coord_strictMono k) (Nat.lt_add_of_pos_right hn)) h with h |
    h
  · exact Or.inl fun _ hj _ hl hjl ↦ hle hj hl (h (hmap hj) (hmap hl) (hm hjl))
  · exact Or.inr fun _ hj _ hl hjl ↦ hle hl hj (h (hmap hj) (hmap hl) (hm hjl))

/-- In an interior grid block belonging to one cubic piece, ordered Bernstein controls
certify the exact variation and bound the absolute height sum using just the endpoint heights. -/
theorem refined_abs_cubic_controls {i n k : ℕ} (hi : 0 < i) (hn : 0 < n) (hend : i + n ≤ 66560)
    (hleft : refinedCubicPieceIndex i = k) (hright : refinedCubicPieceIndex (i + n) = k)
    (h :
      let r :=
        refinedCubicControls k ((2 * (i : ℚ) - 1) / 256 - k) ((2 * ((i + n : ℕ) : ℚ) - 1) / 256 - k)
      (r.1 ≤ r.2.1 ∧ r.2.1 ≤ r.2.2.1 ∧ r.2.2.1 ≤ r.2.2.2) ∨
        (r.2.1 ≤ r.1 ∧ r.2.2.1 ≤ r.2.1 ∧ r.2.2.2 ≤ r.2.2.1)) :
    let p := refinedAbsBlock i (refinedSplineSample i) n
    p.1 = |refinedSplineSample (i + n) - refinedSplineSample i| ∧
      p.2.1 ≤ 2 * (n : ℤ) * max |refinedSplineSample i| |refinedSplineSample (i + n)| := by
  exact refined_abs_block_of_ordered (refined_cubic_samples_ordered hi hn hend hleft hright h)

/-- Add variation and absolute height bounds for adjacent blocks starting at the actual samples.
The terminal height of the first block supplies the starting height for the second. -/
theorem refined_abs_bounds_append {i m n : ℕ} {v₁ s₁ v₂ s₂ : ℤ}
    (h₁ :
      let p := refinedAbsBlock i (refinedSplineSample i) m
      p.1 ≤ v₁ ∧ p.2.1 ≤ s₁)
    (h₂ :
      let p := refinedAbsBlock (i + m) (refinedSplineSample (i + m)) n
      p.1 ≤ v₂ ∧ p.2.1 ≤ s₂) :
    let p := refinedAbsBlock i (refinedSplineSample i) (m + n)
    p.1 ≤ v₁ + v₂ ∧ p.2.1 ≤ s₁ + s₂ := by
  have hend : (refinedAbsBlock i (refinedSplineSample i) m).2.2 = refinedSplineSample (i + m) :=
    congrArg (fun p : ℤ × ℤ × ℤ ↦ p.2.2) (refined_abs_block_eq i m)
  rw [refined_abs_block_append]
  dsimp only at h₁ h₂ ⊢
  rw [hend]
  exact ⟨add_le_add h₁.1 h₂.1, add_le_add h₁.2 h₂.2⟩

/-- Check a single cell or a span of one cubic piece with ordered controls.
The inputs `a` and `b` are the endpoint heights. On success return the variation and an upper
bound for the sum of absolute heights. -/
private def cubicSpan (i n : ℕ) (a b : ℤ) : Option (ℤ × ℤ) :=
  if n = 1 then some (|b - a|, |a| + |b|)
  else
    let k := refinedCubicPieceIndex i
    let r := refinedCubicControls k (cubicCoord k i) (cubicCoord k (i + n))
    if
        0 < i ∧
          0 < n ∧
          i + n ≤ 66560 ∧
          refinedCubicPieceIndex (i + n) = k ∧
          ((r.1 ≤ r.2.1 ∧ r.2.1 ≤ r.2.2.1 ∧ r.2.2.1 ≤ r.2.2.2) ∨
            (r.2.1 ≤ r.1 ∧ r.2.2.1 ≤ r.2.1 ∧ r.2.2.2 ≤ r.2.2.1)) then
      some (|b - a|, 2 * (n : ℤ) * max |a| |b|)
    else none

/-- When the endpoint heights are the declared samples, a successful span check bounds
both absolute sums over that span. -/
private theorem cubic_span_sound {i n : ℕ} {v s : ℤ}
    (h : cubicSpan i n (refinedSplineSample i) (refinedSplineSample (i + n)) = some (v, s)) :
    let p := refinedAbsBlock i (refinedSplineSample i) n
    p.1 ≤ v ∧ p.2.1 ≤ s := by
  unfold cubicSpan at h
  split at h
  · rename_i hn
    subst n
    cases h
    rw [refined_abs_block_eq]
    simp only [Finset.sum_range_one, Nat.add_zero, le_rfl, and_self]
  · dsimp only at h
    split at h
    · rename_i he
      cases h
      obtain ⟨hV, hS⟩ := refined_abs_cubic_controls he.1 he.2.1 he.2.2.1 rfl he.2.2.2.1 he.2.2.2.2
      exact ⟨hV.le, hS⟩
    · cases h

/-- Check consecutive spans starting at index `i` and height `a`. Reuse the sampled
right endpoint at the next span and accumulate the length and the two bounds. -/
private def cubicFold (i : ℕ) (a : ℤ) : List ℕ → Option (ℕ × ℤ × ℤ)
  | [] => some (0, 0, 0)
  | n :: ns =>
    let b := refinedSplineSample (i + n)
    match cubicSpan i n a b with
    | none => none
    | some (v, s) =>
      match cubicFold (i + n) b ns with
      | none => none
      | some (m, w, t) => some (n + m, v + w, s + t)

/-- Check a partition of consecutive cells starting at `i`. A successful result records
its covered length, total variation and an upper bound for the absolute height sum. -/
def refinedCubicCheck (i : ℕ) (parts : List ℕ) : Option (ℕ × ℤ × ℤ) :=
  cubicFold i (refinedSplineSample i) parts

/-- The two outputs of a successful partition check bound the corresponding sums of
`refinedAbsBlock` over the entire recorded length. -/
theorem refined_cubic_check_sound {i n : ℕ} {parts : List ℕ} {v s : ℤ}
    (h : refinedCubicCheck i parts = some (n, v, s)) :
    let p := refinedAbsBlock i (refinedSplineSample i) n
    p.1 ≤ v ∧ p.2.1 ≤ s := by
  unfold refinedCubicCheck at h
  induction parts generalizing i n v s with
  | nil =>
    cases h
    exact ⟨le_rfl, le_rfl⟩
  | cons k ks ih =>
    rw [cubicFold.eq_def] at h
    dsimp only at h
    cases h₁ : cubicSpan i k (refinedSplineSample i) (refinedSplineSample (i + k)) with
    | none =>
      rw [h₁] at h
      cases h
    | some p =>
      cases h₂ : cubicFold (i + k) (refinedSplineSample (i + k)) ks with
      | none =>
        rw [h₁, h₂] at h
        cases h
      | some q =>
        obtain ⟨v₁, s₁⟩ := p
        obtain ⟨m, v₂, s₂⟩ := q
        rw [h₁, h₂] at h
        cases h
        exact refined_abs_bounds_append (cubic_span_sound h₁) (ih h₂)

/-- Combine checked bounds whose endpoints and totals are recorded as numerals.
The supplied equalities align neighboring intervals without evaluating their sample blocks. -/
theorem refined_abs_bounds_join {i m j n l : ℕ} {v₁ s₁ v₂ s₂ v s : ℤ} (hj : i + m = j)
    (hl : m + n = l) (hv : v₁ + v₂ = v) (hs : s₁ + s₂ = s)
    (h₁ :
      let p := refinedAbsBlock i (refinedSplineSample i) m
      p.1 ≤ v₁ ∧ p.2.1 ≤ s₁)
    (h₂ :
      let p := refinedAbsBlock j (refinedSplineSample j) n
      p.1 ≤ v₂ ∧ p.2.1 ≤ s₂) :
    let p := refinedAbsBlock i (refinedSplineSample i) l
    p.1 ≤ v ∧ p.2.1 ≤ s := by
  subst j
  subst l
  subst v
  subst s
  exact refined_abs_bounds_append h₁ h₂

end PseudoPrime.PrimeTestBounds.MillerRabin
