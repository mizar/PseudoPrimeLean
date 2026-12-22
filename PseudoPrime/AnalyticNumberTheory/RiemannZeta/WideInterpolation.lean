/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.WideBands
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.WideGrids
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.WideBands
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.WideNodes
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.WideCenters
import PseudoPrime.AnalyticNumberTheory.RiemannZeta.ZeroHeadPhaseInterpolation

/-! # Disjoint root boxes and interpolation on two log ranges -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- Linear interpolation at mesh 1/704 costs less than 0.108 by the
ordinate sum bound. At the right endpoint use the final node directly. -/
private theorem prefix_nodes_le {n : ℕ} {g : Fin n → ℝ} (hp : ∀ i, 0 < g i)
    (hm : (∑ i, 2 * g i) ≤ 426000)
    (hn : ∀ j : ℕ, 9152 ≤ j → j ≤ 549824 → |zeroHeadPhase g (j / 704 : ℝ)| ≤ 0.990) (z : ℝ)
    (hl : 13 ≤ z) (hu : z ≤ 781) : |zeroHeadPhase g z| ≤ 1.10 := by
  have hcurv : 2 * ∑ i, |g i| ≤ 426000 := by
    simp_rw [fun i ↦ abs_of_pos (hp i), Finset.mul_sum]
    exact hm
  rcases hu.eq_or_lt with rfl | hu
  · have h := hn 549824 (by decide) le_rfl
    norm_num only at h
    linarith only [h]
  let j := Nat.floor (704 * z)
  have hj : 9152 ≤ j :=
    (Nat.le_floor
      (by
        norm_num only; linarith only [hl]))
  have hk : j < 549824 :=
    (Nat.floor_lt (by linarith only [hl])).mpr
      (by
        norm_num only
        linarith only [hu])
  have hv : z ∈ Set.Icc (j / 704 : ℝ) ((↑(j + 1 : ℕ) : ℝ) / 704) := by
    constructor
    · linarith only [Nat.floor_le (by linarith only [hl] : 0 ≤ 704 * z)]
    · rw [Nat.cast_add, Nat.cast_one]
      linarith only [Nat.lt_floor_add_one (704 * z)]
  have hab : (j / 704 : ℝ) < (↑(j + 1 : ℕ) : ℝ) / 704 := by
    rw [Nat.cast_add, Nat.cast_one]
    linarith only
  have h :=
    phase_le_of_endpoint_bounds g hab (by norm_num only : (0 : ℝ) ≤ 426000) hcurv (hn j hj hk.le)
      (hn (j + 1) (hj.trans (Nat.le_succ _)) hk) hv
  rw [Nat.cast_add, Nat.cast_one] at h
  linarith only [h]

/-- A sine-sum bound at the centers of the boxes gives a phase
bound at the true ordinates, with both perturbations included. -/
theorem upper_phase_box_le {n : ℕ} {g r l : Fin n → ℝ} (hl : ∀ i, 0 < l i) (hg : ∀ i, l i ≤ g i)
    (hr : ∀ i, l i ≤ r i) (hd : ∀ i, |g i - r i| ≤ 0.000001) (h1 : (∑ i, 2 / l i) ≤ 3.68)
    (h2 : (∑ i, 1 / (l i) ^ 2) ≤ 0.024) {z : ℝ} (hz : |z| ≤ 1201)
    (he : |∑ i, 2 * Real.sin (r i * z) / r i| ≤ 0.880 + 0.00000001) :
    |zeroHeadPhase g z| ≤ 0.910 := by
  let f := fun i ↦
    2 * (Complex.exp (↑(g i * z) * Complex.I) / (↑(1 / 2 : ℝ) + ↑(g i) * Complex.I)).re
  have hi (i : Fin n) :
    |f i - 2 * Real.sin (r i * z) / r i| ≤
      1 / l i ^ 2 + 0.000001 * (1201 * (2 / l i) + 2 * (1 / l i ^ 2)) := by
    apply (abs_sub_le _ (2 * Real.sin (g i * z) / g i) _).trans
    refine
      add_le_add ((phase_den_error ((hl i).trans_le (hg i)) z).trans ?_)
        (wide_sine_box_error (hl i) (hg i) (hr i) (hd i) hz)
    exact
      div_le_div_of_nonneg_left one_pos.le (pow_pos (hl i) 2) (pow_le_pow_left₀ (hl i).le (hg i) 2)
  have ht :=
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (s := Finset.univ) (fun i _ ↦ hi i))
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum _ _ 0.000001,
    Finset.sum_add_distrib, ← Finset.mul_sum _ _ 1201, ←
    Finset.mul_sum _ (fun i ↦ 1 / l i ^ 2) 2] at ht
  rw [zeroHeadPhase, Complex.re_sum, Finset.mul_sum]
  change |∑ i, f i| ≤ _
  have hu :=
    abs_add_le ((∑ i, f i) - ∑ i, 2 * Real.sin (r i * z) / r i) (∑ i, 2 * Real.sin (r i * z) / r i)
  rw [sub_add_cancel] at hu
  linarith only [hu, ht, he, h1, h2]

/-- Linear interpolation at mesh 1/704 costs less than 0.016 by the
ordinate sum bound. At the right endpoint use the final node directly. -/
private theorem upper_nodes_le {n : ℕ} {g : Fin n → ℝ} (hp : ∀ i, 0 < g i)
    (hm : (∑ i, 2 * g i) ≤ 63000)
    (hn : ∀ j : ℕ, 548416 ≤ j → j ≤ 845504 → |zeroHeadPhase g (j / 704 : ℝ)| ≤ 0.910) (z : ℝ)
    (hl : 779 ≤ z) (hu : z ≤ 1201) : |zeroHeadPhase g z| ≤ 0.930 := by
  have hcurv : 2 * ∑ i, |g i| ≤ 63000 := by
    simp_rw [fun i ↦ abs_of_pos (hp i), Finset.mul_sum]
    exact hm
  rcases hu.eq_or_lt with rfl | hu
  · have h := hn 845504 (by decide) le_rfl
    norm_num only at h
    linarith only [h]
  let j := Nat.floor (704 * z)
  have hj : 548416 ≤ j :=
    (Nat.le_floor
      (by
        norm_num only; linarith only [hl]))
  have hk : j < 845504 :=
    (Nat.floor_lt (by linarith only [hl])).mpr
      (by
        norm_num only
        linarith only [hu])
  have hv : z ∈ Set.Icc (j / 704 : ℝ) ((↑(j + 1 : ℕ) : ℝ) / 704) := by
    constructor
    · linarith only [Nat.floor_le (by linarith only [hl] : 0 ≤ 704 * z)]
    · rw [Nat.cast_add, Nat.cast_one]
      linarith only [Nat.lt_floor_add_one (704 * z)]
  have hab : (j / 704 : ℝ) < (↑(j + 1 : ℕ) : ℝ) / 704 := by
    rw [Nat.cast_add, Nat.cast_one]
    linarith only
  have h :=
    phase_le_of_endpoint_bounds g hab (by norm_num only : (0 : ℝ) ≤ 63000) hcurv (hn j hj hk.le)
      (hn (j + 1) (hj.trans (Nat.le_succ _)) hk) hv
  rw [Nat.cast_add, Nat.cast_one] at h
  linarith only [h]

/-- Finite conditions for the phase estimate. The lower and upper
endpoints control reciprocal and direct sums respectively. The centers
enter only in the finite sine grid. -/
@[expose]
def PrefixBoxes {n : ℕ} (l r u : Fin n → ℝ) : Prop :=
  (∀ i, 0 < l i) ∧
    (∀ i, l i ≤ r i) ∧
    (∀ i, r i - l i ≤ 0.000001) ∧
    (∀ i, u i - r i ≤ 0.000001) ∧
    (∀ i j, i < j → u i < l j) ∧
    (∀ i, ∃ y ∈ Set.Icc (l i) (u i), riemannZeta (((1 / 2 : ℝ) : ℂ) + (y : ℂ) * Complex.I) = 0) ∧
    3.677 ≤ (∑ i, 2 / u i) ∧
    (∑ i, 2 * u i) ≤ 426000 ∧
    (∑ i, 2 / l i) ≤ 3.68 ∧
    (∑ i, 1 / l i ^ 2) ≤ 0.024 ∧
    ∀ j : ℕ,
      9152 ≤ j → j ≤ 549824 → |∑ i, 2 * Real.sin (r i * (j / 704 : ℝ)) / r i| ≤ 0.960 + 0.00000001

/-- Choose a zero in each disjoint interval, transfer the sine grid to
the chosen zeros, and interpolate the phase on the full closed interval. -/
theorem prefix_phase_of_boxes {n : ℕ} {l r u : Fin n → ℝ} (h : PrefixBoxes l r u) :
    ∃ g : Fin n → ℝ, BandData g 13 781 3.677 1.10 := by
  obtain ⟨hl, hr, ha, hb, hs, hz, hm, ht, h1, h2, he⟩ := h
  choose g hg hzero using hz
  have hp (i : Fin n) := (hl i).trans_le (hg i).1
  have hd (i : Fin n) : |g i - r i| ≤ 0.000001 := by
    exact abs_le.mpr ⟨by linarith only [ha i, (hg i).1], by linarith only [hb i, (hg i).2]⟩
  have hsum : (∑ i, 2 * g i) ≤ 426000 :=
    (Finset.sum_le_sum (fun i _ ↦ mul_le_mul_of_nonneg_left (hg i).2 two_pos.le)).trans ht
  refine
    ⟨g, fun i j hij ↦ (hg i).2.trans_lt ((hs i j hij).trans_le (hg j).1), hp, hzero,
      hm.trans (Finset.sum_le_sum (fun i _ ↦ div_le_div_of_nonneg_left two_pos.le (hp i) (hg i).2)),
      hsum, prefix_nodes_le hp hsum ?_⟩
  intro j hj hk
  apply wide_phase_box_le hl (fun i ↦ (hg i).1) hr hd h1 h2 _ (he j hj hk)
  have hcast : (j : ℝ) ≤ 549824 := by exact_mod_cast hk
  rw [abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) (by norm_num only))]
  linarith only [hcast]

/-- All numerical mass and separation requirements have been checked
in the kernel, leaving just zero existence and the finite sine test. -/
theorem prefix_boxes (hz : WideRoots) (hg : PrefixGrid) :
    PrefixBoxes (fun i ↦ (wideCenter i : ℝ) - 1 / 1000000) (fun i ↦ (wideCenter i : ℝ))
      (fun i ↦ (wideCenter i : ℝ) + 1 / 1000000) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, hz, ?_, ?_, ?_, ?_, hg⟩
  · intro i
    have h : (14 : ℝ) < wideCenter i := by exact_mod_cast wide_centers_pos i
    linarith only [h]
  · intro i
    linarith only
  · intro i
    linarith only
  · intro i
    linarith only
  · intro i j hij
    simpa only [Rat.cast_add, Rat.cast_sub, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using
      (Rat.cast_lt (K := ℝ)).mpr (wide_centers_sep i j hij)
  · rw [show (3.677 : ℝ) = 3677 / 1000 by norm_num only]
    simpa only [Rat.cast_sum, Rat.cast_add, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using
      (Rat.cast_le (K := ℝ)).mpr wide_centers_recip
  · simpa only [Rat.cast_sum, Rat.cast_mul, Rat.cast_add, Rat.cast_div, Rat.cast_one,
      Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).mpr wide_centers_sum
  · rw [show (3.68 : ℝ) = 368 / 100 by norm_num only]
    simpa only [Rat.cast_sum, Rat.cast_sub, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using
      (Rat.cast_le (K := ℝ)).mpr wide_centers_upper
  · rw [show (0.024 : ℝ) = 24 / 1000 by norm_num only]
    simpa only [Rat.cast_sum, Rat.cast_sub, Rat.cast_pow, Rat.cast_div, Rat.cast_one,
      Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).mpr wide_centers_sq

/-- The upper range needs only the first 160 centers. -/
@[expose]
def upperCenter (i : Fin 160) : ℚ :=
  wideCenter (upperIndex i)

/-- The upper endpoints supply the curvature bound for interpolation. -/
private theorem upper_centers_sum : (∑ i : Fin 160, 2 * (upperCenter i + 1 / 1000000)) ≤ 63000 := by
  decide +kernel

/-- Upper endpoints give a lower bound for the selected reciprocal mass. -/
private theorem upper_centers_recip :
    (2484 / 1000 : ℚ) ≤ (∑ i : Fin 160, 2 / (upperCenter i + 1 / 1000000)) := by decide +kernel

/-- Lower endpoints control the total phase perturbation. -/
private theorem upper_centers_upper :
    (∑ i : Fin 160, 2 / (upperCenter i - 1 / 1000000)) ≤ 368 / 100 := by decide +kernel

/-- The inverse squares bound the cost of replacing complex denominators. -/
private theorem upper_centers_sq :
    (∑ i : Fin 160, 1 / (upperCenter i - 1 / 1000000) ^ 2) ≤ 24 / 1000 := by decide +kernel

/-- Finite conditions for the phase estimate. The lower and upper
endpoints control reciprocal and direct sums respectively. The centers
enter only in the finite sine grid. -/
@[expose]
def UpperBoxes {n : ℕ} (l r u : Fin n → ℝ) : Prop :=
  (∀ i, 0 < l i) ∧
    (∀ i, l i ≤ r i) ∧
    (∀ i, r i - l i ≤ 0.000001) ∧
    (∀ i, u i - r i ≤ 0.000001) ∧
    (∀ i j, i < j → u i < l j) ∧
    (∀ i, ∃ y ∈ Set.Icc (l i) (u i), riemannZeta (((1 / 2 : ℝ) : ℂ) + (y : ℂ) * Complex.I) = 0) ∧
    2.484 ≤ (∑ i, 2 / u i) ∧
    (∑ i, 2 * u i) ≤ 63000 ∧
    (∑ i, 2 / l i) ≤ 3.68 ∧
    (∑ i, 1 / l i ^ 2) ≤ 0.024 ∧
    ∀ j : ℕ,
      548416 ≤ j → j ≤ 845504 → |∑ i, 2 * Real.sin (r i * (j / 704 : ℝ)) / r i| ≤ 0.880 + 0.00000001

/-- Choose a zero in each disjoint interval, transfer the sine grid to
the chosen zeros, and interpolate the phase on the full closed interval. -/
theorem upper_phase_of_boxes {n : ℕ} {l r u : Fin n → ℝ} (h : UpperBoxes l r u) :
    ∃ g : Fin n → ℝ, BandData g 779 1201 2.484 0.930 := by
  obtain ⟨hl, hr, ha, hb, hs, hz, hm, ht, h1, h2, he⟩ := h
  choose g hg hzero using hz
  have hp (i : Fin n) := (hl i).trans_le (hg i).1
  have hd (i : Fin n) : |g i - r i| ≤ 0.000001 := by
    exact abs_le.mpr ⟨by linarith only [ha i, (hg i).1], by linarith only [hb i, (hg i).2]⟩
  have hsum : (∑ i, 2 * g i) ≤ 63000 :=
    (Finset.sum_le_sum (fun i _ ↦ mul_le_mul_of_nonneg_left (hg i).2 two_pos.le)).trans ht
  refine
    ⟨g, fun i j hij ↦ (hg i).2.trans_lt ((hs i j hij).trans_le (hg j).1), hp, hzero,
      hm.trans (Finset.sum_le_sum (fun i _ ↦ div_le_div_of_nonneg_left two_pos.le (hp i) (hg i).2)),
      hsum.trans (by norm_num only), upper_nodes_le hp hsum ?_⟩
  intro j hj hk
  apply upper_phase_box_le hl (fun i ↦ (hg i).1) hr hd h1 h2 _ (he j hj hk)
  have hcast : (j : ℝ) ≤ 845504 := by exact_mod_cast hk
  rw [abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) (by norm_num only))]
  linarith only [hcast]

/-- All numerical mass and separation requirements have been checked
in the kernel, leaving just zero existence and the finite sine test. -/
theorem upper_boxes (hz : WideRoots) (hg : UpperGrid) :
    UpperBoxes (fun i ↦ (upperCenter i : ℝ) - 1 / 1000000) (fun i ↦ (upperCenter i : ℝ))
      (fun i ↦ (upperCenter i : ℝ) + 1 / 1000000) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, (fun i ↦ hz (upperIndex i)), ?_, ?_, ?_, ?_, hg⟩
  · intro i
    have h : (14 : ℝ) < upperCenter i := by exact_mod_cast wide_centers_pos (upperIndex i)
    linarith only [h]
  · intro i
    linarith only
  · intro i
    linarith only
  · intro i
    linarith only
  · intro i j hij
    unfold upperCenter
    simpa only [Rat.cast_add, Rat.cast_sub, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using
      (Rat.cast_lt (K := ℝ)).mpr (wide_centers_sep (upperIndex i) (upperIndex j) hij)
  · rw [show (2.484 : ℝ) = 2484 / 1000 by norm_num only]
    simpa only [Rat.cast_sum, Rat.cast_add, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using
      (Rat.cast_le (K := ℝ)).mpr upper_centers_recip
  · simpa only [Rat.cast_sum, Rat.cast_mul, Rat.cast_add, Rat.cast_div, Rat.cast_one,
      Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).mpr upper_centers_sum
  · rw [show (3.68 : ℝ) = 368 / 100 by norm_num only]
    simpa only [Rat.cast_sum, Rat.cast_sub, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using
      (Rat.cast_le (K := ℝ)).mpr upper_centers_upper
  · rw [show (0.024 : ℝ) = 24 / 1000 by norm_num only]
    simpa only [Rat.cast_sum, Rat.cast_sub, Rat.cast_pow, Rat.cast_div, Rat.cast_one,
      Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).mpr upper_centers_sq

/-- Below log height 780 use the dense grid. Above it the tangent
at 780 needs only the first 160 ordinates. -/
theorem psi_6598_of_grids (hRH : RiemannHypothesis) {x : ℝ} (hx : 101 ≤ x) (hz : WideRoots)
    (hp : PrefixGrid) (hu : UpperGrid) :
    |Chebyshev.psi x - x| / Real.sqrt x ≤
      min (leeNosalPsiLog (Real.log x) - psiOptimalMargin) (sincLogBound 6.598 (Real.log x)) := by
  apply psi_6598_of_bands hRH hx
  intro hm ht
  have hl : 13.815 ≤ Real.log x := by linarith only [(sinc_log_range hm).1]
  rcases le_or_gt (Real.log x) 780 with h | h
  · obtain ⟨g, hg⟩ := prefix_phase_of_boxes (prefix_boxes hz hp)
    refine ⟨480, g, 13, 781, 3.677, 1.10, hg, by linarith only [hl], by linarith only [h], ?_⟩
    unfold bandCredit
    rw [ite_eq_left ht, ite_eq_left h]
    split_ifs <;> norm_num only
  · obtain ⟨g, hg⟩ := upper_phase_of_boxes (upper_boxes hz hu)
    refine ⟨160, g, 779, 1201, 2.484, 0.930, hg, by linarith only [h], by linarith only [ht], ?_⟩
    unfold bandCredit
    rw [ite_eq_left ht, ite_eq_right (not_le.mpr h),
      ite_eq_right (by linarith only [h] : ¬Real.log x < 20),
      ite_eq_right (by linarith only [h] : ¬Real.log x < 20)]
    norm_num only

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
