/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.LogFreeDensity.SmoothModulusSubdivision
import all PseudoPrime.AnalyticNumberTheory.LogFreeDensity.SmoothModulusSubdivision
import PseudoPrime.Analysis.MidpointQuadrature
import PseudoPrime.AnalyticNumberTheory.Arithmetic.PrimitiveCharacterLabels
import PseudoPrime.AnalyticNumberTheory.LogFreeDensity.DivisorConductorDensity

/-! # Dyadic slope windows and Poisson cutoff estimates -/

public section

namespace PseudoPrime.AnalyticNumberTheory.LogFreeDensity

/-- The positive dyadic slope window with closed real endpoints. -/
noncomputable def positiveSlopeWindow (L : ℝ) : Finset ℤ :=
  Finset.Icc ⌈L⌉ ⌊2 * L⌋

/-- The signed dyadic slope window includes both signs of the positive slopes. -/
noncomputable def signedSlopeWindow (L : ℝ) : Finset ℤ :=
  positiveSlopeWindow L ∪ (positiveSlopeWindow L).image Neg.neg

/-- The finite family of dyadic slope and symmetric shift windows whose
three real scales are positive and strictly below M. The constant C
specifies the multiple of the shift scale used as its radius. -/
noncomputable def affineDyadicWindows (M C : ℝ) : Finset (Finset ℤ × Finset ℤ × Finset ℤ) := by
  classical
    exact
    ((Finset.Icc ⌈-(2 * M)⌉ ⌊2 * M⌋).powerset ×ˢ
          ((Finset.Icc 1 ⌊2 * M⌋).powerset ×ˢ (Finset.Icc ⌈-(C * M)⌉ ⌊C * M⌋).powerset)).filter
      fun w ↦
      ∃ a b s : ℝ,
        0 < a ∧
          a < M ∧
          0 < b ∧
          b < M ∧
          0 < s ∧
          s < M ∧ w = (signedSlopeWindow a, positiveSlopeWindow b, Finset.Icc ⌈-(C * s)⌉ ⌊C * s⌋)

/-- Any admissible real triple contributes its integer windows to the
finite family. Finiteness comes from the integer endpoints at the overall scale. -/
theorem affineDyadicWindows_mem {M C a b s : ℝ} (hC : 0 ≤ C) (ha : 0 < a) (haM : a < M) (hb : 0 < b)
    (hbM : b < M) (hs : 0 < s) (hsM : s < M) :
    (signedSlopeWindow a, positiveSlopeWindow b, Finset.Icc ⌈-(C * s)⌉ ⌊C * s⌋) ∈
      affineDyadicWindows M C := by
  classical
  have hpos {L : ℝ} (hL : 0 < L) (hLM : L < M) : positiveSlopeWindow L ⊆ Finset.Icc 1 ⌊2 * M⌋ := by
    intro j hj
    obtain ⟨hl, hu⟩ := Finset.mem_Icc.mp hj
    have hj₀ : (0 : ℝ) < (j : ℝ) := hL.trans_le (Int.ceil_le.mp hl)
    have hj₁ : 0 < j := by exact_mod_cast hj₀
    exact
      Finset.mem_Icc.mpr
        ⟨Int.add_one_le_iff.mpr hj₁,
          hu.trans (Int.floor_mono (mul_le_mul_of_nonneg_left hLM.le zero_le_two))⟩
  have hsign : signedSlopeWindow a ⊆ Finset.Icc ⌈-(2 * M)⌉ ⌊2 * M⌋ := by
    intro j hj
    have hbound (k : ℤ) (hk : k ∈ positiveSlopeWindow a) : 0 ≤ (k : ℝ) ∧ (k : ℝ) ≤ 2 * M := by
      obtain ⟨hl, hu⟩ := Finset.mem_Icc.mp (hpos ha haM hk)
      exact ⟨by exact_mod_cast (zero_le_one.trans hl), Int.le_floor.mp hu⟩
    have hJ : |(j : ℝ)| ≤ 2 * M := by
      rcases Finset.mem_union.mp hj with h | h
      · rw [abs_of_nonneg (hbound j h).1]
        exact (hbound j h).2
      · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp h
        simp only [Int.cast_neg, abs_neg, abs_of_nonneg (hbound k hk).1]
        exact (hbound k hk).2
    exact Finset.mem_Icc.mpr ⟨Int.ceil_le.mpr (abs_le.mp hJ).1, Int.le_floor.mpr (abs_le.mp hJ).2⟩
  have hshift : Finset.Icc ⌈-(C * s)⌉ ⌊C * s⌋ ⊆ Finset.Icc ⌈-(C * M)⌉ ⌊C * M⌋ := by
    intro j hj
    obtain ⟨hl, hu⟩ := Finset.mem_Icc.mp hj
    have hh := mul_le_mul_of_nonneg_left hsM.le hC
    exact
      Finset.mem_Icc.mpr ⟨(Int.ceil_mono (neg_le_neg hh)).trans hl, hu.trans (Int.floor_mono hh)⟩
  exact
    Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr
          ⟨Finset.mem_powerset.mpr hsign,
            Finset.mem_product.mpr
              ⟨Finset.mem_powerset.mpr (hpos hb hbM), Finset.mem_powerset.mpr hshift⟩⟩,
        ⟨a, b, s, ha, haM, hb, hbM, hs, hsM, rfl⟩⟩

/-- The positive dyadic window contains no zero when its scale is positive. -/
theorem positiveSlopeWindow_ne_zero {L : ℝ} (hL : 0 < L) {j : ℤ} (hj : j ∈ positiveSlopeWindow L) :
    j ≠ 0 := by
  have hp := hL.trans_le (Int.ceil_le.mp (Finset.mem_Icc.mp hj).1)
  exact Int.cast_ne_zero.mp hp.ne'

/-- A positive dyadic window containing an integer reaches at least one.
Its lower endpoint forces that integer to be positive, so its upper endpoint
bounds one. This supplies the width condition in the Poisson estimates. -/
private theorem positive_window_one_le {b : ℝ} (hb : 0 < b) {d : ℤ}
    (hd : d ∈ positiveSlopeWindow b) : 1 ≤ 2 * b := by
  have hp : (0 : ℤ) < d := by exact_mod_cast hb.trans_le (Int.ceil_le.mp (Finset.mem_Icc.mp hd).1)
  have h₁ : (1 : ℝ) ≤ d := by exact_mod_cast (Int.add_one_le_iff.mpr hp : (0 : ℤ) + 1 ≤ d)
  exact h₁.trans (Int.le_floor.mp (Finset.mem_Icc.mp hd).2)

/-- Summing a common weight over two independent copies of the slope window
contributes its squared cardinality. Multiplication by the input mass then
gives the mass square in the second Poisson remainder. -/
private theorem poisson_second_mass_eq (V D : Finset ℤ) (g : ℤ → ℝ) (w : ℝ) :
    (∑ j ∈ V, ∑ _ ∈ D, ∑ _ ∈ D, w * g j) * (∑ j ∈ V, g j) =
      (D.card : ℝ) ^ 2 * w * (∑ j ∈ V, g j) ^ 2 := by
  simp only [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
  ring

/-- Taking both signs of the positive dyadic slopes preserves exclusion of zero. -/
theorem signedSlopeWindow_ne_zero {L : ℝ} (hL : 0 < L) {j : ℤ} (hj : j ∈ signedSlopeWindow L) :
    j ≠ 0 := by
  rcases Finset.mem_union.mp hj with hj | hj
  · exact positiveSlopeWindow_ne_zero hL hj
  · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hj
    exact neg_ne_zero.mpr (positiveSlopeWindow_ne_zero hL ha)

/-- The absolute value of each signed dyadic slope lies between the
window scale and twice that scale. -/
theorem signedSlopeWindow_abs_bounds {a : ℝ} (ha : 0 < a) {j : ℤ} (hj : j ∈ signedSlopeWindow a) :
    a ≤ |(j : ℝ)| ∧ |(j : ℝ)| ≤ 2 * a := by
  have hpos (d : ℤ) (hd : d ∈ positiveSlopeWindow a) : a ≤ |(d : ℝ)| ∧ |(d : ℝ)| ≤ 2 * a := by
    obtain ⟨hl, hu⟩ := Finset.mem_Icc.mp hd
    have hl' := Int.ceil_le.mp hl
    rw [abs_of_nonneg (ha.le.trans hl')]
    exact ⟨hl', Int.le_floor.mp hu⟩
  rcases Finset.mem_union.mp hj with h | h
  · exact hpos j h
  · obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp h
    simpa only [Int.cast_neg, abs_neg] using hpos d hd

/-- Lower and upper bounds on the numerator and denominator control
the reciprocal slope used in both the weighted sum and the tail estimate. -/
private theorem poisson_inv_slope_le {U D : Finset ℤ} {a₀ C : ℝ} (ha₀ : 0 < a₀) (hC : 0 ≤ C)
    (hmin₀ : ∀ j ∈ U, a₀ ≤ |(j : ℝ)|) (hD₀ : ∀ d ∈ D, 0 ≤ (d : ℝ) ∧ (d : ℝ) ≤ C) (j : ℤ)
    (hj : j ∈ U) (d : ℤ) (hd : d ∈ D) : |(j : ℝ) / (d : ℝ)|⁻¹ ≤ C / a₀ := by
  rw [abs_div, abs_of_nonneg (hD₀ d hd).1, inv_div]
  exact
    (div_le_div_of_nonneg_right (hD₀ d hd).2 (abs_nonneg _)).trans
      (div_le_div_of_nonneg_left hC ha₀ (hmin₀ j hj))

/-- Split the inverse square of the Fourier scale into the enlargement factor
and the original frequency factor. The identity also holds at zero. -/
private theorem poisson_tail_scale (P T a b J : ℝ) (r : ℕ) :
    ((2 * Real.pi * (P * T * a / b)) ^ r)⁻¹ ^ 2 * J =
      (P ^ r)⁻¹ ^ 2 * (((2 * Real.pi * (T * a / b)) ^ r)⁻¹ ^ 2 * J) := by
  rw [show 2 * Real.pi * (P * T * a / b) = P * (2 * Real.pi * (T * a / b)) by ring]
  simp only [mul_pow, mul_inv, mul_assoc]

/-- On the signed and positive dyadic windows the numerator has magnitude
at least a and the denominator lies between b and twice b. This gives
one reciprocal bound for the input energy and the derivative tail. -/
private theorem dyadic_inv_slope_le {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∀ j ∈ signedSlopeWindow a, ∀ d ∈ positiveSlopeWindow b, |(j : ℝ) / (d : ℝ)|⁻¹ ≤ 2 * b / a := by
  refine
    poisson_inv_slope_le ha (mul_nonneg zero_le_two hb.le)
      (fun _ hj ↦ (signedSlopeWindow_abs_bounds ha hj).1) ?_
  intro d hd
  obtain ⟨hl, hu⟩ := Finset.mem_Icc.mp hd
  exact ⟨hb.le.trans (Int.ceil_le.mp hl), Int.le_floor.mp hu⟩

/-- A smoothed moment with two positive slope windows at scale b is
bounded by the dyadic maximum. Its outer slopes are enlarged to both
signs and its shift radius is enlarged to C times b. -/
theorem smoothed_dyadic_moment_le_sup {q : ℕ} [NeZero q] (A : Finset (ZMod q))
    (hA : A.image Neg.neg = A) (V : Finset ℤ) (hV : V = A.image (fun a ↦ (a.val : ℤ))) {M C b R : ℝ}
    (hC : 0 ≤ C) (hb : 0 < b) (hbM : b < M) (hR : R ≤ C * b) (ψ : ℝ → ℝ) (f : ℤ → ℝ → ℝ) {B : ℝ}
    (hψI : MeasureTheory.Integrable ψ) (hψ : ∀ x, 0 ≤ ψ x) (hB : ∀ x, ψ x ≤ B)
    (hf : ∀ j ∈ V, MeasureTheory.Integrable (f j)) (hf₀ : ∀ j x, 0 ≤ f j x) :
    let D := positiveSlopeWindow b
    let U := signedSlopeWindow b
    let S := Finset.Icc ⌈-(C * b)⌉ ⌊C * b⌋
    let W := affineDyadicWindows M C
    let hW : W.Nonempty := ⟨(U, D, S), affineDyadicWindows_mem hC hb hbM hb hbM hb hbM⟩
    affineSlopeMoment q V (V.image Neg.neg) (D, D, Finset.Icc ⌈-R⌉ ⌊R⌋)
        (fun j ↦ affineSmooth ψ (f j)) ≤
      affineSlopeMomentSup q V V W hW (fun j ↦ affineSmooth ψ (f j)) := by
  intro D U S W hW
  let g (j : ℤ) := affineSmooth ψ (f j)
  have hs : Finset.Icc ⌈-R⌉ ⌊R⌋ ⊆ S := by
    intro n hn
    obtain ⟨hl, hu⟩ := Finset.mem_Icc.mp hn
    exact
      Finset.mem_Icc.mpr ⟨(Int.ceil_mono (neg_le_neg hR)).trans hl, hu.trans (Int.floor_mono hR)⟩
  have hi :
    affineSlopeMoment q V (V.image Neg.neg) (D, D, Finset.Icc ⌈-R⌉ ⌊R⌋) g ≤
      affineSlopeMoment q V (V.image Neg.neg) (U, D, S) g := by
    have h :=
      smoothedSlopeMoment_le_of_subset q V D U D (fun _ _ ↦ Finset.Icc ⌈-R⌉ ⌊R⌋) (fun _ _ ↦ S)
        Finset.subset_union_left (fun _ _ _ _ ↦ hs) (fun _ hj ↦ signedSlopeWindow_ne_zero hb hj)
        (fun _ hj ↦ positiveSlopeWindow_ne_zero hb hj) ψ f hψI hψ hB hf hf₀
    simpa only [affineSlopeMoment, affineGcdMoment, Finset.sum_image neg_injective.injOn] using h
  have he :
    affineSlopeMoment q V (V.image Neg.neg) (U, D, S) g = affineSlopeMoment q V V (U, D, S) g := by
    unfold affineSlopeMoment
    simpa only [← hV] using
      affineGcdMoment_neg_reps_eq (affineSlopeBlock V U D (fun _ _ ↦ S)) (fun i ↦ i.1)
        (fun i ↦ i.2.1) (fun i ↦ i.2.2.1) (fun i ↦ i.2.2.2) A g hA
  have hw : (U, D, S) ∈ W := affineDyadicWindows_mem hC hb hbM hb hbM hb hbM
  exact hi.trans (he.le.trans (Finset.le_sup' (fun w ↦ affineSlopeMoment q V V w g) hw))

/-- Lift a uniform recurrence on real dyadic scales to the maximum of the
actual integer windows. The smoothed shift radius must fit inside the
admissible shift window at the input slope scale. -/
theorem affineDyadicMoment_recurrence {q : ℕ} [NeZero q] (A : Finset (ZMod q))
    (hA : A.image Neg.neg = A) (V : Finset ℤ) (hV : V = A.image (fun a ↦ (a.val : ℤ))) {M C : ℝ}
    (hC : 0 ≤ C) (hW : (affineDyadicWindows M C).Nonempty) (R : ℝ → ℝ)
    (hR : ∀ b, 0 < b → b < M → R b ≤ C * b) (ψ : ℝ → ℝ) (f : ℤ → ℝ → ℝ) {B : ℝ}
    (hψI : MeasureTheory.Integrable ψ) (hψ : ∀ x, 0 ≤ ψ x) (hB : ∀ x, ψ x ≤ B)
    (hf : ∀ j ∈ V, MeasureTheory.Integrable (f j)) (hf₀ : ∀ j x, 0 ≤ f j x) (u v : ℝ) {w : ℝ}
    (hw : 0 ≤ w) :
    let g (b : ℤ) := affineSmooth ψ (f b)
    (∀ a b s : ℝ,
        0 < a →
          a < M →
          0 < b →
          b < M →
          0 < s →
          s < M →
          u *
              affineSlopeMoment q V V
                (signedSlopeWindow a, positiveSlopeWindow b, Finset.Icc ⌈-(C * s)⌉ ⌊C * s⌋) f ≤
            v +
              w *
                Real.sqrt
                  (affineSlopeMoment q V (V.image Neg.neg)
                    (positiveSlopeWindow b, positiveSlopeWindow b, Finset.Icc ⌈-R b⌉ ⌊R b⌋) g)) →
      u * affineSlopeMomentSup q V V (affineDyadicWindows M C) hW f ≤
        v + w * Real.sqrt (affineSlopeMomentSup q V V (affineDyadicWindows M C) hW g) := by
  classical
  intro g h
  obtain ⟨p, hp, he⟩ := Finset.exists_mem_eq_sup' hW (fun p ↦ affineSlopeMoment q V V p f)
  change affineSlopeMomentSup q V V (affineDyadicWindows M C) hW f = _ at he
  rw [he]
  obtain ⟨a, b, s, ha, haM, hb, hbM, hs, hsM, rfl⟩ := (Finset.mem_filter.mp hp).2
  refine
    (h a b s ha haM hb hbM hs hsM).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) hw))
  exact smoothed_dyadic_moment_le_sup A hA V hV hC hb hbM (hR b hb hbM) ψ f hψI hψ hB hf hf₀

/-- The sum of inverse slope magnitudes in a signed dyadic window is
uniformly at most six, even when its real scale lies below one. -/
theorem signedSlopeWindow_inv_sum_le {L : ℝ} (hL : 0 < L) :
    (∑ j ∈ signedSlopeWindow L, |(j : ℝ)|⁻¹) ≤ 6 := by
  have hp (j : ℤ) (hj : j ∈ positiveSlopeWindow L) : L ≤ (j : ℝ) ∧ (j : ℝ) ≤ 2 * L :=
    ⟨Int.ceil_le.mp (Finset.mem_Icc.mp hj).1, Int.le_floor.mp (Finset.mem_Icc.mp hj).2⟩
  have hl (j : ℤ) (hj : j ∈ signedSlopeWindow L) : L ≤ |(j : ℝ)| := by
    rcases Finset.mem_union.mp hj with hj | hj
    · exact (hp j hj).1.trans (le_abs_self _)
    · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hj
      simpa only [Int.cast_neg, abs_neg] using (hp k hk).1.trans (le_abs_self (k : ℝ))
  by_cases hhalf : (1 / 2 : ℝ) ≤ L
  · have hc := int_closed_window_card_le (3 * L / 2) (R := L / 2) (div_nonneg hL.le zero_le_two)
    rw [show 3 * L / 2 - L / 2 = L by ring, show 3 * L / 2 + L / 2 = 2 * L by ring,
      show 2 * (L / 2) = L by ring] at hc
    have haux :
      (signedSlopeWindow L).card ≤ (positiveSlopeWindow L).card + (positiveSlopeWindow L).card :=
      (Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_image_le _)
    have hcard : ((signedSlopeWindow L).card : ℝ) ≤ 2 * (L + 1) := by
      refine (Nat.cast_le.mpr haux).trans ?_
      rw [Nat.cast_add, two_mul]
      exact add_le_add hc hc
    calc
      _ ≤ ∑ _ ∈ signedSlopeWindow L, L⁻¹ := Finset.sum_le_sum fun j hj ↦ inv_anti₀ hL (hl j hj)
      _ ≤ 6 := by
        rw [Finset.sum_const, nsmul_eq_mul, ← div_eq_mul_inv, div_le_iff₀ hL]
        exact hcard.trans (by linarith only [hhalf])
  · have hempty : positiveSlopeWindow L = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro j hj
      have hj₀ : (0 : ℤ) < j := by exact_mod_cast hL.trans_le (hp j hj).1
      have hj₁ : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hj₀
      exact hhalf (by linarith only [hj₁, (hp j hj).2])
    simp only [signedSlopeWindow, hempty, Finset.image_empty, Finset.union_empty, Finset.sum_empty]
    exact Nat.cast_nonneg (α := ℝ) 6

/-- A fixed smooth bump that is one on the radius-one-half interval
and vanishes outside the unit interval. -/
noncomputable def poissonUnitBump : ContDiffBump (0 : ℝ) where
  rIn := 1 / 2
  rOut := 1
  rIn_pos := half_pos zero_lt_one
  rIn_lt_rOut := half_lt_self zero_lt_one

/-- The complex Schwartz representative of the real Poisson cutoff. -/
noncomputable def poissonUnitCutoff : SchwartzMap ℝ ℂ :=
  (poissonUnitBump.hasCompactSupport.comp_left (g := Complex.ofReal)
        Complex.ofReal_zero).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp poissonUnitBump.contDiff)

/-- The fixed cutoff is real valued, nonnegative and bounded by one. Its
plateau and support give the two integer-cutoff conditions after dilation. -/
theorem poissonUnitCutoff_spec (x : ℝ) :
    ((poissonUnitCutoff x).re : ℂ) = poissonUnitCutoff x ∧
      0 ≤ (poissonUnitCutoff x).re ∧
      (poissonUnitCutoff x).re ≤ 1 ∧
      (|x| ≤ 1 / 2 → poissonUnitCutoff x = 1) ∧ (1 ≤ |x| → poissonUnitCutoff x = 0) := by
  change
    (((poissonUnitBump x : ℂ).re : ℂ) = (poissonUnitBump x : ℂ)) ∧
      0 ≤ (poissonUnitBump x : ℂ).re ∧
      (poissonUnitBump x : ℂ).re ≤ 1 ∧
      (|x| ≤ 1 / 2 → (poissonUnitBump x : ℂ) = 1) ∧ (1 ≤ |x| → (poissonUnitBump x : ℂ) = 0)
  simp only [Complex.ofReal_re]
  refine ⟨trivial, poissonUnitBump.nonneg, poissonUnitBump.le_one, ?_, ?_⟩
  · intro hx
    have hh : x ∈ Metric.closedBall (0 : ℝ) poissonUnitBump.rIn := by
      rw [Metric.mem_closedBall, Real.dist_eq, sub_zero]
      exact hx
    rw [poissonUnitBump.one_of_mem_closedBall hh, Complex.ofReal_one]
  · intro hx
    have hh : x ∉ Function.support poissonUnitBump := by
      rw [poissonUnitBump.support_eq, Metric.mem_ball, Real.dist_eq, sub_zero]
      exact not_lt_of_ge hx
    rw [Function.notMem_support.mp hh, Complex.ofReal_zero]

/-- A positive dilation of the fixed cutoff has integer support in the
full symmetric window and majorizes one on the half-width subwindow. -/
theorem poisson_scaled_cutoff_integer_spec {L : ℝ} (hL : 0 < L) :
    let χ := scaledSchwartzCutoff poissonUnitCutoff hL.ne'
    let S := Finset.Icc ⌈-L⌉ ⌊L⌋
    let S₀ := Finset.Icc ⌈-(L / 2)⌉ ⌊L / 2⌋
    (∀ n : ℤ, n ∉ S → χ n = 0) ∧ S₀ ⊆ S ∧ (∀ n ∈ S, 0 ≤ (χ n).re) ∧ ∀ n ∈ S₀, 1 ≤ (χ n).re := by
  intro χ S S₀
  have hhalf : L / 2 ≤ L := half_le_self hL.le
  refine
    ⟨scaled_cutoff_integer_support poissonUnitCutoff hL
        (fun x hx ↦ (poissonUnitCutoff_spec x).2.2.2.2 hx.le),
      ?_, ?_, ?_⟩
  · intro n hn
    obtain ⟨hl, hu⟩ := Finset.mem_Icc.mp hn
    exact
      Finset.mem_Icc.mpr
        ⟨(Int.ceil_mono (neg_le_neg hhalf)).trans hl, hu.trans (Int.floor_mono hhalf)⟩
  · intro n _
    dsimp only [χ]
    rw [scaledSchwartzCutoff_apply]
    exact (poissonUnitCutoff_spec _).2.1
  · intro n hn
    obtain ⟨hl, hu⟩ := Finset.mem_Icc.mp hn
    have habs : |(n : ℝ)| ≤ L / 2 := abs_le.mpr ⟨Int.ceil_le.mp hl, Int.le_floor.mp hu⟩
    have hh : |(n : ℝ) / L| ≤ 1 / 2 := by
      rw [abs_div, abs_of_pos hL, div_le_iff₀ hL, one_div_mul_eq_div]
      exact habs
    dsimp only [χ]
    rw [scaledSchwartzCutoff_apply, (poissonUnitCutoff_spec _).2.2.2.1 hh, Complex.one_re]

/-- The unit cutoff has L¹ norm at most the length of its support interval. -/
theorem poissonUnitCutoff_norm_toLp_le : ‖poissonUnitCutoff.toLp 1‖ ≤ 2 := by
  rw [SchwartzMap.norm_toLp_one]
  let I := Set.Icc (-1 : ℝ) 1
  have hI : MeasurableSet I := measurableSet_Icc
  have hv : MeasureTheory.volume I ≠ ⊤ := by
    dsimp only [I]
    rw [Real.volume_Icc]
    exact ENNReal.ofReal_ne_top
  have h₁ : MeasureTheory.IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) I :=
    MeasureTheory.integrableOn_const hv
  have h₂ : MeasureTheory.Integrable (I.indicator (fun _ : ℝ ↦ (1 : ℝ))) :=
    (MeasureTheory.integrable_indicator_iff hI).mpr h₁
  calc
    _ ≤ ∫ x : ℝ, I.indicator (fun _ ↦ (1 : ℝ)) x := by
      refine MeasureTheory.integral_mono poissonUnitCutoff.integrable.norm h₂ fun x ↦ ?_
      dsimp only
      have hx := poissonUnitCutoff_spec x
      by_cases h : x ∈ I
      · rw [Set.indicator_of_mem h, ← hx.1, Complex.norm_real, Real.norm_of_nonneg hx.2.1]
        exact hx.2.2.1
      · have h' : 1 ≤ |x| := le_of_lt (lt_of_not_ge fun hn ↦ h (abs_le.mp hn))
        rw [Set.indicator_of_notMem h, hx.2.2.2.2 h', norm_zero]
    _ = 2 := by
      rw [MeasureTheory.integral_indicator hI, MeasureTheory.setIntegral_const, smul_eq_mul,
        mul_one, Real.volume_real_Icc_of_le (show (-1 : ℝ) ≤ 1 by norm_num only)]
      norm_num only

/-- Count the positive integers in a dyadic slope window by comparing
with the interval from one to the floor of twice the scale. -/
theorem positiveSlopeWindow_card_le {L : ℝ} (hL : 0 < L) :
    ((positiveSlopeWindow L).card : ℝ) ≤ 2 * L := by
  have hsub : positiveSlopeWindow L ⊆ Finset.Icc 1 ⌊2 * L⌋ := by
    intro j hj
    obtain ⟨hl, hu⟩ := Finset.mem_Icc.mp hj
    have h : (0 : ℤ) < j := by exact_mod_cast hL.trans_le (Int.ceil_le.mp hl)
    exact Finset.mem_Icc.mpr ⟨Int.add_one_le_iff.mpr h, hu⟩
  have hfloor : 0 ≤ ⌊2 * L⌋ := Int.floor_nonneg.mpr (mul_nonneg zero_le_two hL.le)
  refine (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans ?_
  rw [Int.card_Icc, add_sub_cancel_right, ← Int.cast_natCast, Int.toNat_of_nonneg hfloor]
  exact Int.floor_le _

/-- The total positive slope weight in the dyadic window is at most four
times the square of its scale. -/
theorem positiveSlopeWindow_sum_le {L : ℝ} (hL : 0 < L) :
    (∑ j ∈ positiveSlopeWindow L, (j : ℝ)) ≤ 4 * L ^ 2 := by
  calc
    _ ≤ ∑ _ ∈ positiveSlopeWindow L, 2 * L :=
      Finset.sum_le_sum fun j hj ↦ Int.le_floor.mp (Finset.mem_Icc.mp hj).2
    _ ≤ _ := by
      rw [Finset.sum_const, nsmul_eq_mul]
      exact
        (mul_le_mul_of_nonneg_right (positiveSlopeWindow_card_le hL)
              (mul_nonneg zero_le_two hL.le)).trans_eq
          (by ring)

/-- Count both signs in the dyadic slope window using the positive count. -/
theorem signedSlopeWindow_card_le {L : ℝ} (hL : 0 < L) :
    ((signedSlopeWindow L).card : ℝ) ≤ 4 * L := by
  have haux :
    (signedSlopeWindow L).card ≤ (positiveSlopeWindow L).card + (positiveSlopeWindow L).card :=
    (Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_image_le _)
  exact
    (Nat.cast_le.mpr haux).trans
      (by
        rw [Nat.cast_add]
        linarith only [positiveSlopeWindow_card_le hL])

/-- Count the integers in a symmetric real window, including its center. -/
theorem symmetric_integer_window_card_le {L : ℝ} (hL : 0 ≤ L) :
    ((Finset.Icc ⌈-L⌉ ⌊L⌋).card : ℝ) ≤ 2 * L + 1 := by
  have hfloor := Int.floor_nonneg.mpr hL
  rw [Int.card_Icc, Int.ceil_neg, sub_neg_eq_add, ← Int.cast_natCast,
    Int.toNat_of_nonneg (add_nonneg (add_nonneg hfloor zero_le_one) hfloor)]
  push_cast
  linarith only [Int.floor_le L]

/-- Bound the product of the signed slope, positive slope and widened
shift counts by the product of their three scales and the fixed constant 48. -/
theorem dyadic_window_card_product_le {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hbc : b ≤ c) :
    ((signedSlopeWindow a).card : ℝ) * ((positiveSlopeWindow b).card : ℝ) *
        ((Finset.Icc ⌈-(2 * c)⌉ ⌊2 * c⌋).card : ℝ) ≤
      48 * a * b * c := by
  by_cases hc : 1 ≤ 2 * c
  swap
  · have hempty : positiveSlopeWindow b = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro n hn
      have hn₀ : (0 : ℤ) < n := by
        exact_mod_cast hb.trans_le (Int.ceil_le.mp (Finset.mem_Icc.mp hn).1)
      have hn₁ : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hn₀
      have hn₂ := Int.le_floor.mp (Finset.mem_Icc.mp hn).2
      exact hc (hn₁.trans (hn₂.trans (mul_le_mul_of_nonneg_left hbc zero_le_two)))
    rw [hempty, Finset.card_empty, Nat.cast_zero, mul_zero, zero_mul]
    exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num only) ha.le) hb.le) (hb.le.trans hbc)
  have hshift := symmetric_integer_window_card_le (zero_le_one.trans hc)
  have hshift' : ((Finset.Icc ⌈-(2 * c)⌉ ⌊2 * c⌋).card : ℝ) ≤ 6 * c := by linarith only [hshift, hc]
  calc
    _ ≤ (4 * a) * (2 * b) * (6 * c) := by
      gcongr
      · exact signedSlopeWindow_card_le ha
      · exact positiveSlopeWindow_card_le hb
    _ = _ := by ring

/-- For any three natural counts their product in the reals is nonnegative.
Combine the cast signs before squaring the window count or bounding the affine tail. -/
private theorem dyadic_three_counts_nonneg (u v w : ℕ) : 0 ≤ (u : ℝ) * v * w := by
  exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)

/-- Include the input count in the dyadic cardinality loss of the
high-frequency residual and square that loss. -/
theorem dyadic_high_card_loss_le (V : Finset ℤ) {a b c : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hbc : b ≤ c) :
    (((signedSlopeWindow a).card : ℝ) * ((V ×ˢ positiveSlopeWindow b).card : ℝ) *
          ((Finset.Icc ⌈-(2 * c)⌉ ⌊2 * c⌋).card : ℝ)) ^
        2 ≤
      ((V.card : ℝ) * (48 * a * b * c)) ^ 2 := by
  apply pow_le_pow_left₀ (dyadic_three_counts_nonneg _ _ _) _ 2
  rw [Finset.card_product, Nat.cast_mul]
  have h :=
    mul_le_mul_of_nonneg_left (dyadic_window_card_product_le ha hb hbc) (Nat.cast_nonneg V.card)
  convert h using 1
  ring

/-- For nonnegative real inputs, the first-power norm of their complex
Schwartz representative is exactly their spatial mass. -/
theorem poisson_input_norm_eq_mass (F : SchwartzMap ℝ ℂ) (f : ℝ → ℝ)
    (hF : (F : ℝ → ℂ) = fun x ↦ (f x : ℂ)) (hf : ∀ x, 0 ≤ f x) : ‖F.toLp 1‖ = ∫ x : ℝ, f x := by
  rw [SchwartzMap.norm_toLp_one]
  apply MeasureTheory.integral_congr_ae
  exact
    Filter.Eventually.of_forall fun x ↦ by
      change ‖(F : ℝ → ℂ) x‖ = f x
      rw [hF, Complex.norm_real, Real.norm_of_nonneg (hf x)]

/-- For the fixed dilated cutoff and dyadic slope windows, the zero dual
term costs a constant times the squared total input mass times
M₁ M₂⁴ M₃ and the squared modulus divisor count. -/
theorem dyadic_zero_energy_budget_le {q : ℕ} [NeZero q] (V : Finset ℤ) (F : ℤ → SchwartzMap ℝ ℂ)
    (f : ℤ → ℝ → ℝ) (hF : ∀ b, (F b : ℝ → ℂ) = fun x ↦ (f b x : ℂ)) (hf : ∀ b x, 0 ≤ f b x)
    {M₁ M₂ M₃ R P : ℝ} (h₁ : 0 < M₁) (h₂ : 0 < M₂) (h₃ : 0 < M₃) (hP : 0 ≤ P)
    (hR₃ : R ≤ P * (q : ℝ) / M₃) :
    let U := signedSlopeWindow M₁
    let D := positiveSlopeWindow M₂
    let χ := scaledSchwartzCutoff poissonUnitCutoff (mul_pos zero_lt_two h₃).ne'
    let A := ∑ b ∈ V, ∫ x : ℝ, f b x
    2 * ((2 * M₁) * R / (q : ℝ)) *
        (∑ j ∈ U,
            ((q.divisors.card : ℝ) * ‖χ.toLp 1‖) *
              ∑ p ∈ V ×ˢ D, |((j : ℝ) / (p.2 : ℝ))|⁻¹ * ‖(F p.1).toLp 1‖) ^
          2 ≤
      P * (4 * (96 * (q.divisors.card : ℝ)) ^ 2 * (M₁ * M₂ ^ 4 * M₃) * A ^ 2) := by
  intro U D χ A
  let τ : ℝ := q.divisors.card
  have hτ : 0 ≤ τ := Nat.cast_nonneg _
  have hA : 0 ≤ A := Finset.sum_nonneg fun b _ ↦ MeasureTheory.integral_nonneg (hf b)
  have hc : ‖χ.toLp 1‖ ≤ 4 * M₃ := by
    rw [norm_scaled_cutoff_toLp_one _ (mul_pos zero_lt_two h₃)]
    exact
      (mul_le_mul_of_nonneg_left poissonUnitCutoff_norm_toLp_le
            (mul_nonneg zero_le_two h₃.le)).trans_eq
        (by ring)
  have hslope (d : ℤ) (hd : d ∈ D) : 0 ≤ (d : ℝ) :=
    h₂.le.trans (Int.ceil_le.mp (Finset.mem_Icc.mp hd).1)
  have he (j : ℤ) :
    (∑ p ∈ V ×ˢ D, |((j : ℝ) / (p.2 : ℝ))|⁻¹ * ‖(F p.1).toLp 1‖) =
      (|(j : ℝ)|⁻¹ * ∑ d ∈ D, (d : ℝ)) * A := by
    rw [Finset.sum_product]
    dsimp only [A]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    rw [abs_div, inv_div, abs_of_nonneg (hslope d hd), poisson_input_norm_eq_mass _ _ (hF b) (hf b)]
    rw [div_eq_mul_inv, mul_comm (d : ℝ)]
  have hsum :
    (∑ j ∈ U, (τ * ‖χ.toLp 1‖) * ∑ p ∈ V ×ˢ D, |((j : ℝ) / (p.2 : ℝ))|⁻¹ * ‖(F p.1).toLp 1‖) =
      (τ * ‖χ.toLp 1‖) * ((∑ j ∈ U, |(j : ℝ)|⁻¹) * (∑ d ∈ D, (d : ℝ)) * A) := by
    simp only [he, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
  have hsumle :
    (∑ j ∈ U, (τ * ‖χ.toLp 1‖) * ∑ p ∈ V ×ˢ D, |((j : ℝ) / (p.2 : ℝ))|⁻¹ * ‖(F p.1).toLp 1‖) ≤
      (96 * τ) * (M₂ ^ 2 * M₃) * A := by
    rw [hsum]
    have hi := signedSlopeWindow_inv_sum_le h₁
    have hd := positiveSlopeWindow_sum_le h₂
    have hh := mul_le_mul hi hd (Finset.sum_nonneg hslope) (Nat.cast_nonneg (α := ℝ) 6)
    refine
      (mul_le_mul (mul_le_mul_of_nonneg_left hc hτ) (mul_le_mul_of_nonneg_right hh hA)
            (mul_nonneg
              (mul_nonneg (Finset.sum_nonneg fun _ _ ↦ inv_nonneg.mpr (abs_nonneg _))
                (Finset.sum_nonneg hslope))
              hA)
            (mul_nonneg hτ (mul_nonneg zero_le_four h₃.le))).trans_eq
        ?_
    ring
  have hn :
    0 ≤ ∑ j ∈ U, (τ * ‖χ.toLp 1‖) * ∑ p ∈ V ×ˢ D, |((j : ℝ) / (p.2 : ℝ))|⁻¹ * ‖(F p.1).toLp 1‖ := by
    rw [hsum]
    exact
      mul_nonneg (mul_nonneg hτ (norm_nonneg _))
        (mul_nonneg
          (mul_nonneg (Finset.sum_nonneg fun _ _ ↦ inv_nonneg.mpr (abs_nonneg _))
            (Finset.sum_nonneg hslope))
          hA)
  have hq : (0 : ℝ) < q := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q))
  have hR' : R / (q : ℝ) ≤ P * M₃⁻¹ := by
    rw [div_le_iff₀ hq, show P * M₃⁻¹ * (q : ℝ) = P * (q : ℝ) / M₃ by ring]
    exact hR₃
  have hpref : 2 * ((2 * M₁) * R / (q : ℝ)) ≤ 4 * M₁ * (P * M₃⁻¹) := by
    rw [show 2 * ((2 * M₁) * R / (q : ℝ)) = 4 * M₁ * (R / (q : ℝ)) by ring]
    exact mul_le_mul_of_nonneg_left hR' (mul_nonneg zero_le_four h₁.le)
  change 2 * ((2 * M₁) * R / (q : ℝ)) * _ ≤ _
  refine
    (mul_le_mul hpref (pow_le_pow_left₀ hn hsumle _) (sq_nonneg _)
          (mul_nonneg (mul_nonneg zero_le_four h₁.le)
            (mul_nonneg hP (inv_nonneg.mpr h₃.le)))).trans_eq
      ?_
  conv_rhs => rw [← mul_one (_ * _), ← mul_inv_cancel₀ h₃.ne']
  ring

/-- The real unit-mass bump at scale T, with support of radius 1/T
when T is positive. -/
noncomputable def poissonSmoothingKernel (T : ℝ) (x : ℝ) : ℝ :=
  T * poissonUnitBump.normed MeasureTheory.volume (T * x)

/-- The constant plateau value of the scaled unit-mass bump. -/
noncomputable def poissonSmoothingHeight (T : ℝ) : ℝ :=
  T / ∫ x : ℝ, poissonUnitBump x

/-- The smoothing kernel is integrable, measurable, and of mass one.
Its plateau extends to half the support radius and gives a uniform height
for the short displacement intervals in the second Poisson estimate. -/
theorem poissonSmoothingKernel_spec {T : ℝ} (hT : 0 < T) :
    let ψ := poissonSmoothingKernel T
    let B := poissonSmoothingHeight T
    (0 < B) ∧
      MeasureTheory.Integrable ψ ∧
      Measurable ψ ∧
      (∫ x : ℝ, ψ x) = 1 ∧
      (∀ x, 0 ≤ ψ x ∧ ψ x ≤ B) ∧ (∀ x, ψ x ≠ 0 → |x| < T⁻¹) ∧ (∀ x, |x| ≤ (2 * T)⁻¹ → ψ x = B) := by
  intro ψ B
  let f := poissonUnitBump.normed MeasureTheory.volume
  have hmass : 0 < ∫ x : ℝ, poissonUnitBump x :=
    poissonUnitBump.integral_pos (μ := MeasureTheory.volume)
  have hI : MeasureTheory.Integrable ψ :=
    ((poissonUnitBump.integrable_normed (μ := MeasureTheory.volume)).comp_mul_left'
          hT.ne').const_mul
      T
  have hm : Continuous ψ :=
    continuous_const.mul
      (poissonUnitBump.continuous_normed.comp (continuous_const.mul continuous_id))
  refine ⟨div_pos hT hmass, hI, hm.measurable, ?_, ?_, ?_, ?_⟩
  · change (∫ x : ℝ, T * f (T * x)) = 1
    rw [MeasureTheory.integral_const_mul, MeasureTheory.Measure.integral_comp_mul_left f,
      smul_eq_mul, abs_inv, abs_of_pos hT, ContDiffBump.integral_normed, mul_one,
      mul_inv_cancel₀ hT.ne']
  · intro x
    refine ⟨mul_nonneg hT.le (poissonUnitBump.nonneg_normed (T * x)), ?_⟩
    change T * (poissonUnitBump (T * x) / _) ≤ _
    rw [show B = T * (1 / ∫ x : ℝ, poissonUnitBump x)
        by
        dsimp only [B, poissonSmoothingHeight]
        rw [mul_one_div]]
    exact
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right poissonUnitBump.le_one hmass.le) hT.le
  · intro x hx
    have hf : T * x ∈ Function.support f := right_ne_zero_of_mul hx
    have hh : |T * x| < 1 := by
      rw [ContDiffBump.support_normed_eq] at hf
      simpa only [Metric.mem_ball, Real.dist_eq, sub_zero, poissonUnitBump] using hf
    rw [abs_mul, abs_of_pos hT, mul_comm T] at hh
    rw [← one_div]
    exact (lt_div_iff₀ hT).mpr hh
  · intro x hx
    have hTx : |T * x| ≤ 1 / 2 := by
      rw [abs_mul, abs_of_pos hT]
      calc
        _ ≤ T * (2 * T)⁻¹ := mul_le_mul_of_nonneg_left hx hT.le
        _ = _ := by rw [mul_inv_rev, ← mul_assoc, mul_inv_cancel₀ hT.ne', one_div, one_mul]
    have hball : T * x ∈ Metric.closedBall (0 : ℝ) poissonUnitBump.rIn := by
      rw [Metric.mem_closedBall, Real.dist_eq, sub_zero]
      exact hTx
    change T * (poissonUnitBump (T * x) / _) = _
    rw [poissonUnitBump.one_of_mem_closedBall hball]
    exact mul_one_div _ _

/-- The normalization constant is between one and two, so the plateau
height of the scaled kernel is between T/2 and T. -/
theorem poissonSmoothingHeight_bounds {T : ℝ} (hT : 0 < T) :
    T / 2 ≤ poissonSmoothingHeight T ∧ poissonSmoothingHeight T ≤ T := by
  let m := ∫ x : ℝ, poissonUnitBump x
  have hm : 0 < m := poissonUnitBump.integral_pos (μ := MeasureTheory.volume)
  have h₂ : m ≤ 2 := by
    have he :=
      poisson_input_norm_eq_mass poissonUnitCutoff poissonUnitBump rfl poissonUnitBump.nonneg'
    dsimp only [m]
    rw [← he]
    exact poissonUnitCutoff_norm_toLp_le
  let I := Set.Icc (-(1 / 2) : ℝ) (1 / 2)
  have hconst : (∫ x in I, poissonUnitBump x) = 1 := by
    have he (x : ℝ) (hx : x ∈ I) : poissonUnitBump x = 1 := by
      apply poissonUnitBump.one_of_mem_closedBall
      rw [Metric.mem_closedBall, Real.dist_eq, sub_zero]
      exact abs_le.mpr hx
    rw [MeasureTheory.setIntegral_congr_fun measurableSet_Icc he, MeasureTheory.setIntegral_const,
      smul_eq_mul, mul_one, Real.volume_real_Icc_of_le (by norm_num only : (-(1 / 2) : ℝ) ≤ 1 / 2)]
    norm_num only
  have h₁ : 1 ≤ m :=
    hconst ▸
      MeasureTheory.setIntegral_le_integral poissonUnitBump.integrable
        (Filter.Eventually.of_forall poissonUnitBump.nonneg')
  exact ⟨div_le_div_of_nonneg_left hT.le hm h₂, div_le_self hT.le h₁⟩

/-- If all input slopes have magnitude at least a, the radius
a divided by 2qT fits inside the plateau of the normalized kernel. -/
theorem poissonSmoothingKernel_second_window {ι : Type*} {q T a : ℝ} (hq : 0 < q) (hT : 0 < T)
    (ha : 0 < a) (V : Finset ι) (d : ι → ℝ) (hd : ∀ j ∈ V, a ≤ |d j|) :
    let R := a * (2 * T)⁻¹ / q
    0 < R ∧
      ∀ j ∈ V,
        ∀ x, |x| < q * R / |d j| → poissonSmoothingHeight T ≤ poissonSmoothingKernel T x := by
  intro R
  have h := (poissonSmoothingKernel_spec hT).2.2.2.2.2.2
  exact
    second_poisson_radius_fits hq V d ha (inv_pos.mpr (mul_pos zero_lt_two hT)) hd
      (poissonSmoothingKernel T) (fun x hx ↦ (h x hx.le).ge)

/-- Convolving with the chosen normalized kernel preserves mass and does
not increase squared energy for a bounded nonnegative integrable input. -/
theorem poissonSmoothingKernel_moments {T C : ℝ} (hT : 0 < T) (hC : 0 ≤ C) (f : ℝ → ℝ)
    (hf : MeasureTheory.Integrable f) (hf₀ : ∀ x, 0 ≤ f x) (hfC : ∀ x, f x ≤ C) :
    let ψ := poissonSmoothingKernel T
    MeasureTheory.Integrable (affineSmooth ψ f) ∧
      (∫ x : ℝ, affineSmooth ψ f x) = (∫ x : ℝ, f x) ∧
      (∫ x : ℝ, affineSmooth ψ f x ^ 2) ≤ (∫ x : ℝ, f x ^ 2) := by
  intro ψ
  obtain ⟨_, hI, _, hmass, hn, _, _⟩ := poissonSmoothingKernel_spec hT
  obtain ⟨hIf, he, _⟩ := affineSmooth_preserves_mass ψ f hI (fun x ↦ (hn x).1) hmass hf hf₀ hC hfC
  exact
    ⟨hIf, he,
      affineSmooth_sq_integral_le ψ f hC hI (fun x ↦ (hn x).1) hmass hf
        (fun x ↦ by
          rw [Real.norm_of_nonneg (hf₀ x)]
          exact hfC x)⟩

/-- Multiplying the nonzero product multiplicity by the shift scale
absorbs the inverse shift scale in the number of residue periods. -/
theorem dyadic_product_multiplicity_le {q : ℕ} [NeZero q] (D : ℕ) {M₁ M₃ M R P : ℝ} (h₁ : 0 < M₁)
    (h₃ : 0 < M₃) (h₁M : M₁ ≤ M) (h₃M : M₃ ≤ M) (hR : 0 ≤ R) (hP : 1 ≤ P)
    (hR₃ : R ≤ P * (q : ℝ) / M₃) :
    let N := (⌊2 * ((2 * M₁ * R) / (q : ℝ)) + 1⌋₊ * (2 * D) : ℕ)
    (N : ℝ) * M₃ ≤ 10 * D * P * M := by
  intro N
  have hq : (0 : ℝ) < q := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q))
  have hM : 0 ≤ M := h₁.le.trans h₁M
  have hR' : (R / (q : ℝ)) * M₃ ≤ P := by
    calc
      _ ≤ (P * (q : ℝ) / M₃ / (q : ℝ)) * M₃ :=
        mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hR₃ hq.le) h₃.le
      _ = _ := by rw [div_right_comm, mul_div_cancel_right₀ _ hq.ne', div_mul_cancel₀ _ h₃.ne']
  have hN : (N : ℝ) ≤ (2 * ((2 * M₁ * R) / (q : ℝ)) + 1) * (2 * D) := by
    dsimp only [N]
    simp only [Nat.cast_mul, Nat.cast_ofNat]
    exact
      mul_le_mul_of_nonneg_right
        (Nat.floor_le
          (add_nonneg
            (mul_nonneg zero_le_two
              (div_nonneg (mul_nonneg (mul_nonneg zero_le_two h₁.le) hR) hq.le))
            zero_le_one))
        (mul_nonneg zero_le_two (Nat.cast_nonneg _))
  calc
    _ ≤ (2 * ((2 * M₁ * R) / (q : ℝ)) + 1) * (2 * D) * M₃ := mul_le_mul_of_nonneg_right hN h₃.le
    _ = (2 * D) * (4 * M₁ * ((R / (q : ℝ)) * M₃) + M₃) := by ring
    _ ≤ (2 * D) * (4 * M * P + M * P) := by
      refine
        mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (mul_nonneg zero_le_two (Nat.cast_nonneg _))
      · exact
          mul_le_mul (mul_le_mul_of_nonneg_left h₁M zero_le_four) hR'
            (mul_nonneg (div_nonneg hR hq.le) h₃.le) (mul_nonneg zero_le_four hM)
      · exact h₃M.trans (le_mul_of_one_le_right hM hP)
    _ = _ := by ring

/-- The modulus is at most its totient times its number of divisors.
Sum the totients of all divisors and use divisibility of their totients. -/
theorem modulus_le_totient_mul_divisors (q : ℕ) [NeZero q] :
    (q : ℝ) ≤ (q.totient : ℝ) * (q.divisors.card : ℝ) := by
  have hφ : 0 < q.totient := Nat.totient_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q))
  have h : q ≤ q.totient * q.divisors.card := by
    calc
      q = ∑ r ∈ q.divisors, r.totient := (Nat.sum_totient q).symm
      _ ≤ ∑ _ ∈ q.divisors, q.totient := by
        refine Finset.sum_le_sum fun r hr ↦ ?_
        exact Nat.le_of_dvd hφ (Nat.totient_dvd_of_dvd (Nat.dvd_of_mem_divisors hr))
      _ = _ := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  exact_mod_cast h

/-- Bound the coefficient multiplying the product of square roots in the
nonzero-frequency recurrence. The dyadic scales enter only through M²,
the modulus, and the two window enlargement factors. -/
theorem dyadic_nonzero_coefficient_le {q : ℕ} [NeZero q] (D : ℕ) {M₁ M₂ M₃ M R L T P Q : ℝ}
    (h₁ : 0 < M₁) (h₂ : 0 < M₂) (h₃ : 0 < M₃) (h₁M : M₁ ≤ M) (h₂M : M₂ ≤ M) (h₃M : M₃ ≤ M)
    (hR : 0 ≤ R) (hL : 0 ≤ L) (hT : 0 < T) (hP : 1 ≤ P) (hQ : 0 ≤ Q) (hR₃ : R ≤ P * (q : ℝ) / M₃)
    (hL₂ : L ≤ Q * (q : ℝ) * T / M₂) :
    let N := (⌊2 * ((2 * M₁ * R) / (q : ℝ)) + 1⌋₊ * (2 * D) : ℕ)
    let W := scaledSchwartzCutoff poissonUnitCutoff (mul_pos zero_lt_two h₃).ne'
    let I := ∑ j ∈ signedSlopeWindow M₁, |(j : ℝ)|⁻¹
    (3 * ((q : ℝ) * (N : ℝ)) *
          (((q.divisors.card : ℝ) * ‖W.toLp 1‖) ^ 2 *
            (I * (2 * (R / (q : ℝ)) * ((2 * M₂) ^ 2 * (L * ‖poissonUnitCutoff.toLp 1‖)))))) /
        ((q : ℝ) * T) ≤
      46080 * D * (q.divisors.card : ℝ) ^ 3 * P ^ 2 * Q * (q.totient : ℝ) * M ^ 2 := by
  intro N W I
  let τ : ℝ := q.divisors.card
  have hq : (0 : ℝ) < q := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q))
  have hP₀ : 0 ≤ P := zero_le_one.trans hP
  have hM : 0 ≤ M := h₁.le.trans h₁M
  have hw : ‖W.toLp 1‖ ≤ 4 * M₃ := by
    rw [norm_scaled_cutoff_toLp_one _ (mul_pos zero_lt_two h₃)]
    exact
      (mul_le_mul_of_nonneg_left poissonUnitCutoff_norm_toLp_le
            (mul_nonneg zero_le_two h₃.le)).trans_eq
        (by ring)
  have hI : I ≤ 6 := signedSlopeWindow_inv_sum_le h₁
  have hW₀ : 0 ≤ τ * ‖W.toLp 1‖ := mul_nonneg (Nat.cast_nonneg _) (norm_nonneg _)
  have hLχ : L * ‖poissonUnitCutoff.toLp 1‖ ≤ L * 2 :=
    mul_le_mul_of_nonneg_left poissonUnitCutoff_norm_toLp_le hL
  have hs :
    I * (2 * (R / (q : ℝ)) * ((2 * M₂) ^ 2 * (L * ‖poissonUnitCutoff.toLp 1‖))) ≤
      6 * (2 * (R / (q : ℝ)) * ((2 * M₂) ^ 2 * (L * 2))) := by
    have htail :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hLχ (sq_nonneg (2 * M₂)))
        (mul_nonneg zero_le_two (div_nonneg hR hq.le))
    exact
      mul_le_mul hI htail
        (mul_nonneg (mul_nonneg zero_le_two (div_nonneg hR hq.le))
          (mul_nonneg (sq_nonneg _) (mul_nonneg hL (norm_nonneg _))))
        (Nat.cast_nonneg (α := ℝ) 6)
  have hp : (R * M₃) * (L * M₂) ≤ (P * (q : ℝ)) * (Q * (q : ℝ) * T) :=
    mul_le_mul ((le_div_iff₀ h₃).mp hR₃) ((le_div_iff₀ h₂).mp hL₂) (mul_nonneg hL h₂.le)
      (mul_nonneg hP₀ hq.le)
  have hN : (N : ℝ) * M₃ ≤ 10 * D * P * M :=
    dyadic_product_multiplicity_le D h₁ h₃ h₁M h₃M hR hP hR₃
  apply (div_le_iff₀ (mul_pos hq hT)).mpr
  calc
    _ ≤
        3 * ((q : ℝ) * (N : ℝ)) *
          ((τ * (4 * M₃)) ^ 2 * (6 * (2 * (R / (q : ℝ)) * ((2 * M₂) ^ 2 * (L * 2))))) :=
      by
      apply
        mul_le_mul_of_nonneg_left _
          (mul_nonneg zero_le_three (mul_nonneg hq.le (Nat.cast_nonneg _)))
      exact
        mul_le_mul (pow_le_pow_left₀ hW₀ (mul_le_mul_of_nonneg_left hw (Nat.cast_nonneg _)) _) hs
          (mul_nonneg (Finset.sum_nonneg fun _ _ ↦ inv_nonneg.mpr (abs_nonneg _))
            (mul_nonneg (mul_nonneg zero_le_two (div_nonneg hR hq.le))
              (mul_nonneg (sq_nonneg _) (mul_nonneg hL (norm_nonneg _)))))
          (sq_nonneg _)
    _ = (4608 * τ ^ 2) * (((N : ℝ) * M₃) * ((R * M₃) * (L * M₂)) * M₂) := by
      rw [div_eq_mul_inv R]
      conv_rhs => rw [← mul_one (_ * _), ← mul_inv_cancel₀ hq.ne']
      ring
    _ ≤ (4608 * τ ^ 2) * ((10 * D * P * M) * ((P * (q : ℝ)) * (Q * (q : ℝ) * T)) * M) := by
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg (by norm_num only) (sq_nonneg _))
      have hN₀ := (mul_nonneg (Nat.cast_nonneg _) h₃.le).trans hN
      have hp₀ := mul_nonneg (mul_nonneg hR h₃.le) (mul_nonneg hL h₂.le)
      exact mul_le_mul (mul_le_mul hN hp hp₀ hN₀) h₂M h₂.le (mul_nonneg hN₀ (hp₀.trans hp))
    _ = (46080 * D * τ ^ 2 * P ^ 2 * Q * (q : ℝ) ^ 2 * M ^ 2) * T := by ring
    _ = (46080 * D * τ ^ 2 * P ^ 2 * Q * M ^ 2 * ((q : ℝ) * T)) * (q : ℝ) := by ring
    _ ≤ (46080 * D * τ ^ 2 * P ^ 2 * Q * M ^ 2 * ((q : ℝ) * T)) * ((q.totient : ℝ) * τ) :=
      mul_le_mul_of_nonneg_left (modulus_le_totient_mul_divisors q)
        (mul_nonneg
          (mul_nonneg
            (mul_nonneg
              (mul_nonneg
                (mul_nonneg (mul_nonneg (by norm_num only) (Nat.cast_nonneg _)) (sq_nonneg _))
                (sq_nonneg _))
              hQ)
            (sq_nonneg _))
          (mul_nonneg hq.le hT.le))
    _ = _ := by ring

/-- In the first Poisson remainder for a dilated cutoff, each additional
derivative gives a factor q divided by the product of cutoff width and
frequency radius. The identity uses total division and also holds at zero radius. -/
theorem first_poisson_remainder_scale (χ : SchwartzMap ℝ ℂ) (m : ℕ) {q W R Z : ℝ} (hW : 0 < W) :
    let χ₁ := scaledSchwartzCutoff χ hW.ne'
    let D₀ := ((2 * Real.pi) ^ (m + 2))⁻¹ * ∫ x : ℝ, ‖iteratedDeriv (m + 2) χ x‖
    let D₁ := ((2 * Real.pi) ^ (m + 2))⁻¹ * ∫ x : ℝ, ‖iteratedDeriv (m + 2) χ₁ x‖
    poissonFirstRadiusFactor R * (Z * D₁ * (q⁻¹ ^ (m + 2))⁻¹) * (R ^ m)⁻¹ =
      poissonFirstRadiusFactor R * Z * D₀ * W * (q / W) ^ 2 * (q / (W * R)) ^ m := by
  intro χ₁ D₀ D₁
  dsimp only [D₀, D₁]
  rw [integral_scaled_cutoff_deriv χ (m + 2) hW]
  simp only [inv_pow, inv_inv, mul_pow, pow_add, div_eq_mul_inv, mul_inv_rev]
  ring

/-- The second Poisson remainder at any positive radius depends on the
inverse power of the product of the sample width and the radius. -/
theorem second_poisson_remainder_scale (m : ℕ) {L R D : ℝ} (hL : 0 < L) (hR : 0 < R) :
    L * ((1 + (R ^ 2)⁻¹) * (D * (L ^ (m + 2))⁻¹) * (R ^ m)⁻¹) =
      D * L * (1 + R ^ 2) * ((L * R) ^ (m + 2))⁻¹ := by
  have hR₂ : R ^ 2 ≠ 0 := pow_ne_zero _ hR.ne'
  rw [← div_eq_mul_inv D, ← div_eq_mul_inv, ← div_eq_mul_inv, ← mul_div_assoc, ← mul_div_assoc, ←
    mul_div_assoc, div_div]
  have hLR := mul_ne_zero hL.ne' hR.ne'
  apply
    (div_eq_div_iff (mul_ne_zero (pow_ne_zero _ hL.ne') (pow_ne_zero _ hR.ne'))
        (pow_ne_zero _ hLR)).mpr
  rw [show 1 + (R ^ 2)⁻¹ = (1 + R ^ 2) / R ^ 2 by rw [add_div, div_self hR₂, one_div, add_comm],
    mul_pow, pow_add R, div_mul_eq_mul_div, ← mul_div_assoc, div_mul_eq_mul_div, div_eq_iff hR₂]
  ring

/-- For an admissible input scale and shift scale, enlarge the shift
scale to at least the input scale while keeping it below the common cap.
The original integer shifts remain in the enlarged window. -/
theorem dyadic_shift_enlarge {b s M C : ℝ} (hb : 0 < b) (hbM : b < M) (hsM : s < M) (hC : 0 ≤ C) :
    let w := max b s
    0 < w ∧ w < M ∧ b ≤ w ∧ Finset.Icc ⌈-(C * s)⌉ ⌊C * s⌋ ⊆ Finset.Icc ⌈-(C * w)⌉ ⌊C * w⌋ := by
  intro w
  refine ⟨hb.trans_le (le_max_left _ _), max_lt hbM hsM, le_max_left _ _, ?_⟩
  intro n hn
  obtain ⟨hl, hu⟩ := Finset.mem_Icc.mp hn
  have h := mul_le_mul_of_nonneg_left (le_max_right b s) hC
  exact Finset.mem_Icc.mpr ⟨(Int.ceil_mono (neg_le_neg h)).trans hl, hu.trans (Int.floor_mono h)⟩

/-- Choose the frequency cutoff and the two Poisson radii on their
natural scales. The retained integer block fits in the plateau of the
second cutoff, and the product of its width and radius is twice P.
The first-Poisson radius is at least one exactly under the stated comparison. -/
theorem poisson_dyadic_window_choices {q a b c T P : ℝ} (hq : 0 < q) (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hbc : b ≤ c) (hT : 1 ≤ T) (hP : 1 ≤ P) :
    let X := P * T * a / b
    let R₀ := P * q / c
    let L := 4 * P * q * T / b
    let R := b * (2 * T)⁻¹ / q
    0 < X ∧
      0 < R₀ ∧ 0 < L ∧ 0 < R ∧ L * R = 2 * P ∧ (1 ≤ R₀ ↔ c ≤ P * q) ∧ q * X / a + R₀ ≤ L / 2 := by
  intro X R₀ L R
  have hT₀ : 0 < T := zero_lt_one.trans_le hT
  have hP₀ : 0 < P := zero_lt_one.trans_le hP
  have hX : 0 < X := div_pos (mul_pos (mul_pos hP₀ hT₀) ha) hb
  have hR₀ : 0 < R₀ := div_pos (mul_pos hP₀ hq) hc
  have hL : 0 < L := div_pos (mul_pos (mul_pos (mul_pos (by norm_num only) hP₀) hq) hT₀) hb
  have hR : 0 < R := div_pos (mul_pos hb (inv_pos.mpr (mul_pos zero_lt_two hT₀))) hq
  refine ⟨hX, hR₀, hL, hR, ?_, ?_, ?_⟩
  · dsimp only [L, R]
    rw [div_mul_div_comm, ← mul_assoc, div_eq_iff (mul_ne_zero hb.ne' hq.ne'), mul_comm b, ←
      mul_assoc, ← div_eq_mul_inv, div_eq_iff (mul_ne_zero (two_ne_zero : (2 : ℝ) ≠ 0) hT₀.ne')]
    ring
  · dsimp only [R₀]
    rw [le_div_iff₀ hc, one_mul]
  · have hRle : R₀ ≤ P * q * T / b := by
      refine (div_le_div_of_nonneg_left (mul_nonneg hP₀.le hq.le) hb hbc).trans ?_
      exact div_le_div_of_nonneg_right (le_mul_of_one_le_right (mul_nonneg hP₀.le hq.le) hT) hb.le
    have he : q * X / a = P * q * T / b := by
      dsimp only [X]
      rw [← mul_div_assoc, div_right_comm, ← mul_assoc, mul_div_cancel_right₀ _ ha.ne']
      ring
    have hL₂ : L / 2 = P * q * T / b + P * q * T / b := by
      dsimp only [L]
      ring
    rw [he, hL₂]
    exact add_le_add_right hRle _

/-- A sample block whose radius fits in the half-width plateau satisfies
both integer-cutoff hypotheses for the chosen second-Poisson profile. -/
theorem poisson_cutoff_covers_block {L r : ℝ} (hL : 0 < L) (hr : r ≤ L / 2) :
    ∀ n ∈ Finset.Icc ⌈-r⌉ ⌊r⌋,
      n ∈ Finset.Icc ⌈-L⌉ ⌊L⌋ ∧ 1 ≤ (poissonUnitCutoff ((n : ℝ) / L)).re := by
  intro n hn
  obtain ⟨hl, hu⟩ := Finset.mem_Icc.mp hn
  have hs : n ∈ Finset.Icc ⌈-(L / 2)⌉ ⌊L / 2⌋ :=
    Finset.mem_Icc.mpr ⟨(Int.ceil_mono (neg_le_neg hr)).trans hl, hu.trans (Int.floor_mono hr)⟩
  have h := poisson_scaled_cutoff_integer_spec hL
  refine ⟨h.2.1 hs, ?_⟩
  have hh := h.2.2.2 n hs
  rw [scaledSchwartzCutoff_apply] at hh
  exact hh

/-- Bound the first dyadic Poisson remainder by the sum of its constant and
inverse-square radius contributions. At width 2c and radius Pq/c, positive
q, c and P give a nonnegative factor (2P)⁻¹ per derivative by cancellation. -/
theorem first_poisson_dyadic_remainder_le (χ : SchwartzMap ℝ ℂ) (m : ℕ) {q c P Z : ℝ} (hq : 0 < q)
    (hc : 0 < c) (hP : 0 < P) (hZ : 0 ≤ Z) :
    let W := 2 * c
    let R := P * q / c
    let χ₁ := scaledSchwartzCutoff χ (mul_pos zero_lt_two hc).ne'
    let D₀ := ((2 * Real.pi) ^ (m + 2))⁻¹ * ∫ x : ℝ, ‖iteratedDeriv (m + 2) χ x‖
    let D₁ := ((2 * Real.pi) ^ (m + 2))⁻¹ * ∫ x : ℝ, ‖iteratedDeriv (m + 2) χ₁ x‖
    poissonFirstRadiusFactor R * (Z * D₁ * (q⁻¹ ^ (m + 2))⁻¹) * (R ^ m)⁻¹ ≤
      (2 + (R ^ 2)⁻¹) * Z * D₀ * W * (q / W) ^ 2 * ((2 * P)⁻¹) ^ m := by
  intro W R χ₁ D₀ D₁
  have hdecay : q / (2 * c * (P * q / c)) = (2 * P)⁻¹ := by
    rw [mul_assoc, mul_div_cancel₀ _ hc.ne', ← mul_assoc, mul_comm (2 * P), ← div_div,
      div_self hq.ne', one_div]
  rw [first_poisson_remainder_scale χ m (q := q) (Z := Z) (R := R) (mul_pos zero_lt_two hc), hdecay]
  gcongr
  exact poissonFirstRadiusFactor_le R

/-- Expand the first dyadic Poisson prefactor. Even at a short radius,
its inverse-square contribution is linear in the cutoff scale. -/
theorem first_poisson_dyadic_prefactor {q c P : ℝ} (hq : 0 < q) (hc : 0 < c) (hP : 0 < P) :
    (2 + ((P * q / c) ^ 2)⁻¹) * (2 * c) * (q / (2 * c)) ^ 2 = q ^ 2 / c + c / (2 * P ^ 2) := by
  have h₁ : 2 * (2 * c) * (q / (2 * c)) ^ 2 = q ^ 2 / c := by
    rw [div_pow, ← mul_div_assoc,
      div_eq_div_iff (pow_ne_zero _ (mul_ne_zero (two_ne_zero : (2 : ℝ) ≠ 0) hc.ne')) hc.ne']
    ring
  rw [add_mul, add_mul, h₁, div_pow (P * q), inv_div, div_pow, div_mul_eq_mul_div, div_mul_div_comm]
  congr 1
  apply (div_eq_div_iff _ _).mpr
  · ring
  · exact
      mul_ne_zero (pow_ne_zero _ (mul_ne_zero hP.ne' hq.ne'))
        (pow_ne_zero _ (mul_ne_zero (two_ne_zero : (2 : ℝ) ≠ 0) hc.ne'))
  · exact mul_ne_zero (two_ne_zero : (2 : ℝ) ≠ 0) (pow_ne_zero _ hP.ne')

/-- Bound the squared first-Poisson remainder in the spatial moment.
The nonnegative weight is the cardinality and input-energy factor of that moment. -/
theorem first_poisson_dyadic_moment_le (χ : SchwartzMap ℝ ℂ) (m : ℕ) {q c P Z A : ℝ} (hq : 0 < q)
    (hc : 0 < c) (hP : 0 < P) (hZ : 0 ≤ Z) (hA : 0 ≤ A) :
    let R := P * q / c
    let χ₁ := scaledSchwartzCutoff χ (mul_pos zero_lt_two hc).ne'
    let D₀ := ((2 * Real.pi) ^ (m + 2))⁻¹ * ∫ x : ℝ, ‖iteratedDeriv (m + 2) χ x‖
    let D₁ := ((2 * Real.pi) ^ (m + 2))⁻¹ * ∫ x : ℝ, ‖iteratedDeriv (m + 2) χ₁ x‖
    let S := ∑' n : ℤ, if n = 0 then 1 else 2 * (|(n : ℝ)| ^ 2)⁻¹
    let E := poissonFirstRadiusFactor R * (Z * D₁ * (q⁻¹ ^ (m + 2))⁻¹) * (R ^ m)⁻¹ * S
    E ^ 2 * A ≤ ((q ^ 2 / c + c / (2 * P ^ 2)) * Z * D₀ * ((2 * P)⁻¹) ^ m * S) ^ 2 * A := by
  intro R χ₁ D₀ D₁ S E
  have hS : 0 ≤ S := by
    apply tsum_nonneg
    intro n
    split
    · exact zero_le_one
    · exact mul_nonneg zero_le_two (inv_nonneg.mpr (sq_nonneg _))
  have hE : 0 ≤ E := by
    have hD₁ : 0 ≤ D₁ :=
      mul_nonneg (inv_nonneg.mpr (pow_nonneg (mul_nonneg zero_le_two Real.pi_pos.le) _))
        (MeasureTheory.integral_nonneg fun _ ↦ norm_nonneg _)
    have hR : 0 ≤ R := div_nonneg (mul_nonneg hP.le hq.le) hc.le
    exact
      mul_nonneg
        (mul_nonneg
          (mul_nonneg (zero_le_two.trans (le_max_left _ _))
            (mul_nonneg (mul_nonneg hZ hD₁) (inv_nonneg.mpr (pow_nonneg (inv_nonneg.mpr hq.le) _))))
          (inv_nonneg.mpr (pow_nonneg hR _)))
        hS
  apply mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hE ?_ 2) hA
  have h := mul_le_mul_of_nonneg_right (first_poisson_dyadic_remainder_le χ m hq hc hP hZ) hS
  have hf := first_poisson_dyadic_prefactor hq hc hP
  calc
    E ≤ (2 + (R ^ 2)⁻¹) * Z * D₀ * (2 * c) * (q / (2 * c)) ^ 2 * ((2 * P)⁻¹) ^ m * S := h
    _ = ((2 + (R ^ 2)⁻¹) * (2 * c) * (q / (2 * c)) ^ 2) * Z * D₀ * ((2 * P)⁻¹) ^ m * S := by ring
    _ = _ := by rw [show (2 + (R ^ 2)⁻¹) * (2 * c) * (q / (2 * c)) ^ 2 = _ from hf]

/-- Choose one derivative order that absorbs a fixed polynomial loss for
every base at least one, when the window enlargement is a positive power
of that base. -/
theorem exists_poisson_decay_order {ε : ℝ} (hε : 0 < ε) (d : ℝ) :
    ∃ m : ℕ, ∀ X : ℝ, 1 ≤ X → X ^ d * ((X ^ ε) ^ m)⁻¹ ≤ 1 := by
  obtain ⟨m, hm⟩ := exists_nat_ge (d / ε)
  refine ⟨m, fun X hX ↦ ?_⟩
  have hX₀ : 0 < X := zero_lt_one.trans_le hX
  have hexp : d ≤ ε * (m : ℝ) := by
    rw [mul_comm]
    exact (div_le_iff₀ hε).mp hm
  rw [← Real.rpow_natCast (X ^ ε) m, ← Real.rpow_mul hX₀.le, ← div_eq_mul_inv,
    div_le_iff₀ (Real.rpow_pos_of_pos hX₀ _), one_mul]
  exact Real.rpow_le_rpow_of_exponent_le hX hexp

/-- A doubled enlargement absorbs the factor two from the ratio of
dyadic slope bounds and yields twice the chosen decay order in the
squared high-frequency term. -/
theorem exists_poisson_high_decay {ε : ℝ} (hε : 0 < ε) (d : ℝ) :
    ∃ r : ℕ, ∀ X : ℝ, 1 ≤ X → X ^ d * (2 / (2 * X ^ ε)) ^ (2 * r) ≤ 1 := by
  obtain ⟨r, hr⟩ := exists_poisson_decay_order (mul_pos zero_lt_two hε) d
  refine ⟨r, fun X hX ↦ ?_⟩
  have hX₀ := zero_lt_one.trans_le hX
  have hpow : (X ^ ε) ^ (2 * r) = (X ^ (2 * ε)) ^ r := by
    rw [pow_mul, ← Real.rpow_natCast (X ^ ε) 2, ← Real.rpow_mul hX₀.le]
    congr 2
    ring
  have he : (2 : ℝ) / (2 * X ^ ε) = (X ^ ε)⁻¹ := by rw [← div_div, div_self two_ne_zero, one_div]
  rw [he, inv_pow, hpow]
  exact hr X hX

/-- Absorb the polynomial losses in the high-frequency residual uniformly.
Here v counts inputs, a, b and c are window scales, and k times the total
mass bounds the normalized Fourier amplitude. -/
theorem exists_poisson_high_budget {ε δ : ℝ} (hε : 0 < ε) :
    ∃ r : ℕ,
      ∀ {X a b c v q T M C k K mass : ℝ},
        1 ≤ X →
          0 < a →
          0 ≤ b →
          0 ≤ c →
          0 ≤ v →
          0 ≤ q →
          0 ≤ T →
          0 ≤ M →
          0 ≤ C →
          0 ≤ k →
          0 ≤ K →
          0 ≤ mass →
          a ≤ X →
          b ≤ X →
          c ≤ X →
          v ≤ X →
          q ≤ X →
          T ≤ X →
          M ≤ 2 * a →
          C ≤ 2 * X →
          k ≤ K * X ^ δ →
          (v * (48 * a * b * c)) ^ 2 * q ^ 2 * (M / ((2 * X ^ ε) * a)) ^ (2 * r) * (C / a) *
              ((k * mass) ^ 2 * (Real.pi * T)) ≤
            4608 * Real.pi * K ^ 2 * mass ^ 2 := by
  obtain ⟨r, hr⟩ := exists_poisson_high_decay hε (11 + 2 * δ)
  refine ⟨r, ?_⟩
  intro X a b c v q T M C k K mass hX ha hb hc hv hq hT hM hC hk hK hmass haX hbX hcX hvX hqX hTX
    hMa hCX hkX
  have hX₀ := zero_lt_one.trans_le hX
  have hP := mul_pos zero_lt_two (Real.rpow_pos_of_pos hX₀ ε)
  have hSlope : M / ((2 * X ^ ε) * a) ≤ 2 / (2 * X ^ ε) := by
    rw [div_le_div_iff₀ (mul_pos hP ha) hP]
    nlinarith only [mul_le_mul_of_nonneg_right hMa hP.le]
  calc
    _ =
        (v * (48 * b * c)) ^ 2 * q ^ 2 * (M / ((2 * X ^ ε) * a)) ^ (2 * r) * (a * C) *
          ((k * mass) ^ 2 * (Real.pi * T)) :=
      by
      rw [div_eq_mul_inv C]
      conv_rhs => rw [← mul_one (_ * _), ← mul_inv_cancel₀ ha.ne']
      ring
    _ ≤
        (X * (48 * X * X)) ^ 2 * X ^ 2 * (2 / (2 * X ^ ε)) ^ (2 * r) * (X * (2 * X)) *
          (((K * X ^ δ) * mass) ^ 2 * (Real.pi * X)) :=
      by gcongr
    _ = (4608 * Real.pi * K ^ 2 * mass ^ 2) * (X ^ (11 + 2 * δ) * (2 / (2 * X ^ ε)) ^ (2 * r)) := by
      have he : X ^ (11 + 2 * δ) = X ^ (11 : ℕ) * (X ^ δ) ^ 2 := by
        rw [Real.rpow_add hX₀, ← Real.rpow_two (X ^ δ), ← Real.rpow_mul hX₀.le, mul_comm δ 2]
        rw [← Real.rpow_natCast X 11]
        norm_num only [Nat.cast_ofNat]
      rw [he]
      ring
    _ ≤ _ :=
      mul_le_of_le_one_right
        (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num only) Real.pi_pos.le) (sq_nonneg _))
          (sq_nonneg _))
        (hr X hX)

/-- A nonnegative budget K gives a nonnegative first window coefficient
for any cutoff and mass. Both enter as squares in the two budget comparisons. -/
private theorem first_window_budget_nonneg (D mass : ℝ) {K : ℝ} (hK : 0 ≤ K) :
    0 ≤ 1152 * D ^ 2 * K * mass ^ 2 := by
  exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num only) (sq_nonneg _)) hK) (sq_nonneg _)

/-- Absorb the first Poisson squared remainder on a dyadic window.
A nonempty positive slope window ensures the lower bound on the shift scale. -/
theorem exists_poisson_first_budget {ε δ : ℝ} (hε : 0 < ε) :
    ∃ m : ℕ,
      ∀ {X c q τ N W D k K mass : ℝ},
        1 ≤ X →
          1 ≤ 2 * c →
          c ≤ X →
          0 ≤ q →
          q ≤ X →
          0 ≤ τ →
          τ ≤ X →
          0 ≤ N →
          N ≤ 8 * X ^ 3 →
          0 ≤ W →
          W ≤ 16 * X ^ 2 →
          0 ≤ D →
          0 ≤ k →
          0 ≤ K →
          k ≤ K * X ^ δ →
          0 ≤ mass →
          ((q ^ 2 / c + c / (2 * (2 * X ^ ε) ^ 2)) * τ * D * ((2 * (2 * X ^ ε))⁻¹) ^ m) ^ 2 * N *
              (W * (k * mass ^ 2)) ≤
            1152 * D ^ 2 * K * mass ^ 2 := by
  obtain ⟨m, hm⟩ := exists_poisson_high_decay hε (11 + δ)
  refine ⟨m, ?_⟩
  intro X c q τ N W D k K mass hX hc hcX hq hqX hτ hτX hN hNX hW hWX hD hk hK hkX hmass
  have hX₀ := zero_lt_one.trans_le hX
  have he : 1 ≤ X ^ ε := Real.one_le_rpow hX hε.le
  let P := 2 * X ^ ε
  have hP : 0 < P := mul_pos zero_lt_two (Real.rpow_pos_of_pos hX₀ ε)
  have hP₁ : 1 ≤ P := by
    dsimp only [P]; linarith only [he]
  have hc₀ : 0 < c := by linarith only [hc]
  have hq' : q ^ 2 / c ≤ 2 * X ^ 2 := by
    rw [div_le_iff₀ hc₀]
    exact
      (pow_le_pow_left₀ hq hqX 2).trans
        (by nlinarith only [mul_le_mul_of_nonneg_right hc (sq_nonneg X)])
  have hc' : c / (2 * P ^ 2) ≤ X ^ 2 := by
    rw [div_le_iff₀ (mul_pos zero_lt_two (sq_pos_of_pos hP))]
    have hPP : 1 ≤ P ^ 2 := by nlinarith only [hP₁, sq_nonneg (P - 1)]
    have hXX : X ≤ X ^ 2 := by nlinarith only [hX, sq_nonneg (X - 1)]
    have hmul := mul_le_mul_of_nonneg_right hPP (sq_nonneg X)
    exact (hcX.trans hXX).trans (by nlinarith only [hmul])
  have hpref : q ^ 2 / c + c / (2 * P ^ 2) ≤ 3 * X ^ 2 := by linarith only [hq', hc']
  have hdec : (2 * P)⁻¹ ≤ 2 / P := by
    rw [mul_inv_rev, div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left (by norm_num only) (inv_nonneg.mpr hP.le)
  calc
    _ ≤
        (3 * X ^ 2 * X * D * (2 / P) ^ m) ^ 2 * (8 * X ^ 3) *
          ((16 * X ^ 2) * ((K * X ^ δ) * mass ^ 2)) :=
      by gcongr
    _ = (1152 * D ^ 2 * K * mass ^ 2) * (X ^ (11 + δ) * (2 / P) ^ (2 * m)) := by
      rw [Real.rpow_add hX₀, pow_mul,
        show X ^ (11 : ℝ) = X ^ (11 : ℕ) by
          rw [← Real.rpow_natCast X 11]; norm_num only [Nat.cast_ofNat]]
      ring
    _ ≤ _ := mul_le_of_le_one_right (first_window_budget_nonneg _ _ hK) (hm X hX)

/-- At the second dyadic Poisson window, a sufficiently high derivative
order absorbs any prescribed polynomial growth in the outside coefficient. -/
theorem exists_poisson_second_budget {ε : ℝ} (hε : 0 < ε) (d : ℝ) :
    ∃ m : ℕ,
      ∀ {X b : ℝ},
        1 ≤ X →
          1 ≤ 2 * b →
            b ≤ X →
              let P := 2 * X ^ ε
              let L := 4 * P * X / b
              let R := b / (2 * X)
              X ^ d * (L * (1 + R ^ 2) * ((2 * P) ^ (m + 2))⁻¹) ≤ 32 := by
  obtain ⟨m, hm⟩ := exists_poisson_decay_order hε (d + 1 + ε)
  refine ⟨m, ?_⟩
  intro X b hX hb hbX P L R
  have hX₀ := zero_lt_one.trans_le hX
  have hb₀ : 0 < b := by linarith only [hb]
  have hpow : 1 ≤ X ^ ε := Real.one_le_rpow hX hε.le
  have hP : 0 < P := by exact mul_pos zero_lt_two (Real.rpow_pos_of_pos hX₀ _)
  have hL : L ≤ 8 * P * X := by
    dsimp only [L]
    rw [div_le_iff₀ hb₀]
    nlinarith only [mul_le_mul_of_nonneg_right hb (mul_nonneg hP.le hX₀.le)]
  have hR₀ : 0 ≤ R := by exact div_nonneg hb₀.le (mul_nonneg zero_le_two hX₀.le)
  have hR : R ≤ 1 := by
    dsimp only [R]
    rw [div_le_iff₀ (mul_pos zero_lt_two hX₀)]
    linarith only [hbX, hX₀.le]
  have hR₂ : 1 + R ^ 2 ≤ 2 := by
    have hs := pow_le_pow_left₀ hR₀ hR 2
    rw [one_pow] at hs
    linarith only [hs]
  have hdec : ((2 * P) ^ (m + 2))⁻¹ ≤ ((X ^ ε) ^ m)⁻¹ := by
    apply inv_anti₀ (pow_pos (Real.rpow_pos_of_pos hX₀ ε) m)
    rw [pow_add]
    have hbase : X ^ ε ≤ 2 * P := by
      dsimp only [P]; linarith only [hpow]
    have hsq : 1 ≤ (2 * P) ^ 2 := by
      simpa only [one_pow] using pow_le_pow_left₀ zero_le_one (hpow.trans hbase) 2
    exact
      (pow_le_pow_left₀ (zero_le_one.trans hpow) hbase m).trans
        (le_mul_of_one_le_right (pow_nonneg (mul_nonneg zero_le_two hP.le) _) hsq)
  calc
    _ ≤ X ^ d * ((8 * P * X) * 2 * ((X ^ ε) ^ m)⁻¹) := by gcongr
    _ = 32 * (X ^ (d + 1 + ε) * ((X ^ ε) ^ m)⁻¹) := by
      rw [Real.rpow_add hX₀, Real.rpow_add hX₀, Real.rpow_one]
      dsimp only [P]
      ring
    _ ≤ _ := by
      simpa only [mul_one] using
        mul_le_mul_of_nonneg_left (hm X hX) (by norm_num only : (0 : ℝ) ≤ 32)

/-- For nonnegative scale, length and budget and positive width, the second
window error is nonnegative. Bound the quotient, quadratic correction and inverse
power separately in both second window estimates. -/
private theorem second_window_error_nonneg {P X b D : ℝ} (hP : 0 ≤ P) (hX : 0 ≤ X) (hb : 0 < b)
    (hD : 0 ≤ D) (R : ℝ) (m : ℕ) :
    0 ≤ D * (4 * P * X / b * (1 + R ^ 2) * ((2 * P) ^ (m + 2))⁻¹) := by
  exact
    mul_nonneg hD
      (mul_nonneg
        (mul_nonneg (div_nonneg (mul_nonneg (mul_nonneg zero_le_four hP) hX) hb.le)
          (add_nonneg zero_le_one (sq_nonneg _)))
        (inv_nonneg.mpr (pow_nonneg (mul_nonneg zero_le_two hP) _)))

/-- Absorb the second Poisson contribution to the spatial moment after
division by the positive left-hand normalization. The number of retained
representatives can grow as a fixed power with coefficient K. -/
theorem exists_poisson_second_moment {ε δ : ℝ} (hε : 0 < ε) :
    ∃ m : ℕ,
      ∀ {X b c q τ I C n N K D mass : ℝ},
        1 ≤ X →
          1 ≤ 2 * b →
            b ≤ X →
              0 < c →
                0 ≤ q →
                  q ≤ X →
                    0 ≤ τ →
                      τ ≤ X →
                        0 ≤ I →
                          I ≤ 6 →
                            0 ≤ C →
                              C ≤ 2 * X →
                                0 ≤ n →
                                  n ≤ 2 * X →
                                    0 ≤ N →
                                      0 ≤ K →
                                        N * c ≤ K * X ^ δ →
                                          0 ≤ D →
                                            let P := 2 * X ^ ε
                                            let L := 4 * P * X / b
                                            let R := b / (2 * X)
                                            let E := D * (L * (1 + R ^ 2) * ((2 * P) ^ (m + 2))⁻¹)
                                            3 * N * (τ * (4 * c)) ^ 2 * I * (2 * (P / c)) * C ^ 2 *
                                                n ^ 2 *
                                                q *
                                                E *
                                                mass ^ 2 ≤
                                              589824 * K * D * mass ^ 2 := by
  obtain ⟨m, hm⟩ := exists_poisson_second_budget hε (7 + ε + δ)
  refine ⟨m, ?_⟩
  intro X b c q τ I C n N K D mass hX hb hbX hc hq hqX hτ hτX hI hI₀ hC hCX hn hnX hN hK hNX hD P L
    R E
  have hX₀ := zero_lt_one.trans_le hX
  have hb₀ : 0 < b := by linarith only [hb]
  have hP : 0 < P := by exact mul_pos zero_lt_two (Real.rpow_pos_of_pos hX₀ _)
  have he : 0 ≤ E := by exact second_window_error_nonneg hP.le hX₀.le hb₀ hD R m
  have hpow : X ^ (7 + ε + δ) = X ^ (7 : ℕ) * X ^ ε * X ^ δ := by
    rw [Real.rpow_add hX₀, Real.rpow_add hX₀,
      show X ^ (7 : ℝ) = X ^ (7 : ℕ) by
        rw [← Real.rpow_natCast X 7]; norm_num only [Nat.cast_ofNat]]
  calc
    _ = 96 * (N * c) * τ ^ 2 * I * P * C ^ 2 * n ^ 2 * q * E * mass ^ 2 := by
      rw [div_eq_mul_inv P]
      conv_rhs => rw [← mul_one (_ * _), ← mul_inv_cancel₀ hc.ne']
      ring
    _ ≤ 96 * (K * X ^ δ) * X ^ 2 * 6 * P * (2 * X) ^ 2 * (2 * X) ^ 2 * X * E * mass ^ 2 := by gcongr
    _ =
        (18432 * K * D * mass ^ 2) *
          (X ^ (7 + ε + δ) * (L * (1 + R ^ 2) * ((2 * P) ^ (m + 2))⁻¹)) :=
      by
      rw [hpow]
      dsimp only [E, P]
      ring
    _ ≤ _ :=
      (mul_le_mul_of_nonneg_left (hm hX hb hbX)
            (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num only) hK) hD) (sq_nonneg _))).trans_eq
        (by ring)

/-- Bound the retained divisor count uniformly at the chosen dyadic windows.
The small power is controlled by the exponent in the divisor bound. -/
theorem dyadic_retained_divisor_count_le {q k : ℕ} [NeZero q] {a b c T ε M₀ : ℝ} (hk : 0 < k)
    (ha : 0 < a) (hb : 1 ≤ 2 * b) (hbc : b ≤ c) (hT : 1 ≤ T) (hε : 0 ≤ ε) (hM₀ : M₀ ≤ 2 * a)
    (haX : a ≤ (q : ℝ) * T) :
    let X := (q : ℝ) * T
    let P := 2 * X ^ ε
    let X₀ := P * T * a / b
    let R₀ := P * (q : ℝ) / c
    let B := (NumberTheory.Heilbronn.divisorPowerBoundConstant k : ℝ)
    let Nτ := ⌊(B * ((q : ℝ) * X₀ + max 0 M₀ * R₀ + 1)) ^ (1 / (k : ℝ))⌋₊
    (Nτ : ℝ) ≤ (14 * B) ^ (1 / (k : ℝ)) * X ^ ((2 + ε) / (k : ℝ)) := by
  intro X P X₀ R₀ B Nτ
  have hq : 0 < (q : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q))
  have hq₁ : 1 ≤ (q : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hX : 1 ≤ X := by
    dsimp only [X]; nlinarith only [mul_le_mul hq₁ hT zero_le_one hq.le]
  have hX₀ : 0 < X := zero_lt_one.trans_le hX
  have hpow : 1 ≤ X ^ ε := Real.one_le_rpow hX hε
  have hP : 0 < P := by exact mul_pos zero_lt_two (Real.rpow_pos_of_pos hX₀ _)
  have hP₁ : 1 ≤ P := by
    dsimp only [P]; linarith only [hpow]
  have hb₀ : 0 < b := by linarith only [hb]
  have hc₀ := hb₀.trans_le hbc
  have haq : (q : ℝ) ≤ X := by
    dsimp only [X]; exact le_mul_of_one_le_right hq.le hT
  have hfst : (q : ℝ) * X₀ ≤ 2 * P * X ^ 2 := by
    dsimp only [X₀]
    rw [← mul_div_assoc, div_le_iff₀ hb₀]
    have ht := mul_le_mul_of_nonneg_left haX (mul_nonneg hP.le hX₀.le)
    have hb' := mul_le_mul_of_nonneg_right hb (mul_nonneg hP.le (sq_nonneg X))
    change P * X * a ≤ P * X * X at ht
    change (q : ℝ) * (P * T * a) ≤ _
    calc
      _ = P * X * a := by
        dsimp only [X]; ring
      _ ≤ _ := by nlinarith only [ht, hb']
  have hR₀ : 0 ≤ R₀ := div_nonneg (mul_nonneg hP.le hq.le) hc₀.le
  have hsnd : max 0 M₀ * R₀ ≤ 4 * P * X ^ 2 := by
    have hm : max 0 M₀ ≤ 2 * a := max_le (mul_nonneg zero_le_two ha.le) hM₀
    refine (mul_le_mul_of_nonneg_right hm hR₀).trans ?_
    dsimp only [R₀]
    rw [← mul_div_assoc, div_le_iff₀ hc₀]
    have hc : 1 ≤ 2 * c := hb.trans (mul_le_mul_of_nonneg_left hbc zero_le_two)
    have ht := mul_le_mul haX haq hq.le hX₀.le
    have ht' := mul_le_mul_of_nonneg_left ht hP.le
    have hc' := mul_le_mul_of_nonneg_right hc (mul_nonneg hP.le (sq_nonneg X))
    nlinarith only [ht', hc']
  have hone : 1 ≤ P * X ^ 2 := by
    have hx := pow_le_pow_left₀ zero_le_one hX 2
    rw [one_pow] at hx
    nlinarith only [mul_le_mul hP₁ hx zero_le_one hP.le]
  have hsum : (q : ℝ) * X₀ + max 0 M₀ * R₀ + 1 ≤ 7 * P * X ^ 2 := by
    linarith only [hfst, hsnd, hone]
  have hscale : B * (7 * P * X ^ 2) = (14 * B) * X ^ (2 + ε) := by
    rw [Real.rpow_add hX₀, Real.rpow_two]
    dsimp only [P]
    ring
  have hB : 0 ≤ B := Nat.cast_nonneg _
  have hExp : 0 ≤ 1 / (k : ℝ) := one_div_nonneg.mpr (Nat.cast_pos.mpr hk).le
  have hX₁ : 0 ≤ X₀ :=
    div_nonneg (mul_nonneg (mul_nonneg hP.le (zero_le_one.trans hT)) ha.le) hb₀.le
  have hbase :=
    mul_nonneg hB
      (add_nonneg (add_nonneg (mul_nonneg hq.le hX₁) (mul_nonneg (le_max_left 0 M₀) hR₀))
        zero_le_one)
  calc
    _ ≤ (B * ((q : ℝ) * X₀ + max 0 M₀ * R₀ + 1)) ^ (1 / (k : ℝ)) := by
      apply Nat.floor_le
      exact Real.rpow_nonneg hbase _
    _ ≤ ((14 * B) * X ^ (2 + ε)) ^ (1 / (k : ℝ)) := by
      rw [← hscale]
      exact Real.rpow_le_rpow hbase (mul_le_mul_of_nonneg_left hsum hB) hExp
    _ = _ := by
      rw [Real.mul_rpow (mul_nonneg (by norm_num only) hB) (Real.rpow_nonneg hX₀.le _), ←
        Real.rpow_mul hX₀.le]
      congr 2
      ring

/-- Bound the full retained product multiplicity times the shift scale.
The shift factor cancels the reciprocal shift width before the small
power from the divisor bound is applied. -/
theorem dyadic_retained_multiplicity_le {q k : ℕ} [NeZero q] {a b c T ε M₀ : ℝ} (hk : 0 < k)
    (ha : 0 < a) (hb : 1 ≤ 2 * b) (hbc : b ≤ c) (hT : 1 ≤ T) (hε : 0 ≤ ε) (hM₀ : M₀ ≤ 2 * a)
    (haX : a ≤ (q : ℝ) * T) (hcX : c ≤ (q : ℝ) * T) :
    let X := (q : ℝ) * T
    let P := 2 * X ^ ε
    let X₀ := P * T * a / b
    let R₀ := P * (q : ℝ) / c
    let B := (NumberTheory.Heilbronn.divisorPowerBoundConstant k : ℝ)
    let Nτ := ⌊(B * ((q : ℝ) * X₀ + max 0 M₀ * R₀ + 1)) ^ (1 / (k : ℝ))⌋₊
    let N := (⌊2 * ((M₀ * R₀) / (q : ℝ)) + 1⌋₊ * (2 * Nτ) : ℕ)
    (N : ℝ) * c ≤ 20 * (14 * B) ^ (1 / (k : ℝ)) * X ^ (1 + ε + (2 + ε) / (k : ℝ)) := by
  intro X P X₀ R₀ B Nτ N
  have hq : 0 < (q : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q))
  have hq₁ : 1 ≤ (q : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hX : 1 ≤ X := by
    dsimp only [X]; nlinarith only [mul_le_mul hq₁ hT zero_le_one hq.le]
  have hX₀ := zero_lt_one.trans_le hX
  have hc₀ : 0 < c := by linarith only [hb, hbc]
  have hPpow := Real.one_le_rpow hX hε
  have hP : 1 ≤ P := by
    dsimp only [P]; linarith only [hPpow]
  have hR : 0 ≤ R₀ := div_nonneg (mul_nonneg (zero_le_one.trans hP) hq.le) hc₀.le
  have hτ : (Nτ : ℝ) ≤ (14 * B) ^ (1 / (k : ℝ)) * X ^ ((2 + ε) / (k : ℝ)) :=
    dyadic_retained_divisor_count_le hk ha hb hbc hT hε hM₀ haX
  let Nmax : ℕ := ⌊2 * ((2 * a * R₀) / (q : ℝ)) + 1⌋₊ * (2 * Nτ)
  have hSlope := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hM₀ hR) hq.le
  have hN : N ≤ Nmax :=
    Nat.mul_le_mul_right _
      (Nat.floor_mono (add_le_add_left (mul_le_mul_of_nonneg_left hSlope zero_le_two) 1))
  calc
    _ ≤ (Nmax : ℝ) * c := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hN) hc₀.le
    _ ≤ 10 * (Nτ : ℝ) * P * X := dyadic_product_multiplicity_le Nτ ha hc₀ haX hcX hR hP le_rfl
    _ ≤ 10 * ((14 * B) ^ (1 / (k : ℝ)) * X ^ ((2 + ε) / (k : ℝ))) * P * X := by gcongr
    _ = _ := by
      rw [Real.rpow_add hX₀, Real.rpow_add hX₀, Real.rpow_one]
      dsimp only [P]
      ring

/-- Cancel the angular-frequency scale in the high-frequency residual
against the normalization of the Fourier decay constant. -/
theorem poisson_high_normalization (r : ℕ) {a P T M K : ℝ} (hT : 0 < T) :
    (M / (2 * Real.pi * P * T * a)) ^ (2 * r) * (((2 * Real.pi * T) ^ r) * K) ^ 2 =
      (M / (P * a)) ^ (2 * r) * K ^ 2 := by
  have he : (M / (2 * Real.pi * P * T * a)) * (2 * Real.pi * T) = M / (P * a) := by
    rw [show 2 * Real.pi * P * T * a = (P * a) * (2 * Real.pi * T) by ring, div_mul_eq_div_div]
    exact div_mul_cancel₀ _ (mul_pos (mul_pos zero_lt_two Real.pi_pos) hT).ne'
  rw [← he]
  simp only [mul_comm 2 r, pow_mul, mul_pow]
  ring

/-- For nonnegative Schwartz inputs bounded by a common supremum, the total
square integral is at most that supremum times the total mass. -/
theorem schwartz_family_energy_le_mass (V : Finset ℤ) (F : ℤ → SchwartzMap ℝ ℂ) (f : ℤ → ℝ → ℝ)
    (hF : ∀ b, (F b : ℝ → ℂ) = fun x ↦ (f b x : ℂ)) (hf : ∀ b x, 0 ≤ f b x) {S : ℝ}
    (hS : ∀ b ∈ V, ∀ x, ‖F b x‖ ≤ S) :
    (∑ b ∈ V, ∫ x : ℝ, ‖F b x‖ ^ 2) ≤ S * ∑ b ∈ V, ∫ x : ℝ, f b x := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun b hb ↦ ?_
  rw [← MeasureTheory.integral_const_mul]
  refine
    MeasureTheory.integral_mono
      (((F b).memLp 2 two_ne_zero).integrable_norm_pow (Nat.succ_ne_zero 1)) ?_ ?_
  · have hi : MeasureTheory.Integrable (fun x ↦ ‖F b x‖) := (F b).integrable.norm
    refine (hi.const_mul S).congr (Filter.Eventually.of_forall fun x ↦ ?_)
    change S * ‖(F b : ℝ → ℂ) x‖ = S * f b x
    rw [hF, Complex.norm_real, Real.norm_of_nonneg (hf b x)]
  · intro x
    have hnorm : ‖F b x‖ = f b x := by rw [hF, Complex.norm_real, Real.norm_of_nonneg (hf b x)]
    change ‖F b x‖ ^ 2 ≤ S * f b x
    rw [hnorm, sq]
    exact mul_le_mul_of_nonneg_right (hnorm ▸ hS b hb x) (hf b x)

/-- For nonnegative real inputs, a supremum bound proportional to their total
mass yields a quadratic energy bound. Apply the family energy estimate and
multiply the supremum bound by the nonnegative mass. -/
private theorem poisson_energy_le_mass_sq (V : Finset ℤ) (F : ℤ → SchwartzMap ℝ ℂ) (f : ℤ → ℝ → ℝ)
    (hF : ∀ b, (F b : ℝ → ℂ) = fun x ↦ (f b x : ℂ)) (hf : ∀ b x, 0 ≤ f b x) {S K : ℝ}
    (hS : ∀ b ∈ V, ∀ x, ‖F b x‖ ≤ S) (hm : 0 ≤ ∑ b ∈ V, ∫ x : ℝ, f b x)
    (h : S ≤ K * ∑ b ∈ V, ∫ x : ℝ, f b x) :
    (∑ b ∈ V, ∫ x : ℝ, ‖F b x‖ ^ 2) ≤ K * (∑ b ∈ V, ∫ x : ℝ, f b x) ^ 2 := by
  refine (schwartz_family_energy_le_mass V F f hF hf hS).trans ?_
  rw [pow_two, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right h hm

/-- Choose a positive enlargement exponent and a positive divisor order so
the combined retained-window loss fits within any prescribed power. -/
theorem exists_poisson_loss_parameters {η : ℝ} (hη : 0 < η) :
    ∃ (ε : ℝ) (k : ℕ), 0 < ε ∧ 0 < k ∧ 3 * ε + (5 + ε) / (k : ℝ) ≤ η := by
  let ε := η / 6
  have hε : 0 < ε := by exact div_pos hη (by norm_num only)
  have hgap : 0 < η - 3 * ε := by
    dsimp only [ε]; linarith only [hη]
  obtain ⟨k, hk⟩ := exists_nat_ge (max 1 ((5 + ε) / (η - 3 * ε)))
  have hk₁ : (1 : ℝ) ≤ k := (le_max_left _ _).trans hk
  have hk₀ : 0 < k := by exact_mod_cast zero_lt_one.trans_le hk₁
  refine ⟨ε, k, hε, hk₀, ?_⟩
  have h := (div_le_iff₀ hgap).mp ((le_max_right _ _).trans hk)
  have h' : (5 + ε) / (k : ℝ) ≤ η - 3 * ε :=
    (div_le_iff₀ (Nat.cast_pos.mpr hk₀)).mpr (by simpa only [mul_comm (η - 3 * ε)] using h)
  linarith only [h']

/-- Bound the enlargement and divisor factors in the main and zero terms by
the same prescribed power of the common base. Here n is the retained
divisor bound and τ the divisor count of the modulus. -/
theorem poisson_common_power_le {X ε η B τ n : ℝ} {k : ℕ} (hX : 1 ≤ X) (hε : 0 ≤ ε) (hk : 0 < k)
    (hτ : 0 ≤ τ) (hB : 0 ≤ B) (hτB : τ ≤ B * X ^ (1 / (k : ℝ)))
    (hnB : n ≤ B * X ^ ((2 + ε) / (k : ℝ))) (hη : 3 * ε + (5 + ε) / (k : ℝ) ≤ η) :
    let P := 2 * X ^ ε
    n * τ ^ 3 * P ^ 3 ≤ 8 * B ^ 4 * X ^ η ∧ P * τ ^ 2 ≤ 2 * B ^ 2 * X ^ η := by
  intro P
  have hX₀ := zero_lt_one.trans_le hX
  have hk₀ : 0 < (k : ℝ) := Nat.cast_pos.mpr hk
  have hP : 0 ≤ P := by exact mul_nonneg zero_le_two (Real.rpow_nonneg hX₀.le _)
  have hpow (x : ℝ) (m : ℕ) : (X ^ x) ^ m = X ^ (x * (m : ℝ)) := by
    rw [← Real.rpow_natCast (X ^ x) m, Real.rpow_mul hX₀.le]
  have he₀ : ε + 1 / (k : ℝ) * 2 ≤ η := by
    have hgap : 0 ≤ (3 + ε) / (k : ℝ) := div_nonneg (add_nonneg zero_le_three hε) hk₀.le
    have he : (5 + ε) / (k : ℝ) = 1 / (k : ℝ) * 2 + (3 + ε) / (k : ℝ) := by ring
    linarith only [hε, hη, hgap, he]
  constructor
  · calc
      _ ≤ (B * X ^ ((2 + ε) / (k : ℝ))) * (B * X ^ (1 / (k : ℝ))) ^ 3 * P ^ 3 := by gcongr
      _ = 8 * B ^ 4 * X ^ (3 * ε + (5 + ε) / (k : ℝ)) := by
        have he : 3 * ε + (5 + ε) / (k : ℝ) = ((2 + ε) / (k : ℝ) + 1 / (k : ℝ) * 3) + ε * 3 := by
          ring
        rw [he, Real.rpow_add hX₀, Real.rpow_add hX₀]
        dsimp only [P]
        simp only [mul_pow, hpow, Nat.cast_ofNat]
        ring
      _ ≤ _ :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hX hη)
          (mul_nonneg (by norm_num only) (pow_nonneg hB _))
  · calc
      _ ≤ P * (B * X ^ (1 / (k : ℝ))) ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hτ hτB 2) hP
      _ = 2 * B ^ 2 * X ^ (ε + 1 / (k : ℝ) * 2) := by
        rw [Real.rpow_add hX₀]
        dsimp only [P]
        simp only [mul_pow, hpow, Nat.cast_ofNat]
        ring
      _ ≤ _ :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hX he₀)
          (mul_nonneg zero_le_two (sq_nonneg _))

/-- The zero-frequency term has degree six in the common window cap.
The remaining factors are the enlargement, the squared divisor count,
and the squared total mass. -/
theorem dyadic_zero_mass_coeff_le {B C M a b c P τ mass : ℝ} (hM : 0 ≤ M) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hP : 0 ≤ P) (hC : 0 ≤ C) (hτ : 0 ≤ τ) (hmass : 0 ≤ mass) (hB : 0 ≤ B) (haM : a ≤ 2 * M)
    (hbM : b ≤ M) (hcM : c ≤ M) (hCM : C ≤ 2 * M) (hB₂ : B ≤ 2) :
    8 * a * P * c * (τ * B * (8 * b * C) * mass) ^ 2 ≤ 16384 * P * τ ^ 2 * M ^ 6 * mass ^ 2 := by
  calc
    _ ≤ 8 * (2 * M) * P * M * (τ * 2 * (8 * M * (2 * M)) * mass) ^ 2 := by gcongr
    _ = _ := by ring

/-- Control the high-frequency affine energy by the dyadic window counts
and the normalized Fourier amplitude. -/
private theorem dyadic_affine_tail_le {q : ℕ} [NeZero q] (V D U S : Finset ℤ) (A : Finset (ZMod q))
    (F : ℤ → SchwartzMap ℝ ℂ) (r : ℕ) {a₀ b₀ c₀ P₀ T M₀ C K₀ K₁ Kmass : ℝ} (ha₀ : 0 < a₀)
    (hb₀ : 0 < b₀) (hc₀ : 0 < c₀) (hbc : b₀ ≤ c₀) (hP₀ : 0 < P₀) (hT₁ : 1 ≤ T) (hM₀nn : 0 ≤ M₀)
    (hC : 0 ≤ C) (hM₀ : ∀ j ∈ U, |(j : ℝ)| ≤ M₀) (hDmin : ∀ d ∈ D, b₀ ≤ (d : ℝ))
    (hInvSlope : ∀ j ∈ U, ∀ d ∈ D, |(j : ℝ) / (d : ℝ)|⁻¹ ≤ C / a₀)
    (hUwin : U ⊆ signedSlopeWindow a₀) (hDwin : D ⊆ positiveSlopeWindow b₀)
    (hS : S = Finset.Icc ⌈-(2 * c₀)⌉ ⌊2 * c₀⌋)
    (hFourier₀ :
      ∀ ξ : ℝ, (2 * Real.pi * |ξ|) ^ r * (∑ b ∈ V, ‖FourierTransform.fourier (F b : ℝ → ℂ) ξ‖) ≤ K₀)
    (hFourier₁ :
      ∀ ξ : ℝ,
        |T⁻¹ * ξ| *
            ((2 * Real.pi * |ξ|) ^ r * (∑ b ∈ V, ‖FourierTransform.fourier (F b : ℝ → ℂ) ξ‖)) ≤
          K₁)
    (hKmass : K₀ + K₁ ≤ (2 * Real.pi * T) ^ r * Kmass) :
    let ψ₁ := scaledSchwartzCutoff poissonUnitCutoff (mul_pos zero_lt_two hc₀).ne'
    let P := V ×ˢ D
    let B₂ :=
      (A.card : ℝ) * ((V.card : ℝ) * (48 * a₀ * b₀ * c₀)) ^ 2 * (q : ℝ) ^ 2 *
        (M₀ / (P₀ * a₀)) ^ (2 * r) *
        (C / a₀) *
        (Kmass ^ 2 * (Real.pi * T))
    (P₀ ^ r)⁻¹ ^ 2 *
        (((2 * Real.pi * (T * a₀ / b₀)) ^ r)⁻¹ ^ 2 *
          ∑ a ∈ A,
            (U.card : ℝ) * (P.card : ℝ) * (S.card : ℝ) *
              ∑ j ∈ U,
                ∑ b ∈ P,
                  ∑ n ∈ S,
                    (‖(↑(Int.gcd (q : ℤ) (n + ((a.val : ℤ) * j + b.1 * b.2))) : ℂ) * ψ₁ n‖ *
                          |(j : ℝ) / (b.2 : ℝ)| ^ r) ^
                        2 *
                      |(j : ℝ) / (b.2 : ℝ)|⁻¹ *
                      ∫ x : ℝ, ‖iteratedDeriv r (F b.1) x‖ ^ 2) ≤
      B₂ := by
  subst S
  intro ψ₁ P B₂
  let S := Finset.Icc ⌈-(2 * c₀)⌉ ⌊2 * c₀⌋
  have hq : 0 < (q : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q))
  let upper : ℝ :=
    (P₀ ^ r)⁻¹ ^ 2 *
      (((2 * Real.pi * (T * a₀ / b₀)) ^ r)⁻¹ ^ 2 *
        ∑ _ ∈ A,
          ((U.card : ℝ) * (P.card : ℝ) * (S.card : ℝ)) *
            ∑ _ ∈ U,
              ∑ _ ∈ P,
                ∑ _ ∈ S, ((q : ℝ) * (M₀ / b₀) ^ r) ^ 2 * (C / a₀) * ((K₀ + K₁) ^ 2 * (Real.pi * T)))
  refine le_trans (b := upper) ?_ ?_
  · dsimp only [upper, P]
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)) (sq_nonneg _)
    refine
      Finset.sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left ?_ (dyadic_three_counts_nonneg _ _ _)
    refine Finset.sum_le_sum fun j hj ↦ Finset.sum_le_sum fun b hb ↦ ?_
    refine Finset.sum_le_sum fun n _ ↦ ?_
    obtain ⟨hbV, hbD⟩ := Finset.mem_product.mp hb
    have hdpos := hb₀.trans_le (hDmin b.2 hbD)
    have hSlope : |(j : ℝ) / (b.2 : ℝ)| ≤ M₀ / b₀ := by
      rw [abs_div, abs_of_pos hdpos]
      exact
        (div_le_div_of_nonneg_right (hM₀ j hj) hdpos.le).trans
          (div_le_div_of_nonneg_left hM₀nn hb₀ (hDmin b.2 hbD))
    have hInv := hInvSlope j hj b.2 hbD
    have hCutoff : ‖ψ₁ n‖ ≤ 1 := by
      rw [show ψ₁ = _ from rfl, scaledSchwartzCutoff_apply]
      have hspec := poissonUnitCutoff_spec ((n : ℝ) / (2 * c₀))
      rw [← hspec.1, Complex.norm_real, Real.norm_of_nonneg hspec.2.1]
      exact hspec.2.2.1
    have hCoeff : ‖(↑(Int.gcd (q : ℤ) (n + ((a.val : ℤ) * j + b.1 * b.2))) : ℂ) * ψ₁ n‖ ≤ q := by
      rw [norm_mul, Complex.norm_natCast]
      refine (mul_le_mul_of_nonneg_left hCutoff (Nat.cast_nonneg _)).trans ?_
      rw [mul_one]
      exact
        Nat.cast_le.mpr
          (Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne q))
            (Int.natCast_dvd_natCast.mp (Int.gcd_dvd_left _ _)))
    refine
      mul_le_mul ?_ ?_ (MeasureTheory.integral_nonneg fun _ ↦ sq_nonneg _)
        (mul_nonneg (sq_nonneg _) (div_nonneg hC ha₀.le))
    · refine mul_le_mul ?_ hInv (inv_nonneg.mpr (abs_nonneg _)) (sq_nonneg _)
      refine pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) (pow_nonneg (abs_nonneg _) _)) ?_ 2
      exact
        mul_le_mul hCoeff (pow_le_pow_left₀ (abs_nonneg _) hSlope r) (pow_nonneg (abs_nonneg _) _)
          hq.le
    simpa only [div_inv_eq_mul] using
      schwartz_deriv_energy_le_cauchy (F b.1) r (inv_pos.mpr (zero_lt_one.trans_le hT₁))
        (fun ξ ↦ by
          have hterm :=
            Finset.single_le_sum (f := fun j ↦ ‖FourierTransform.fourier (F j : ℝ → ℂ) ξ‖)
              (fun j _ ↦ norm_nonneg _) hbV
          have hw :=
            mul_le_mul_of_nonneg_left hterm
              (pow_nonneg (mul_nonneg (mul_nonneg zero_le_two Real.pi_pos.le) (abs_nonneg ξ)) r)
          exact
            fourier_adjacent_powers_le (hw.trans (hFourier₀ ξ))
              ((mul_le_mul_of_nonneg_left hw (abs_nonneg _)).trans (hFourier₁ ξ)))
  · have hRatio :
      (P₀ ^ r)⁻¹ * ((2 * Real.pi * (T * a₀ / b₀)) ^ r)⁻¹ * (M₀ / b₀) ^ r =
        (M₀ / (2 * Real.pi * P₀ * T * a₀)) ^ r := by
      simp only [← inv_pow, ← mul_pow]
      congr 1
      rw [← mul_div_assoc (2 * Real.pi), inv_div]
      conv_rhs => rw [← mul_one (_ / _), ← mul_inv_cancel₀ hb₀.ne']
      simp only [div_eq_mul_inv, mul_inv]
      ring
    have hRatioSq :
      (P₀ ^ r)⁻¹ ^ 2 * (((2 * Real.pi * (T * a₀ / b₀)) ^ r)⁻¹ ^ 2 * ((q : ℝ) * (M₀ / b₀) ^ r) ^ 2) =
        (q : ℝ) ^ 2 * (M₀ / (2 * Real.pi * P₀ * T * a₀)) ^ (2 * r) := by
      rw [mul_comm 2 r, pow_mul, ← hRatio]
      ring
    let scale :=
      (q : ℝ) ^ 2 * (M₀ / (2 * Real.pi * P₀ * T * a₀)) ^ (2 * r) * (C / a₀) *
        ((K₀ + K₁) ^ 2 * (Real.pi * T))
    have hUpper :
      upper = (A.card : ℝ) * ((U.card : ℝ) * (P.card : ℝ) * (S.card : ℝ)) ^ 2 * scale := by
      dsimp only [upper, scale]
      simp only [Finset.sum_const, nsmul_eq_mul]
      linear_combination
        ((A.card : ℝ) * ((U.card : ℝ) * (P.card : ℝ) * (S.card : ℝ)) ^ 2 * (C / a₀) *
            ((K₀ + K₁) ^ 2 * (Real.pi * T))) *
          hRatioSq
    have hCard :
      ((U.card : ℝ) * (P.card : ℝ) * (S.card : ℝ)) ^ 2 ≤
        ((V.card : ℝ) * (48 * a₀ * b₀ * c₀)) ^ 2 := by
      refine le_trans ?_ (dyadic_high_card_loss_le V ha₀ hb₀ hbc)
      apply pow_le_pow_left₀ (dyadic_three_counts_nonneg _ _ _) _ 2
      refine
        mul_le_mul_of_nonneg_right (mul_le_mul ?_ ?_ (Nat.cast_nonneg _) (Nat.cast_nonneg _))
          (Nat.cast_nonneg _)
      · exact Nat.cast_le.mpr (Finset.card_le_card hUwin)
      · exact
          Nat.cast_le.mpr (Finset.card_le_card (Finset.product_subset_product (fun _ h ↦ h) hDwin))
    rw [hUpper]
    have hT₀ := zero_le_one.trans hT₁
    have hπT := mul_nonneg Real.pi_pos.le hT₀
    have hr₀ : 0 ≤ (M₀ / (2 * Real.pi * P₀ * T * a₀)) ^ (2 * r) :=
      pow_nonneg
        (div_nonneg hM₀nn
          (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two Real.pi_pos.le) hP₀.le) hT₀)
            ha₀.le))
        _
    have hscale : 0 ≤ scale :=
      mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) hr₀) (div_nonneg hC ha₀.le))
        (mul_nonneg (sq_nonneg _) hπT)
    refine
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hCard (Nat.cast_nonneg A.card))
            hscale).trans
        ?_
    have hzero :
      0 ≤ (2 * Real.pi * |(0 : ℝ)|) ^ r * ∑ b ∈ V, ‖FourierTransform.fourier (F b : ℝ → ℂ) 0‖ :=
      mul_nonneg (pow_nonneg (mul_nonneg (mul_nonneg zero_le_two Real.pi_pos.le) (abs_nonneg _)) _)
        (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
    have hKnn : 0 ≤ K₀ + K₁ :=
      add_nonneg (hzero.trans (hFourier₀ 0)) ((mul_nonneg (abs_nonneg _) hzero).trans (hFourier₁ 0))
    have hEnergyScale := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hKnn hKmass 2) hπT
    let coeff :=
      (A.card : ℝ) * ((V.card : ℝ) * (48 * a₀ * b₀ * c₀)) ^ 2 * (q : ℝ) ^ 2 *
        (M₀ / (2 * Real.pi * P₀ * T * a₀)) ^ (2 * r) *
        (C / a₀)
    have hCoeff : 0 ≤ coeff := by
      exact
        mul_nonneg
          (mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)) (sq_nonneg _)) hr₀)
          (div_nonneg hC ha₀.le)
    refine
      (show _ ≤ coeff * (((2 * Real.pi * T) ^ r * Kmass) ^ 2 * (Real.pi * T)) by
            simpa only [scale, coeff, mul_assoc] using
              mul_le_mul_of_nonneg_left hEnergyScale hCoeff).trans_eq
        ?_
    have hTpos := zero_lt_one.trans_le hT₁
    dsimp only [B₂, coeff]
    linear_combination
      ((A.card : ℝ) * ((V.card : ℝ) * (48 * a₀ * b₀ * c₀)) ^ 2 * (q : ℝ) ^ 2 * (C / a₀) *
          (Real.pi * T)) *
        poisson_high_normalization r (a := a₀) (P := P₀) (M := M₀) (K := Kmass) hTpos

/-- Apply the second Poisson budget to one window. The empty slope block
contributes zero, and the nonempty block supplies the lower width bound. -/
private theorem second_window_coeff_le {ε δ X b c q τ I C n N K G w : ℝ} (hε : 0 < ε) (hX : 1 ≤ X)
    (hb : 0 < b) (hbX : b ≤ X) (hc : 0 < c) (hq : 0 ≤ q) (hqX : q ≤ X) (hτ : 0 ≤ τ) (hτX : τ ≤ X)
    (hI : 0 ≤ I) (hI₀ : I ≤ 6) (hC : 0 ≤ C) (hCX : C ≤ 2 * X) (hn : 0 ≤ n) (hnX : n ≤ 2 * X)
    (hN : 0 ≤ N) (hK : 0 ≤ K) (hG : 0 ≤ G) (hw : 0 ≤ w) (hwcap : w ≤ 4 * c)
    (hhalf : n ≠ 0 → 1 ≤ 2 * b) (hrep : n ≠ 0 → N * c ≤ K * X ^ δ) :
    let m := Classical.choose (exists_poisson_second_moment (δ := δ) hε)
    let P := 2 * X ^ ε
    let E := G * ((4 * P * X / b) * (1 + (b / (2 * X)) ^ 2) * ((2 * P) ^ (m + 2))⁻¹)
    3 * N * (τ * w) ^ 2 * I * (2 * (P / c)) * C ^ 2 * n ^ 2 * q * E ≤ 589824 * K * G := by
  intro m P E
  by_cases hzero : n = 0
  · simp only [hzero, zero_pow (Nat.succ_ne_zero 1), mul_zero, zero_mul]
    exact mul_nonneg (mul_nonneg (by norm_num only) hK) hG
  have hBudget :=
    @Classical.choose_spec ℕ _ (exists_poisson_second_moment (δ := δ) hε) X b c q τ I C n N K G 1 hX
      (hhalf hzero) hbX hc hq hqX hτ hτX hI hI₀ hC hCX hn hnX hN hK (hrep hzero) hG
  have hX₀ := zero_le_one.trans hX
  have hP₀ : 0 ≤ P := mul_nonneg zero_le_two (Real.rpow_nonneg hX₀ _)
  have hE : 0 ≤ E := second_window_error_nonneg hP₀ hX₀ hb hG _ _
  have hCut := pow_le_pow_left₀ (mul_nonneg hτ hw) (mul_le_mul_of_nonneg_left hwcap hτ) 2
  calc
    _ ≤ 3 * N * (τ * (4 * c)) ^ 2 * I * (2 * (P / c)) * C ^ 2 * n ^ 2 * q * E := by
      refine
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (sq_nonneg n)) hq) hE
      exact
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hCut (mul_nonneg zero_le_three hN)) hI)
            (mul_nonneg zero_le_two (div_nonneg hP₀ hc.le)))
          (sq_nonneg C)
    _ ≤ _ := by simpa only [one_pow, mul_one] using hBudget

/-- Compare the main coefficient while keeping the window data opaque. -/
private theorem main_window_coeff_mono {q T N N' W I I' R C C' L : ℝ} (hq : 0 < q) (hT : 0 < T)
    (hN : N ≤ N') (hN' : 0 ≤ N') (hW : 0 ≤ W) (hI₀ : 0 ≤ I) (hI : I ≤ I') (hR : 0 ≤ R) (hC₀ : 0 ≤ C)
    (hC : C ≤ C') (hL : 0 ≤ L) :
    3 * N * W * I * R * C ^ 2 * (L / T) ≤
      (3 * (q * N') * (W * (I' * (R * (C' ^ 2 * L))))) / (q * T) := by
  calc
    _ ≤ 3 * N' * W * I' * R * C' ^ 2 * (L / T) := by
      have hI' := hI₀.trans hI
      gcongr
    _ = _ := by
      rw [← mul_div_assoc, div_eq_div_iff hT.ne' (mul_pos hq hT).ne']
      ring

/-- Perform the common normalization at the level of real coefficients,
before substituting the integral and divisor expressions. -/
private theorem normalize_window_moment (q T N A L J E D Z F G W I R C mass : ℝ) (hT : T ≠ 0) :
    3 *
          (q * N * (W * (I * (R * (C * (L * J + D * (q * T * E) * mass ^ 2))))) +
            A * (q * T * (Z + F))) +
        q * T * G =
      q * T *
        ((3 * N * W * I * R * C * (L / T)) * J + (3 * N * W * I * R * C * D * q * E) * mass ^ 2 +
          3 * A * (Z + F) +
          G) := by
  rw [div_eq_mul_inv]
  linear_combination (-3 * q * N * W * I * R * C * L * J) * mul_inv_cancel₀ hT

/-- Compare the three residuals without expanding the common main term. -/
private theorem moment_residuals_mono {J A Q Z Z' F F' G G' : ℝ} (hA : 0 ≤ A) (hQ : 0 ≤ Q)
    (hZ : Z ≤ Z') (hF : F ≤ F') (hG : G ≤ G') :
    3 * (J + A * (Q * (Z + F))) + Q * G ≤ 3 * (J + A * (Q * (Z' + F'))) + Q * G' := by
  have h := mul_le_mul_of_nonneg_left (add_le_add hZ hF) hQ
  exact
    add_le_add
      (mul_le_mul_of_nonneg_left (add_le_add_right (mul_le_mul_of_nonneg_left h hA) J)
        (by norm_num only))
      (mul_le_mul_of_nonneg_left hG hQ)

/-- Cancel the scale of the first cutoff in the zero-frequency term. -/
private theorem zero_window_scale (M P c τ W u mass : ℝ) (hc : c ≠ 0) :
    2 * (M * (P / c)) * (τ * (2 * c * u) * (W * mass)) ^ 2 =
      8 * M * P * c * (τ * u * W * mass) ^ 2 := by
  rw [div_eq_mul_inv P]
  conv_rhs => rw [← mul_one (_ * _), ← mul_inv_cancel₀ hc]
  ring

/-- Compare the total mass coefficient after factoring out the mass. -/
private theorem mass_coeff_mono {A Φ Z F G E mass : ℝ} (hA : A ≤ Φ) (h : 0 ≤ 3 * (Z + F) + G) :
    E * mass ^ 2 + 3 * A * (Z * mass ^ 2 + F * mass ^ 2) + A * (G * mass ^ 2) ≤
      (E + Φ * (3 * (Z + F) + G)) * mass ^ 2 := by
  linear_combination mul_le_mul_of_nonneg_right hA (mul_nonneg h (sq_nonneg mass))

/-- Absorb the first Poisson remainder, with the width lower bound needed
only when the product of the two slope counts is nonzero. -/
private theorem first_window_mass_le {ε δ X c q τ N W D S k K mass P : ℝ} {m : ℕ} (hε : 0 < ε)
    (hX : 1 ≤ X) (hcX : c ≤ X) (hq : 0 ≤ q) (hqX : q ≤ X) (hτ : 0 ≤ τ) (hτX : τ ≤ X) (hN : 0 ≤ N)
    (hNX : N ≤ 8 * X ^ 3) (hW : 0 ≤ W) (hWX : W ≤ 16 * X ^ 2) (hD : 0 ≤ D * S) (hk : 0 ≤ k)
    (hK : 0 ≤ K) (hkX : k ≤ K * X ^ δ) (hmass : 0 ≤ mass) (hc : N ≠ 0 → 1 ≤ 2 * c)
    (hP : P = 2 * X ^ ε) (hm : m = Classical.choose (exists_poisson_first_budget (δ := δ) hε)) :
    (((q ^ 2 / c + c / (2 * P ^ 2)) * τ * D * ((2 * P)⁻¹) ^ m) * S) ^ 2 * N * (W * (k * mass ^ 2)) ≤
      1152 * (D * S) ^ 2 * K * mass ^ 2 := by
  by_cases hzero : N = 0
  · rw [hzero, mul_zero, zero_mul]
    exact first_window_budget_nonneg _ _ hK
  have hBudget :=
    @Classical.choose_spec ℕ _ (exists_poisson_first_budget (δ := δ) hε) X c q τ N W (D * S) k K
      mass hX (hc hzero) hcX hq hqX hτ hτX hN hNX hW hWX hD hk hK hkX hmass
  rw [← hm] at hBudget
  rw [hP]
  have hAssoc (a b c d : ℝ) : a * b * c * d = a * (b * d) * c := by ring
  rw [hAssoc _ D _ S]
  exact hBudget

/-- Bound the divisor count by the same real-base power as the retained
divisor count, with the common enlarged divisor constant. -/
private theorem modulus_divisors_common_le {q k : ℕ} (hq : 0 < q) (hk : 0 < k) {X : ℝ}
    (hqX : (q : ℝ) ≤ X) :
    let B := (NumberTheory.Heilbronn.divisorPowerBoundConstant k : ℝ)
    (q.divisors.card : ℝ) ≤ (14 * B) ^ (1 / (k : ℝ)) * X ^ (1 / (k : ℝ)) := by
  intro B
  have hB : 0 ≤ B := Nat.cast_nonneg _
  have hX : 0 ≤ X := (Nat.cast_nonneg q).trans hqX
  have hexp : 0 ≤ 1 / (k : ℝ) := one_div_nonneg.mpr (Nat.cast_pos.mpr hk).le
  calc
    _ ≤ (B * (q : ℝ)) ^ (1 / (k : ℝ)) := divisors_card_le_at_cutoff hq le_rfl hk
    _ ≤ ((14 * B) * X) ^ (1 / (k : ℝ)) := by
      apply Real.rpow_le_rpow (mul_nonneg hB (Nat.cast_nonneg q)) _ hexp
      exact
        mul_le_mul (by linarith only [hB]) hqX (Nat.cast_nonneg q)
          (mul_nonneg (by norm_num only) hB)
    _ = _ := Real.mul_rpow (mul_nonneg (by norm_num only) hB) hX

/-- Combine the mass remainders using the common power factor. A nonempty
positive slope window ensures that the sixth power of the cap is at least
one sixty-fourth. -/
private theorem poisson_mass_common_le {Φ M Y Z Zc F G E : ℝ} (hΦ : 1 ≤ Φ) (hM : 1 ≤ 2 * M)
    (hY : 1 ≤ Y) (hZ : Z ≤ Zc * M ^ 6 * Y) (hF : 0 ≤ F) (hG : 0 ≤ G) (hE : 0 ≤ E) :
    E + Φ * (3 * (Z + F) + G) ≤ (3 * Zc + 64 * (E + 3 * F + G)) * Φ * M ^ 6 * Y := by
  have hM₀ : 0 ≤ M := by linarith only [hM]
  have hM₆ : (1 : ℝ) ≤ 64 * M ^ 6 := by
    have hp := pow_le_pow_left₀ (a := (1 : ℝ)) zero_le_one hM 6
    norm_num only [one_pow, mul_pow, OfNat.ofNat] at hp
    exact hp
  have hScale : 1 ≤ 64 * M ^ 6 * Y := hM₆.trans (le_mul_of_one_le_right (zero_le_one.trans hM₆) hY)
  have hΦ₀ := zero_le_one.trans hΦ
  have hRem : E + 3 * F + G ≤ (E + 3 * F + G) * (64 * M ^ 6 * Y) :=
    le_mul_of_one_le_right (add_nonneg (add_nonneg hE (mul_nonneg zero_le_three hF)) hG) hScale
  have h := mul_le_mul_of_nonneg_left hRem hΦ₀
  have hEΦ := mul_le_mul_of_nonneg_right hΦ hE
  have hZΦ := mul_le_mul_of_nonneg_left hZ (mul_nonneg zero_le_three hΦ₀)
  nlinarith only [h, hEΦ, hZΦ]

/-- Give both dyadic moment coefficients the same power loss at a nonempty
positive slope window. The three residual coefficients are independent of
the base, and are absorbed into the mass term using the lower window scale. -/
theorem dyadic_moment_loss_le {q k : ℕ} [NeZero q] {a b c T ε η M₀ M F G E : ℝ} (hk : 0 < k)
    (ha : 0 < a) (hb : 1 ≤ 2 * b) (hbc : b ≤ c) (hT : 1 ≤ T) (hε : 0 ≤ ε)
    (hη : 3 * ε + (5 + ε) / (k : ℝ) ≤ η) (hM₀ : M₀ ≤ 2 * a) (haX : a ≤ (q : ℝ) * T) (hbM : b ≤ M)
    (hF : 0 ≤ F) (hG : 0 ≤ G) (hE : 0 ≤ E) :
    let X := (q : ℝ) * T
    let P := 2 * X ^ ε
    let X₀ := P * T * a / b
    let R₀ := P * (q : ℝ) / c
    let B := (NumberTheory.Heilbronn.divisorPowerBoundConstant k : ℝ)
    let K := (14 * B) ^ (1 / (k : ℝ))
    let Nτ := ⌊(B * ((q : ℝ) * X₀ + max 0 M₀ * R₀ + 1)) ^ (1 / (k : ℝ))⌋₊
    let Φ := (q.totient : ℝ)
    let τ := (q.divisors.card : ℝ)
    let Z := 16384 * P * τ ^ 2 * M ^ 6
    (184320 * (Nτ : ℝ) * τ ^ 3 * P ^ 3 * Φ * M ^ 2 ≤ (1474560 * K ^ 4) * Φ * M ^ 2 * X ^ η) ∧
      (E + Φ * (3 * (Z + F) + G) ≤ (98304 * K ^ 2 + 64 * (E + 3 * F + G)) * Φ * M ^ 6 * X ^ η) := by
  intro X P X₀ R₀ B K Nτ Φ τ Z
  have hq : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  have hq₁ : 1 ≤ (q : ℝ) := by exact_mod_cast hq
  have hqX : (q : ℝ) ≤ X := le_mul_of_one_le_right (Nat.cast_nonneg _) hT
  have hX := hq₁.trans hqX
  have hΦ : 1 ≤ Φ := by
    dsimp only [Φ]
    exact_mod_cast (Nat.succ_le_of_lt (Nat.totient_pos.mpr hq) : 1 ≤ q.totient)
  have hK : 0 ≤ K := by exact Real.rpow_nonneg (mul_nonneg (by norm_num only) (Nat.cast_nonneg _)) _
  have hτ := modulus_divisors_common_le hq hk hqX
  have hN := dyadic_retained_divisor_count_le (q := q) hk ha hb hbc hT hε hM₀ haX
  obtain ⟨hmain, hzero⟩ :=
    poisson_common_power_le hX hε hk (Nat.cast_nonneg q.divisors.card) hK hτ hN hη
  have hη₀ : 0 ≤ η :=
    (add_nonneg (mul_nonneg zero_le_three hε)
          (div_nonneg (add_nonneg (by norm_num only) hε) (Nat.cast_nonneg _))).trans
      hη
  have hY := Real.one_le_rpow hX hη₀
  have hM := hb.trans (mul_le_mul_of_nonneg_left hbM zero_le_two)
  constructor
  · linear_combination (184320 * Φ * M ^ 2) * hmain
  · have hZ : Z ≤ (32768 * K ^ 2) * M ^ 6 * X ^ η := by
      dsimp only [Z]
      linear_combination (16384 * M ^ 6) * hzero
    exact (poisson_mass_common_le hΦ hM hY hZ hF hG hE).trans_eq (by ring)

end PseudoPrime.AnalyticNumberTheory.LogFreeDensity
