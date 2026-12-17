/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortSignedMass

/-! # Reflection and even counts for signed zero comparisons -/

public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- For a self-dual primitive nonprincipal character, reflection about one half
preserves zero multiplicities. The conductor power and root number are units,
and the affine change of variable has nonzero derivative. -/
theorem reflected_order {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} (hp : χ.IsPrimitive)
    (hne : χ ≠ 1) (hi : χ⁻¹ = χ) (z : ℂ) :
    analyticOrderNatAt χ.completedLFunction (1 - z) =
      analyticOrderNatAt χ.completedLFunction z := by
  let g (s : ℂ) := 1 - s
  let a (s : ℂ) := (q : ℂ) ^ (s - 1 / 2) * χ.rootNumber
  have hq : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  have ha : AnalyticAt ℂ a z := by
    unfold a
    have hsl : (q : ℂ) ∈ Complex.slitPlane := by
      rw [← Complex.ofReal_natCast, Complex.ofReal_mem_slitPlane]
      exact Nat.cast_pos.mpr (NeZero.pos q)
    fun_prop (disch := exact hsl)
  have hu : a z ≠ 0 :=
    mul_ne_zero (Complex.cpow_ne_zero_iff.mpr (Or.inl hq))
      (AnalyticNumberTheory.DirichletL.rootNumber_ne_zero_of_primitive hp)
  have he : χ.completedLFunction ∘ g = a * χ.completedLFunction := by
    funext s
    exact
      (hp.completedLFunction_one_sub s).trans
        (by
          rw [hi]; rfl)
  have hg : AnalyticAt ℂ g z := analyticAt_const.sub analyticAt_id
  have hd : deriv g z ≠ 0 := by
    rw [show deriv g z = -1 from ((hasDerivAt_id' z).const_sub 1).deriv]
    exact neg_ne_zero.mpr one_ne_zero
  unfold analyticOrderNatAt
  change (analyticOrderAt χ.completedLFunction (g z)).toNat = _
  rw [← analyticOrderAt_comp_of_deriv_ne_zero hg hd, he,
    analyticOrderAt_mul ha ((χ.differentiable_completedLFunction hne).analyticAt z),
    analyticOrderAt_eq_zero.mpr (Or.inr hu), zero_add]

/-- Under individual RH the real Fourier values at the completed zeros
are absolutely summable with their multiplicities. Compare the transform
with the inverse-square mass at the real point one. -/
theorem summable_zero_fourier {q : ℕ} [NeZero q] (hq : 2 ≤ q) {χ : DirichletCharacter ℂ q}
    (hRH : AnalyticNumberTheory.GRH.DirichletRiemannHypothesis χ) (hp : χ.IsPrimitive) (hne : χ ≠ 1)
    {f : ℝ → ℝ} {K : ℝ} (hf : ∀ t, ‖splineAngularFourier f t‖ ≤ K / (1 / 4 + t ^ 2)) :
    Summable
      (fun ρ : AnalyticNumberTheory.DirichletL.CompletedZero χ ↦
        (analyticOrderNatAt χ.completedLFunction (ρ : ℂ) : ℝ) *
          (splineAngularFourier f (ρ : ℂ).im).re) := by
  have hinv := inv_ne_one.mpr hne
  let Z := AnalyticNumberTheory.DirichletL.CompletedZero χ
  let γ (ρ : Z) := (ρ : ℂ).im
  let w (ρ : Z) : ℝ := analyticOrderNatAt χ.completedLFunction (ρ : ℂ)
  have hr (ρ : Z) : (ρ : ℂ).re = 1 / 2 :=
    AnalyticNumberTheory.DirichletL.completed_zero_re_eq_half_of_RH hRH hp hinv ρ.property
  have hs : Summable (fun ρ : Z ↦ w ρ / (1 / 4 + (γ ρ) ^ 2)) := by
    refine
      (AnalyticNumberTheory.DirichletL.summable_zero_invSquare_RH hq hRH hp hne hinv
            (show (1 : ℝ) ≤ 1 from le_rfl)).congr
        ?_
    intro ρ
    have hh : ‖(ρ : ℂ) - ((1 : ℝ) : ℂ)‖ ^ 2 = 1 / 4 + (γ ρ) ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re, Complex.sub_im, hr]
      simp only [Complex.ofReal_re, Complex.ofReal_im, sub_zero, γ]
      ring
    rw [hh]
  apply Summable.of_norm_bounded (hs.mul_left K)
  intro ρ
  change ‖w ρ * (splineAngularFourier f (γ ρ)).re‖ ≤ K * (w ρ / (1 / 4 + γ ρ ^ 2))
  have hw : 0 ≤ w ρ := Nat.cast_nonneg _
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hw, mul_div_assoc', mul_comm K, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans (hf _)) hw

/-- An integer count split between the two orientations of an orbit gives
an even total. The upper test dominates each nonnegative half, and closedness
of the integers keeps the sum integral under passage to the limit. -/
private theorem even_bracket {ι : Type} (e : ι ≃ ι) {a b : ι → ℝ} (ha : Summable a)
    (hb : Summable b) (k : ι → ℕ)
    (h : ∀ i, -a i ≤ (k i : ℝ) + k (e i) ∧ (k i : ℝ) + k (e i) ≤ b i) :
    ∃ j : ℤ, -(∑' i, a i) ≤ 2 * j ∧ 2 * (j : ℝ) ≤ ∑' i, b i := by
  classical
  have hs : Summable (fun i ↦ (k i : ℝ)) :=
    Summable.of_nonneg_of_le (fun i ↦ Nat.cast_nonneg _)
      (fun i ↦ (le_add_of_nonneg_right (Nat.cast_nonneg _)).trans (h i).2) hb
  have hr : (∑' i, (k i : ℝ)) ∈ Set.range ((↑) : ℤ → ℝ) := by
    apply Real.isClosed_range_intCast.mem_of_tendsto hs.hasSum
    exact
      Filter.Eventually.of_forall fun s ↦
        ⟨∑ i ∈ s, (k i : ℤ), by simp only [Int.cast_sum, Int.cast_natCast]⟩
  obtain ⟨j, hj⟩ := hr
  have ht : Summable (fun i ↦ (k (e i) : ℝ)) := e.summable_iff.mpr hs
  refine ⟨j, ?_⟩
  rw [hj, two_mul]
  have he := e.tsum_eq (fun i ↦ (k i : ℝ))
  have hl := ha.neg.tsum_le_tsum (fun i ↦ (h i).1) (hs.add ht)
  have hu := (hs.add ht).tsum_le_tsum (fun i ↦ (h i).2) hb
  rw [tsum_neg, hs.tsum_add ht, he] at hl
  rw [hs.tsum_add ht, he] at hu
  exact ⟨hl, hu⟩

/-- Two even tests bracket an even integer after summing over the completed
zeros of a primitive self-dual character. At noncentral zeros the pointwise
bracket contains a whole count, and the center carries zero weight. -/
theorem even_zero_bracket {q : ℕ} [NeZero q] (hq : 2 ≤ q) {χ : DirichletCharacter ℂ q}
    (hRH : AnalyticNumberTheory.GRH.DirichletRiemannHypothesis χ) (hp : χ.IsPrimitive) (hne : χ ≠ 1)
    (hi : χ⁻¹ = χ)
    (hz :
      ∀ ρ : AnalyticNumberTheory.DirichletL.CompletedZero χ,
        (ρ : ℂ).im = 0 → analyticOrderNatAt χ.completedLFunction (ρ : ℂ) = 0)
    {f g : ℝ → ℝ} {A B : ℝ} (he : Function.Even f) (hg : Function.Even g)
    (hf : ∀ t, ‖splineAngularFourier f t‖ ≤ A / (1 / 4 + t ^ 2))
    (hb : ∀ t, ‖splineAngularFourier g t‖ ≤ B / (1 / 4 + t ^ 2)) (count : ℝ → ℕ)
    (h :
      ∀ ρ : AnalyticNumberTheory.DirichletL.CompletedZero χ,
        (ρ : ℂ).im ≠ 0 →
          analyticOrderNatAt χ.completedLFunction (ρ : ℂ) ≠ 0 →
          -(splineAngularFourier f (ρ : ℂ).im).re ≤ count |(ρ : ℂ).im| ∧
            (count |(ρ : ℂ).im| : ℝ) ≤ (splineAngularFourier g (ρ : ℂ).im).re) :
    ∃ k : ℤ,
      -(splineDirichletMellinZeros χ f).re ≤ 2 * k ∧
        2 * (k : ℝ) ≤ (splineDirichletMellinZeros χ g).re := by
  let Z := AnalyticNumberTheory.DirichletL.CompletedZero χ
  let r (ρ : Z) : Z :=
    ⟨1 - (ρ : ℂ), by rw [hp.completedLFunction_one_sub, hi, ρ.property, mul_zero]⟩
  have hr : Function.Involutive r := fun ρ ↦ Subtype.ext (sub_sub_cancel 1 (ρ : ℂ))
  let e : Z ≃ Z := ⟨r, r, hr, hr⟩
  rw [spline_dirichlet_zero_fourier hRH hp (inv_ne_one.mpr hne) he,
    spline_dirichlet_zero_fourier hRH hp (inv_ne_one.mpr hne) hg, Complex.ofReal_re,
    Complex.ofReal_re]
  let k (ρ : Z) :=
    if 0 < (ρ : ℂ).im then analyticOrderNatAt χ.completedLFunction (ρ : ℂ) * count |(ρ : ℂ).im|
    else 0
  apply
    even_bracket e (summable_zero_fourier hq hRH hp hne hf) (summable_zero_fourier hq hRH hp hne hb)
      k
  intro ρ
  have him : (e ρ : ℂ).im = -(ρ : ℂ).im := by
    change (1 - (ρ : ℂ)).im = _
    rw [Complex.sub_im, Complex.one_im, zero_sub]
  have hw :
    analyticOrderNatAt χ.completedLFunction (e ρ : ℂ) =
      analyticOrderNatAt χ.completedLFunction (ρ : ℂ) :=
    reflected_order hp hne hi _
  dsimp only [k]
  rw [him, hw, abs_neg]
  by_cases hc : (ρ : ℂ).im = 0
  · simp only [hz ρ hc, Nat.cast_zero, zero_mul, ite_self, zero_add, neg_zero, le_refl, and_self]
  by_cases hm : analyticOrderNatAt χ.completedLFunction (ρ : ℂ) = 0
  · simp only [hm, Nat.cast_zero, zero_mul, ite_self, zero_add, neg_zero, le_refl, and_self]
  have ht := h ρ hc hm
  have hn := Nat.cast_nonneg (α := ℝ) (analyticOrderNatAt χ.completedLFunction (ρ : ℂ))
  have hl := mul_le_mul_of_nonneg_left ht.1 hn
  have hu := mul_le_mul_of_nonneg_left ht.2 hn
  rw [mul_neg] at hl
  rcases lt_or_gt_of_ne hc with ht | ht
  · rw [ite_eq_right (not_lt_of_ge ht.le), ite_eq_left (neg_pos.mpr ht), Nat.cast_zero, zero_add,
      Nat.cast_mul]
    exact ⟨hl, hu⟩
  rw [ite_eq_left ht, ite_eq_right (not_lt_of_ge (neg_nonpos.mpr ht.le)), Nat.cast_zero, add_zero,
    Nat.cast_mul]
  exact ⟨hl, hu⟩

end PseudoPrime.PrimeTestBounds.MillerRabin
