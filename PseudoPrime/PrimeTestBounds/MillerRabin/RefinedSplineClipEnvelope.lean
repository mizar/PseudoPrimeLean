/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedSplineConvolution
import all PseudoPrime.PrimeTestBounds.MillerRabin.SplineEnvelope
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Clipped subcells for the refined spline convolution -/

public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The negative-side envelope on the subcell with local endpoints `x,y`.
Restrict the cubic by its blossom, clip its four controls, and apply the
same normalization as the convolution. -/
noncomputable def refinedSplineClipSubcell (j : ℕ) (x y t : ℝ) : ℝ :=
  let (a, b, c, d) := refinedSplineControls j
  cubicBernstein (splineLowerControl (cubicBlossom a b c d x x x))
      (splineLowerControl (cubicBlossom a b c d x x y))
      (splineLowerControl (cubicBlossom a b c d x y y))
      (splineLowerControl (cubicBlossom a b c d y y y)) t /
    (6 * 10240 * (10 ^ 15) ^ 2)

/-- Every point of a translated subcell satisfies the two linear bounds
required by the clipped prime-power envelope. The proof uses nonnegative
Bernstein weights and the exact convolution formula on the original cell. -/
theorem refined_spline_clip_subcell_le {j : ℕ} (hj : j < 578560) {x y t : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1) (ht : t ∈ Set.Icc (0 : ℝ) 1) (e : ℝ) :
    let s := (1 - t) * x + t * y
    let u := ((j : ℝ) + s) / 10240 - 13 / 2 + e
    let F := ∫ v : ℝ, refinedSplineLinear v * refinedSplineLinear (u - e - v)
    refinedSplineClipSubcell j x y t ≤ min F (-F / 3) := by
  let s := (1 - t) * x + t * y
  let q : ℝ := 6 * 10240 * (10 ^ 15) ^ 2
  have hq : 0 ≤ q := by norm_num only [q]
  have ht' := sub_nonneg.mpr ht.2
  have hs₀ : 0 ≤ s := add_nonneg (mul_nonneg ht' hx.1) (mul_nonneg ht.1 hy.1)
  have hs₁ : s ≤ 1 := by
    have h := add_le_add (mul_le_mul_of_nonneg_left hx.2 ht') (mul_le_mul_of_nonneg_left hy.2 ht.1)
    simpa only [mul_one, sub_add_cancel] using h
  rcases hc : refinedSplineControls j with ⟨a, b, c, d⟩
  have hv := integral_refined_spline_cell hj hs₀ hs₁
  rw [hc] at hv
  dsimp only at hv
  change refinedSplineClipSubcell j x y t ≤ _
  simp only [add_sub_cancel_right, refinedSplineClipSubcell, hc]
  let F : ℝ :=
    ∫ v : ℝ, refinedSplineLinear v * refinedSplineLinear (((j : ℝ) + s) / 10240 - 13 / 2 - v)
  change _ ≤ min F (-F / 3)
  dsimp only [F]
  rw [hv]
  have hb := (cubic_bernstein_refined_lower (a : ℝ) b c d x y t hx hy ht).2
  have h := div_le_div_of_nonneg_right hb hq
  exact
    le_min (h.trans (div_le_div_of_nonneg_right (min_le_left _ _) hq))
      (by
        have hn := h.trans (div_le_div_of_nonneg_right (min_le_right _ _) hq)
        convert hn using 1
        dsimp only [q]
        ring)

/-- At every point of a translated refined subcell, the clipped cubic is
a lower bound for the convolution weighted by an admissible pair trace. -/
theorem refined_spline_clip_subcell_le_trace {j : ℕ} (hj : j < 578560) {x y t T : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1) (ht : t ∈ Set.Icc (0 : ℝ) 1) (e : ℝ)
    (hlo : -1 / 3 ≤ T) (hhi : T ≤ 1) :
    let s := (1 - t) * x + t * y
    let u := ((j : ℝ) + s) / 10240 - 13 / 2 + e
    refinedSplineClipSubcell j x y t ≤
      T * (∫ v : ℝ, refinedSplineLinear v * refinedSplineLinear (u - e - v)) :=
  (refined_spline_clip_subcell_le hj hx hy ht e).trans (spline_knot_envelope_le hlo hhi)

/-- Translate the actual refined self-convolution by `e` in the physical coordinate. -/
noncomputable def refinedSplineTranslatedKernel (e u : ℝ) : ℝ :=
  ∫ v : ℝ, refinedSplineLinear v * refinedSplineLinear (u - e - v)

/-- Clipping commutes with division by a nonnegative normalization factor. -/
private theorem clip_div (a : ℝ) {q : ℝ} (hq : 0 ≤ q) :
    splineLowerControl a / q = splineLowerControl (a / q) := by
  unfold splineLowerControl
  rw [← min_div_div_right hq, show -a / 3 / q = -(a / q) / 3 by ring]

/-- The diagonal of the cubic blossom is the original cubic. -/
private theorem cubic_blossom_diagonal (a b c d t : ℝ) :
    cubicBlossom a b c d t t t = cubicBernstein a b c d t := by
  unfold cubicBlossom cubicBernstein
  ring

/-- The two endpoints of a clipped subcell are the pointwise clip of
the translated kernel at the physical endpoints. The identity is independent
of the other endpoint and of whether the adjoining cell is subdivided. -/
theorem refined_spline_clip_subcell_endpoints {j : ℕ} (hj : j < 578560) {x y : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1) (e : ℝ) :
    refinedSplineClipSubcell j x y 0 =
        splineLowerControl (refinedSplineTranslatedKernel e (((j : ℝ) + x) / 10240 - 13 / 2 + e)) ∧
      refinedSplineClipSubcell j x y 1 =
        splineLowerControl
          (refinedSplineTranslatedKernel e (((j : ℝ) + y) / 10240 - 13 / 2 + e)) := by
  rcases hc : refinedSplineControls j with ⟨a, b, c, d⟩
  have hxF := integral_refined_spline_cell hj hx.1 hx.2
  have hyF := integral_refined_spline_cell hj hy.1 hy.2
  rw [hc] at hxF hyF
  dsimp only at hxF hyF
  simp only [refinedSplineClipSubcell, hc, refinedSplineTranslatedKernel, add_sub_cancel_right, hxF,
    hyF]
  rw [show ∀ A B C D : ℝ, cubicBernstein A B C D 0 = A from fun A B C D ↦ by
      norm_num only [cubicBernstein, zero_pow, sub_zero, one_pow, zero_mul, mul_zero, one_mul,
        add_zero],
    show ∀ A B C D : ℝ, cubicBernstein A B C D 1 = D from fun A B C D ↦ by
      norm_num only [cubicBernstein, zero_pow, sub_self, one_pow, zero_mul, mul_zero, one_mul,
        add_zero, zero_add]]
  simp only [cubic_blossom_diagonal]
  exact ⟨clip_div _ (by norm_num only), clip_div _ (by norm_num only)⟩

/-- A clipped subcell is polynomial in the local parameter, so it is
continuous up to both endpoints. -/
theorem continuous_refined_spline_clip_subcell (j : ℕ) (x y : ℝ) :
    Continuous (refinedSplineClipSubcell j x y) := by
  rcases hc : refinedSplineControls j with ⟨a, b, c, d⟩
  change Continuous (fun t : ℝ ↦ refinedSplineClipSubcell j x y t)
  simp only [refinedSplineClipSubcell, hc, cubicBernstein]
  fun_prop

/-- Two subcells meeting at the same physical coordinate have the same
clipped value there. This includes a finely subdivided cell meeting a
coarse cell. -/
theorem refined_spline_clip_subcell_glue {j k : ℕ} (hj : j < 578560) (hk : k < 578560) {a b c d : ℝ}
    (ha : a ∈ Set.Icc (0 : ℝ) 1) (hb : b ∈ Set.Icc (0 : ℝ) 1) (hc : c ∈ Set.Icc (0 : ℝ) 1)
    (hd : d ∈ Set.Icc (0 : ℝ) 1) (hjoin : (j : ℝ) + b = (k : ℝ) + c) :
    refinedSplineClipSubcell j a b 1 = refinedSplineClipSubcell k c d 0 := by
  rw [(refined_spline_clip_subcell_endpoints hj ha hb 0).2,
    (refined_spline_clip_subcell_endpoints hk hc hd 0).1, hjoin]

/-- Outside the sum of the two translated supports, one factor of the convolution
vanishes at every integration point. -/
theorem refined_spline_translated_kernel_zero {e u : ℝ} (hu : u - e ≤ -13 / 2 ∨ 50 ≤ u - e) :
    refinedSplineTranslatedKernel e u = 0 := by
  unfold refinedSplineTranslatedKernel
  have hz :
    (fun v : ℝ ↦ refinedSplineLinear v * refinedSplineLinear (u - e - v)) = (fun _ ↦ 0) := by
    funext v
    rcases hu with hu | hu
    · rcases le_or_gt v (-13 / 4) with hv | hv
      · rw [refined_spline_linear_zero (Or.inl hv), zero_mul]
      · have hw : u - e - v ≤ -13 / 4 := by linarith only [hu, hv]
        rw [refined_spline_linear_zero (Or.inl hw), mul_zero]
    · rcases le_or_gt 25 v with hv | hv
      · rw [refined_spline_linear_zero (Or.inr hv), zero_mul]
      · have hw : 25 ≤ u - e - v := by linarith only [hu, hv]
        rw [refined_spline_linear_zero (Or.inr hw), mul_zero]
  rw [hz, MeasureTheory.integral_zero]

/-- The outermost clipped values are zero at both support endpoints,
so the first and last polynomials also glue to the zero exterior. -/
theorem refined_spline_clip_support_endpoints {x y : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1)
    (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    refinedSplineClipSubcell 0 0 y 0 = 0 ∧ refinedSplineClipSubcell 578559 x 1 1 = 0 := by
  have hl :=
    (refined_spline_clip_subcell_endpoints (by decide : 0 < 578560)
        (Set.left_mem_Icc.mpr (by norm_num only)) hy 0).1
  have hr :=
    (refined_spline_clip_subcell_endpoints (by decide : 578559 < 578560) hx
        (Set.right_mem_Icc.mpr (by norm_num only)) 0).2
  have hleft : refinedSplineTranslatedKernel 0 (-(13 / 2)) = 0 :=
    refined_spline_translated_kernel_zero (Or.inl (by norm_num only))
  have hright : refinedSplineTranslatedKernel 0 50 = 0 :=
    refined_spline_translated_kernel_zero (Or.inr (by norm_num only))
  norm_num only [Nat.cast_zero, Nat.cast_ofNat, zero_add, zero_div, add_zero] at hl hr
  rw [hleft, splineLowerControl, neg_zero, zero_div, min_self] at hl
  rw [hright, splineLowerControl, neg_zero, zero_div, min_self] at hr
  exact ⟨hl, hr⟩

/-- The translated Appendix A envelope. On the negative side choose the
containing grid cell and divide it into 128 subcells exactly for the cells
in `fine`. On the nonnegative side keep the actual translated kernel. -/
noncomputable def refinedSplineClipKernel (fine : Finset ℕ) (e u : ℝ) : ℝ :=
  if 0 ≤ u then refinedSplineTranslatedKernel e u
  else
    let z := 10240 * (u - e + 13 / 2)
    if z ∈ Set.Ico (0 : ℝ) 578560 then
      let j := ⌊z⌋₊
      let s := z - j
      let n : ℕ := if j ∈ fine then 128 else 1
      let k := ⌊(n : ℝ) * s⌋₊
      refinedSplineClipSubcell j (k / (n : ℝ)) ((k + 1 : ℝ) / n) ((n : ℝ) * s - k)
    else 0

/-- On the nonnegative side the envelope agrees with the actual kernel,
as required for prime powers through the cutoff. -/
theorem refined_spline_clip_kernel_eq {fine : Finset ℕ} {e u : ℝ} (hu : 0 ≤ u) :
    refinedSplineClipKernel fine e u = refinedSplineTranslatedKernel e u := by
  rw [refinedSplineClipKernel, ite_eq_left hu]

/-- On a half-open subcell the floor selectors recover the specified
parent cell and child, including the child's left endpoint. -/
theorem refined_spline_clip_kernel_on_subcell {fine : Finset ℕ} {e s : ℝ} {j k n : ℕ}
    (hj : j < 578560) (hn : n = if j ∈ fine then 128 else 1) (hk : k < n) (hs₀ : (k : ℝ) / n ≤ s)
    (hs₁ : s < ((k : ℝ) + 1) / n) (hu : ((j : ℝ) + s) / 10240 - 13 / 2 + e < 0) :
    refinedSplineClipKernel fine e (((j : ℝ) + s) / 10240 - 13 / 2 + e) =
      refinedSplineClipSubcell j (k / (n : ℝ)) ((k + 1 : ℝ) / n) ((n : ℝ) * s - k) := by
  have hn₀ : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hk)
  have hn₁ : ((k : ℝ) + 1) ≤ n := by exact_mod_cast Nat.succ_le_of_lt hk
  have hs' : 0 ≤ s := (div_nonneg (Nat.cast_nonneg _) hn₀.le).trans hs₀
  have hs'' : s < 1 := hs₁.trans_le ((div_le_iff₀ hn₀).mpr (by simpa only [one_mul] using hn₁))
  have hzs : 0 ≤ (j : ℝ) + s := add_nonneg (Nat.cast_nonneg _) hs'
  have hzj : (j : ℝ) + s < (j : ℝ) + 1 := by linarith only [hs'']
  have hbound : (j : ℝ) + 1 ≤ 578560 := by exact_mod_cast Nat.succ_le_of_lt hj
  have hgrid : (j : ℝ) + s ∈ Set.Ico (0 : ℝ) 578560 := ⟨hzs, hzj.trans_le hbound⟩
  have hjfloor : ⌊(j : ℝ) + s⌋₊ = j := (Nat.floor_eq_iff hzs).mpr ⟨le_add_of_nonneg_right hs', hzj⟩
  have hkfloor : ⌊(n : ℝ) * s⌋₊ = k := by
    apply (Nat.floor_eq_iff (mul_nonneg hn₀.le hs')).mpr
    exact
      ⟨by simpa only [mul_comm] using (div_le_iff₀ hn₀).mp hs₀, by
        simpa only [mul_comm] using (lt_div_iff₀ hn₀).mp hs₁⟩
  have hcoord : 10240 * (((j : ℝ) + s) / 10240 - 13 / 2 + e - e + 13 / 2) = (j : ℝ) + s := by ring
  rw [refinedSplineClipKernel, ite_eq_right hu.not_ge]
  dsimp only
  rw [hcoord, ite_eq_left hgrid]
  rw [hjfloor, ← hn, add_sub_cancel_left, hkfloor]

/-- At a negative left endpoint the actual floor-selected envelope equals
the pointwise clipped kernel, so a subcell ending there can glue to it. -/
theorem refined_spline_clip_kernel_at_left {fine : Finset ℕ} {e : ℝ} {j k n : ℕ} (hj : j < 578560)
    (hn : n = if j ∈ fine then 128 else 1) (hk : k < n)
    (hu : ((j : ℝ) + (k : ℝ) / n) / 10240 - 13 / 2 + e < 0) :
    let u := ((j : ℝ) + (k : ℝ) / n) / 10240 - 13 / 2 + e
    refinedSplineClipKernel fine e u = splineLowerControl (refinedSplineTranslatedKernel e u) := by
  let a := (k : ℝ) / n
  let b := ((k : ℝ) + 1) / n
  have hn₀ : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hk)
  have hnext : ((k : ℝ) + 1) ≤ n := by exact_mod_cast Nat.succ_le_of_lt hk
  have hab : a < b := div_lt_div_of_pos_right (lt_add_one _) hn₀
  have ha : 0 ≤ a := div_nonneg (Nat.cast_nonneg _) hn₀.le
  have hb : b ≤ 1 := (div_le_iff₀ hn₀).mpr (by simpa only [one_mul] using hnext)
  dsimp only
  rw [refined_spline_clip_kernel_on_subcell hj hn hk le_rfl hab hu,
    show (n : ℝ) * ((k : ℝ) / n) - k = 0 by rw [mul_comm, div_mul_cancel₀ _ hn₀.ne', sub_self]]
  exact (refined_spline_clip_subcell_endpoints hj ⟨ha, hab.le.trans hb⟩ ⟨ha.trans hab.le, hb⟩ e).1

/-- On each selected half-open subcell below zero, the assembled envelope
is continuous as a function of the parent cell coordinate. -/
theorem continuousOn_refined_spline_clip_subcell {fine : Finset ℕ} {e : ℝ} {j k n : ℕ}
    (hj : j < 578560) (hn : n = if j ∈ fine then 128 else 1) (hk : k < n) :
    ContinuousOn (fun s : ℝ ↦ refinedSplineClipKernel fine e (((j : ℝ) + s) / 10240 - 13 / 2 + e))
      (Set.Ico ((k : ℝ) / n) (((k : ℝ) + 1) / n) ∩
        {s | ((j : ℝ) + s) / 10240 - 13 / 2 + e < 0}) := by
  have harg : Continuous (fun s : ℝ ↦ (n : ℝ) * s - k) :=
    (continuous_const.mul continuous_id).sub continuous_const
  exact
    ((continuous_refined_spline_clip_subcell j _ _).comp harg).continuousOn.congr
      (fun _ hs ↦ refined_spline_clip_kernel_on_subcell hj hn hk hs.1.1 hs.1.2 hs.2)

/-- A finite chain of continuous restrictions to closed adjacent
intervals gives continuity on the full interval. Repeated cuts are allowed. -/
theorem continuousOn_of_adjacent_intervals {F : ℝ → ℝ} {knots : ℕ → ℝ} (hknots : Monotone knots)
    {n : ℕ} (h : ∀ j < n, ContinuousOn F (Set.Icc (knots j) (knots (j + 1)))) :
    ContinuousOn F (Set.Icc (knots 0) (knots n)) := by
  induction n with
  | zero =>
    rw [Set.Icc_self]; exact continuousOn_singleton F (knots 0)
  | succ n
    ih =>
    rw [← Set.Icc_union_Icc_eq_Icc (hknots (Nat.zero_le n)) (hknots (Nat.le_succ n))]
    exact
      (continuousOn_union_iff_of_isClosed isClosed_Icc isClosed_Icc).mpr
        ⟨ih (fun j hj ↦ h j (hj.trans (Nat.lt_succ_self n))), h n (Nat.lt_succ_self n)⟩

/-- On the negative side the assembled envelope satisfies the pointwise
clip inequality at every real argument, including outside the support. -/
theorem refined_spline_clip_kernel_le {fine : Finset ℕ} {e u : ℝ} (hu : u < 0) :
    refinedSplineClipKernel fine e u ≤
      min (refinedSplineTranslatedKernel e u) (-refinedSplineTranslatedKernel e u / 3) := by
  rw [refinedSplineClipKernel, ite_eq_right hu.not_ge]
  let z : ℝ := 10240 * (u - e + 13 / 2)
  by_cases hz : z ∈ Set.Ico (0 : ℝ) 578560
  · simp only [← show z = 10240 * (u - e + 13 / 2) from rfl, ite_eq_left hz]
    let j := ⌊z⌋₊
    let s := z - j
    let n : ℕ := if j ∈ fine then 128 else 1
    let k := ⌊(n : ℝ) * s⌋₊
    have hj : j < 578560 := (Nat.floor_lt hz.1).mpr hz.2
    have hs₀ : 0 ≤ s := sub_nonneg.mpr (Nat.floor_le hz.1)
    have hs₁ : s < 1 :=
      sub_lt_iff_lt_add.mpr (by simpa only [add_comm] using Nat.lt_floor_add_one z)
    have hn : 0 < n := by by_cases h : j ∈ fine <;> norm_num only [n, h, ite_true, ite_false]
    have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hns : 0 ≤ (n : ℝ) * s := mul_nonneg hn'.le hs₀
    have hk : k < n :=
      (Nat.floor_lt hns).mpr (by simpa only [mul_one] using mul_lt_mul_of_pos_left hs₁ hn')
    let a : ℝ := k / (n : ℝ)
    let b : ℝ := ((k : ℝ) + 1) / n
    let t : ℝ := (n : ℝ) * s - k
    have hb : b ≤ 1 :=
      (div_le_iff₀ hn').mpr
        (by
          simpa only [one_mul, Nat.cast_succ] using
            (Nat.cast_le (α := ℝ)).mpr (Nat.succ_le_of_lt hk))
    have ha : a ≤ b := div_le_div_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hn'.le
    have ht₀ : 0 ≤ t := sub_nonneg.mpr (Nat.floor_le hns)
    have ht₁ : t ≤ 1 :=
      (sub_lt_iff_lt_add.mpr (by simpa only [add_comm] using Nat.lt_floor_add_one ((n : ℝ) * s))).le
    have hsub :=
      refined_spline_clip_subcell_le hj ⟨div_nonneg (Nat.cast_nonneg k) hn'.le, ha.trans hb⟩
        ⟨(div_nonneg (Nat.cast_nonneg k) hn'.le).trans ha, hb⟩ ⟨ht₀, ht₁⟩ e
    have hs : (1 - t) * a + t * b = s := by
      calc
        _ = ((k : ℝ) + t) / n := by
          dsimp only [a, b]; ring
        _ = ((n : ℝ) * s) / n := by
          rw [show (k : ℝ) + t = (n : ℝ) * s by
              dsimp only [t]; ring]
        _ = s := by rw [mul_comm, mul_div_cancel_right₀ _ hn'.ne']
    have hcoord : ((j : ℝ) + s) / 10240 - 13 / 2 + e = u := by
      dsimp only [s, z]
      ring
    dsimp only at hsub
    rw [hs, hcoord] at hsub
    exact hsub
  · have hnot : ¬10240 * (u - e + 13 / 2) ∈ Set.Ico (0 : ℝ) 578560 := hz
    simp only [ite_eq_right hnot]
    have hs : u - e ≤ -13 / 2 ∨ 50 ≤ u - e := by
      by_cases hf : 0 ≤ z
      · exact
          Or.inr
            (by
              have hhigh : (578560 : ℝ) ≤ z := le_of_not_gt (fun h ↦ hz ⟨hf, h⟩)
              dsimp only [z] at hhigh
              linarith only [hhigh])
      · exact
          Or.inl
            (by
              have hlow := le_of_not_ge hf
              dsimp only [z] at hlow
              linarith only [hlow])
    rw [refined_spline_translated_kernel_zero hs, neg_zero, zero_div, min_self]

/-- The assembled envelope vanishes outside the translated convolution
support. The strict inequality at the left endpoint avoids any convention
about selecting the first cell at its zero endpoint. -/
theorem refined_spline_clip_kernel_zero {fine : Finset ℕ} {e u : ℝ}
    (hu : u - e < -13 / 2 ∨ 50 ≤ u - e) : refinedSplineClipKernel fine e u = 0 := by
  by_cases hpos : 0 ≤ u
  · rw [refined_spline_clip_kernel_eq hpos]
    exact refined_spline_translated_kernel_zero (hu.imp le_of_lt id)
  · have hz : ¬10240 * (u - e + 13 / 2) ∈ Set.Ico (0 : ℝ) 578560 := by
      intro h
      rcases hu with hl | hr
      · linarith only [hl, h.1]
      · linarith only [hr, h.2]
    simp only [refinedSplineClipKernel, ite_eq_right hpos, ite_eq_right hz]

/-- At a negative right endpoint the selected envelope equals the
pointwise clipped kernel, including when the selector advances to a new
parent cell or exits the support. -/
theorem refined_spline_clip_kernel_at_right {fine : Finset ℕ} {e : ℝ} {j k n : ℕ} (hj : j < 578560)
    (hn : n = if j ∈ fine then 128 else 1) (hk : k < n)
    (hu : ((j : ℝ) + ((k : ℝ) + 1) / n) / 10240 - 13 / 2 + e < 0) :
    let u := ((j : ℝ) + ((k : ℝ) + 1) / n) / 10240 - 13 / 2 + e
    refinedSplineClipKernel fine e u = splineLowerControl (refinedSplineTranslatedKernel e u) := by
  let a : ℝ := ((k : ℝ) + 1) / n
  let u : ℝ := ((j : ℝ) + a) / 10240 - 13 / 2 + e
  change refinedSplineClipKernel fine e u = splineLowerControl (refinedSplineTranslatedKernel e u)
  rcases lt_or_eq_of_le (Nat.succ_le_of_lt hk) with hnext | hlast
  · simpa only [u, a, Nat.cast_succ] using
      (refined_spline_clip_kernel_at_left hj hn hnext (by simpa only [Nat.cast_succ] using hu))
  · have hn₀ : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hk)
    have ha : a = 1 := by
      unfold a
      rw [← Nat.cast_succ, hlast, div_self hn₀.ne']
    rcases lt_or_eq_of_le (Nat.succ_le_of_lt hj) with hjnext | hjlast
    · let r : ℕ := if j + 1 ∈ fine then 128 else 1
      have hr : 0 < r := by
        by_cases h : j + 1 ∈ fine <;> norm_num only [r, ite_eq_left, ite_eq_right, h]
      have hv : ((↑(j + 1) : ℝ) + (↑(0 : ℕ) : ℝ) / r) / 10240 - 13 / 2 + e = u := by
        simp only [u, ha, Nat.cast_add, Nat.cast_one, Nat.cast_zero, zero_div, add_zero]
      rw [← hv]
      exact refined_spline_clip_kernel_at_left hjnext rfl hr (hv ▸ hu)
    · have hv : 50 ≤ u - e := by
        have hcast : (j : ℝ) + 1 = 578560 := by exact_mod_cast hjlast
        dsimp only [u]
        rw [ha, hcast]
        norm_num only
        linarith only
      rw [refined_spline_clip_kernel_zero (Or.inr hv),
        refined_spline_translated_kernel_zero (Or.inr hv), splineLowerControl, neg_zero, zero_div,
        min_self]

/-- On a closed subcell below zero the floor-selected envelope agrees
with that subcell's polynomial even at its right endpoint. -/
theorem refined_spline_clip_kernel_on_closed {fine : Finset ℕ} {e s : ℝ} {j k n : ℕ}
    (hj : j < 578560) (hn : n = if j ∈ fine then 128 else 1) (hk : k < n) (hs₀ : (k : ℝ) / n ≤ s)
    (hs₁ : s ≤ ((k : ℝ) + 1) / n) (hu : ((j : ℝ) + s) / 10240 - 13 / 2 + e < 0) :
    refinedSplineClipKernel fine e (((j : ℝ) + s) / 10240 - 13 / 2 + e) =
      refinedSplineClipSubcell j (k / (n : ℝ)) ((k + 1 : ℝ) / n) ((n : ℝ) * s - k) := by
  rcases lt_or_eq_of_le hs₁ with hlt | heq
  · exact refined_spline_clip_kernel_on_subcell hj hn hk hs₀ hlt hu
  · subst s
    have hn₀ : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hk)
    have hnext : ((k : ℝ) + 1) ≤ n := by exact_mod_cast Nat.succ_le_of_lt hk
    have ha : 0 ≤ (k : ℝ) / n := div_nonneg (Nat.cast_nonneg _) hn₀.le
    have hab : (k : ℝ) / n ≤ ((k : ℝ) + 1) / n :=
      div_le_div_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hn₀.le
    have hb : ((k : ℝ) + 1) / n ≤ 1 := (div_le_iff₀ hn₀).mpr (by simpa only [one_mul] using hnext)
    rw [refined_spline_clip_kernel_at_right hj hn hk hu,
      show (n : ℝ) * (((k : ℝ) + 1) / n) - k = 1 by
        rw [mul_comm, div_mul_cancel₀ _ hn₀.ne', add_sub_cancel_left]]
    exact (refined_spline_clip_subcell_endpoints hj ⟨ha, hab.trans hb⟩ ⟨ha.trans hab, hb⟩ e).2.symm

/-- The assembled envelope is continuous on every closed subcell
restricted to negative physical arguments. -/
theorem continuousOn_refined_spline_clip_closed {fine : Finset ℕ} {e : ℝ} {j k n : ℕ}
    (hj : j < 578560) (hn : n = if j ∈ fine then 128 else 1) (hk : k < n) :
    ContinuousOn (fun s : ℝ ↦ refinedSplineClipKernel fine e (((j : ℝ) + s) / 10240 - 13 / 2 + e))
      (Set.Icc ((k : ℝ) / n) (((k : ℝ) + 1) / n) ∩
        {s | ((j : ℝ) + s) / 10240 - 13 / 2 + e < 0}) := by
  have harg : Continuous (fun s : ℝ ↦ (n : ℝ) * s - k) :=
    (continuous_const.mul continuous_id).sub continuous_const
  exact
    ((continuous_refined_spline_clip_subcell j _ _).comp harg).continuousOn.congr
      (fun _ hs ↦ refined_spline_clip_kernel_on_closed hj hn hk hs.1.1 hs.1.2 hs.2)

/-- If the parent cell lies strictly below zero, the assembled envelope
is continuous on the entire closed parent cell in its local coordinate. -/
theorem continuousOn_refined_spline_clip_parent {fine : Finset ℕ} {e : ℝ} {j : ℕ} (hj : j < 578560)
    (hneg : ((j : ℝ) + 1) / 10240 - 13 / 2 + e < 0) :
    ContinuousOn (fun s : ℝ ↦ refinedSplineClipKernel fine e (((j : ℝ) + s) / 10240 - 13 / 2 + e))
      (Set.Icc (0 : ℝ) 1) := by
  let n : ℕ := if j ∈ fine then 128 else 1
  have hn : 0 < n := by by_cases hf : j ∈ fine <;> norm_num only [n, hf, ite_true, ite_false]
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hmono : Monotone (fun k : ℕ ↦ (k : ℝ) / n) := fun k l h ↦
    div_le_div_of_nonneg_right (Nat.cast_le.mpr h) hn'.le
  have hc :=
    continuousOn_of_adjacent_intervals (n := n) hmono (F := fun s : ℝ ↦
      refinedSplineClipKernel fine e (((j : ℝ) + s) / 10240 - 13 / 2 + e))
      (fun k hk ↦ by
        have hkn : ((k : ℝ) + 1) ≤ n := by exact_mod_cast Nat.succ_le_of_lt hk
        have hright : ((k : ℝ) + 1) / n ≤ 1 :=
          (div_le_iff₀ hn').mpr (by simpa only [one_mul] using hkn)
        apply (continuousOn_refined_spline_clip_closed (fine := fine) (e := e) hj rfl hk).mono
        intro s hs
        have hs' : s ≤ ((k : ℝ) + 1) / n := by
          have hs' := hs.2
          rwa [Nat.cast_succ] at hs'
        have hs₁ := hs'.trans hright
        refine ⟨⟨hs.1, hs'⟩, ?_⟩
        change ((j : ℝ) + s) / 10240 - 13 / 2 + e < 0
        linarith only [hs₁, hneg])
  simpa only [Nat.cast_zero, zero_div, div_self hn'.ne'] using hc

/-- Transfer continuity on the parent coordinate to the physical
interval of a parent cell strictly below the origin. -/
theorem continuousOn_refined_spline_clip_physical {fine : Finset ℕ} {e : ℝ} {j : ℕ}
    (hj : j < 578560) (hneg : ((j : ℝ) + 1) / 10240 - 13 / 2 + e < 0) :
    ContinuousOn (refinedSplineClipKernel fine e)
      (Set.Icc ((j : ℝ) / 10240 - 13 / 2 + e) (((j : ℝ) + 1) / 10240 - 13 / 2 + e)) := by
  let arg (u : ℝ) := 10240 * (u - e + 13 / 2) - j
  have harg : Continuous arg := by
    dsimp only [arg]; fun_prop
  have hmaps :
    Set.MapsTo arg (Set.Icc ((j : ℝ) / 10240 - 13 / 2 + e) (((j : ℝ) + 1) / 10240 - 13 / 2 + e))
      (Set.Icc (0 : ℝ) 1) := by
    intro u hu
    have hlo := hu.1
    have hhi := hu.2
    refine ⟨?_, ?_⟩
    · change 0 ≤ arg u
      dsimp only [arg]
      linarith only [hlo]
    · change arg u ≤ 1
      dsimp only [arg]
      linarith only [hhi]
  refine
    ((continuousOn_refined_spline_clip_parent (fine := fine) hj hneg).comp harg.continuousOn
          hmaps).congr
      ?_
  intro u _
  change _ = refinedSplineClipKernel fine e (((j : ℝ) + arg u) / 10240 - 13 / 2 + e)
  rw [show ((j : ℝ) + arg u) / 10240 - 13 / 2 + e = u by
      dsimp only [arg]; ring]

/-- For a passing uniform triple, the prime-power sum of the assembled
noncharacter envelope is bounded by the signed sum of the translated kernel. -/
theorem refined_spline_ukt_sum_ge_envelope {n p q r : ℕ} [NeZero p] [NeZero q] [NeZero r] [NeZero n]
    [Fact p.Prime] [Fact q.Prime] [Fact r.Prime] [Fact (2 < p)] [Fact (2 < q)] [Fact (2 < r)]
    (hn : 1 < n) (ho : Odd n) (hu : UniformKorseltTriple n) (hprod : n = p * q * r) (hp : Odd p)
    (hq : Odd q) (hr : Odd r) {X : ℝ} (hX : 0 < X) (M fine : Finset ℕ) (e : ℝ)
    (hpass : ∀ l : ℕ, l.Prime → (l : ℝ) ≤ X → PrimeTest.StrongMillerRabinPass n (l : ZMod n))
    (hM : ∀ m ∈ M, 0 < m) :
    (∑ m ∈ M,
        (ArithmeticFunction.vonMangoldt m / Real.sqrt m) *
          refinedSplineClipKernel fine e (Real.log X - Real.log m)) ≤
      ∑ m ∈ M,
        (ArithmeticFunction.vonMangoldt m / Real.sqrt m) *
          (splinePairTrace hp hq hr m *
            refinedSplineTranslatedKernel e (Real.log X - Real.log m)) :=
  spline_ukt_sum_ge_clipped hn ho hu hprod hp hq hr hX M (refinedSplineTranslatedKernel e)
    (refinedSplineClipKernel fine e) hpass hM (fun _ h ↦ refined_spline_clip_kernel_eq h)
    (fun _ h ↦ refined_spline_clip_kernel_le h)

end PseudoPrime.PrimeTestBounds.MillerRabin
