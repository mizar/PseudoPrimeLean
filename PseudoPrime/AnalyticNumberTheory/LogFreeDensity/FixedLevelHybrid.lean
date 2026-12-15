/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

import PseudoPrime.Analysis.ExponentialMeanSquarePointBounds
import PseudoPrime.Analysis.MidpointQuadrature
public import PseudoPrime.AnalyticNumberTheory.LogFreeDensity.GrahamCharacterBounds
public import PseudoPrime.AnalyticNumberTheory.LogFreeDensity.PreSiftedHybrid

/-! # Fixed-level character bounds in logarithmic localization windows -/

@[expose] public section

namespace PseudoPrime.AnalyticNumberTheory.LogFreeDensity

/-- On the nonzero support of the height-localizing kernel, character orthogonality
costs at most `6 δ X + 2 + q` for indices through `X`. The exponential window
width, rather than the full prefix length, controls collisions modulo `q`. -/
theorem charPoly_fixed_window_le {q X : ℕ} [NeZero q] (S : Finset ℕ) (hS : S ⊆ Finset.Ioc 0 X)
    (x δ : ℝ) (hδ : 0 < δ) (hδ' : δ ≤ 1 / 4) (a : ℕ → ℂ) :
    let W := S.filter (fun n ↦ preSiftedHybridKernel δ (x - Real.log (n : ℕ)) ≠ 0)
    (∑ χ : DirichletCharacter ℂ q, Complex.normSq (∑ n ∈ W, a n * χ (n : ZMod q))) ≤
      (6 * δ * X + 2 + q) * ∑ n ∈ W, ‖a n‖ ^ 2 := by
  intro W
  by_cases hw : W.Nonempty
  · obtain ⟨m, hm⟩ := hw
    let A := ⌊Real.exp (x - δ)⌋₊
    let H := ⌊Real.exp (x + δ)⌋₊ + 1
    have hsub : W ⊆ Finset.Icc A (A + (H - A)) := by
      intro n hn
      obtain ⟨hnS, hk⟩ := Finset.mem_filter.mp hn
      obtain ⟨hl, hu⟩ := kernel_nat_floor_Ico (Finset.mem_Ioc.mp (hS hnS)).1 x δ hδ hk
      change n < H at hu
      have hAH : A ≤ H := hl.trans hu.le
      rw [Nat.add_sub_of_le hAH]
      exact Finset.mem_Icc.mpr ⟨hl, hu.le⟩
    obtain ⟨hmS, hk⟩ := Finset.mem_filter.mp hm
    have hmX := Finset.mem_Ioc.mp (hS hmS)
    have he := expWindow_width_le hmX.1 x δ hδ hδ' (kernel_ne_zero_abs_lt _ _ hδ hk)
    have hx :=
      mul_le_mul_of_nonneg_left (Nat.cast_le (α := ℝ).mpr hmX.2)
        (mul_nonneg (by norm_num only : (0 : ℝ) ≤ 6) hδ.le)
    have hb : ((H - A : ℕ) : ℝ) ≤ 6 * δ * X + 2 :=
      (floorExp_window_le x δ hδ).trans (add_le_add_left (he.trans hx) 2)
    exact
      (charPoly_fixed_interval_le W hsub a).trans
        (mul_le_mul_of_nonneg_right (add_le_add_left hb (q : ℝ))
          (Finset.sum_nonneg fun n _ ↦ sq_nonneg _))
  · simp only [Finset.not_nonempty_iff_eq_empty.mp hw, Finset.sum_empty, Complex.normSq_zero,
      Finset.sum_const_zero, mul_zero, le_refl]

/-- The local orthogonality coefficient is nonnegative for a positive window
and natural length and modulus. Combine the cast signs before integrating the bound. -/
private theorem fixed_window_coeff_nonneg (X q : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    0 ≤ 6 * δ * X + 2 + (q : ℝ) := by
  exact
    add_nonneg
      (add_nonneg (mul_nonneg (mul_nonneg (by norm_num only) hδ.le) (Nat.cast_nonneg _))
        zero_le_two)
      (Nat.cast_nonneg _)

/-- Summing the squared localized polynomials over all characters at one level
costs only the local window width plus the modulus. Terms outside the window vanish. -/
theorem localized_fixed_level_le {q X : ℕ} [NeZero q] (S : Finset ℕ) (hS : S ⊆ Finset.Ioc 0 X)
    (x δ : ℝ) (hδ : 0 < δ) (hδ' : δ ≤ 1 / 4) (a : ℕ → ℂ) :
    (∑ χ : DirichletCharacter ℂ q,
        ‖hybridLocalizedSum δ hδ S (fun n ↦ a n * χ (n : ZMod q)) x‖ ^ 2) ≤
      (6 * δ * X + 2 + q) *
        ∑ n ∈ S, ‖a n * (preSiftedHybridKernel δ (x - Real.log n) : ℂ)‖ ^ 2 := by
  classical
  let k (n : ℕ) := preSiftedHybridKernel δ (x - Real.log n)
  let W := S.filter (fun n ↦ k n ≠ 0)
  have he (χ : DirichletCharacter ℂ q) :
    hybridLocalizedSum δ hδ S (fun n ↦ a n * χ (n : ZMod q)) x =
      ∑ n ∈ W, (a n * (k n : ℂ)) * χ (n : ZMod q) := by
    rw [coe_localizedSum]
    change (∑ n ∈ S, (a n * χ (n : ZMod q)) * (k n : ℂ)) = _
    simp only [W, Finset.sum_filter]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    by_cases hz : k n = 0
    · simp only [hz, ne_eq, not_true_eq_false, ite_false, Complex.ofReal_zero, mul_zero]
    · rw [ite_eq_left hz, mul_right_comm]
  simp only [he]
  conv_lhs => simp only [← Complex.normSq_eq_norm_sq]
  apply (charPoly_fixed_window_le (q := q) S hS x δ hδ hδ' (fun n ↦ a n * (k n : ℂ))).trans
  apply mul_le_mul_of_nonneg_left _ (fixed_window_coeff_nonneg X q hδ)
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun n _ _ ↦ sq_nonneg _)

/-- Integrating up to height `T` over all characters of a fixed modulus costs
the local window bound times its inverse scale, by Fourier localization and
the integral of the squared kernel. -/
theorem fixed_level_height_integral {q X : ℕ} [NeZero q] (S : Finset ℕ) (hS : S ⊆ Finset.Ioc 0 X)
    (δ T : ℝ) (hδ : 0 < δ) (hδ' : δ ≤ 1 / 4) (hT : 0 ≤ T) (hδT : δ * T ≤ 1 / 4) (a : ℕ → ℂ) :
    (∑ χ : DirichletCharacter ℂ q,
        ∫ t in (-T)..T, ‖hybridDirichletPoly S (fun n ↦ a n * χ (n : ZMod q)) t‖ ^ 2) ≤
      8 * Real.pi * ((6 * δ * X + 2 + q) * ((∑ n ∈ S, ‖a n‖ ^ 2) * δ⁻¹)) := by
  classical
  let F (χ : DirichletCharacter ℂ q) := hybridLocalizedSum δ hδ S (fun n ↦ a n * χ (n : ZMod q))
  let g (n : ℕ) (x : ℝ) := ‖a n * (preSiftedHybridKernel δ (x - Real.log n) : ℂ)‖ ^ 2
  let C := 6 * δ * X + 2 + q
  have hg (n : ℕ) : MeasureTheory.Integrable (g n) := shiftKernel_normSq_L1 δ hδ (a n) (Real.log n)
  have hF (χ : DirichletCharacter ℂ q) := integrable_norm_sq (F χ)
  have hlocal (x : ℝ) : (∑ χ, ‖F χ x‖ ^ 2) ≤ C * ∑ n ∈ S, g n x :=
    localized_fixed_level_le S hS x δ hδ hδ' a
  apply
    (Finset.sum_le_sum
        (fun χ _ ↦ polyInt_eight_pi_le δ T hδ hT hδT S (fun n ↦ a n * χ (n : ZMod q)))).trans
  rw [← Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (by norm_num only) Real.pi_pos.le)
  change (∑ χ, ∫ x : ℝ, ‖F χ x‖ ^ 2) ≤ _
  rw [← MeasureTheory.integral_finsetSum _ (fun χ _ ↦ hF χ)]
  apply
    (MeasureTheory.integral_mono (MeasureTheory.integrable_finsetSum _ (fun χ _ ↦ hF χ))
        ((MeasureTheory.integrable_finsetSum S (fun n _ ↦ hg n)).const_mul C) hlocal).trans
  rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_finsetSum S (fun n _ ↦ hg n)]
  apply mul_le_mul_of_nonneg_left _ (fixed_window_coeff_nonneg X q hδ)
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun n _ ↦ shiftKernel_normSq_le δ hδ (a n) (Real.log n)

/-- With inverse-height window scale, the hybrid mean square at a fixed level
has cost linear in the length plus modulus times height, uniformly for `T ≥ 1`. -/
theorem fixed_level_hybrid_le {q X : ℕ} [NeZero q] (S : Finset ℕ) (hS : S ⊆ Finset.Ioc 0 X) (T : ℝ)
    (hT : 1 ≤ T) (a : ℕ → ℂ) :
    (∑ χ : DirichletCharacter ℂ q,
        ∫ t in (-T)..T, ‖hybridDirichletPoly S (fun n ↦ a n * χ (n : ZMod q)) t‖ ^ 2) ≤
      8 * Real.pi * (6 * X + 4 * (2 + q) * T) * ∑ n ∈ S, ‖a n‖ ^ 2 := by
  have hp := zero_lt_one.trans_le hT
  have hd : 0 < 4 * T := mul_pos (by norm_num only) hp
  have hw : (4 * T)⁻¹ ≤ 1 / 4 := by
    rw [← one_div]
    exact div_le_div_of_nonneg_left zero_le_one (by norm_num only) (by linarith only [hT])
  have ht : (4 * T)⁻¹ * T ≤ 1 / 4 := by
    rw [mul_inv_rev, mul_right_comm, inv_mul_cancel₀ hp.ne', one_mul, one_div]
  apply (fixed_level_height_integral S hS _ T (inv_pos.mpr hd) hw hp.le ht a).trans_eq
  rw [inv_inv]
  have he : (4 * T)⁻¹ * (4 * T) = 1 := inv_mul_cancel₀ hd.ne'
  linear_combination (8 * Real.pi * 6 * X * ∑ n ∈ S, ‖a n‖ ^ 2) * he

/-- The height derivative of a finite Dirichlet polynomial multiplies each
coefficient by `-i log n`. This identifies the energy used in height sampling. -/
theorem hasDerivAt_hybridPoly (S : Finset ℕ) (a : ℕ → ℂ) (t : ℝ) :
    HasDerivAt (hybridDirichletPoly S a)
      (hybridDirichletPoly S (fun n ↦ -Complex.I * Real.log n * a n) t) t := by
  have he (b : ℕ → ℂ) :
    hybridDirichletPoly S b =
      Analysis.ExponentialMeanSquare.exponentialSum S (fun n ↦ -Real.log n) b := by
    funext v
    apply Finset.sum_congr rfl
    intro n _
    congr 2
    simp only [Complex.ofReal_neg, Complex.ofReal_mul]
    ring
  rw [he, he]
  simpa only [Complex.ofReal_neg, mul_neg, neg_mul] using
    Analysis.ExponentialMeanSquare.hasDerivAt_exponentialSum S (fun n ↦ -Real.log n) a t

/-- On a uniform midpoint mesh covering the symmetric height interval, the sampled
fixed-level character energy is bounded by the hybrid sieve constant times the
coefficient energy plus the height derivative energy weighted by half the squared mesh. -/
theorem fixed_level_midpoint_le {q X : ℕ} [NeZero q] (S : Finset ℕ) (hS : S ⊆ Finset.Ioc 0 X)
    (T h : ℝ) (hT : 1 ≤ T) (hh : 0 < h) (m : ℕ) (hspan : -T + m * h = T) (a : ℕ → ℂ) :
    let C := 8 * Real.pi * (6 * X + 4 * (2 + q) * T)
    let b (n : ℕ) := -Complex.I * Real.log n * a n
    (h / 2) *
        (∑ k ∈ Finset.range m,
          ∑ χ : DirichletCharacter ℂ q,
            ‖hybridDirichletPoly S (fun n ↦ a n * χ (n : ZMod q)) (-T + ((k : ℝ) + 1 / 2) * h)‖ ^
              2) ≤
      C * (∑ n ∈ S, ‖a n‖ ^ 2) + h ^ 2 / 2 * (C * ∑ n ∈ S, ‖b n‖ ^ 2) := by
  intro C b
  let F (v : ℕ → ℂ) (χ : DirichletCharacter ℂ q) :=
    hybridDirichletPoly S (fun n ↦ v n * χ (n : ZMod q))
  have hc (v : ℕ → ℂ) (χ : DirichletCharacter ℂ q) : Continuous (F v χ) :=
    continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_hybridPoly S _ t).continuousAt
  have hd (χ : DirichletCharacter ℂ q) (t : ℝ) : HasDerivAt (F a χ) (F b χ t) t := by
    simpa only [F, b, mul_assoc] using hasDerivAt_hybridPoly S (fun n ↦ a n * χ (n : ZMod q)) t
  have hs :=
    Analysis.uniform_grid_sum_norm_sq_le_integrals Finset.univ (a := -T) (n := m) hh
      (fun χ _ ↦ hc a χ) (fun χ _ ↦ hc b χ) (fun χ _ ↦ hd χ)
  have hi (v : ℕ → ℂ) : (∫ t in (-T)..T, ∑ χ, ‖F v χ t‖ ^ 2) ≤ C * ∑ n ∈ S, ‖v n‖ ^ 2 := by
    rw [intervalIntegral.integral_finsetSum (f := fun χ t ↦ ‖F v χ t‖ ^ 2)
        (fun χ _ ↦ ((hc v χ).norm.pow 2).intervalIntegrable ..)]
    exact fixed_level_hybrid_le S hS T hT v
  rw [hspan] at hs
  exact
    hs.trans
      (add_le_add (hi a) (mul_le_mul_of_nonneg_left (hi b) (div_nonneg (sq_nonneg _) zero_le_two)))

/-- On a positive prefix the squared logarithmic derivative weight is bounded by
`log² X`. Hence uniform height sampling incurs the explicit relative loss
`1 + h² log² X / 2` in the fixed-level hybrid estimate. -/
theorem fixed_level_grid_energy_le {q X : ℕ} [NeZero q] (S : Finset ℕ) (hS : S ⊆ Finset.Ioc 0 X)
    (T h : ℝ) (hT : 1 ≤ T) (hh : 0 < h) (m : ℕ) (hspan : -T + m * h = T) (a : ℕ → ℂ) :
    (h / 2) *
        (∑ k ∈ Finset.range m,
          ∑ χ : DirichletCharacter ℂ q,
            ‖hybridDirichletPoly S (fun n ↦ a n * χ (n : ZMod q)) (-T + ((k : ℝ) + 1 / 2) * h)‖ ^
              2) ≤
      (8 * Real.pi * (6 * X + 4 * (2 + q) * T)) * (1 + h ^ 2 * (Real.log X) ^ 2 / 2) *
        ∑ n ∈ S, ‖a n‖ ^ 2 := by
  let C := 8 * Real.pi * (6 * X + 4 * (2 + q) * T)
  have hC : 0 ≤ C := by
    exact
      mul_nonneg (mul_nonneg (by norm_num only) Real.pi_pos.le)
        (add_nonneg (mul_nonneg (by norm_num only) (Nat.cast_nonneg _))
          (mul_nonneg (mul_nonneg zero_le_four (add_nonneg zero_le_two (Nat.cast_nonneg _)))
            (zero_le_one.trans hT)))
  have hb :
    (∑ n ∈ S, ‖-Complex.I * (Real.log n : ℂ) * a n‖ ^ 2) ≤
      (Real.log X) ^ 2 * ∑ n ∈ S, ‖a n‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun n hn ↦ ?_
    obtain ⟨hn₀, hnX⟩ := Finset.mem_Ioc.mp (hS hn)
    have hl := Real.log_nonneg (Nat.one_le_cast (α := ℝ).mpr hn₀)
    simp only [norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg hl, mul_pow]
    exact
      mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ hl (Real.log_le_log (Nat.cast_pos.mpr hn₀) (Nat.cast_le.mpr hnX)) 2)
        (sq_nonneg _)
  apply (fixed_level_midpoint_le S hS T h hT hh m hspan a).trans
  have he :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hb hC)
      (div_nonneg (sq_nonneg h) zero_le_two)
  change C * _ + _ ≤ C * _ * _
  linarith only [he]

/-- Disjoint radius-`r` intervals around separated heights fit inside the full
height window, so their integrals of a continuous nonnegative function add to
at most the integral on that window. -/
theorem separated_window_integrals_le (H : Finset ℝ) {T r : ℝ} (hr : 0 < r) (hT : 0 ≤ T)
    (hH : ∀ t ∈ H, |t| + r ≤ T) (hsep : ∀ s ∈ H, ∀ t ∈ H, s ≠ t → 2 * r ≤ |s - t|) (f : ℝ → ℝ)
    (hf : Continuous f) (hp : ∀ x, 0 ≤ f x) :
    (∑ t ∈ H, ∫ x in (t - r)..(t + r), f x) ≤ ∫ x in (-T)..T, f x := by
  let I (t : ℝ) := Set.Ioc (t - r) (t + r)
  have hd : Set.PairwiseDisjoint (H : Set ℝ) I := by
    intro s hs t ht hne
    apply Set.disjoint_left.mpr
    intro x hx hy
    rcases le_abs.mp (hsep s hs t ht hne) with h | h
    · linarith only [hx.1, hy.2, h]
    · linarith only [hy.1, hx.2, h]
  have hsub : (⋃ t ∈ H, I t) ⊆ Set.Ioc (-T) T := by
    intro x hx
    obtain ⟨t, ht, hx⟩ := Set.mem_iUnion₂.mp hx
    have hb := hH t ht
    exact ⟨by linarith only [neg_abs_le t, hx.1, hb], by linarith only [le_abs_self t, hx.2, hb]⟩
  have ho (t : ℝ) : t - r ≤ t + r := by linarith only [hr]
  simp only [intervalIntegral.integral_of_le (ho _),
    intervalIntegral.integral_of_le (neg_le_self hT)]
  change (∑ t ∈ H, ∫ x in I t, f x) ≤ _
  rw [←
    MeasureTheory.integral_biUnion_finset H (fun _ _ ↦ measurableSet_Ioc) hd
      (fun t _ ↦ hf.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)]
  exact
    MeasureTheory.setIntegral_mono_set (hf.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
      (Filter.Eventually.of_forall hp) (Filter.Eventually.of_forall hsub)

/-- Twice any real radius squared is nonnegative. The derivative energy
therefore preserves order in both weighted and unweighted sample bounds. -/
private theorem fixed_sample_coeff_nonneg (r : ℝ) : 0 ≤ 2 * r ^ 2 := by
  exact mul_nonneg zero_le_two (sq_nonneg _)

/-- Heights may be chosen separately for each character. Separation by `2r`
makes the radius-`r` intervals disjoint for that character; local derivative
energy and the fixed-level hybrid integral then bound the total sampled energy. -/
theorem fixed_level_separated_le {q X : ℕ} [NeZero q] (S : Finset ℕ) (hS : S ⊆ Finset.Ioc 0 X)
    (T r : ℝ) (hT : 1 ≤ T) (hr : 0 < r) (H : DirichletCharacter ℂ q → Finset ℝ)
    (hH : ∀ χ, ∀ t ∈ H χ, |t| + r ≤ T) (hsep : ∀ χ, ∀ s ∈ H χ, ∀ t ∈ H χ, s ≠ t → 2 * r ≤ |s - t|)
    (a : ℕ → ℂ) :
    let C := 8 * Real.pi * (6 * X + 4 * (2 + q) * T)
    let b (n : ℕ) := -Complex.I * Real.log n * a n
    r * (∑ χ, ∑ t ∈ H χ, ‖hybridDirichletPoly S (fun n ↦ a n * χ (n : ZMod q)) t‖ ^ 2) ≤
      C * (∑ n ∈ S, ‖a n‖ ^ 2) + 2 * r ^ 2 * (C * ∑ n ∈ S, ‖b n‖ ^ 2) := by
  intro C b
  let F (v : ℕ → ℂ) (χ : DirichletCharacter ℂ q) :=
    hybridDirichletPoly S (fun n ↦ v n * χ (n : ZMod q))
  have hc (v : ℕ → ℂ) (χ : DirichletCharacter ℂ q) : Continuous (F v χ) :=
    continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_hybridPoly S _ t).continuousAt
  have hd (χ : DirichletCharacter ℂ q) (t : ℝ) : HasDerivAt (F a χ) (F b χ t) t := by
    simpa only [F, b, mul_assoc] using hasDerivAt_hybridPoly S (fun n ↦ a n * χ (n : ZMod q)) t
  have hi (v : ℕ → ℂ) (χ : DirichletCharacter ℂ q) :=
    separated_window_integrals_le (H χ) hr (zero_le_one.trans hT) (hH χ) (hsep χ)
      (fun t ↦ ‖F v χ t‖ ^ 2) ((hc v χ).norm.pow 2) (fun _ ↦ sq_nonneg _)
  have hχ (χ : DirichletCharacter ℂ q) :
    r * (∑ t ∈ H χ, ‖F a χ t‖ ^ 2) ≤
      (∫ x in (-T)..T, ‖F a χ x‖ ^ 2) + 2 * r ^ 2 * (∫ x in (-T)..T, ‖F b χ x‖ ^ 2) := by
    have hs :=
      Finset.sum_le_sum (s := H χ)
        (fun t _ ↦
          Analysis.cell_norm_sq_le_integral_add_derivative_energy (x := t) (hc a χ) (hc b χ) hr
            (fun x _ ↦ hd χ x))
    rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum] at hs
    exact
      hs.trans
        (add_le_add (hi a χ) (mul_le_mul_of_nonneg_left (hi b χ) (fixed_sample_coeff_nonneg r)))
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun χ _ ↦ hχ χ)
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum] at hs
  exact
    hs.trans
      (add_le_add (fixed_level_hybrid_le S hS T hT a)
        (mul_le_mul_of_nonneg_left (fixed_level_hybrid_le S hS T hT b)
          (fixed_sample_coeff_nonneg r)))

/-- A family of radius-`r` height windows with local mass at most `B`
contributes at most `B` times the full integral. Nonnegative weights allow
coincident heights and zeros counted with multiplicity. -/
theorem weighted_window_integrals_le {ι : Type*} (Z : Finset ι) (t w : ι → ℝ) {T r B : ℝ}
    (hr : 0 < r) (hT : 0 ≤ T) (hw : ∀ i ∈ Z, 0 ≤ w i) (ht : ∀ i ∈ Z, |t i| + r ≤ T)
    (hm : ∀ x, (∑ i ∈ Z with |t i - x| ≤ r, w i) ≤ B) (f : ℝ → ℝ) (hf : Continuous f)
    (hp : ∀ x, 0 ≤ f x) :
    (∑ i ∈ Z, w i * ∫ x in (t i - r)..(t i + r), f x) ≤ B * ∫ x in (-T)..T, f x := by
  classical
  let I (i : ι) := Set.Ioc (t i - r) (t i + r)
  let J := Set.Ioc (-T) T
  have hi (i : ι) : MeasureTheory.Integrable ((I i).indicator f) :=
    (MeasureTheory.integrable_indicator_iff measurableSet_Ioc).mpr
      (hf.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
  have hj : MeasureTheory.Integrable (J.indicator f) :=
    (MeasureTheory.integrable_indicator_iff measurableSet_Ioc).mpr
      (hf.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
  have hsub (i : ι) (hiZ : i ∈ Z) : I i ⊆ J := by
    intro x hx
    have hb := ht i hiZ
    exact
      ⟨by linarith only [hx.1, neg_abs_le (t i), hb], by
        linarith only [hx.2, le_abs_self (t i), hb]⟩
  have hpoint (x : ℝ) : (∑ i ∈ Z, w i * (I i).indicator f x) ≤ B * J.indicator f x := by
    by_cases hx : x ∈ J
    · rw [Set.indicator_of_mem hx]
      have he (i : ι) : w i * (I i).indicator f x = (if x ∈ I i then w i else 0) * f x := by
        by_cases h : x ∈ I i <;>
          simp only [Set.indicator_apply, h, ite_true, ite_false, mul_zero, zero_mul]
      simp only [he, ← Finset.sum_mul, ← Finset.sum_filter]
      apply mul_le_mul_of_nonneg_right _ (hp x)
      apply
        (Finset.sum_le_sum_of_subset_of_nonneg _
              (fun i hi _ ↦ hw i (Finset.mem_filter.mp hi).1)).trans
          (hm x)
      intro i hiZ
      obtain ⟨hiZ, h⟩ := Finset.mem_filter.mp hiZ
      exact Finset.mem_filter.mpr ⟨hiZ, abs_le.mpr ⟨by linarith only [h.2], by linarith only [h.1]⟩⟩
    · rw [Set.indicator_of_notMem hx, mul_zero, Finset.sum_eq_zero]
      intro i hiZ
      rw [Set.indicator_of_notMem (fun h ↦ hx (hsub i hiZ h)), mul_zero]
  have hh :=
    MeasureTheory.integral_mono
      (MeasureTheory.integrable_finsetSum Z (fun i _ ↦ (hi i).const_mul (w i))) (hj.const_mul B)
      hpoint
  rw [MeasureTheory.integral_finsetSum Z (fun i _ ↦ (hi i).const_mul (w i))] at hh
  have ho (i : ι) : t i - r ≤ t i + r := by linarith only [hr]
  simpa only [MeasureTheory.integral_const_mul, I, J,
    MeasureTheory.integral_indicator measurableSet_Ioc, intervalIntegral.integral_of_le (ho _),
    intervalIntegral.integral_of_le (neg_le_self hT)] using hh

/-- A local bound for multiplicities replaces height separation in point sampling:
the weighted sample energy is controlled by the function and derivative integrals. -/
theorem weighted_height_samples_le {ι : Type*} (Z : Finset ι) (t w : ι → ℝ) {T r B : ℝ} (hr : 0 < r)
    (hT : 0 ≤ T) (hw : ∀ i ∈ Z, 0 ≤ w i) (ht : ∀ i ∈ Z, |t i| + r ≤ T)
    (hm : ∀ x, (∑ i ∈ Z with |t i - x| ≤ r, w i) ≤ B) (f g : ℝ → ℂ) (hf : Continuous f)
    (hg : Continuous g) (hd : ∀ x, HasDerivAt f (g x) x) :
    r * (∑ i ∈ Z, w i * ‖f (t i)‖ ^ 2) ≤
      B * (∫ x in (-T)..T, ‖f x‖ ^ 2) + 2 * r ^ 2 * (B * ∫ x in (-T)..T, ‖g x‖ ^ 2) := by
  have hs :=
    Finset.sum_le_sum (s := Z)
      (fun i hi ↦
        mul_le_mul_of_nonneg_left
          (Analysis.cell_norm_sq_le_integral_add_derivative_energy (x := t i) hf hg hr
            (fun x _ ↦ hd x))
          (hw i hi))
  simp only [mul_add, mul_left_comm (w _) r, mul_left_comm (w _) (2 * r ^ 2),
    Finset.sum_add_distrib, ← Finset.mul_sum] at hs
  have hbound (v : ℝ → ℂ) (hv : Continuous v) :=
    weighted_window_integrals_le Z t w hr hT hw ht hm (fun x ↦ ‖v x‖ ^ 2) (hv.norm.pow 2)
      (fun _ ↦ sq_nonneg _)
  exact
    hs.trans
      (add_le_add (hbound f hf)
        (mul_le_mul_of_nonneg_left (hbound g hg) (fixed_sample_coeff_nonneg r)))

/-- For character-dependent samples with local weighted count at most `B`,
the fixed-level hybrid estimate controls their total weighted polynomial energy.
Repeated ordinates and orders of vanishing may be included in the weights. -/
theorem fixed_level_weighted_samples {ι : Type*} {q X : ℕ} [NeZero q] (S : Finset ℕ)
    (hS : S ⊆ Finset.Ioc 0 X) (T r B : ℝ) (hT : 1 ≤ T) (hr : 0 < r) (hB : 0 ≤ B)
    (Z : DirichletCharacter ℂ q → Finset ι) (t w : DirichletCharacter ℂ q → ι → ℝ)
    (hw : ∀ χ, ∀ i ∈ Z χ, 0 ≤ w χ i) (ht : ∀ χ, ∀ i ∈ Z χ, |t χ i| + r ≤ T)
    (hm : ∀ χ x, (∑ i ∈ Z χ with |t χ i - x| ≤ r, w χ i) ≤ B) (a : ℕ → ℂ) :
    let C := 8 * Real.pi * (6 * X + 4 * (2 + q) * T)
    let b (n : ℕ) := -Complex.I * Real.log n * a n
    r *
        (∑ χ,
          ∑ i ∈ Z χ, w χ i * ‖hybridDirichletPoly S (fun n ↦ a n * χ (n : ZMod q)) (t χ i)‖ ^ 2) ≤
      B * (C * ∑ n ∈ S, ‖a n‖ ^ 2) + 2 * r ^ 2 * (B * (C * ∑ n ∈ S, ‖b n‖ ^ 2)) := by
  intro C b
  let F (v : ℕ → ℂ) (χ : DirichletCharacter ℂ q) :=
    hybridDirichletPoly S (fun n ↦ v n * χ (n : ZMod q))
  have hc (v : ℕ → ℂ) (χ : DirichletCharacter ℂ q) : Continuous (F v χ) :=
    continuous_iff_continuousAt.mpr fun x ↦ (hasDerivAt_hybridPoly S _ x).continuousAt
  have hd (χ : DirichletCharacter ℂ q) (x : ℝ) : HasDerivAt (F a χ) (F b χ x) x := by
    simpa only [F, b, mul_assoc] using hasDerivAt_hybridPoly S (fun n ↦ a n * χ (n : ZMod q)) x
  have hs :=
    Finset.sum_le_sum (s := Finset.univ)
      (fun χ _ ↦
        weighted_height_samples_le (Z χ) (t χ) (w χ) hr (zero_le_one.trans hT) (hw χ) (ht χ) (hm χ)
          (F a χ) (F b χ) (hc a χ) (hc b χ) (hd χ))
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hs
  have hbound (v : ℕ → ℂ) :=
    mul_le_mul_of_nonneg_left (fixed_level_hybrid_le (q := q) S hS T hT v) hB
  exact
    hs.trans
      (add_le_add (hbound a) (mul_le_mul_of_nonneg_left (hbound b) (fixed_sample_coeff_nonneg r)))

end PseudoPrime.AnalyticNumberTheory.LogFreeDensity
