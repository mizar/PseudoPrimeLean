/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.AGP.TupleSieveHitConvolution
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.Pi

/-! # Coordinate masses and the ratio of the Maynard profile integrals -/

namespace PseudoPrime.AnalyticNumberTheory.AGP

/-- The one-coordinate factor in the unscaled Maynard profile. -/
@[expose]
public noncomputable def maynardLine (k : ℕ) (x : ℝ) : ℝ :=
  maynardCutoff (x * Real.sqrt k) / (1 + (k : ℝ) * Real.log k * x)

/-- The nonnegative denominator parameter used by the Maynard profile. -/
private theorem maynard_line_rate_nonneg (k : ℕ) : 0 ≤ (k : ℝ) * Real.log k :=
  mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg _)

/-- A line factor is nonnegative on nonnegative inputs. -/
private theorem maynard_line_nonneg (k : ℕ) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ maynardLine k x :=
  div_nonneg (maynard_cutoff_unit _).1
    (add_nonneg zero_le_one (mul_nonneg (maynard_line_rate_nonneg k) hx))

/-- The coordinate factor is continuous on the nonnegative half-line,
where the denominator stays strictly positive. -/
private theorem maynard_line_continuousOn (k : ℕ) : ContinuousOn (maynardLine k) (Set.Ici 0) := by
  have h₁ : Continuous (fun x : ℝ ↦ maynardCutoff (x * Real.sqrt k)) :=
    maynard_cutoff_smooth.continuous.comp (continuous_id.mul_const _)
  have h₂ : Continuous (fun x : ℝ ↦ 1 + (k : ℝ) * Real.log k * x) :=
    continuous_const.add (continuous_id.const_mul _)
  exact
    h₁.continuousOn.div h₂.continuousOn fun x hx ↦
      (add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg (maynard_line_rate_nonneg k) hx)).ne'

/-- The squared coordinate factor has finite mass on the unit interval. -/
@[expose]
public noncomputable def maynardLineMass (k : ℕ) : ℝ :=
  ∫ x in Set.Icc (0 : ℝ) 1, maynardLine k x ^ 2

/-- First moment of the squared coordinate factor on the unit interval. -/
@[expose]
public noncomputable def maynardLineMoment (k : ℕ) : ℝ :=
  ∫ x in Set.Icc (0 : ℝ) 1, x * maynardLine k x ^ 2

/-- The line integral available to a hit when the remaining coordinates
sum to at most four fifths. -/
@[expose]
public noncomputable def maynardLineWindow (k : ℕ) : ℝ :=
  ∫ x in (0 : ℝ)..(1 / 10), maynardLine k x

/-- The integral on the nonnegative unit cube of separated factors is
the product of their one-dimensional integrals. -/
private theorem cube_integral_prod {ι : Type*} [Fintype ι] (f : ι → ℝ → ℝ) :
    (∫ x in (Set.Icc 0 1 : Set (ι → ℝ)), ∏ i, f i (x i)) =
      ∏ i, ∫ t in Set.Icc (0 : ℝ) 1, f i t := by
  classical
  have he : (Set.Icc 0 1 : Set (ι → ℝ)) = Set.univ.pi (fun _ ↦ Set.Icc 0 1) := by
    ext x
    exact
      ⟨fun hx i _ ↦ ⟨hx.1 i, hx.2 i⟩, fun hx ↦
        ⟨fun i ↦ (hx i (Set.mem_univ i)).1, fun i ↦ (hx i (Set.mem_univ i)).2⟩⟩
  rw [he, MeasureTheory.volume_pi, MeasureTheory.Measure.restrict_pi_pi]
  exact MeasureTheory.integral_fintype_prod_eq_prod f

/-- The product of continuous coordinate factors is integrable on
the unit cube. -/
private theorem cube_integrable_prod {ι : Type*} [Fintype ι] (f : ι → ℝ → ℝ)
    (hf : ∀ i, ContinuousOn (f i) (Set.Icc 0 1)) :
    MeasureTheory.IntegrableOn (fun x : ι → ℝ ↦ ∏ i, f i (x i)) (Set.Icc 0 1) := by
  apply ContinuousOn.integrableOn_compact isCompact_Icc
  exact
    continuousOn_finsetProd _ fun i _ ↦
      (hf i).comp (continuous_apply i).continuousOn (fun _ hx ↦ ⟨hx.1 i, hx.2 i⟩)

/-- Dropping the outer simplex cutoff bounds the full squared profile
integral by the product of the squared line masses. -/
public theorem maynard_profile_mass_le (ι : Type*) [Fintype ι] :
    maynardProfileIntegral ι ≤ maynardLineMass (Fintype.card ι) ^ Fintype.card ι := by
  let k := Fintype.card ι
  let g (x : ℝ) := maynardLine k x ^ 2
  have hg : ContinuousOn g (Set.Icc 0 1) :=
    ((maynard_line_continuousOn k).mono (fun _ (hx : _ ∈ Set.Icc (0 : ℝ) 1) ↦ hx.1)).pow _
  obtain ⟨K, hK⟩ := maynard_profile_lipschitz_nonneg (ι := ι)
  have hf : MeasureTheory.IntegrableOn (fun x : ι → ℝ ↦ maynardProfile x ^ 2) (Set.Icc 0 1) :=
    ((hK.continuousOn.mono (fun _ (hx : _ ∈ Set.Icc (0 : ι → ℝ) 1) ↦ hx.1)).pow
          2).integrableOn_compact
      isCompact_Icc
  have he : (∫ x in (Set.Icc 0 1 : Set (ι → ℝ)), ∏ i, g (x i)) = maynardLineMass k ^ k := by
    rw [cube_integral_prod, Finset.prod_const, Finset.card_univ]
    rfl
  rw [maynardProfileIntegral, ← he]
  apply
    MeasureTheory.setIntegral_mono_on hf (cube_integrable_prod (fun _ ↦ g) (fun _ ↦ hg))
      measurableSet_Icc
  intro x _
  change (maynardCutoff (∑ i, x i) * ∏ i, maynardLine k (x i)) ^ 2 ≤ ∏ i, maynardLine k (x i) ^ 2
  rw [Finset.prod_pow, mul_pow]
  exact
    mul_le_of_le_one_left (sq_nonneg _)
      (by
        have h := maynard_cutoff_unit (∑ i, x i)
        simpa only [one_pow] using (pow_le_pow_left₀ h.1 h.2 2))

/-- The first moment of the coordinate sum against a product has one
copy of the one-dimensional first moment for every coordinate. The
extra mass factor avoids subtracting one from a zero dimension. -/
private theorem cube_sum_prod_moment {ι : Type*} [Fintype ι] (g : ℝ → ℝ)
    (hg : ContinuousOn g (Set.Icc 0 1)) :
    let M := ∫ x in Set.Icc (0 : ℝ) 1, g x
    let P := ∫ x in Set.Icc (0 : ℝ) 1, x * g x
    M * (∫ x in (Set.Icc 0 1 : Set (ι → ℝ)), (∑ i, x i) * ∏ i, g (x i)) =
      (Fintype.card ι : ℝ) * P * M ^ Fintype.card ι := by
  classical
  intro M P
  let f (i j : ι) (t : ℝ) := if j = i then t * g t else g t
  have hf (i j : ι) : ContinuousOn (f i j) (Set.Icc 0 1) := by
    by_cases h : j = i
    · have hh : ContinuousOn (fun t : ℝ ↦ t * g t) (Set.Icc 0 1) := continuousOn_id.mul hg
      simpa only [f, h, ite_true] using hh
    · simpa only [f, h, ite_false] using hg
  have hpoint (i : ι) (x : ι → ℝ) : (∏ j, f i j (x j)) = x i * ∏ j, g (x j) := by
    rw [← Finset.mul_prod_erase Finset.univ (fun j ↦ f i j (x j)) (Finset.mem_univ i), ←
      Finset.mul_prod_erase Finset.univ (fun j ↦ g (x j)) (Finset.mem_univ i)]
    have he : (∏ j ∈ Finset.univ.erase i, f i j (x j)) = ∏ j ∈ Finset.univ.erase i, g (x j) :=
      Finset.prod_congr rfl fun j hj ↦ ite_eq_right (Finset.mem_erase.mp hj).1
    rw [he, show f i i (x i) = x i * g (x i) from ite_eq_left rfl, mul_assoc]
  have hterm (i : ι) :
    M * (∫ x in (Set.Icc 0 1 : Set (ι → ℝ)), ∏ j, f i j (x j)) = P * M ^ Fintype.card ι := by
    rw [cube_integral_prod, ←
      Finset.mul_prod_erase Finset.univ (fun j ↦ ∫ t in Set.Icc (0 : ℝ) 1, f i j t)
        (Finset.mem_univ i)]
    have he :
      (∏ j ∈ Finset.univ.erase i, ∫ t in Set.Icc (0 : ℝ) 1, f i j t) =
        ∏ _j ∈ (Finset.univ : Finset ι).erase i, M := by
      refine Finset.prod_congr rfl fun j hj ↦ ?_
      simp only [f, ite_eq_right (Finset.mem_erase.mp hj).1, M]
    rw [he, show (∫ t in Set.Icc (0 : ℝ) 1, f i i t) = P from by simp only [f, ite_true, P],
      mul_left_comm M P, Finset.mul_prod_erase _ (fun _ ↦ M) (Finset.mem_univ i), Finset.prod_const,
      Finset.card_univ]
  have heq (x : ι → ℝ) : (∑ i, x i) * ∏ i, g (x i) = ∑ i, ∏ j, f i j (x j) := by
    simp only [hpoint, Finset.sum_mul]
  rw [show (fun x : ι → ℝ ↦ (∑ i, x i) * ∏ i, g (x i)) = (fun x ↦ ∑ i, ∏ j, f i j (x j)) from
      funext heq,
    MeasureTheory.integral_finsetSum _ (fun i _ ↦ cube_integrable_prod (f i) (hf i)),
    Finset.mul_sum, Finset.sum_congr rfl (fun i _ ↦ hterm i), Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul]
  ring

/-- Inserting the hit coordinate gives the outer cutoff applied to
the retained sum plus the hit variable, and factors out every retained
coordinate. -/
private theorem maynard_insert_hit_profile {ι : Type*} [Fintype ι] [DecidableEq ι] (m : ι)
    (x : { i // i ≠ m } → ℝ) (t : ℝ) :
    maynardProfile (fun i ↦ maynardHitExtend m x i + if m = i then t else 0) =
      (∏ i, maynardLine (Fintype.card ι) (x i)) *
        (maynardCutoff ((∑ i, x i) + t) * maynardLine (Fintype.card ι) t) := by
  let z (i : ι) := maynardHitExtend m x i + if m = i then t else 0
  have hm : z m = t := by
    simp only [z, maynardHitExtend, not_false_eq_true, ne_eq, not_true_eq_false, dite_eq_right,
      ite_true, zero_add]
  have hi (i : { i // i ≠ m }) : z i.val = x i := by
    dsimp only [z]
    rw [maynardHitExtend, dite_eq_left i.property, ite_eq_right (Ne.symm i.property), add_zero]
  have hmem (i : ι) : i ∈ Finset.univ.erase m ↔ i ≠ m := by
    simp only [Finset.mem_erase, Finset.mem_univ, and_true]
  have hsum : (∑ i, z i) = (∑ i, x i) + t := by
    rw [← Finset.sum_erase_add Finset.univ z (Finset.mem_univ m), Finset.sum_subtype _ hmem, hm,
      Finset.sum_congr rfl (fun i _ ↦ hi i)]
  have hprod :
    (∏ i, maynardLine (Fintype.card ι) (z i)) =
      (∏ i, maynardLine (Fintype.card ι) (x i)) * maynardLine (Fintype.card ι) t := by
    rw [←
      Finset.prod_erase_mul Finset.univ (fun i ↦ maynardLine (Fintype.card ι) (z i))
        (Finset.mem_univ m),
      Finset.prod_subtype _ hmem, hm,
      Finset.prod_congr rfl (fun i _ ↦ congrArg (maynardLine (Fintype.card ι)) (hi i))]
  change maynardCutoff (∑ i, z i) * (∏ i, maynardLine (Fintype.card ι) (z i)) = _
  rw [hsum, hprod]
  ring

/-- When the retained coordinate sum is at most four fifths, the
unit slice covers a segment of length one tenth on which the outer
cutoff is one. The slice is nonnegative on the whole orthant. -/
private theorem maynard_hit_slice_window {ι : Type*} [Fintype ι] [DecidableEq ι] (m : ι)
    (x : { i // i ≠ m } → ℝ) (hx : 0 ≤ x) :
    let k := Fintype.card ι
    let S := maynardHitSliceIntegral m (maynardHitExtend m x)
    0 ≤ S ∧ ((∑ i, x i) ≤ 4 / 5 → maynardLineWindow k * (∏ i, maynardLine k (x i)) ≤ S) := by
  intro k S
  let c := ∏ i, maynardLine k (x i)
  let f (t : ℝ) := c * (maynardCutoff ((∑ i, x i) + t) * maynardLine k t)
  have hc : 0 ≤ c := Finset.prod_nonneg fun i _ ↦ maynard_line_nonneg k (hx i)
  have hf (t : ℝ) (ht : 0 ≤ t) : 0 ≤ f t :=
    mul_nonneg hc (mul_nonneg (maynard_cutoff_unit _).1 (maynard_line_nonneg k ht))
  have he : S = ∫ t in (0 : ℝ)..1, f t := by
    exact intervalIntegral.integral_congr fun t _ ↦ maynard_insert_hit_profile m x t
  have hcont : ContinuousOn f (Set.Icc 0 1) :=
    continuousOn_const.mul
      ((maynard_cutoff_smooth.continuous.comp (continuous_const.add continuous_id)).continuousOn.mul
        ((maynard_line_continuousOn k).mono fun _ ht ↦ ht.1))
  rw [he]
  refine ⟨intervalIntegral.integral_nonneg zero_le_one fun t ht ↦ hf t ht.1, ?_⟩
  intro hsum
  have hwin : (∫ t in (0 : ℝ)..(1 / 10), f t) = c * maynardLineWindow k := by
    rw [maynardLineWindow, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le (by norm_num only)] at ht
    exact congrArg (c * ·) (by rw [maynard_cutoff_one (by linarith only [hsum, ht.2]), one_mul])
  rw [mul_comm (maynardLineWindow k), ← hwin]
  exact
    intervalIntegral.integral_mono_interval le_rfl (by norm_num only) (by norm_num only)
      ((MeasureTheory.ae_restrict_iff' measurableSet_Ioc).mpr
        (Filter.Eventually.of_forall fun t ht ↦ hf t ht.1.le))
      (hcont.intervalIntegrable_of_Icc zero_le_one)

/-- Use the first moment of the retained coordinate sum to bound
the loss outside the region where the hit slice has its full window.
The estimate uses the same squared line mass as the diagonal bound. -/
public theorem maynard_hit_mass_lower {ι : Type*} [Fintype ι] [DecidableEq ι] (m : ι) :
    let k := Fintype.card ι
    let d := Fintype.card { i // i ≠ m }
    let M := maynardLineMass k
    let P := maynardLineMoment k
    let L := maynardLineWindow k
    L ^ 2 * M ^ d * (M - (5 / 4 : ℝ) * d * P) ≤ M * maynardHitOtherIntegral m := by
  intro k d M P L
  let τ := { i // i ≠ m }
  let B := (Set.Icc 0 1 : Set (τ → ℝ))
  let g (t : ℝ) := maynardLine k t ^ 2
  let G (x : τ → ℝ) := ∏ i, g (x i)
  let A (x : τ → ℝ) := ∑ i, x i
  have hM : 0 ≤ M := MeasureTheory.integral_nonneg fun _ ↦ sq_nonneg _
  have hL : 0 ≤ L :=
    intervalIntegral.integral_nonneg (by norm_num only) fun t ht ↦ maynard_line_nonneg k ht.1
  have hG (x : τ → ℝ) : 0 ≤ G x := Finset.prod_nonneg fun _ _ ↦ sq_nonneg _
  have hpoint (x : τ → ℝ) (hx : x ∈ B) :
    L ^ 2 * (G x - (5 / 4 : ℝ) * (A x * G x)) ≤ maynardHitOtherProfile m x := by
    have ha : 0 ≤ A x := Finset.sum_nonneg fun i _ ↦ hx.1 i
    have hneg : (0 : ℝ) ≤ (5 / 4 : ℝ) * (A x * G x) :=
      mul_nonneg (by norm_num only) (mul_nonneg ha (hG x))
    by_cases hgood : A x ≤ 4 / 5
    · have hx' := (maynard_hit_slice_window m x hx.1).2 hgood
      have hc : 0 ≤ L * ∏ i, maynardLine k (x i) :=
        mul_nonneg hL (Finset.prod_nonneg fun i _ ↦ maynard_line_nonneg k (hx.1 i))
      refine (mul_le_mul_of_nonneg_left (sub_le_self _ hneg) (sq_nonneg _)).trans ?_
      change L ^ 2 * (∏ i, maynardLine k (x i) ^ 2) ≤ _
      rw [Finset.prod_pow, ← mul_pow]
      exact pow_le_pow_left₀ hc hx' _
    · have h : (1 : ℝ) ≤ (5 / 4 : ℝ) * A x := by linarith only [lt_of_not_ge hgood]
      have hz : G x ≤ (5 / 4 : ℝ) * (A x * G x) := by
        rw [← mul_assoc]
        exact le_mul_of_one_le_left (hG x) h
      exact (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (sub_nonpos.mpr hz)).trans (sq_nonneg _)
  have hg : ContinuousOn g (Set.Icc 0 1) :=
    ((maynard_line_continuousOn k).mono (fun _ (hx : _ ∈ Set.Icc (0 : ℝ) 1) ↦ hx.1)).pow _
  have hGc : ContinuousOn G B :=
    continuousOn_finsetProd _ fun i _ ↦
      hg.comp (continuous_apply i).continuousOn (fun _ hx ↦ ⟨hx.1 i, hx.2 i⟩)
  have hAc : ContinuousOn A B := (continuous_finsetSum _ fun i _ ↦ continuous_apply i).continuousOn
  have hGi : MeasureTheory.IntegrableOn G B := hGc.integrableOn_compact isCompact_Icc
  have hAG : MeasureTheory.IntegrableOn (fun x ↦ A x * G x) B :=
    (hAc.mul hGc).integrableOn_compact isCompact_Icc
  obtain ⟨K, hK⟩ := maynard_hit_other_profile_lip (ι := ι)
  have hFi : MeasureTheory.IntegrableOn (maynardHitOtherProfile m) B :=
    ((hK m).continuousOn.mono (fun _ (hx : _ ∈ B) ↦ hx.1)).integrableOn_compact isCompact_Icc
  have hi :=
    MeasureTheory.setIntegral_mono_on ((hGi.sub (hAG.const_mul (5 / 4 : ℝ))).const_mul (L ^ 2)) hFi
      measurableSet_Icc hpoint
  rw [MeasureTheory.integral_const_mul] at hi
  change L ^ 2 * (∫ x in B, G x - (5 / 4 : ℝ) * (A x * G x)) ≤ _ at hi
  rw [MeasureTheory.integral_sub hGi (hAG.const_mul _), MeasureTheory.integral_const_mul] at hi
  have hmass : (∫ x in B, G x) = M ^ d := by
    dsimp only [G, B]
    rw [cube_integral_prod, Finset.prod_const, Finset.card_univ]
    rfl
  have hmoment : M * (∫ x in B, A x * G x) = (d : ℝ) * P * M ^ d := cube_sum_prod_moment g hg
  have hi' := mul_le_mul_of_nonneg_left hi hM
  change M * (L ^ 2 * ((∫ x in B, G x) - (5 / 4 : ℝ) * ∫ x in B, A x * G x)) ≤ _ at hi'
  rw [hmass] at hi'
  calc
    _ = L ^ 2 * (M * M ^ d - (5 / 4 : ℝ) * (M * ∫ x in B, A x * G x)) := by
      rw [hmoment]
      ring
    _ = M * (L ^ 2 * (M ^ d - (5 / 4 : ℝ) * ∫ x in B, A x * G x)) := by ring
    _ ≤ _ := hi'

/-- Integrate the reciprocal of a positive affine denominator over a
nonnegative interval. -/
private theorem integral_recip_affine {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) :
    (∫ x in (0 : ℝ)..b, 1 / (1 + a * x)) = Real.log (1 + a * b) / a := by
  have hp {x : ℝ} (hx : 0 ≤ x) : 0 < 1 + a * x :=
    add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg ha.le hx)
  have hderiv (x : ℝ) (hx : x ∈ Set.uIcc 0 b) :
    HasDerivAt (fun t ↦ Real.log (1 + a * t) / a) (1 / (1 + a * x)) x := by
    rw [Set.uIcc_of_le hb] at hx
    have h : HasDerivAt (fun t : ℝ ↦ 1 + a * t) a x := by
      simpa only [mul_one, id_eq] using ((hasDerivAt_id x).const_mul a).const_add 1
    have hl := (h.log (hp hx.1).ne').div_const a
    rw [div_div, mul_comm (1 + a * x) a, ← div_div, div_self ha.ne'] at hl
    exact hl
  have hc : ContinuousOn (fun t : ℝ ↦ 1 / (1 + a * t)) (Set.Icc 0 b) :=
    continuousOn_const.div (continuous_const.add (continuous_id.const_mul a)).continuousOn
      (fun _ hx ↦ (hp hx.1).ne')
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hc.intervalIntegrable_of_Icc hb),
    mul_zero, add_zero, Real.log_one, zero_div, sub_zero]

/-- The squared reciprocal affine denominator has a rational primitive
on every nonnegative interval. -/
private theorem integral_sq_recip_affine {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) :
    (∫ x in (0 : ℝ)..b, (1 / (1 + a * x)) ^ 2) = b / (1 + a * b) := by
  have hp {x : ℝ} (hx : 0 ≤ x) : 0 < 1 + a * x :=
    add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg ha.le hx)
  have hderiv (x : ℝ) (hx : x ∈ Set.uIcc 0 b) :
    HasDerivAt (fun t ↦ t / (1 + a * t)) ((1 / (1 + a * x)) ^ 2) x := by
    rw [Set.uIcc_of_le hb] at hx
    have h : HasDerivAt (fun t : ℝ ↦ 1 + a * t) a x := by
      simpa only [mul_one, id_eq] using ((hasDerivAt_id x).const_mul a).const_add 1
    have hl := (hasDerivAt_id x).div h (hp hx.1).ne'
    rw [one_mul, id_eq, mul_comm x a, add_sub_cancel_right] at hl
    rw [one_div_pow]
    exact hl
  have hc : ContinuousOn (fun t : ℝ ↦ 1 / (1 + a * t)) (Set.Icc 0 b) :=
    continuousOn_const.div (continuous_const.add (continuous_id.const_mul a)).continuousOn
      (fun _ hx ↦ (hp hx.1).ne')
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((hc.pow 2).intervalIntegrable_of_Icc hb),
    zero_div, sub_zero]

/-- The smooth coordinate factor is bounded by the reciprocal affine
function on nonnegative inputs. -/
private theorem maynard_line_le_recip (k : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    maynardLine k t ≤ 1 / (1 + (k : ℝ) * Real.log k * t) :=
  div_le_div_of_nonneg_right (maynard_cutoff_unit _).2
    (add_nonneg zero_le_one (mul_nonneg (maynard_line_rate_nonneg k) ht))

/-- When the coordinate lies in the plateau of the smooth cutoff,
the coordinate factor is exactly reciprocal affine. -/
private theorem maynard_line_on_plateau (k : ℕ) {t : ℝ} (ht : t * Real.sqrt k ≤ 9 / 10) :
    maynardLine k t = 1 / (1 + (k : ℝ) * Real.log k * t) := by
  rw [maynardLine, maynard_cutoff_one ht]

/-- The part of the line where the coordinate cutoff is one supplies
a mass lower bound, and integration of the reciprocal square on the
full unit interval supplies the matching upper bound. -/
public theorem maynard_line_mass_bounds {k : ℕ} (hk : 1 < k) {b : ℝ} (hb : b ∈ Set.Icc 0 1)
    (hcut : b * Real.sqrt k ≤ 9 / 10) :
    let a := (k : ℝ) * Real.log k
    b / (1 + a * b) ≤ maynardLineMass k ∧ maynardLineMass k ≤ 1 / a := by
  intro a
  have ha : 0 < a :=
    mul_pos (Nat.cast_pos.mpr (zero_lt_one.trans hk)) (Real.log_pos (Nat.one_lt_cast.mpr hk))
  let f (t : ℝ) := maynardLine k t ^ 2
  have hf : ContinuousOn f (Set.Icc 0 1) :=
    ((maynard_line_continuousOn k).mono (fun _ (hx : _ ∈ Set.Icc (0 : ℝ) 1) ↦ hx.1)).pow _
  have hu : ContinuousOn (fun t : ℝ ↦ (1 / (1 + a * t)) ^ 2) (Set.Icc 0 1) :=
    (continuousOn_const.div (continuous_const.add (continuous_id.const_mul a)).continuousOn
          (fun _ (hx : _ ∈ Set.Icc (0 : ℝ) 1) ↦
            (add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg ha.le hx.1)).ne')).pow
      _
  have he : maynardLineMass k = ∫ t in (0 : ℝ)..1, f t := by
    rw [maynardLineMass, intervalIntegral.integral_of_le zero_le_one,
      MeasureTheory.integral_Icc_eq_integral_Ioc]
  rw [he]
  constructor
  · have h : (∫ t in (0 : ℝ)..b, f t) = b / (1 + a * b) := by
      rw [← integral_sq_recip_affine ha hb.1]
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [Set.uIcc_of_le hb.1] at ht
      change maynardLine k t ^ 2 = _
      rw [maynard_line_on_plateau k
          ((mul_le_mul_of_nonneg_right ht.2 (Real.sqrt_nonneg _)).trans hcut)]
    rw [← h]
    exact
      intervalIntegral.integral_mono_interval le_rfl hb.1 hb.2
        (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _) (hf.intervalIntegrable_of_Icc zero_le_one)
  · calc
      _ ≤ ∫ t in (0 : ℝ)..1, (1 / (1 + a * t)) ^ 2 :=
        intervalIntegral.integral_mono_on zero_le_one (hf.intervalIntegrable_of_Icc zero_le_one)
          (hu.intervalIntegrable_of_Icc zero_le_one) fun t ht ↦
          pow_le_pow_left₀ (maynard_line_nonneg k ht.1) (maynard_line_le_recip k ht.1) _
      _ = 1 / (1 + a) := by rw [integral_sq_recip_affine ha zero_le_one, mul_one]
      _ ≤ _ := div_le_div_of_nonneg_left zero_le_one ha (le_add_of_nonneg_left zero_le_one)

/-- The reciprocal integral on any segment inside the available
window and the coordinate plateau bounds the window integral below. -/
public theorem maynard_line_window_lower {k : ℕ} (hk : 1 < k) {b : ℝ} (hb : b ∈ Set.Icc 0 (1 / 10))
    (hcut : b * Real.sqrt k ≤ 9 / 10) :
    let a := (k : ℝ) * Real.log k
    Real.log (1 + a * b) / a ≤ maynardLineWindow k := by
  intro a
  have ha : 0 < a :=
    mul_pos (Nat.cast_pos.mpr (zero_lt_one.trans hk)) (Real.log_pos (Nat.one_lt_cast.mpr hk))
  have he : (∫ t in (0 : ℝ)..b, maynardLine k t) = Real.log (1 + a * b) / a := by
    rw [← integral_recip_affine ha hb.1]
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le hb.1] at ht
    exact
      maynard_line_on_plateau k ((mul_le_mul_of_nonneg_right ht.2 (Real.sqrt_nonneg _)).trans hcut)
  rw [← he, maynardLineWindow]
  have hc : ContinuousOn (maynardLine k) (Set.Icc 0 (1 / 10)) :=
    (maynard_line_continuousOn k).mono fun _ hx ↦ hx.1
  exact
    intervalIntegral.integral_mono_interval le_rfl hb.1 hb.2
      ((MeasureTheory.ae_restrict_iff' measurableSet_Ioc).mpr
        (Filter.Eventually.of_forall fun _ ht ↦ maynard_line_nonneg k ht.1.le))
      (hc.intervalIntegrable_of_Icc (by norm_num only))

/-- The first moment of the squared line factor is bounded by the
reciprocal affine integral up to the coordinate cutoff. -/
public theorem maynard_line_moment_upper {k : ℕ} (hk : 1 < k) :
    let a := (k : ℝ) * Real.log k
    let b := 1 / Real.sqrt (k : ℝ)
    maynardLineMoment k ≤ Real.log (1 + a * b) / a ^ 2 := by
  intro a b
  have hk' : (1 : ℝ) ≤ k := Nat.one_le_cast.mpr hk.le
  have ha : 0 < a :=
    mul_pos (Nat.cast_pos.mpr (zero_lt_one.trans hk)) (Real.log_pos (Nat.one_lt_cast.mpr hk))
  have hs : 1 ≤ Real.sqrt (k : ℝ) := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt hk'
  have hs₀ : 0 < Real.sqrt (k : ℝ) := zero_lt_one.trans_le hs
  have hb₀ : 0 ≤ b := one_div_nonneg.mpr hs₀.le
  have hb₁ : b ≤ 1 := div_le_one_of_le₀ hs hs₀.le
  let f (t : ℝ) := t * maynardLine k t ^ 2
  have hg : ContinuousOn (fun t : ℝ ↦ maynardLine k t ^ 2) (Set.Icc 0 1) :=
    ((maynard_line_continuousOn k).mono (fun _ (hx : _ ∈ Set.Icc (0 : ℝ) 1) ↦ hx.1)).pow 2
  have hc : ContinuousOn f (Set.Icc 0 1) := continuousOn_id.mul hg
  have h₁ : IntervalIntegrable f MeasureTheory.volume 0 b :=
    (hc.mono (Set.Icc_subset_Icc_right hb₁)).intervalIntegrable_of_Icc hb₀
  have h₂ : IntervalIntegrable f MeasureTheory.volume b 1 :=
    (hc.mono (Set.Icc_subset_Icc_left hb₀)).intervalIntegrable_of_Icc hb₁
  have htail : (∫ t in b..1, f t) = 0 := by
    refine
      (intervalIntegral.integral_congr (g := fun _ ↦ 0) ?_).trans intervalIntegral.integral_zero
    intro t ht
    rw [Set.uIcc_of_le hb₁] at ht
    have h : 1 ≤ t * Real.sqrt k := (div_le_iff₀ hs₀).mp ht.1
    simp only [f, maynardLine, maynard_cutoff_zero h, zero_div, zero_pow (by decide : 2 ≠ 0),
      mul_zero]
  have he : maynardLineMoment k = ∫ t in (0 : ℝ)..b, f t := by
    rw [maynardLineMoment, MeasureTheory.integral_Icc_eq_integral_Ioc, ←
      intervalIntegral.integral_of_le (by exact zero_le_one : (0 : ℝ) ≤ 1)]
    change (∫ t in (0 : ℝ)..1, f t) = _
    rw [← intervalIntegral.integral_add_adjacent_intervals h₁ h₂, htail, add_zero]
  have hu : ContinuousOn (fun t : ℝ ↦ (1 / a) * (1 / (1 + a * t))) (Set.Icc 0 b) :=
    continuousOn_const.mul
      (continuousOn_const.div (continuous_const.add (continuous_id.const_mul a)).continuousOn
        fun t ht ↦ (add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg ha.le ht.1)).ne')
  rw [he]
  calc
    _ ≤ ∫ t in (0 : ℝ)..b, (1 / a) * (1 / (1 + a * t)) := by
      refine intervalIntegral.integral_mono_on hb₀ h₁ (hu.intervalIntegrable_of_Icc hb₀) ?_
      intro t ht
      have ht' : 0 ≤ t := ht.1
      let u := 1 + a * t
      have hu₀ : 0 < u := add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg ha.le ht')
      calc
        _ ≤ t * (1 / u) ^ 2 :=
          mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (maynard_line_nonneg k ht') (maynard_line_le_recip k ht') _) ht'
        _ = (a * t / u) * ((1 / a) * (1 / u)) := by
          simp only [div_eq_mul_inv, one_mul, pow_two]
          calc
            _ = (a * a⁻¹) * (t * (u⁻¹ * u⁻¹)) := by rw [mul_inv_cancel₀ ha.ne', one_mul]
            _ = _ := by ring
        _ ≤ _ :=
          mul_le_of_le_one_left (mul_nonneg (one_div_nonneg.mpr ha.le) (one_div_nonneg.mpr hu₀.le))
            (div_le_one_of_le₀ (le_add_of_nonneg_left zero_le_one) hu₀.le)
    _ = _ := by
      rw [intervalIntegral.integral_const_mul, integral_recip_affine ha hb₀, pow_two]
      ring

/-- A bound on the squared line's first moment gives a lower bound on
each hit integral and compares their sum with the full profile integral.
The coefficient `β` is the fraction of product mass retained by the
first-moment estimate. -/
public theorem maynard_profile_ratio_bound {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {β : ℝ} (hβ : 0 ≤ β) :
    let k := Fintype.card ι
    let M := maynardLineMass k
    let P := maynardLineMoment k
    let L := maynardLineWindow k
    0 < M →
      (5 / 4 : ℝ) * ((k - 1 : ℕ) : ℝ) * P ≤ (1 - β) * M →
      (∀ m : ι, β * L ^ 2 * M ^ (k - 1) ≤ maynardHitOtherIntegral m) ∧
        (β * k * (L ^ 2 / M)) * maynardProfileIntegral ι ≤ ∑ m : ι, maynardHitOtherIntegral m := by
  intro k M P L hM hP
  have hcard (m : ι) : Fintype.card { i // i ≠ m } = k - 1 :=
    (Fintype.card_subtype_compl (· = m)).trans (congrArg (k - ·) (Fintype.card_subtype_eq m))
  have hJ (m : ι) : β * L ^ 2 * M ^ (k - 1) ≤ maynardHitOtherIntegral m := by
    have h := maynard_hit_mass_lower m
    dsimp only at h
    rw [hcard m] at h
    have he : β * M ≤ M - (5 / 4 : ℝ) * ((k - 1 : ℕ) : ℝ) * P := by
      linarith only [hP, sub_mul 1 β M, one_mul M]
    apply le_of_mul_le_mul_left _ hM
    calc
      _ = L ^ 2 * M ^ (k - 1) * (β * M) := by ring
      _ ≤ _ :=
        (mul_le_mul_of_nonneg_left he (mul_nonneg (sq_nonneg _) (pow_nonneg hM.le _))).trans h
  refine ⟨hJ, ?_⟩
  have hk : k - 1 + 1 = k := Nat.sub_add_cancel Fintype.card_pos
  have hs : (β * k * (L ^ 2 / M)) * M ^ k = (k : ℝ) * (β * L ^ 2 * M ^ (k - 1)) := by
    have hp : M ^ k = M ^ (k - 1) * M := by rw [← pow_succ, hk]
    rw [hp]
    calc
      (β * k * (L ^ 2 / M)) * (M ^ (k - 1) * M) = (β * k * M ^ (k - 1)) * ((L ^ 2 / M) * M) := by
        ring
      _ = _ := by
        rw [div_mul_cancel₀ _ hM.ne']; ring
  calc
    _ ≤ (β * k * (L ^ 2 / M)) * M ^ k :=
      mul_le_mul_of_nonneg_left (maynard_profile_mass_le ι)
        (mul_nonneg (mul_nonneg hβ (Nat.cast_nonneg _)) (div_nonneg (sq_nonneg _) hM.le))
    _ = ∑ _m : ι, β * L ^ 2 * M ^ (k - 1) := by
      rw [hs, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ _ := Finset.sum_le_sum fun m _ ↦ hJ m

/-- At large dimension a logarithmic cap on the truncated reciprocal
integral gives a growing ratio between the sum of hit integrals and the
full profile integral. Each individual hit integral is positive. -/
public theorem maynard_profile_ratio_log {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (hk : 25 ≤ Fintype.card ι) (hl : 4 ≤ Real.log (Fintype.card ι))
    (hcap :
      Real.log (1 + Real.sqrt (Fintype.card ι) * Real.log (Fintype.card ι)) ≤
        (3 / 5 : ℝ) * Real.log (Fintype.card ι)) :
    let k := Fintype.card ι
    let η := (1 / 10 : ℝ) * maynardLineWindow k ^ 2 * maynardLineMass k ^ (k - 1)
    0 < η ∧
      (∀ m : ι, η ≤ maynardHitOtherIntegral m) ∧
      (Real.log k / 40) * maynardProfileIntegral ι ≤ ∑ m : ι, maynardHitOtherIntegral m := by
  let k := Fintype.card ι
  let l := Real.log k
  let s := Real.sqrt (k : ℝ)
  let a := (k : ℝ) * l
  let b := 1 / (2 * s)
  let M := maynardLineMass k
  let P := maynardLineMoment k
  let L := maynardLineWindow k
  have hl₀ : 0 < l := lt_of_lt_of_le (by norm_num only) hl
  have hk₀ : (0 : ℝ) < k := Nat.cast_pos.mpr (lt_of_lt_of_le (by decide : 0 < 25) hk)
  have ha : 0 < a := mul_pos hk₀ hl₀
  have hs : 5 ≤ s := by
    have hk' : (25 : ℝ) ≤ k := by exact_mod_cast hk
    have h := Real.sqrt_le_sqrt hk'
    have hfive : Real.sqrt (25 : ℝ) = 5 := by
      rw [show (25 : ℝ) = 5 ^ 2 by norm_num only, Real.sqrt_sq (by norm_num only : (0 : ℝ) ≤ 5)]
    simpa only [hfive] using h
  have hs₀ : 0 < s := (by norm_num only : (0 : ℝ) < 5).trans_le hs
  have hb₀ : 0 < b := div_pos zero_lt_one (mul_pos zero_lt_two hs₀)
  have hb₁ : b ≤ 1 / 10 := by
    apply div_le_div_of_nonneg_left zero_le_one (by norm_num only : (0 : ℝ) < 10)
    linarith only [hs]
  have hab : a * b = s * l / 2 := by
    have he : s ^ 2 = (k : ℝ) := Real.sq_sqrt hk₀.le
    calc
      _ = (s * l) * s / (2 * s) := by
        dsimp only [a, b]
        rw [mul_one_div, ← he, pow_two]
        ring
      _ = _ := mul_div_mul_right _ _ hs₀.ne'
  have hbcut : b * s ≤ 9 / 10 := by
    have h : b * s = 1 / 2 := by
      dsimp only [b]
      rw [div_mul_eq_mul_div]
      exact mul_div_mul_right _ _ hs₀.ne'
    rw [h]
    norm_num only
  have hm :=
    maynard_line_mass_bounds (k := k) (b := b) (lt_of_lt_of_le (by decide : 1 < 25) hk)
      ⟨hb₀.le, hb₁.trans (by norm_num only)⟩ hbcut
  have hw :=
    maynard_line_window_lower (k := k) (b := b) (lt_of_lt_of_le (by decide : 1 < 25) hk)
      ⟨hb₀.le, hb₁⟩ hbcut
  have hp := maynard_line_moment_upper (k := k) (lt_of_lt_of_le (by decide : 1 < 25) hk)
  have hp₀ : 0 ≤ P := by
    unfold P maynardLineMoment
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
    exact intervalIntegral.integral_nonneg zero_le_one fun t ht ↦ mul_nonneg ht.1 (sq_nonneg _)
  have hM₀ : 0 < M :=
    (div_pos hb₀ (add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg ha.le hb₀.le))).trans_le hm.1
  have hM₁ : 10 / 11 ≤ a * M := by
    have hab₁ : 10 ≤ a * b := by
      rw [hab]
      have h := mul_le_mul hs hl (by norm_num only : (0 : ℝ) ≤ 4) hs₀.le
      linarith only [h]
    calc
      _ ≤ (a * b) / (1 + a * b) :=
        (le_div_iff₀ (add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg ha.le hb₀.le))).mpr
          (by linarith only [hab₁])
      _ = a * (b / (1 + a * b)) := mul_div_assoc _ _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left hm.1 ha.le
  have hP : ((k : ℝ) * a) * P ≤ 3 / 5 := by
    have he : a * (1 / s) = s * l := by
      have hs' : s ^ 2 = (k : ℝ) := Real.sq_sqrt hk₀.le
      calc
        _ = (s * l) * s / s := by
          dsimp only [a]; rw [mul_one_div, ← hs', pow_two]; ring
        _ = _ := mul_div_cancel_right₀ _ hs₀.ne'
    dsimp only at hp
    change P ≤ Real.log (1 + a * (1 / s)) / a ^ 2 at hp
    rw [he] at hp
    refine
      (mul_le_mul_of_nonneg_left (hp.trans (div_le_div_of_nonneg_right hcap (sq_nonneg a)))
            (mul_nonneg hk₀.le ha.le)).trans_eq
        ?_
    rw [← mul_div_assoc,
      show ((k : ℝ) * a) * (3 / 5 * l) = (3 / 5) * a ^ 2 by
        dsimp only [a]; ring,
      mul_div_cancel_right₀ _ (pow_ne_zero _ ha.ne')]
  have hbnd : (5 / 4 : ℝ) * ((k - 1 : ℕ) : ℝ) * P ≤ (1 - 1 / 10) * M := by
    apply le_of_mul_le_mul_left _ ha
    calc
      _ ≤ (5 / 4 : ℝ) * (((k : ℝ) * a) * P) := by
        have h := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le k 1)) hp₀
        have h' :=
          mul_le_mul_of_nonneg_left h (mul_nonneg ha.le (by norm_num only : (0 : ℝ) ≤ 5 / 4))
        linarith only [h']
      _ ≤ _ := by linarith only [hP, hM₁]
  have hL : l / (2 * a) ≤ L := by
    have hinside : s ≤ 1 + a * b := by
      rw [hab]
      have h : s * 4 ≤ s * l := mul_le_mul_of_nonneg_left hl hs₀.le
      linarith only [h, hs₀.le]
    have h := Real.log_le_log hs₀ hinside
    change Real.log (Real.sqrt (k : ℝ)) ≤ _ at h
    rw [Real.log_sqrt hk₀.le] at h
    calc
      _ = (l / 2) / a := by rw [div_div]
      _ ≤ _ := (div_le_div_of_nonneg_right h ha.le).trans hw
  obtain ⟨hJ, hratio⟩ :=
    maynard_profile_ratio_bound (ι := ι) (β := 1 / 10) (by norm_num only) hM₀ hbnd
  have hL₀ : 0 < L := (div_pos hl₀ (mul_pos zero_lt_two ha)).trans_le hL
  have hconst : l / 40 ≤ (1 / 10 : ℝ) * k * (L ^ 2 / M) := by
    rw [← mul_div_assoc]
    apply (le_div_iff₀ hM₀).mpr
    have he : (k : ℝ) * (l / (2 * a)) = 1 / 2 := by
      rw [← mul_div_assoc, show (k : ℝ) * l = a from rfl]
      simpa only [one_mul] using (mul_div_mul_right (1 : ℝ) 2 ha.ne')
    calc
      _ ≤ (l / 40) * (1 / a) :=
        mul_le_mul_of_nonneg_left hm.2 (div_nonneg hl₀.le (by norm_num only))
      _ = (1 / 10 : ℝ) * k * (l / (2 * a)) ^ 2 := by
        rw [pow_two, mul_assoc (1 / 10 : ℝ), ← mul_assoc (k : ℝ), he]
        ring
      _ ≤ _ :=
        mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (div_nonneg hl₀.le (mul_nonneg zero_le_two ha.le)) hL 2)
          (mul_nonneg (by norm_num only) hk₀.le)
  have hI : 0 ≤ maynardProfileIntegral ι := MeasureTheory.integral_nonneg fun _ ↦ sq_nonneg _
  exact
    ⟨mul_pos (mul_pos (by norm_num only) (pow_pos hL₀ _)) (pow_pos hM₀ _), hJ,
      (mul_le_mul_of_nonneg_right hconst hI).trans hratio⟩

/-- The logarithm of the affine denominator at the coordinate cutoff
is eventually at most three fifths of the dimension logarithm. -/
private theorem maynard_line_log_cap :
    ∀ᶠ x : ℝ in Filter.atTop,
      Real.log (1 + Real.sqrt x * Real.log x) ≤ (3 / 5 : ℝ) * Real.log x := by
  have hlog :=
    (isLittleO_log_rpow_rpow_atTop (1 : ℝ) (show (0 : ℝ) < 1 / 10 by norm_num only)).bound
      (show (0 : ℝ) < 1 / 2 by norm_num only)
  have hpow := (tendsto_rpow_atTop (show (0 : ℝ) < 3 / 5 by norm_num only)).eventually_ge_atTop 2
  filter_upwards [hlog, hpow, Filter.eventually_ge_atTop (1 : ℝ)] with x hl hp hx
  have hx₀ := zero_lt_one.trans_le hx
  have hl' : Real.log x ≤ (1 / 2 : ℝ) * x ^ (1 / 10 : ℝ) := by
    simpa only [Real.rpow_one, Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg hx),
      abs_of_nonneg (Real.rpow_nonneg hx₀.le _)] using hl
  have hh : Real.sqrt x * Real.log x ≤ (x ^ (3 / 5 : ℝ)) / 2 := by
    refine (mul_le_mul_of_nonneg_left hl' (Real.sqrt_nonneg x)).trans_eq ?_
    rw [mul_left_comm, Real.sqrt_eq_rpow, ← Real.rpow_add hx₀]
    have he : (1 / 2 : ℝ) + 1 / 10 = 3 / 5 := by norm_num only
    rw [he, one_div_mul_eq_div]
  have hb : 1 + Real.sqrt x * Real.log x ≤ x ^ (3 / 5 : ℝ) := by linarith only [hh, hp]
  have h :=
    Real.log_le_log
      (add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg (Real.sqrt_nonneg x) (Real.log_nonneg hx)))
      hb
  rwa [Real.log_rpow hx₀] at h

/-- The total hit-slice integral eventually exceeds any prescribed
multiple of the full profile integral, with all individual hit integrals
positive. The statement applies to any index type of that dimension. -/
public theorem maynard_profile_ratio_eventually (C : ℝ) :
    ∀ᶠ k : ℕ in Filter.atTop,
      ∃ η : ℝ,
        0 < η ∧
          ∀ (ι : Type*) [Fintype ι] [DecidableEq ι] [Nonempty ι],
            Fintype.card ι = k →
              (∀ m : ι, η ≤ maynardHitOtherIntegral m) ∧
                C * maynardProfileIntegral ι ≤ ∑ m : ι, maynardHitOtherIntegral m := by
  have hcast := tendsto_natCast_atTop_atTop (R := ℝ)
  have hl := Real.tendsto_log_atTop.comp hcast
  filter_upwards [hcast.eventually maynard_line_log_cap, hl.eventually_ge_atTop (max 4 (40 * C)),
    Filter.eventually_ge_atTop (25 : ℕ)] with k hcap hlog hk
  change max 4 (40 * C) ≤ Real.log (k : ℝ) at hlog
  have hlog₄ : 4 ≤ Real.log (k : ℝ) := (le_max_left _ _).trans hlog
  let η := (1 / 10 : ℝ) * maynardLineWindow k ^ 2 * maynardLineMass k ^ (k - 1)
  let _ : Nonempty (Fin k) := ⟨⟨0, (by decide : 0 < 25).trans_le hk⟩⟩
  have hf :=
    maynard_profile_ratio_log (ι := Fin k) (by simpa only [Fintype.card_fin] using hk)
      (by simpa only [Fintype.card_fin] using hlog₄) (by simpa only [Fintype.card_fin] using hcap)
  have hη : 0 < η := by simpa only [Fintype.card_fin, η] using hf.1
  refine ⟨η, hη, ?_⟩
  intro ι _ _ _ hι
  obtain ⟨_, hp, h⟩ :=
    maynard_profile_ratio_log (ι := ι) (hι.symm ▸ hk) (hι.symm ▸ hlog₄) (hι.symm ▸ hcap)
  have hb : C ≤ Real.log (Fintype.card ι) / 40 :=
    (le_div_iff₀ (by norm_num only)).mpr
      (by
        rw [hι, mul_comm C]; exact (le_max_right _ _).trans hlog)
  exact
    ⟨(by simpa only [hι, η] using hp),
      (mul_le_mul_of_nonneg_right hb (MeasureTheory.integral_nonneg fun _ ↦ sq_nonneg _)).trans h⟩

/-- For any positive divisor-cutoff exponent, choose a fixed dimension
large enough that the analytic part of the Larsen moment margin is
strictly positive. The error tolerance works for every index type of
that dimension. -/
public theorem maynard_profile_margin_eventually {ρ : ℝ} (hρ : 0 < ρ) :
    ∀ᶠ k : ℕ in Filter.atTop,
      ∃ ε δ : ℝ,
        0 < ε ∧
          0 < δ ∧
          ∀ (ι : Type*) [Fintype ι] [DecidableEq ι] [Nonempty ι],
            Fintype.card ι = k →
              (∀ m : ι, ε ≤ maynardHitOtherIntegral m) ∧
                δ ≤
                  ρ / 4 * (∑ m : ι, (maynardHitOtherIntegral m - ε)) -
                    4 * (maynardProfileIntegral ι + ε) := by
  filter_upwards [maynard_profile_ratio_eventually (20 / ρ),
    Filter.eventually_gt_atTop (0 : ℕ)] with k hk hk₀
  obtain ⟨η, hη, hk⟩ := hk
  let δ := ρ * k * η / 40
  let r := ρ / 4 * k + 4
  let ε := min η (δ / r)
  have hd : 0 < δ := div_pos (mul_pos (mul_pos hρ (Nat.cast_pos.mpr hk₀)) hη) (by norm_num only)
  have hr : 0 < r :=
    add_pos_of_nonneg_of_pos (mul_nonneg (div_nonneg hρ.le (by norm_num only)) (Nat.cast_nonneg _))
      (by norm_num only)
  refine ⟨ε, δ, lt_min hη (div_pos hd hr), hd, ?_⟩
  intro ι _ _ _ hι
  obtain ⟨hηi, hJ⟩ := hk ι hι
  let I := maynardProfileIntegral ι
  let S := ∑ m : ι, maynardHitOtherIntegral m
  refine ⟨fun m ↦ (min_le_left _ _).trans (hηi m), ?_⟩
  have hsum : (k : ℝ) * η ≤ S := by
    have h := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) ↦ hηi i)
    rw [Finset.sum_const, Finset.card_univ, hι, nsmul_eq_mul] at h
    exact h
  have hI : 4 * I ≤ (ρ / 5) * S := by
    have h := mul_le_mul_of_nonneg_left hJ (div_nonneg hρ.le (by norm_num only : (0 : ℝ) ≤ 5))
    have he : (ρ / 5) * (20 / ρ) = 4 := by
      rw [div_mul_div_comm, mul_comm (5 : ℝ), mul_div_mul_left _ _ hρ.ne']
      norm_num only
    rwa [← mul_assoc, he] at h
  have hv : 2 * δ ≤ (ρ / 4) * S - 4 * I := by
    have h := mul_le_mul_of_nonneg_left hsum (div_nonneg hρ.le (by norm_num only : (0 : ℝ) ≤ 20))
    dsimp only [δ]
    linarith only [h, hI]
  have he : r * ε ≤ δ :=
    (mul_le_mul_of_nonneg_left (min_le_right _ _) hr.le).trans_eq
      (by rw [mul_comm, div_mul_cancel₀ _ hr.ne'])
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, hι, nsmul_eq_mul]
  change δ ≤ (ρ / 4) * (S - k * ε) - 4 * (I + ε)
  dsimp only [r] at he
  linarith only [he, hv]

end PseudoPrime.AnalyticNumberTheory.AGP
