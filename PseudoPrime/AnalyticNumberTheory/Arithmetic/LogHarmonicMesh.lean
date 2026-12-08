/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Order.Interval.Set.Union

/-! # Harmonic quadrature on the normalized logarithmic mesh -/

namespace PseudoPrime.AnalyticNumberTheory.Arithmetic

/-- The point of the normalized logarithmic mesh at coordinate `j`.
For a cutoff `N + 1`, points zero through `N` cover the unit interval. -/
@[expose] public noncomputable def logMeshPoint (N j : ℕ) : ℝ :=
  Real.log ((j : ℝ) + 1) / Real.log ((N : ℝ) + 1)

/-- The length of a cell of the normalized logarithmic mesh. -/
@[expose] public noncomputable def logMeshLength (N j : ℕ) : ℝ :=
  logMeshPoint N (j + 1) - logMeshPoint N j

/-- The harmonic mass associated to the left end of a logarithmic cell. -/
@[expose] public noncomputable def logMeshHarmonic (N j : ℕ) : ℝ :=
  (1 / ((j : ℝ) + 1)) / Real.log ((N : ℝ) + 1)

/-- At a positive cutoff the logarithmic mesh increases. -/
public theorem log_mesh_mono {N : ℕ} (hN : 0 < N) : Monotone (logMeshPoint N) := by
  have hL : 0 < Real.log ((N : ℝ) + 1) := Real.log_pos
    (lt_add_of_pos_left 1 (Nat.cast_pos.mpr hN))
  intro i j hij
  exact div_le_div_of_nonneg_right
    (Real.log_le_log (by positivity) (add_le_add (Nat.cast_le.mpr hij) le_rfl)) hL.le

/-- The terminal mesh point is one. The positive cutoff avoids a zero
normalizing logarithm. -/
public theorem log_mesh_end {N : ℕ} (hN : 0 < N) : logMeshPoint N N = 1 := by
  have hL : 0 < Real.log ((N : ℝ) + 1) := Real.log_pos
    (lt_add_of_pos_left 1 (Nat.cast_pos.mpr hN))
  exact div_self hL.ne'

/-- All cell lengths add to one by telescoping. -/
public theorem log_mesh_length_sum {N : ℕ} (hN : 0 < N) :
    (∑ j ∈ Finset.range N, logMeshLength N j) = 1 := by
  rw [show (∑ j ∈ Finset.range N, logMeshLength N j) =
    logMeshPoint N N - logMeshPoint N 0 from Finset.sum_range_sub (logMeshPoint N) N,
    log_mesh_end hN]
  simp only [logMeshPoint, Nat.cast_zero, zero_add, Real.log_one, zero_div, sub_zero]

/-- The length of one logarithmic interval lies between the right and
left rectangle masses for the reciprocal function. -/
public theorem log_mesh_length_bounds {N : ℕ} (hN : 0 < N) (j : ℕ) :
    logMeshHarmonic N (j + 1) ≤ logMeshLength N j ∧
      logMeshLength N j ≤ logMeshHarmonic N j := by
  have hL : 0 < Real.log ((N : ℝ) + 1) := Real.log_pos
    (lt_add_of_pos_left 1 (Nat.cast_pos.mpr hN))
  let a : ℝ := (j : ℝ) + 1
  have ha : 0 < a := by dsimp [a]; positivity
  have hb : 0 < a + 1 := by positivity
  have hc := div_pos hb ha
  have hu : Real.log ((a + 1) / a) ≤ 1 / a := by
    calc
      _ ≤ (a + 1) / a - 1 := Real.log_le_sub_one_of_pos hc
      _ = _ := by rw [add_div, div_self ha.ne', add_sub_cancel_left]
  have hl : 1 / (a + 1) ≤ Real.log ((a + 1) / a) := by
    calc
      _ = 1 - ((a + 1) / a)⁻¹ := by
        rw [inv_div]
        calc
          _ = ((a + 1) - a) / (a + 1) := by rw [add_sub_cancel_left]
          _ = _ := by rw [sub_div, div_self hb.ne']
      _ ≤ _ := Real.one_sub_inv_le_log_of_pos hc
  have hmesh : logMeshLength N j = Real.log ((a + 1) / a) / Real.log ((N : ℝ) + 1) := by
    rw [logMeshLength, logMeshPoint, logMeshPoint, ← sub_div,
      Real.log_div hb.ne' ha.ne']
    simp only [a, Nat.cast_add, Nat.cast_one]
  have hmass : logMeshHarmonic N (j + 1) = (1 / (a + 1)) / Real.log ((N : ℝ) + 1) := by
    simp only [logMeshHarmonic, a, Nat.cast_add, Nat.cast_one]
  rw [hmesh, hmass]
  exact ⟨div_le_div_of_nonneg_right hl hL.le, div_le_div_of_nonneg_right hu hL.le⟩

/-- Total excess of left harmonic masses over logarithmic cell lengths.
The endpoint bounds telescope, leaving at most the first harmonic mass. -/
public theorem log_mesh_harmonic_excess {N : ℕ} (hN : 0 < N) :
    (∑ j ∈ Finset.range N, (logMeshHarmonic N j - logMeshLength N j)) ≤
      1 / Real.log ((N : ℝ) + 1) := by
  calc
    _ ≤ ∑ j ∈ Finset.range N, (logMeshHarmonic N j - logMeshHarmonic N (j + 1)) :=
      Finset.sum_le_sum fun j _ ↦ sub_le_sub_left (log_mesh_length_bounds hN j).1 _
    _ = logMeshHarmonic N 0 - logMeshHarmonic N N :=
      Finset.sum_range_sub' (logMeshHarmonic N) N
    _ ≤ _ := by
      have hL : 0 < Real.log ((N : ℝ) + 1) := Real.log_pos
        (lt_add_of_pos_left 1 (Nat.cast_pos.mpr hN))
      simp only [logMeshHarmonic, Nat.cast_zero, zero_add, div_one]
      exact sub_le_self _ (div_nonneg (div_nonneg zero_le_one (by positivity)) hL.le)

/-- A mesh cell is nonnegative and no longer than the first harmonic mass. -/
public theorem log_mesh_length_le {N : ℕ} (hN : 0 < N) (j : ℕ) :
    0 ≤ logMeshLength N j ∧ logMeshLength N j ≤ 1 / Real.log ((N : ℝ) + 1) := by
  refine ⟨sub_nonneg.mpr (log_mesh_mono hN (Nat.le_succ j)),
    (log_mesh_length_bounds hN j).2.trans ?_⟩
  have hL := (Real.log_pos (lt_add_of_pos_left 1 (Nat.cast_pos.mpr hN))).le
  exact div_le_div_of_nonneg_right ((div_le_one (by positivity)).mpr
    (le_add_of_nonneg_left (Nat.cast_nonneg j))) hL

/-- The logarithmic mesh boxes are the Cartesian products of the cells. -/
@[expose] public noncomputable def logMeshBox {ι : Type*} {N : ℕ} (j : ι → Fin N) :
    Set (ι → ℝ) :=
  Set.univ.pi fun i ↦ Set.Ioc (logMeshPoint N (j i).val) (logMeshPoint N ((j i).val + 1))

/-- All logarithmic mesh boxes lie in the unit cube with left faces open. -/
private theorem log_mesh_box_subset {ι : Type*} {N : ℕ} (hN : 0 < N) (j : ι → Fin N) :
    logMeshBox j ⊆ (Set.univ.pi fun _ : ι ↦ Set.Ioc (0 : ℝ) 1) := by
  intro x hx
  refine fun i _ ↦ ⟨?_, ?_⟩
  · have h := log_mesh_mono hN (Nat.zero_le (j i).val)
    rw [show logMeshPoint N 0 = 0 by simp only [logMeshPoint, Nat.cast_zero, zero_add,
      Real.log_one, zero_div]] at h
    exact h.trans_lt (hx i (Set.mem_univ _)).1
  · exact (hx i (Set.mem_univ _)).2.trans
      ((log_mesh_mono hN (j i).isLt).trans (log_mesh_end hN).le)

/-- The mesh boxes partition the half-open unit cube. Choose each cell
independently from the one-dimensional cover. -/
public theorem log_mesh_box_cover {ι : Type*} {N : ℕ} (hN : 0 < N) :
    (⋃ j : ι → Fin N, logMeshBox j) = (Set.univ.pi fun _ : ι ↦ Set.Ioc (0 : ℝ) 1) := by
  classical
  refine Set.Subset.antisymm (Set.iUnion_subset (log_mesh_box_subset hN)) ?_
  intro x hx
  have h (i : ι) : ∃ j : Fin N, x i ∈
      Set.Ioc (logMeshPoint N j.val) (logMeshPoint N (j.val + 1)) := by
    have hxi : x i ∈ Set.Ioc (logMeshPoint N 0) (logMeshPoint N N) := by
      rw [show logMeshPoint N 0 = 0 by simp only [logMeshPoint, Nat.cast_zero, zero_add,
        Real.log_one, zero_div], log_mesh_end hN]
      exact hx i (Set.mem_univ i)
    obtain ⟨j, hj, hcell⟩ := Set.mem_iUnion₂.mp
      (Ioc_subset_biUnion_Ioc N (logMeshPoint N) hxi)
    exact ⟨⟨j, Finset.mem_range.mp hj⟩, hcell⟩
  exact Set.mem_iUnion.mpr ⟨fun i ↦ (h i).choose, fun i _ ↦ (h i).choose_spec⟩

/-- Distinct mesh boxes are disjoint because some coordinate intervals
are disjoint. The half-open convention places each boundary in one cell. -/
public theorem log_mesh_box_disjoint {ι : Type*} {N : ℕ} (hN : 0 < N) :
    Pairwise (Function.onFun Disjoint (logMeshBox (ι := ι) (N := N))) := by
  intro j k hjk
  refine Set.disjoint_left.mpr fun x hj hk ↦ hjk ?_
  funext i
  have hji := hj i (Set.mem_univ _)
  have hki := hk i (Set.mem_univ _)
  apply le_antisymm
  · by_contra! hn
    exact (not_lt_of_ge (hki.2.trans (log_mesh_mono hN hn))) hji.1
  · by_contra! hn
    exact (not_lt_of_ge (hji.2.trans (log_mesh_mono hN hn))) hki.1

/-- The volume of a mesh box is the product of its cell lengths. -/
public theorem log_mesh_box_volume {ι : Type*} [Fintype ι] {N : ℕ}
    (hN : 0 < N) (j : ι → Fin N) :
    (MeasureTheory.volume (logMeshBox j)).toReal =
      ∏ i, logMeshLength N (j i).val := by
  exact Real.volume_pi_Ioc_toReal (fun i ↦ log_mesh_mono hN (Nat.le_succ (j i).val))

/-- The total one-dimensional harmonic mass is at most one plus the
reciprocal of the normalizing logarithm. -/
public theorem log_mesh_harmonic_sum_le {N : ℕ} (hN : 0 < N) :
    (∑ j : Fin N, logMeshHarmonic N j.val) ≤ 1 + 1 / Real.log ((N : ℝ) + 1) := by
  rw [Fin.sum_univ_eq_sum_range]
  have h := log_mesh_harmonic_excess hN
  rw [Finset.sum_sub_distrib, log_mesh_length_sum hN] at h
  exact (sub_le_iff_le_add.mp h).trans_eq (add_comm _ _)

/-- A box sample is at sup distance at most one mesh length from every
point of its box. -/
private theorem log_mesh_norm_le {ι : Type*} [Fintype ι] {N : ℕ} (hN : 0 < N)
    (j : ι → Fin N) {x : ι → ℝ} (hx : x ∈ logMeshBox j) :
    ‖x - (fun i ↦ logMeshPoint N (j i).val)‖ ≤ 1 / Real.log ((N : ℝ) + 1) := by
  have hL := (Real.log_pos (lt_add_of_pos_left 1 (Nat.cast_pos.mpr hN))).le
  apply (pi_norm_le_iff_of_nonneg (div_nonneg zero_le_one hL)).mpr
  intro i
  obtain ⟨hl, hu⟩ := hx i (Set.mem_univ i)
  change |x i - logMeshPoint N (j i).val| ≤ _
  rw [abs_of_nonneg (sub_nonneg.mpr hl.le)]
  exact (sub_le_sub_right hu _).trans (log_mesh_length_le hN (j i).val).2

/-- Normalized product harmonic sums approximate integration on the cube.
The harmonic excess is bounded independently of the sampled function,
and the spatial error is bounded by its Lipschitz constant times the mesh. -/
public theorem log_mesh_harmonic_integral {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ}
    (hN : 0 < N) {f : (ι → ℝ) → ℝ} {K : NNReal} {M : ℝ} (hM : 0 ≤ M)
    (hf : LipschitzOnWith K f (Set.Icc 0 1)) (hb : ∀ x ∈ Set.Icc 0 1, |f x| ≤ M) :
    let δ := 1 / Real.log ((N : ℝ) + 1)
    |(∑ j : ι → Fin N,
        f (fun i ↦ logMeshPoint N (j i).val) * ∏ i, logMeshHarmonic N (j i).val) -
      ∫ x in Set.univ.pi (fun _ : ι ↦ Set.Ioc (0 : ℝ) 1), f x| ≤
      M * ((1 + δ) ^ Fintype.card ι - 1) + (K : ℝ) * δ := by
  intro δ
  let X (j : ι → Fin N) (i : ι) := logMeshPoint N (j i).val
  let H (j : ι → Fin N) := ∏ i, logMeshHarmonic N (j i).val
  let L (j : ι → Fin N) := ∏ i, logMeshLength N (j i).val
  have hs (j : ι → Fin N) : X j ∈ Set.Icc 0 1 := by
    refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
    · change (0 : ℝ) ≤ X j i
      simpa only [logMeshPoint, Nat.cast_zero, zero_add, Real.log_one, zero_div, X] using
        log_mesh_mono hN (Nat.zero_le (j i).val)
    · exact (log_mesh_mono hN (j i).isLt.le).trans (log_mesh_end hN).le
  have hL (j : ι → Fin N) : 0 ≤ L j := Finset.prod_nonneg fun i _ ↦ (log_mesh_length_le hN _).1
  have hLH (j : ι → Fin N) : L j ≤ H j :=
    Finset.prod_le_prod₀ (fun i _ ↦ (log_mesh_length_le hN _).1)
      (fun i _ ↦ (log_mesh_length_bounds hN _).2)
  have hsumL : (∑ j, L j) = 1 := by
    change (∑ j : ι → Fin N, ∏ i, logMeshLength N (j i).val) = 1
    rw [← Fintype.prod_sum (fun (_ : ι) (j : Fin N) ↦ logMeshLength N j.val),
      Fin.sum_univ_eq_sum_range, log_mesh_length_sum hN, Finset.prod_const_one]
  have hsumH : (∑ j, H j) ≤ (1 + δ) ^ Fintype.card ι := by
    change (∑ j : ι → Fin N, ∏ i, logMeshHarmonic N (j i).val) ≤ _
    rw [← Fintype.prod_sum (fun (_ : ι) (j : Fin N) ↦ logMeshHarmonic N j.val),
      Finset.prod_const, Finset.card_univ]
    exact pow_le_pow_left₀ (Finset.sum_nonneg fun j _ ↦ by
      have hLpos := (Real.log_pos (lt_add_of_pos_left 1 (Nat.cast_pos.mpr hN))).le
      exact div_nonneg (div_nonneg zero_le_one (by positivity)) hLpos)
      (log_mesh_harmonic_sum_le hN) _
  have hsub (j : ι → Fin N) : logMeshBox j ⊆ Set.Icc 0 1 := by
    intro x hx
    have h := log_mesh_box_subset hN j hx
    exact ⟨fun i ↦ (h i (Set.mem_univ i)).1.le, fun i ↦ (h i (Set.mem_univ i)).2⟩
  have hi (j : ι → Fin N) : MeasureTheory.IntegrableOn f (logMeshBox j) :=
    (hf.continuousOn.integrableOn_compact isCompact_Icc).mono_set (hsub j)
  have hcell (j : ι → Fin N) :
      |f (X j) * L j - ∫ x in logMeshBox j, f x| ≤ ((K : ℝ) * δ) * L j := by
    have hμ : MeasureTheory.volume (logMeshBox j) < ⊤ :=
      (MeasureTheory.measure_mono (hsub j)).trans_lt (isCompact_Icc.measure_lt_top)
    have hnorm :
        ‖∫ x in logMeshBox j, (f (X j) - f x)‖ ≤
          ((K : ℝ) * δ) * MeasureTheory.volume.real (logMeshBox j) := by
      apply MeasureTheory.norm_setIntegral_le_of_norm_le_const hμ
      intro x hx
      have hdist := log_mesh_norm_le hN j hx
      rw [norm_sub_rev]
      exact (lipschitzOnWith_iff_norm_sub_le.mp hf (hsub j hx) (hs j)).trans
        (mul_le_mul_of_nonneg_left hdist K.coe_nonneg)
    rw [MeasureTheory.integral_sub (MeasureTheory.integrableOn_const hμ.ne) (hi j),
      MeasureTheory.setIntegral_const, smul_eq_mul, Real.norm_eq_abs,
      MeasureTheory.measureReal_def, log_mesh_box_volume hN j, mul_comm (L j) (f (X j))] at hnorm
    exact hnorm
  have hint :
      (∫ x in Set.univ.pi (fun _ : ι ↦ Set.Ioc (0 : ℝ) 1), f x) =
        ∑ j : ι → Fin N, ∫ x in logMeshBox j, f x := by
    rw [← log_mesh_box_cover hN]
    exact MeasureTheory.integral_iUnion_fintype
      (fun j ↦ MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioc) (log_mesh_box_disjoint hN) hi
  change |(∑ j, f (X j) * H j) - _| ≤ _
  rw [hint]
  calc
    _ ≤ |(∑ j, f (X j) * H j) - ∑ j, f (X j) * L j| +
        |(∑ j, f (X j) * L j) - ∑ j, ∫ x in logMeshBox j, f x| :=
      abs_sub_le _ _ _
    _ ≤ _ := by
      refine add_le_add ?_ ?_
      · rw [← Finset.sum_sub_distrib]
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        calc
          _ ≤ ∑ j, M * (H j - L j) := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            rw [← mul_sub, abs_mul, abs_of_nonneg (sub_nonneg.mpr (hLH j))]
            exact mul_le_mul_of_nonneg_right (hb _ (hs j)) (sub_nonneg.mpr (hLH j))
          _ ≤ _ := by
            rw [← Finset.mul_sum, Finset.sum_sub_distrib, hsumL]
            exact mul_le_mul_of_nonneg_left (sub_le_sub_right hsumH _) hM
      · rw [← Finset.sum_sub_distrib]
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        calc
          _ ≤ ∑ j, ((K : ℝ) * δ) * L j := Finset.sum_le_sum fun j _ ↦ hcell j
          _ = _ := by rw [← Finset.mul_sum, hsumL, mul_one]

end PseudoPrime.AnalyticNumberTheory.Arithmetic
