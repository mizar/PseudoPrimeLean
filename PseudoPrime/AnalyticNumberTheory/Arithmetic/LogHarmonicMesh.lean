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
@[expose]
public noncomputable def logMeshPoint (N j : ℕ) : ℝ :=
  Real.log ((j : ℝ) + 1) / Real.log ((N : ℝ) + 1)

/-- The length of a cell of the normalized logarithmic mesh. -/
@[expose]
public noncomputable def logMeshLength (N j : ℕ) : ℝ :=
  logMeshPoint N (j + 1) - logMeshPoint N j

/-- The harmonic mass associated to the left end of a logarithmic cell. -/
@[expose]
public noncomputable def logMeshHarmonic (N j : ℕ) : ℝ :=
  (1 / ((j : ℝ) + 1)) / Real.log ((N : ℝ) + 1)

/-- At a positive cutoff the logarithmic mesh increases. -/
public theorem log_mesh_mono {N : ℕ} (hN : 0 < N) : Monotone (logMeshPoint N) := by
  have hL : 0 < Real.log ((N : ℝ) + 1) := Real.log_pos (lt_add_of_pos_left 1 (Nat.cast_pos.mpr hN))
  intro i j hij
  exact
    div_le_div_of_nonneg_right
      (Real.log_le_log (Nat.cast_add_one_pos i) (add_le_add (Nat.cast_le.mpr hij) le_rfl)) hL.le

/-- The terminal mesh point is one. The positive cutoff avoids a zero
normalizing logarithm. -/
public theorem log_mesh_end {N : ℕ} (hN : 0 < N) : logMeshPoint N N = 1 := by
  have hL : 0 < Real.log ((N : ℝ) + 1) := Real.log_pos (lt_add_of_pos_left 1 (Nat.cast_pos.mpr hN))
  exact div_self hL.ne'

/-- All cell lengths add to one by telescoping. -/
public theorem log_mesh_length_sum {N : ℕ} (hN : 0 < N) :
    (∑ j ∈ Finset.range N, logMeshLength N j) = 1 := by
  rw [show (∑ j ∈ Finset.range N, logMeshLength N j) = logMeshPoint N N - logMeshPoint N 0 from
      Finset.sum_range_sub (logMeshPoint N) N,
    log_mesh_end hN]
  simp only [logMeshPoint, Nat.cast_zero, zero_add, Real.log_one, zero_div, sub_zero]

/-- The length of one logarithmic interval lies between the right and
left rectangle masses for the reciprocal function. -/
public theorem log_mesh_length_bounds {N : ℕ} (hN : 0 < N) (j : ℕ) :
    logMeshHarmonic N (j + 1) ≤ logMeshLength N j ∧ logMeshLength N j ≤ logMeshHarmonic N j := by
  have hL : 0 < Real.log ((N : ℝ) + 1) := Real.log_pos (lt_add_of_pos_left 1 (Nat.cast_pos.mpr hN))
  let a : ℝ := (j : ℝ) + 1
  have ha : 0 < a := add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) zero_lt_one
  have hb : 0 < a + 1 := add_pos ha zero_lt_one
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
    rw [logMeshLength, logMeshPoint, logMeshPoint, ← sub_div, Real.log_div hb.ne' ha.ne']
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
    _ = logMeshHarmonic N 0 - logMeshHarmonic N N := Finset.sum_range_sub' (logMeshHarmonic N) N
    _ ≤ _ := by
      have hL : 0 < Real.log ((N : ℝ) + 1) :=
        Real.log_pos (lt_add_of_pos_left 1 (Nat.cast_pos.mpr hN))
      simp only [logMeshHarmonic, Nat.cast_zero, zero_add, div_one]
      exact sub_le_self _ (div_nonneg (div_nonneg zero_le_one (Nat.cast_add_one_pos N).le) hL.le)

/-- A mesh cell is nonnegative and no longer than the first harmonic mass. -/
public theorem log_mesh_length_le {N : ℕ} (hN : 0 < N) (j : ℕ) :
    0 ≤ logMeshLength N j ∧ logMeshLength N j ≤ 1 / Real.log ((N : ℝ) + 1) := by
  refine
    ⟨sub_nonneg.mpr (log_mesh_mono hN (Nat.le_succ j)), (log_mesh_length_bounds hN j).2.trans ?_⟩
  have hL := (Real.log_pos (lt_add_of_pos_left 1 (Nat.cast_pos.mpr hN))).le
  exact
    div_le_div_of_nonneg_right
      ((div_le_one (Nat.cast_add_one_pos j)).mpr (le_add_of_nonneg_left (Nat.cast_nonneg j))) hL

/-- The logarithmic mesh boxes are the Cartesian products of the cells. -/
@[expose]
public noncomputable def logMeshBox {ι : Type*} {N : ℕ} (j : ι → Fin N) : Set (ι → ℝ) :=
  Set.univ.pi fun i ↦ Set.Ioc (logMeshPoint N (j i).val) (logMeshPoint N ((j i).val + 1))

/-- All logarithmic mesh boxes lie in the unit cube with left faces open. -/
private theorem log_mesh_box_subset {ι : Type*} {N : ℕ} (hN : 0 < N) (j : ι → Fin N) :
    logMeshBox j ⊆ (Set.univ.pi fun _ : ι ↦ Set.Ioc (0 : ℝ) 1) := by
  intro x hx
  refine fun i _ ↦ ⟨?_, ?_⟩
  · have h := log_mesh_mono hN (Nat.zero_le (j i).val)
    rw [show logMeshPoint N 0 = 0 by
        simp only [logMeshPoint, Nat.cast_zero, zero_add, Real.log_one, zero_div]] at h
    exact h.trans_lt (hx i (Set.mem_univ _)).1
  · exact (hx i (Set.mem_univ _)).2.trans ((log_mesh_mono hN (j i).isLt).trans (log_mesh_end hN).le)

/-- The mesh boxes partition the half-open unit cube. Choose each cell
independently from the one-dimensional cover. -/
public theorem log_mesh_box_cover {ι : Type*} {N : ℕ} (hN : 0 < N) :
    (⋃ j : ι → Fin N, logMeshBox j) = (Set.univ.pi fun _ : ι ↦ Set.Ioc (0 : ℝ) 1) := by
  classical
  refine Set.Subset.antisymm (Set.iUnion_subset (log_mesh_box_subset hN)) ?_
  intro x hx
  have h (i : ι) :
    ∃ j : Fin N, x i ∈ Set.Ioc (logMeshPoint N j.val) (logMeshPoint N (j.val + 1)) := by
    have hxi : x i ∈ Set.Ioc (logMeshPoint N 0) (logMeshPoint N N) := by
      rw [show logMeshPoint N 0 = 0 by
          simp only [logMeshPoint, Nat.cast_zero, zero_add, Real.log_one, zero_div],
        log_mesh_end hN]
      exact hx i (Set.mem_univ i)
    obtain ⟨j, hj, hcell⟩ := Set.mem_iUnion₂.mp (Ioc_subset_biUnion_Ioc N (logMeshPoint N) hxi)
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
public theorem log_mesh_box_volume {ι : Type*} [Fintype ι] {N : ℕ} (hN : 0 < N) (j : ι → Fin N) :
    (MeasureTheory.volume (logMeshBox j)).toReal = ∏ i, logMeshLength N (j i).val := by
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
private theorem log_mesh_norm_le {ι : Type*} [Fintype ι] {N : ℕ} (hN : 0 < N) (j : ι → Fin N)
    {x : ι → ℝ} (hx : x ∈ logMeshBox j) :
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
    |(∑ j : ι → Fin N, f (fun i ↦ logMeshPoint N (j i).val) * ∏ i, logMeshHarmonic N (j i).val) -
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
    rw [← Fintype.prod_sum (fun (_ : ι) (j : Fin N) ↦ logMeshHarmonic N j.val), Finset.prod_const,
      Finset.card_univ]
    exact
      pow_le_pow_left₀
        (Finset.sum_nonneg fun j _ ↦ by
          have hLpos := (Real.log_pos (lt_add_of_pos_left 1 (Nat.cast_pos.mpr hN))).le
          exact div_nonneg (div_nonneg zero_le_one (Nat.cast_add_one_pos j.val).le) hLpos)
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
      exact
        (lipschitzOnWith_iff_norm_sub_le.mp hf (hsub j hx) (hs j)).trans
          (mul_le_mul_of_nonneg_left hdist K.coe_nonneg)
    rw [MeasureTheory.integral_sub (MeasureTheory.integrableOn_const hμ.ne) (hi j),
      MeasureTheory.setIntegral_const, smul_eq_mul, Real.norm_eq_abs, MeasureTheory.measureReal_def,
      log_mesh_box_volume hN j, mul_comm (L j) (f (X j))] at hnorm
    exact hnorm
  have hint :
    (∫ x in Set.univ.pi (fun _ : ι ↦ Set.Ioc (0 : ℝ) 1), f x) =
      ∑ j : ι → Fin N, ∫ x in logMeshBox j, f x := by
    rw [← log_mesh_box_cover hN]
    exact
      MeasureTheory.integral_iUnion_fintype
        (fun j ↦ MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioc) (log_mesh_box_disjoint hN) hi
  change |(∑ j, f (X j) * H j) - _| ≤ _
  rw [hint]
  calc
    _ ≤
        |(∑ j, f (X j) * H j) - ∑ j, f (X j) * L j| +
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

/-- The left rectangle on a unit-length or shorter interval has error
at most the Lipschitz constant times the interval length. -/
private theorem log_mesh_left_error {f : ℝ → ℝ} {K : NNReal} (hf : LipschitzOnWith K f (Set.Ici 0))
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hstep : b - a ≤ 1) :
    |f a * (b - a) - ∫ x in a..b, f x| ≤ (K : ℝ) * (b - a) := by
  have hi : IntervalIntegrable f MeasureTheory.volume a b :=
    (hf.continuousOn.mono
        (by
          rw [Set.uIcc_of_le hab]
          exact fun _ hx ↦ ha.trans hx.1)).intervalIntegrable
  rw [show f a * (b - a) = ∫ _ in a..b, f a by
      rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]]
  rw [← intervalIntegral.integral_sub intervalIntegrable_const hi]
  have h :=
    intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := b) (f := fun x ↦ f a - f x)
      (C := (K : ℝ)) ?_
  · rwa [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hab)] at h
  · intro x hx
    rw [Set.uIoc_of_le hab] at hx
    have hdist : |a - x| ≤ 1 := by
      rw [abs_of_nonpos (sub_nonpos.mpr hx.1.le), neg_sub]
      exact (sub_le_sub_right hx.2 a).trans hstep
    calc
      _ ≤ (K : ℝ) * ‖a - x‖ := lipschitzOnWith_iff_norm_sub_le.mp hf ha (ha.trans hx.1.le)
      _ ≤ _ := by
        rw [Real.norm_eq_abs]
        exact mul_le_of_le_one_right K.coe_nonneg hdist

/-- A shifted logarithmic mesh compares a weighted harmonic sum with the
integral between its first and last cell boundaries. The total
harmonic excess costs the uniform bound on the test function, and the
Lipschitz error costs the logarithmic length times its constant. -/
public theorem shifted_log_mesh_integral {f : ℝ → ℝ} {K : NNReal} {M : ℝ} (hM : 0 ≤ M)
    (hf : LipschitzOnWith K f (Set.Ici 0)) (hb : ∀ x, 0 ≤ x → |f x| ≤ M) (t : ℝ) (ht : 0 ≤ t)
    (N : ℕ) :
    |(∑ j ∈ Finset.range N, f (t + Real.log ((j : ℝ) + 1)) / ((j : ℝ) + 1)) -
          ∫ x in t..t + Real.log ((N : ℝ) + 1), f x| ≤
      M + (K : ℝ) * Real.log ((N : ℝ) + 1) := by
  let a (j : ℕ) := t + Real.log ((j : ℝ) + 1)
  let w (j : ℕ) := 1 / ((j : ℝ) + 1)
  let d (j : ℕ) := a (j + 1) - a j
  have hpos (j : ℕ) : 0 ≤ a j :=
    add_nonneg ht (Real.log_nonneg (le_add_of_nonneg_left (Nat.cast_nonneg j)))
  have hstep (j : ℕ) : w (j + 1) ≤ d j ∧ d j ≤ w j := by
    have hlog : 0 < Real.log (((1 : ℕ) : ℝ) + 1) := by
      rw [Nat.cast_one]
      exact Real.log_pos (by norm_num only)
    obtain ⟨hl, hu⟩ := log_mesh_length_bounds (N := 1) Nat.one_pos j
    change w (j + 1) / Real.log ((1 : ℕ) + 1 : ℝ) ≤ _ at hl
    change _ ≤ w j / Real.log ((1 : ℕ) + 1 : ℝ) at hu
    rw [logMeshLength, logMeshPoint, logMeshPoint, ← sub_div] at hl hu
    have he : d j = Real.log (((j + 1 : ℕ) : ℝ) + 1) - Real.log ((j : ℝ) + 1) := by
      dsimp only [d, a]
      ring
    rw [he]
    exact ⟨(div_le_div_iff_of_pos_right hlog).mp hl, (div_le_div_iff_of_pos_right hlog).mp hu⟩
  have hmono (j : ℕ) : a j ≤ a (j + 1) :=
    sub_nonneg.mp
      ((div_nonneg zero_le_one (add_nonneg (Nat.cast_nonneg _) zero_le_one)).trans (hstep j).1)
  have hone (j : ℕ) : d j ≤ 1 :=
    (hstep j).2.trans
      ((div_le_one (add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) zero_lt_one)).mpr
        (le_add_of_nonneg_left (Nat.cast_nonneg _)))
  have hzero : a 0 = t := by simp only [a, Nat.cast_zero, zero_add, Real.log_one, add_zero]
  have hint (j : ℕ) : IntervalIntegrable f MeasureTheory.volume (a j) (a (j + 1)) :=
    (hf.continuousOn.mono
        (by
          rw [Set.uIcc_of_le (hmono j)]
          exact fun _ hx ↦ (hpos j).trans hx.1)).intervalIntegrable
  have htel : (∫ x in t..a N, f x) = ∑ j ∈ Finset.range N, ∫ x in a j..a (j + 1), f x := by
    rw [intervalIntegral.sum_integral_adjacent_intervals (fun j _ ↦ hint j), hzero]
  have hexc : (∑ j ∈ Finset.range N, (w j - d j)) ≤ 1 := by
    calc
      _ ≤ ∑ j ∈ Finset.range N, (w j - w (j + 1)) :=
        Finset.sum_le_sum fun j _ ↦ sub_le_sub_left (hstep j).1 _
      _ = w 0 - w N := Finset.sum_range_sub' w N
      _ ≤ 1 := by
        have hw : 0 ≤ w N := div_nonneg zero_le_one (add_nonneg (Nat.cast_nonneg _) zero_le_one)
        have h0 : w 0 = 1 := by simp only [w, Nat.cast_zero, zero_add, div_one]
        rw [h0]
        exact sub_le_self _ hw
  have hlen : (∑ j ∈ Finset.range N, d j) = Real.log ((N : ℝ) + 1) := by
    rw [show (∑ j ∈ Finset.range N, d j) = a N - a 0 from Finset.sum_range_sub a N, hzero]
    exact add_sub_cancel_left t _
  change |(∑ j ∈ Finset.range N, f (a j) / ((j : ℝ) + 1)) - ∫ x in t..a N, f x| ≤ _
  rw [htel, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ j ∈ Finset.range N, (M * (w j - d j) + (K : ℝ) * d j) := by
      refine Finset.sum_le_sum fun j _ ↦ ?_
      have hcell := log_mesh_left_error hf (hpos j) (hmono j) (hone j)
      rw [div_eq_mul_one_div]
      change |f (a j) * w j - ∫ x in a j..a (j + 1), f x| ≤ _
      have heq :
        f (a j) * w j - (∫ x in a j..a (j + 1), f x) =
          f (a j) * (w j - d j) + (f (a j) * d j - ∫ x in a j..a (j + 1), f x) := by
        ring
      rw [heq]
      refine (abs_add_le _ _).trans (add_le_add ?_ hcell)
      rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr (hstep j).2)]
      exact mul_le_mul_of_nonneg_right (hb _ (hpos j)) (sub_nonneg.mpr (hstep j).2)
    _ ≤ _ := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hlen]
      exact add_le_add (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hexc hM) le_rfl

/-- A logarithmic harmonic sum with a multiplicative shift and product
cutoff approximates the unshifted integral up to `log L`. The missing
initial segment costs `M log d`, and the last cell overshoot costs at
most `M`. The estimate includes the empty sum when `L < d`. -/
public theorem log_harmonic_cutoff_integral {f : ℝ → ℝ} {K : NNReal} {M : ℝ} (hM : 0 ≤ M)
    (hf : LipschitzOnWith K f (Set.Ici 0)) (hb : ∀ x, 0 ≤ x → |f x| ≤ M) {d L : ℕ} (hd : 0 < d)
    (hL : 0 < L) :
    |(∑ b ∈ Finset.Icc 1 L with d * b ≤ L, f (Real.log ((d * b : ℕ) : ℝ)) / (b : ℝ)) -
          ∫ x in 0..Real.log L, f x| ≤
      M * (2 + Real.log d) + (K : ℝ) * (1 + Real.log L) := by
  let N := L / d
  let t := Real.log d
  let u := Real.log L
  let v := t + Real.log ((N : ℝ) + 1)
  have ht : 0 ≤ t := Real.log_natCast_nonneg _
  have hu : 0 ≤ u := Real.log_natCast_nonneg _
  have hi {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) : IntervalIntegrable f MeasureTheory.volume a b :=
    (hf.continuousOn.mono
        (by
          rw [Set.uIcc_of_le hab]
          exact fun _ hx ↦ ha.trans hx.1)).intervalIntegrable
  have hbound {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) : |∫ x in a..b, f x| ≤ M * (b - a) := by
    have h :=
      intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := b) (f := f) (C := M)
        (fun x hx ↦ by
          rw [Set.uIoc_of_le hab] at hx
          rw [Real.norm_eq_abs]
          exact hb x (ha.trans hx.1.le))
    rwa [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hab)] at h
  have hset : (Finset.Icc 1 L).filter (fun b ↦ d * b ≤ L) = Finset.Icc 1 N := by
    ext b
    simp only [Finset.mem_filter, Finset.mem_Icc]
    constructor
    · intro h
      exact
        ⟨h.1.1,
          (Nat.le_div_iff_mul_le hd).mpr
            (by
              rw [mul_comm]; exact h.2)⟩
    · intro h
      exact
        ⟨⟨h.1, h.2.trans (Nat.div_le_self _ _)⟩, by
          rw [mul_comm]; exact (Nat.le_div_iff_mul_le hd).mp h.2⟩
  rw [hset]
  by_cases h : d ≤ L
  · have htu : t ≤ u := Real.log_le_log (Nat.cast_pos.mpr hd) (Nat.cast_le.mpr h)
    have hvlog : v = Real.log ((d * (N + 1) : ℕ) : ℝ) := by
      simp only [v, t, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      rw [Real.log_mul (Nat.cast_ne_zero.mpr hd.ne') ((Nat.cast_add_one_pos N).ne')]
    have huv : u ≤ v := by
      rw [hvlog]
      apply Real.log_le_log (Nat.cast_pos.mpr hL)
      apply Nat.cast_le.mpr
      rw [Nat.mul_add, Nat.mul_one, mul_comm d N]
      exact (Nat.lt_div_mul_add hd).le
    have hvu : v - u ≤ 1 := by
      have hprod : d * (N + 1) ≤ 2 * L := by
        rw [Nat.mul_add, Nat.mul_one, mul_comm d N, two_mul]
        exact add_le_add (Nat.div_mul_le_self _ _) h
      have he :=
        Real.log_le_log (Nat.cast_pos.mpr (Nat.mul_pos hd (Nat.succ_pos N))) (Nat.cast_le.mpr hprod)
      rw [← hvlog, Nat.cast_mul, Nat.cast_ofNat,
        Real.log_mul (by norm_num only) (Nat.cast_ne_zero.mpr hL.ne')] at he
      have hlog : Real.log (2 : ℝ) ≤ 1 := by
        simpa only [Nat.cast_ofNat, show (2 : ℝ) - 1 = 1 by norm_num only] using
          Real.log_le_sub_one_of_pos (by norm_num only : 0 < (2 : ℝ))
      exact sub_le_iff_le_add.mpr (he.trans (add_le_add hlog le_rfl))
    have hn : Real.log ((N : ℝ) + 1) ≤ 1 + u := by
      rw [show Real.log ((N : ℝ) + 1) = v - t from (add_sub_cancel_left t _).symm]
      calc
        _ ≤ v := sub_le_self _ ht
        _ ≤ 1 + u := (sub_le_iff_le_add.mp hvu)
    have hsum :
      (∑ b ∈ Finset.Icc 1 N, f (Real.log ((d * b : ℕ) : ℝ)) / (b : ℝ)) =
        ∑ j ∈ Finset.range N, f (t + Real.log ((j : ℝ) + 1)) / ((j : ℝ) + 1) := by
      rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Nat.add_comm 1 j, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
        Real.log_mul (Nat.cast_ne_zero.mpr hd.ne') ((Nat.cast_add_one_pos j).ne')]
    have hend : |(∫ x in t..v, f x) - ∫ x in 0..u, f x| ≤ M * (1 + t) := by
      rw [← intervalIntegral.integral_add_adjacent_intervals (hi ht htu) (hi hu huv), ←
        intervalIntegral.integral_add_adjacent_intervals (hi le_rfl ht) (hi ht htu)]
      have he :
        ((∫ x in t..u, f x) + ∫ x in u..v, f x) - ((∫ x in 0..t, f x) + ∫ x in t..u, f x) =
          (∫ x in u..v, f x) - ∫ x in 0..t, f x := by
        ring
      rw [he]
      refine (abs_sub _ _).trans ?_
      rw [mul_add, mul_one]
      exact
        add_le_add ((hbound hu huv).trans (mul_le_of_le_one_right hM hvu))
          (by simpa only [sub_zero] using hbound le_rfl ht)
    rw [hsum]
    calc
      _ ≤
          |(∑ j ∈ Finset.range N, f (t + Real.log ((j : ℝ) + 1)) / ((j : ℝ) + 1)) -
                ∫ x in t..v, f x| +
            |(∫ x in t..v, f x) - ∫ x in 0..u, f x| :=
        abs_sub_le _ _ _
      _ ≤ (M + (K : ℝ) * Real.log ((N : ℝ) + 1)) + M * (1 + t) :=
        add_le_add (shifted_log_mesh_integral hM hf hb t ht N) hend
      _ ≤ _ := by
        have hh := mul_le_mul_of_nonneg_left hn K.coe_nonneg
        change _ ≤ M * (2 + t) + (K : ℝ) * (1 + u)
        linarith only [hh]
  · have hN : N = 0 := Nat.div_eq_of_lt (lt_of_not_ge h)
    rw [hN, Finset.Icc_eq_empty_of_lt (by decide : 0 < 1), Finset.sum_empty, zero_sub, abs_neg]
    have hut : u ≤ t :=
      Real.log_le_log (Nat.cast_pos.mpr hL) (Nat.cast_le.mpr (le_of_lt (lt_of_not_ge h)))
    calc
      _ ≤ M * (u - 0) := hbound le_rfl hu
      _ ≤ M * (2 + t) := mul_le_mul_of_nonneg_left (by linarith only [hut]) hM
      _ ≤ _ := le_add_of_nonneg_right (mul_nonneg K.coe_nonneg (add_nonneg zero_le_one hu))

/-- Approximate the normalized product harmonic sum of a bounded
Lipschitz function on the unit cube by its integral. The positive
integers sampled in each coordinate are at most `N` with scale `N+1`. -/
public theorem log_harmonic_box_integral {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ}
    (hN : 0 < N) {f : (ι → ℝ) → ℝ} {K : NNReal} (hK : LipschitzOnWith K f (Set.Icc 0 1))
    (hb : ∀ x ∈ Set.Icc 0 1, |f x| ≤ 1) :
    let R := N + 1
    let δ := 1 / Real.log (R : ℝ)
    |(∑ r ∈ Fintype.piFinset (fun _ : ι ↦ Finset.Icc 1 N),
              f (fun i ↦ Real.log (r i) / Real.log R) / ((∏ i, r i : ℕ) : ℝ)) /
            (Real.log R) ^ Fintype.card ι -
          ∫ x in (Set.Icc 0 1 : Set (ι → ℝ)), f x| ≤
      (1 + δ) ^ Fintype.card ι - 1 + (K : ℝ) * δ := by
  intro R δ
  let D := Fintype.piFinset (fun _ : ι ↦ Finset.Icc 1 N)
  let z (j : ι → Fin N) (i : ι) := (j i).val + 1
  have hindex :
    (∑ j : ι → Fin N, f (fun i ↦ Real.log (z j i) / Real.log R) / ((∏ i, z j i : ℕ) : ℝ)) =
      ∑ r ∈ D, f (fun i ↦ Real.log (r i) / Real.log R) / ((∏ i, r i : ℕ) : ℝ) := by
    refine
      Finset.sum_bij (fun j _ ↦ z j) (fun j _ ↦ ?_) (fun j _ j' _ h ↦ ?_) (fun r hr ↦ ?_)
        (fun _ _ ↦ rfl)
    · exact Fintype.mem_piFinset.mpr fun i ↦ Finset.mem_Icc.mpr ⟨Nat.succ_pos _, (j i).isLt⟩
    · funext i
      exact Fin.ext (Nat.add_right_cancel (congrFun h i))
    · have hr' (i : ι) := Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hr i)
      refine
        ⟨fun i ↦
          ⟨r i - 1, Nat.sub_lt_of_pos_le (by decide : 0 < 1) (hr' i).1 |>.trans_le (hr' i).2⟩,
          Finset.mem_univ _, ?_⟩
      exact funext fun i ↦ Nat.sub_add_cancel (hr' i).1
  have hsum :
    (∑ j : ι → Fin N, f (fun i ↦ logMeshPoint N (j i).val) * ∏ i, logMeshHarmonic N (j i).val) =
      (∑ j : ι → Fin N, f (fun i ↦ Real.log (z j i) / Real.log R) / ((∏ i, z j i : ℕ) : ℝ)) /
        (Real.log R) ^ Fintype.card ι := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [logMeshHarmonic, logMeshPoint, z, R, Nat.cast_add, Nat.cast_one,
      Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Nat.cast_prod]
    ring
  have h := log_mesh_harmonic_integral hN zero_le_one hK hb
  dsimp only at h
  have hi :
    (∫ x in Set.univ.pi (fun _ : ι ↦ Set.Ioc (0 : ℝ) 1), f x) =
      ∫ x in (Set.Icc 0 1 : Set (ι → ℝ)), f x := by
    exact
      MeasureTheory.setIntegral_congr_set
        (MeasureTheory.Measure.univ_pi_Ioc_ae_eq_Icc (μ := fun _ : ι ↦
          (MeasureTheory.volume : MeasureTheory.Measure ℝ)) (f := (0 : ι → ℝ)) (g := (1 : ι → ℝ)))
  rw [hsum, hindex, hi] at h
  simpa only [R, δ, Nat.cast_add, Nat.cast_one, one_mul] using h

end PseudoPrime.AnalyticNumberTheory.Arithmetic
