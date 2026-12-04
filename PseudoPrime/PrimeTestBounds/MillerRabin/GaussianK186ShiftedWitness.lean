/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.GaussianK186CheckedBudget
public import PseudoPrime.PrimeTestBounds.MillerRabin.GaussianK186ShiftedComparison
public import PseudoPrime.PrimeTestBounds.MillerRabin.QuarterJointPrimitive

/-! # Finite K186 witness at the translated cutoff -/

public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The twenty checked endpoint and curvature certificates give a strictly
positive unshifted margin throughout the closed cutoff interval. -/
private theorem k186_checked_gap_pos {x : ℝ} (hx : x ∈ Set.Icc (30 : ℝ) 61) :
    0 < k186FiniteGap x := by
  rw [k186_finite_gap_eq_residual]
  have hl := k186_gap_left_checked
  have hr := k186_gap_right_checked
  rw [k186_finite_gap_eq_residual] at hl hr
  exact
    k186_finite_pos_of_cells
      (fun i ↦
        gaussian_mid_cell_bounds (k186FiniteCell i) _ _ _ _ _ (hl i) (hr i)
          (fun _ h ↦ k186_gap_curv_checked i h))
      hx

/-- Under GRH every uniform triple in the finite interval has a rejecting
prime at the shifted K186 cutoff for any shift through 2.975 that leaves enough height. -/
theorem uniform_k186_shifted_2975 {n : ℕ} (hn : 1 < n) (ho : Odd n) (hu : UniformKorseltTriple n)
    (hGRH : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis) {s : ℝ}
    (hs : s ∈ Set.Icc 0 (119 / 40)) (hL : 7000000 + s ≤ Real.log n)
    (hU : Real.log n ≤ 30000000000000) :
    HasRejectingPrime n ((gaussianK186FarScale * (Real.log n - s)) ^ 2) := by
  let L := Real.log n - s
  let X := (gaussianK186FarScale * L) ^ 2
  have hlo : 7000000 ≤ L := by
    dsimp only [L]; linarith only [hL]
  have hup : L ≤ 30000000000000 := by
    dsimp only [L]; linarith only [hU, hs.1]
  have hx := k186_finite_cutoff_log hlo hup
  have hd := k186_direct_cutoff_domain hlo
  have hX : 0 < X := (by norm_num only : (0 : ℝ) < 1000000).trans_le hd.1
  have hρ : 0 < gaussianK186FarScale := by norm_num only [gaussianK186FarScale]
  have hy := mul_pos hρ ((by norm_num only : (0 : ℝ) < 7000000).trans_le hlo)
  have hb : Real.exp (Real.log X / 2) / gaussianK186FarScale + s = Real.log n := by
    dsimp only [X]
    rw [Real.log_pow, Nat.cast_ofNat, mul_div_cancel_left₀ _ (by norm_num only : (2 : ℝ) ≠ 0),
      Real.exp_log hy, mul_div_cancel_left₀ L hρ.ne']
    exact sub_add_cancel _ _
  have hc := k186_shifted_gap_2975 hGRH.riemann hx.1 hs
  dsimp only at hc
  rw [hb] at hc
  have hg := k186_checked_gap_pos hx
  obtain ⟨hi, hv⟩ := k186_comp_cert_caps
  have hf :=
    k186_finite_forward_le hGRH.riemann ((by norm_num only : (20 : ℝ) ≤ 30).trans hx.1)
      (k186_scaled_comp_of_cap (hi.trans (by norm_num only))) (hv.trans (by norm_num only))
  rw [Real.exp_log hX] at hf
  have hz : (profileCorrectionStart .k186 : ℝ) ≤ 5 + Real.log X := by
    simp only [profileCorrectionStart, Rat.cast_ofNat]
    linarith only [hd.2]
  apply uniform_gaussian_witness_from_factors hn ho hu
  intro p q r _ _ _ _ _ _ _ _ _ _ hprod hp hq hr
  by_contra h
  have hpass (l : ℕ) (hl : l.Prime) (hle : (l : ℝ) ≤ X) :
    PrimeTest.StrongMillerRabinPass n (l : ZMod n) :=
    Classical.byContradiction (fun hf ↦ h ⟨l, hl, hle, hf⟩)
  obtain ⟨_, _, _, hχ, _, _, _⟩ := pair_data_of_uniform_pass hn ho hu hprod hp hq hr X hpass
  have hcost := k186_direct_loss_le_finite hχ.1 hχ.2.1 hχ.2.2.1 hχ.2.2.2 (Real.log n) hX hd.2
  have hcomp := k186_direct_inequality_of_pass hGRH hn ho hu hprod hp hq hr hd.1 hd.2 hz hpass
  linarith only [hc, hg, hf, hcost, hcomp]

/-- The original uniform-triple witness for shifts through 2.97 follows
from the extended range. -/
theorem uniform_k186_shifted_witness {n : ℕ} (hn : 1 < n) (ho : Odd n) (hu : UniformKorseltTriple n)
    (hGRH : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis) {s : ℝ}
    (hs : s ∈ Set.Icc 0 (297 / 100)) (hL : 7000000 + s ≤ Real.log n)
    (hU : Real.log n ≤ 30000000000000) :
    HasRejectingPrime n ((gaussianK186FarScale * (Real.log n - s)) ^ 2) :=
  uniform_k186_shifted_2975 hn ho hu hGRH ⟨hs.1, hs.2.trans (by norm_num only)⟩ hL hU

/-- A nonnegative shift cap through 2.975 gives a witness in the finite
range, with the lower endpoint truncating the shift as needed. -/
private theorem k186_shifted_witness_cap {n : ℕ} (hn : 1 < n) (ho : Odd n) (hc : ¬n.Prime)
    (hGRH : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis) (hL : 7000002 ≤ Real.log n)
    (hU : Real.log n ≤ 30000000000000) {m : ℝ} (hm : m ∈ Set.Icc 0 (119 / 40)) :
    HasRejectingPrime n
      ((gaussianK186FarScale * (Real.log n - min m (Real.log n - 7000000))) ^ 2) := by
  let s := min m (Real.log n - 7000000)
  have hs : s ∈ Set.Icc 0 (119 / 40) :=
    ⟨le_min hm.1 (by linarith only [hL]), (min_le_left _ _).trans hm.2⟩
  have hlo : 7000000 + s ≤ Real.log n := by
    have h := min_le_right m (Real.log n - 7000000)
    linarith only [show s ≤ Real.log n - 7000000 from h]
  by_cases hu : UniformKorseltTriple n
  · exact uniform_k186_shifted_2975 hn ho hu hGRH hs hlo hU
  have hw : HasRejectingPrime n (1 / 4 * Real.log n ^ 2) :=
    quarter_nonuniform_high hn ho hc hu hGRH (by linarith only [hL])
  exact hw.mono (quarter_le_k186_shifted (by linarith only [hL]) (by linarith only [hs.2]))

/-- Under GRH, every odd composite in the finite K186 range has a rejecting
prime with shift 2.97, or the largest shift allowed by the lower endpoint.
The quarter bound covers the nonuniform cases. -/
theorem k186_shifted_witness {n : ℕ} (hn : 1 < n) (ho : Odd n) (hc : ¬n.Prime)
    (hGRH : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis) (hL : 7000002 ≤ Real.log n)
    (hU : Real.log n ≤ 30000000000000) :
    HasRejectingPrime n
      ((gaussianK186FarScale * (Real.log n - min (297 / 100) (Real.log n - 7000000))) ^ 2) :=
  k186_shifted_witness_cap hn ho hc hGRH hL hU ⟨by norm_num only, by norm_num only⟩

/-- The extended finite K186 witness for odd composites permits a shift
of 2.975 wherever the lower logarithmic cutoff permits it. -/
theorem k186_shifted_witness_2975 {n : ℕ} (hn : 1 < n) (ho : Odd n) (hc : ¬n.Prime)
    (hGRH : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis) (hL : 7000002 ≤ Real.log n)
    (hU : Real.log n ≤ 30000000000000) :
    HasRejectingPrime n
      ((gaussianK186FarScale * (Real.log n - min (119 / 40) (Real.log n - 7000000))) ^ 2) :=
  k186_shifted_witness_cap hn ho hc hGRH hL hU ⟨by norm_num only, le_rfl⟩

end PseudoPrime.PrimeTestBounds.MillerRabin
