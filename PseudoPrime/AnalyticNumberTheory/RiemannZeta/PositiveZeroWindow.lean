/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.ZeroHeadPhase
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.ZeroConjugateSum
public import PseudoPrime.Analysis.HeightWindowSquare
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # A signed phase on positive zeros with multiplicities -/

@[expose] public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- The nontrivial zeros with ordinates in (0,T]. Filter the
two-sided finite set at T and keep multiplicity in the coefficients.
This single set suffices for the signed head and its moving windows. -/
noncomputable def positiveZeros (T : ℝ) : Finset ℂ :=
  (zerosUpTo T).filter (fun ρ => 0 < ρ.im)

/-- For a positive base y and a zero ρ of height γ > 0, use
m(ρ) γ Re(y^ρ / ρ) / √y. The factor γ cancels the reciprocal
in the later Abel identity and the weight includes all multiplicities.
On the critical line its magnitude is at most m(ρ). -/
noncomputable def positivePhase (y : ℝ) (ρ : ℂ) : ℝ :=
  (riemannZetaZeroMultiplicity ρ : ℝ) * (((y : ℂ) ^ ρ / ρ).re) * ρ.im / Real.sqrt y

/-- For y > 0 and T ≥ 0, the sum of the signed phase weights on (0,T].
The upper endpoint is included. This is the cumulative function in the
reciprocal-weight integral for the unsmoothed zero head. -/
noncomputable def positivePhaseSum (y T : ℝ) : ℝ :=
  ∑ ρ ∈ positiveZeros T, positivePhase y ρ

/-- For y > 0 and T,d > 0, take the real moving square of the phase
on positive zeros through T, normalized by (T+d)/d². The integral uses
a difference of two prefixes and controls the squared full phase sum. -/
noncomputable def positivePhaseMass (y T d : ℝ) : ℝ :=
  Analysis.heightWindowMass (positiveZeros T) Complex.im (positivePhase y) T d

/-- For nonnegative T the positive zero set consists exactly of
zeta zeros with nonnegative real part and ordinate in (0,T].
Remove the absolute value to compare prefixes with smaller heights. -/
theorem mem_positiveZeros {T : ℝ} (hT : 0 ≤ T) {ρ : ℂ} :
    ρ ∈ positiveZeros T ↔ riemannZeta ρ = 0 ∧ 0 ≤ ρ.re ∧ 0 < ρ.im ∧ ρ.im ≤ T := by
  rw [positiveZeros, Finset.mem_filter, mem_zerosUpTo hT]
  constructor
  · rintro ⟨⟨hz, hr, h⟩, hp⟩
    exact ⟨hz, hr, hp, (le_abs_self _).trans h⟩
  · rintro ⟨hz, hr, hp, h⟩
    exact ⟨⟨hz, hr, (abs_of_pos hp).le.trans h⟩, hp⟩

/-- For 0 ≤ t ≤ T, summing v up to t from the fixed ledger at T
gives the sum over the positive zeros at t. Use closed cutoffs to
preserve repeated zero contributions even at the endpoints. -/
theorem positiveZeros_prefix (v : ℂ → ℝ) {t T : ℝ} (ht : 0 ≤ t) (hT : t ≤ T) :
    Analysis.FiniteHeightAbel.heightPrefix (positiveZeros T) Complex.im v t =
      ∑ ρ ∈ positiveZeros t, v ρ := by
  rw [Analysis.FiniteHeightAbel.heightPrefix, ← Finset.sum_filter]
  refine Finset.sum_congr ?_ (fun _ _ => rfl)
  ext ρ
  rw [Finset.mem_filter, mem_positiveZeros ht, mem_positiveZeros (ht.trans hT)]
  exact
    ⟨fun h => ⟨h.1.1, h.1.2.1, h.1.2.2.1, h.2⟩, fun h =>
      ⟨⟨h.1, h.2.1, h.2.2.1, h.2.2.2.trans hT⟩, h.2.2.2⟩⟩

/-- For y positive and Re ρ = 1/2, the magnitude of the real
part of y^ρ/ρ times the positive ordinate is at most √y.
Use the complex norm first, then bound the ordinate by ‖ρ‖. -/
private theorem phase_cpow_bound {y : ℝ} {ρ : ℂ} (hy : 0 < y) (hr : ρ.re = 1 / 2) (hi : 0 < ρ.im) :
    |((y : ℂ) ^ ρ / ρ).re| * ρ.im ≤ Real.sqrt y := by
  have hi' := (le_abs_self ρ.im).trans (Complex.abs_im_le_norm ρ)
  apply (mul_le_mul_of_nonneg_right (Complex.abs_re_le_norm _) hi.le).trans
  rw [norm_div, Complex.norm_cpow_eq_rpow_re_of_pos hy, hr, ← Real.sqrt_eq_rpow, div_mul_eq_mul_div,
    div_le_iff₀ (hi.trans_le hi')]
  exact mul_le_mul_of_nonneg_left hi' (Real.sqrt_nonneg _)

/-- Under RH, at a positive zero through T ≥ 0 and with y > 0, the
phase coefficient has magnitude at most the multiplicity. Substitute
the critical real part and divide the pointwise bound by √y. -/
theorem abs_positivePhase_le (hRH : RiemannHypothesis) {y T : ℝ} (hy : 0 < y) (hT : 0 ≤ T) {ρ : ℂ}
    (hρ : ρ ∈ positiveZeros T) : |positivePhase y ρ| ≤ (riemannZetaZeroMultiplicity ρ : ℝ) := by
  have hz := (mem_positiveZeros hT).mp hρ
  have hr :=
    RiemannXi.xi_zero_re_eq_half_of_riemannHypothesis hRH
      (RiemannXi.xi_zero_of_zeta_zero_of_re_nonneg hz.1 hz.2.1)
  rw [positivePhase, abs_div, abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _),
    abs_of_pos hz.2.2.1, abs_of_nonneg (Real.sqrt_nonneg _), div_le_iff₀ (Real.sqrt_pos.mpr hy),
    mul_assoc]
  exact mul_le_mul_of_nonneg_left (phase_cpow_bound hy hr hz.2.2.1) (Nat.cast_nonneg _)

/-- For a zero counted at nonnegative height T, conjugation
preserves the multiplicity. Use RH to exclude the pole at 1
when pairing both the count and the signed zero sum. -/
theorem multiplicity_conj_upTo (hRH : RiemannHypothesis) {T : ℝ} (hT : 0 ≤ T) {ρ : ℂ}
    (hρ : ρ ∈ zerosUpTo T) :
    riemannZetaZeroMultiplicity ((starRingEnd ℂ) ρ) = riemannZetaZeroMultiplicity ρ := by
  have h := (mem_zerosUpTo hT).mp hρ
  have hr :=
    RiemannXi.xi_zero_re_eq_half_of_riemannHypothesis hRH
      (RiemannXi.xi_zero_of_zeta_zero_of_re_nonneg h.1 h.2.1)
  apply multiplicity_conj
  intro he
  rw [he, Complex.one_re] at hr
  norm_num only at hr

/-- For T ≥ 0 and RH, the total multiplicity on the positive
ledger equals the positive count. Pair the two-sided count under
conjugation without requiring a simple zero enumeration. -/
theorem sum_positiveZeros_eq_count (hRH : RiemannHypothesis) {T : ℝ} (hT : 0 ≤ T) :
    ∑ ρ ∈ positiveZeros T, (riemannZetaZeroMultiplicity ρ : ℝ) = positiveZeroCount T := by
  have h :=
    zero_sum_eq_two_positive hRH hT (fun ρ => (riemannZetaZeroMultiplicity ρ : ℝ))
      (fun _ hρ => congrArg Nat.cast (multiplicity_conj_upTo hRH hT hρ))
  rw [← zeroCount_eq_sum, zeroCount_eq_two_positive hRH hT] at h
  exact mul_left_cancel₀ (ne_of_gt zero_lt_two) h.symm

/-- For y > 0 and T ≥ 0 on RH the phase sum in absolute value
is at most the count of positive zeros, including multiplicities.
Combine the triangle inequality with the individual norm estimate. -/
theorem abs_positivePhaseSum_le_count (hRH : RiemannHypothesis) {y T : ℝ} (hy : 0 < y)
    (hT : 0 ≤ T) : |positivePhaseSum y T| ≤ positiveZeroCount T := by
  apply (Finset.abs_sum_le_sum_abs (positivePhase y) (positiveZeros T)).trans
  rw [← sum_positiveZeros_eq_count hRH hT]
  exact Finset.sum_le_sum fun _ hρ => abs_positivePhase_le hRH hy hT hρ

/-- For T ≥ 0 and d positive the phase sum is bounded by the
square root of the moving square. Use the support of the positive
zeros. This estimate needs neither simplicity nor RH. -/
theorem abs_positivePhaseSum_le_mass (y : ℝ) {T d : ℝ} (hT : 0 ≤ T) (hd : 0 < d) :
    |positivePhaseSum y T| ≤ Real.sqrt (positivePhaseMass y T d) := by
  apply Real.le_sqrt_of_sq_le
  rw [sq_abs]
  apply Analysis.sum_sq_le_heightWindowMass _ _ _ hT hd
  intro ρ hρ
  have h := (mem_positiveZeros hT).mp hρ
  exact ⟨h.2.2.1.le, h.2.2.2⟩

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
