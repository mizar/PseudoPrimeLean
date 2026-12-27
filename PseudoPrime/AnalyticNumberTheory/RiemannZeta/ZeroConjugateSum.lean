/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.ZeroCountConjugation

/-! # Conjugate-invariant finite sums over zeta zeros -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- Under RH, a real-valued conjugate-invariant weight on the finite zero
ledger has total sum twice its positive-height sum. The conjugation bijection
preserves the cutoff and the zero-free interval excludes real zeros. -/
theorem zero_sum_eq_two_positive (hRH : RiemannHypothesis) {T : ℝ} (hT : 0 ≤ T) (f : ℂ → ℝ)
    (hf : ∀ ρ ∈ zerosUpTo T, f ((starRingEnd ℂ) ρ) = f ρ) :
    (∑ ρ ∈ zerosUpTo T, f ρ) = 2 * ∑ ρ ∈ (zerosUpTo T).filter (fun ρ ↦ 0 < ρ.im), f ρ := by
  classical
  have hsplit := Finset.sum_filter_add_sum_filter_not (zerosUpTo T) (fun ρ : ℂ ↦ 0 < ρ.im) f
  rw [← hsplit]
  have heq :
    (∑ ρ ∈ (zerosUpTo T).filter (fun ρ ↦ ¬0 < ρ.im), f ρ) =
      ∑ ρ ∈ (zerosUpTo T).filter (fun ρ ↦ 0 < ρ.im), f ρ := by
    apply Finset.sum_bij (fun ρ _ ↦ (starRingEnd ℂ) ρ)
    · intro ρ hρ
      have hh := Finset.mem_filter.mp hρ
      have hz := (mem_zerosUpTo hT).1 hh.1
      have hgap := zero_height_gt_two_pi hRH hz.1 hz.2.1
      have hneg : ρ.im < 0 := by
        have hp : 0 < 2 * Real.pi := mul_pos (by norm_num only) Real.pi_pos
        have hnon : ρ.im ≠ 0 := by
          intro he
          rw [he, abs_zero] at hgap
          linarith only [hgap, hp]
        exact lt_of_le_of_ne (le_of_not_gt hh.2) hnon
      apply Finset.mem_filter.mpr
      constructor
      · apply (mem_zerosUpTo hT).2
        refine ⟨?_, ?_, ?_⟩
        · rw [riemannZeta_conj, hz.1, map_zero]
        · simpa only [Complex.conj_re] using hz.2.1
        · simpa only [Complex.conj_im, abs_neg] using hz.2.2
      · simpa only [Complex.conj_im] using neg_pos.mpr hneg
    · intro ρ hρ σ hσ h
      have hh := congrArg (starRingEnd ℂ) h
      simpa only [starRingEnd_self_apply] using hh
    · intro σ hσ
      refine ⟨(starRingEnd ℂ) σ, ?_, ?_⟩
      · have hh := Finset.mem_filter.mp hσ
        have hz := (mem_zerosUpTo hT).1 hh.1
        apply Finset.mem_filter.mpr
        constructor
        · apply (mem_zerosUpTo hT).2
          refine ⟨?_, ?_, ?_⟩
          · rw [riemannZeta_conj, hz.1, map_zero]
          · simpa only [Complex.conj_re] using hz.2.1
          · simpa only [Complex.conj_im, abs_neg] using hz.2.2
        · simp only [Complex.conj_im, not_lt]
          linarith only [hh.2]
      · exact starRingEnd_self_apply σ
    · intro ρ hρ
      exact (hf ρ (Finset.mem_filter.mp hρ).1).symm
  rw [heq]
  ring

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
