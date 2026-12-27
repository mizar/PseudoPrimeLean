/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.Analysis.PhasePower
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # A positive lag for a real cosine sum -/

@[expose] public section

namespace PseudoPrime.Analysis

variable {ι : Type*} [Fintype ι]

/-- For real weights b and frequencies a, evaluate the real cosine sum
at u. Symmetrizing its frequencies allows a power estimate while keeping
one real value for the subsequent centered secant argument. -/
noncomputable def phaseCosine (b a : ι → ℝ) (u : ℝ) : ℝ :=
  ∑ i, b i * Real.cos (u * a i)

/-- Two opposite exponential terms of equal half weight give one real
cosine. Use evenness and oddness in Euler's formula to pass from a
doubled spectrum to the original cosine sum. -/
private theorem phase_cosine_pair (b u a : ℝ) :
    ((b / 2 : ℝ) : ℂ) * Complex.exp ((u * a : ℝ) * Complex.I) +
        ((b / 2 : ℝ) : ℂ) * Complex.exp ((u * -a : ℝ) * Complex.I) =
      ((b * Real.cos (u * a) : ℝ) : ℂ) := by
  rw [mul_neg, Complex.ofReal_neg, Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg,
    Complex.sin_neg, Complex.ofReal_div, Complex.ofReal_ofNat, Complex.ofReal_mul b,
    Complex.ofReal_cos]
  ring

/-- Nonnegative weights b extend to the positive and negative copies
of each frequency with half weight on each. The total stays fixed and
the resulting complex exponential sum agrees with the real cosine sum
at every argument. Use the two-summand identity inside a finite sum. -/
private theorem phase_cosine_spectrum (b a : ι → ℝ) (hb : ∀ i, 0 ≤ b i) :
    ∃ w r : ι ⊕ ι → ℝ,
      (∀ s, 0 ≤ w s) ∧
        (∑ s, w s) = ∑ i, b i ∧ ∀ u, phaseExponential w r u = (phaseCosine b a u : ℂ) := by
  refine ⟨Sum.elim (fun i => b i / 2) (fun i => b i / 2), Sum.elim a (fun i => -a i), ?_, ?_, ?_⟩
  · rintro (i | i) <;> exact div_nonneg (hb i) zero_le_two
  · rw [Fintype.sum_sum_type, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun i _ => add_halves (b i))
  · intro u
    rw [phaseExponential, Fintype.sum_sum_type, ← Finset.sum_add_distrib, phaseCosine,
      Complex.ofReal_sum]
    exact Finset.sum_congr rfl (fun i _ => phase_cosine_pair (b i) u (a i))

/-- For m frequencies and nonnegative weights of total B > 0, some
positive multiple dq up to the lag limit D = 2 binomial(2m+k−1,k)
satisfies B^(2k) < D |C(dq)|^(2k). Apply the multinomial Gram bound
to the doubled spectrum, with no distinctness or spacing hypothesis. -/
theorem exists_cosine_power_lag (b a : ι → ℝ) (q : ℝ) (hb : ∀ i, 0 ≤ b i) (hs : 0 < ∑ i, b i)
    (k : ℕ) :
    ∃ d : ℕ,
      1 ≤ d ∧
        d ≤ phaseLagLimit (2 * Fintype.card ι) k ∧
        (∑ i, b i) ^ (k * 2) <
          (phaseLagLimit (2 * Fintype.card ι) k : ℝ) * |phaseCosine b a (d * q)| ^ (k * 2) := by
  obtain ⟨w, r, hw, he, hp⟩ := phase_cosine_spectrum b a hb
  have hpos : 0 < ∑ s, w s := he.symm ▸ hs
  obtain ⟨d, hd, hu, hg⟩ := exists_phase_power_lag w r q hw hpos k
  rw [Fintype.card_sum, ← two_mul] at hu
  rw [he, Fintype.card_sum, ← two_mul, hp, Complex.norm_real, Real.norm_eq_abs] at hg
  exact ⟨d, hd, hu, hg⟩

end PseudoPrime.Analysis
