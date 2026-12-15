/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.QuarterInteriorDivided
import PseudoPrime.LLS.PaperStatements.TriangularNarrowCost

/-! # Interior comparison for a variable subgroup index -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- If the Fermat subgroup index is at least a positive threshold J and there
is no prime witness below r², the joint width-eight principal sum has the
stated upper bound under GRH. The unscaled principal cost is divided by J. -/
public theorem interior_principal_le {n : ℕ} [NeZero n] (hn : 1 < n) (ho : Odd n) {r J : ℝ}
    (hr : 0 < r) (hX : 1 ≤ r ^ 2) (hlog : Real.log (r ^ 2) ≤ 16) (hJ : 0 < J)
    (hi : J ≤ ((PrimeTest.fermatSubgroup n).index : ℝ))
    (hg : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis)
    (hnone :
      ¬∃ p : ℕ, p.Prime ∧ (p : ℝ) ≤ r ^ 2 ∧ ¬PrimeTest.StrongMillerRabinPass n (p : ZMod n)) :
    let K := LLS.PaperStatements.triangularMellinKernel (by norm_num only : (0 : ℝ) < 8)
    (∑ m ∈ Finset.Icc 1 ⌊r ^ 2⌋₊, (K.summand (1 : DirichletCharacter ℂ 1) (r ^ 2) m).re) +
        2 * (∑ m ∈ Finset.Icc 1 ⌊r ^ 2⌋₊, (K.summand (1 : DirichletCharacter ℂ 1) 1 m).re) ≤
      (32 - 2 * Real.log r) * Real.log n +
        (13700 * (r + r⁻¹) + 8800 * (Real.sqrt r + (Real.sqrt r)⁻¹) + 45000) / J := by
  have h :=
    quarter_interior_divided hn ho (a := 8) (by norm_num only) hX (by linarith only [hlog])
      (Real.log_nonneg (by exact_mod_cast hn.le)) le_rfl (by linarith only [hlog]) hg hnone
  have hsum := LLS.PaperStatements.triangular8_principal_sum_le hg.riemann hr
  have hcost : 0 ≤ 13700 * (r + r⁻¹) + 8800 * (Real.sqrt r + (Real.sqrt r)⁻¹) + (45000 : ℝ) := by
    have hs := Real.sqrt_nonneg r
    exact
      add_nonneg
        (add_nonneg (mul_nonneg (by norm_num only) (add_nonneg hr.le (inv_nonneg.mpr hr.le)))
          (mul_nonneg (by norm_num only) (add_nonneg hs (inv_nonneg.mpr hs))))
        (by norm_num only)
  have hdiv :=
    (div_le_div_of_nonneg_right hsum (hJ.trans_le hi).le).trans
      (div_le_div_of_nonneg_left hcost hJ hi)
  rw [Real.log_pow] at h
  norm_num only at h
  exact h.trans (add_le_add_right hdiv _)

end PseudoPrime.PrimeTestBounds.MillerRabin
