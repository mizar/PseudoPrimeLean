/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.LLS.PaperStatements.MellinKernelBounds

/-! # Signed arithmetic averages for triangular zero budgets -/

@[expose] public section

namespace PseudoPrime.LLS.PaperStatements.MellinKernel

/-- At positive scale, replacing a complex Dirichlet character by its inverse
does not change the arithmetic summand's real part. Use conjugate character
values and the real inverse Mellin transform. This preserves signed averages. -/
theorem summand_inv_re_eq (K : MellinKernel) {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {x : ℝ}
    (hx : 0 < x) (n : ℕ) : (K.summand χ⁻¹ x n).re = (K.summand χ x n).re := by
  by_cases hn : n = 0
  · simp only [summand, hn, ite_true, Complex.zero_re]
  · have hu : 0 < (n : ℝ) / x := div_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)) hx
    have hi : (K.transform ((n : ℝ) / x)).im = 0 := K.mellin_real _ hu
    rw [summand, summand, ite_eq_right hn, ite_eq_right hn, ← MulChar.star_apply']
    simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      sub_zero, hi, mul_zero, Complex.star_def, Complex.conj_re]

end PseudoPrime.LLS.PaperStatements.MellinKernel

namespace PseudoPrime.LLS.PaperStatements.MellinKernel

/-- At positive scale, the inverse character arithmetic series has the same
real part as the original series. Commute the continuous real-part map with
the summable series and apply the term identity. This removes inverse terms
from signed zero-mass budgets. -/
theorem tsum_summand_inv_re_eq (K : MellinKernel) {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {x : ℝ} (hx : 0 < x) : (∑' n : ℕ, K.summand χ⁻¹ x n).re = (∑' n : ℕ, K.summand χ x n).re := by
  change Complex.reCLM (∑' n : ℕ, K.summand χ⁻¹ x n) = Complex.reCLM (∑' n : ℕ, K.summand χ x n)
  rw [Complex.reCLM.map_tsum (summable_summand K χ⁻¹ hx),
    Complex.reCLM.map_tsum (summable_summand K χ hx)]
  exact tsum_congr (summand_inv_re_eq K χ hx)

end PseudoPrime.LLS.PaperStatements.MellinKernel
