/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import Mathlib.Topology.UrysohnsLemma
public import PseudoPrime.AnalyticNumberTheory.DirichletL.CenteredHadamard
public import PseudoPrime.LLS.PaperStatements.MellinKernelZeros

/-!
# Sharp conductor-uniform Mellin-kernel zero mass

Use compact continuous height tests and completed-zero equidistribution for
bounded heights. The previously proved uniform tails then give the full mass bound.
-/

@[expose] public section

namespace PseudoPrime.LLS.PaperStatements.MellinKernel

/-- For a nonprincipal character, an absolute kernel zero term is its natural
completed-zero multiplicity times the kernel norm at the height. Entire completion
identifies the divisor with analytic order. This connects the LLS ledger to height tests. -/
theorem norm_kernelZeroTerm_eq_order_mul (K : MellinKernel) {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hne : χ ≠ 1) (ρ : ℂ) :
    ‖K.kernelZeroTerm χ ρ‖ =
      (analyticOrderNatAt χ.completedLFunction ρ : ℝ) * ‖K.function (Complex.I * ρ.im)‖ := by
  rw [kernelZeroTerm, AnalyticNumberTheory.DirichletL.completed_divisor_eq_orderNat hne,
    Int.cast_natCast, norm_mul, norm_natCast]

end PseudoPrime.LLS.PaperStatements.MellinKernel
