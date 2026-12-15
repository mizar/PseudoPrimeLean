/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.NumberField.DedekindZetaConvergence

/-! # Reduction of Dedekind continuation to principal ideals in a lattice -/

noncomputable section

namespace PseudoPrime.AnalyticNumberTheory.NumberField

/-- Existence alone for every small number field, with no condition on zeros.
This supplies a witness when converting the universal statement to an existential one. -/
@[expose]
public def HasDedekindContinuation : Prop :=
  ∀ (K : Type) [Field K] [NumberField K],
    ∃ g : ℂ → ℂ,
      Differentiable ℂ g ∧ ∀ s : ℂ, 1 < s.re → g s = (s - 1) * NumberField.dedekindZeta K s

variable {K : Type} [Field K] [NumberField K]

/-- Nonzero principal integral ideals contained in J. These index the unit
orbits of nonzero elements of J in the lattice sum. -/
public abbrev PrincipalMultiples (J : nonZeroDivisors (Ideal (NumberField.RingOfIntegers K))) :=
  { I : nonZeroDivisors (Ideal (NumberField.RingOfIntegers K)) //
    J ∣ I ∧ Submodule.IsPrincipal I.val }

/-- The series of inverse norm powers for principal ideals divisible by J.
A generator in J contributes once, irrespective of the choice of associate. -/
@[expose]
public def principalZeta (J : nonZeroDivisors (Ideal (NumberField.RingOfIntegers K))) (s : ℂ) : ℂ :=
  ∑' I : PrincipalMultiples J, nonzeroIdealZetaWeight K s I.val

/-- Multiplication by a representative J of the inverse class of C
identifies the ideals in C with the principal multiples of J. This is
the coefficient correspondence used to continue a single class. -/
private def classEquivMultiples {C : ClassGroup (NumberField.RingOfIntegers K)}
    {J : nonZeroDivisors (Ideal (NumberField.RingOfIntegers K))} (hJ : ClassGroup.mk0 J = C⁻¹) :
    { I : nonZeroDivisors (Ideal (NumberField.RingOfIntegers K)) // ClassGroup.mk0 I = C } ≃
      PrincipalMultiples J := by
  refine
    ((Equiv.dvd J).subtypeEquiv fun I ↦ ?_).trans
      (Equiv.subtypeSubtypeEquivSubtypeInter (fun I ↦ J ∣ I) (fun I ↦ Submodule.IsPrincipal I.val))
  rw [← ClassGroup.mk0_eq_one_iff (SetLike.coe_mem _)]
  change ClassGroup.mk0 I = C ↔ ClassGroup.mk0 (J * I) = 1
  rw [map_mul, hJ, inv_mul_eq_one, eq_comm]

/-- Multiplicativity gives the entire correction factor needed to undo
multiplication by J. Reindex the principal sum along the class equivalence. -/
private theorem class_sum_eq {C : ClassGroup (NumberField.RingOfIntegers K)}
    {J : nonZeroDivisors (Ideal (NumberField.RingOfIntegers K))} (hJ : ClassGroup.mk0 J = C⁻¹)
    (s : ℂ) :
    (∑' I : { I : nonZeroDivisors (Ideal (NumberField.RingOfIntegers K)) // ClassGroup.mk0 I = C },
        nonzeroIdealZetaWeight K s I.val) =
      (J.val.absNorm : ℂ) ^ s * principalZeta J s := by
  rw [principalZeta, ← (classEquivMultiples hJ).tsum_eq, ← tsum_mul_left]
  refine tsum_congr fun I ↦ ?_
  change _ = _ * nonzeroIdealZetaWeight K s (J * I.val)
  have hn : (J.val.absNorm : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Ideal.absNorm_pos_of_nonZeroDivisors J).ne'
  rw [map_mul, nonzeroIdealZetaWeight_apply K s J, Complex.cpow_neg, ← mul_assoc,
    mul_inv_cancel₀ (Complex.cpow_ne_zero_iff.mpr (Or.inl hn)), one_mul]

/-- On the convergence half-plane, splitting the absolutely convergent ideal
series by class gives a finite sum of principal series with norm corrections.
The representatives may be chosen independently for each class. -/
public theorem dedekindZeta_eq_sum_principal
    (J :
      ClassGroup (NumberField.RingOfIntegers K) →
        nonZeroDivisors (Ideal (NumberField.RingOfIntegers K)))
    (hJ : ∀ C, ClassGroup.mk0 (J C) = C⁻¹) {s : ℂ} (hs : 1 < s.re) :
    NumberField.dedekindZeta K s = ∑ C, ((J C).val.absNorm : ℂ) ^ s * principalZeta (J C) s := by
  let e := Equiv.sigmaFiberEquiv (ClassGroup.mk0 (R := NumberField.RingOfIntegers K))
  have h := e.summable_iff.mpr (summable_nonzeroIdealZetaWeight K hs)
  rw [dedekindZeta_eq_tsum_nonzero_ideals K hs, ← e.tsum_eq]
  refine h.tsum_sigma.trans ?_
  rw [tsum_fintype]
  exact Finset.sum_congr rfl fun C _ ↦ class_sum_eq (hJ C) s

/-- Entire pole-removed principal series for all integral lattices suffice
for Dedekind continuation. Choose inverse-class representatives, multiply
by their entire norm powers, and add the finitely many resulting functions. -/
public theorem continuation_of_principal
    (h :
      ∀ (K : Type) [Field K] [NumberField K]
        (J : nonZeroDivisors (Ideal (NumberField.RingOfIntegers K))),
        ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ ∀ s : ℂ, 1 < s.re → g s = (s - 1) * principalZeta J s) :
    HasDedekindContinuation := by
  intro K _ _
  choose J hJ using fun C : ClassGroup (NumberField.RingOfIntegers K) ↦
    ClassGroup.mk0_surjective C⁻¹
  choose g hg he using fun C ↦ h K (J C)
  refine ⟨fun s ↦ ∑ C, ((J C).val.absNorm : ℂ) ^ s * g C s, ?_, fun s hs ↦ ?_⟩
  · refine Differentiable.fun_sum fun C _ ↦ Differentiable.mul ?_ (hg C)
    exact
      differentiable_id.const_cpow
        (Or.inl (Nat.cast_ne_zero.mpr (Ideal.absNorm_pos_of_nonZeroDivisors (J C)).ne'))
  · rw [dedekindZeta_eq_sum_principal J hJ hs, Finset.mul_sum]
    refine Finset.sum_congr rfl fun C _ ↦ ?_
    rw [he C s hs, mul_left_comm]

end PseudoPrime.AnalyticNumberTheory.NumberField

end
