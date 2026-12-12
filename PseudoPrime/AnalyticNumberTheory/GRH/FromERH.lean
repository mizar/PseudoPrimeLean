/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.GRH.EquivalentForms
public import PseudoPrime.AnalyticNumberTheory.NumberField.ERH
import PseudoPrime.AnalyticNumberTheory.NumberField.RatDedekindZeta
public import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic
import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.NumberTheory.MulChar.Duality

/-! # Transfer of Dedekind zeta zero bounds to Dirichlet L-functions -/

@[expose] public section

namespace PseudoPrime.AnalyticNumberTheory.GRH

/-- On the half-plane of convergence, each nonprincipal primitive Dirichlet L-function divides
a number field's Dedekind zeta function with a cofactor holomorphic away from `1`. The standard
cyclotomic zeta factorization would supply this input to the ERH transfer. -/
def DedekindZetaDirichletFactors : Prop :=
  ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
    χ.IsPrimitive →
      χ ≠ 1 →
      ∃ (F : Type) (_ : Field F) (_ : NumberField F) (H : ℂ → ℂ),
        DifferentiableOn ℂ H ({1}ᶜ : Set ℂ) ∧
          ∀ s : ℂ, 1 < s.re → NumberField.dedekindZeta F s = χ.LFunction s * H s

/-- The identity theorem extends equality from the half-plane of convergence to the punctured
plane, for two functions holomorphic away from `1`. This transfers the factorization to the
open critical strip. -/
private theorem eqOn_punctured_of_re_gt_one {f g : ℂ → ℂ} (hf : DifferentiableOn ℂ f ({1}ᶜ : Set ℂ))
    (hg : DifferentiableOn ℂ g ({1}ᶜ : Set ℂ)) (h : ∀ s : ℂ, 1 < s.re → f s = g s) :
    Set.EqOn f g ({1}ᶜ : Set ℂ) := by
  have hopen : IsOpen ({1}ᶜ : Set ℂ) := isClosed_singleton.isOpen_compl
  have hc :=
    (isConnected_compl_singleton_of_one_lt_rank (Complex.rank_real_complex ▸ Nat.one_lt_ofNat)
        (1 : ℂ)).isPreconnected
  have htwo : 1 < (Complex.ofReal 2).re := Complex.ofReal_re 2 ▸ one_lt_two
  have htwo_mem : Complex.ofReal 2 ∈ ({1}ᶜ : Set ℂ) := fun e ↦
    (ne_of_gt htwo) (congrArg Complex.re e)
  exact
    (hf.analyticOnNhd hopen).eqOn_of_preconnected_of_eventuallyEq (hg.analyticOnNhd hopen) hc
      htwo_mem
      (Filter.eventually_of_mem ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds htwo)
        fun s hs ↦ h s hs)

/-- A Dirichlet zero in the open critical strip is also a zero of the pole-removed Dedekind zeta
continuation when the L-function is a factor with a holomorphic cofactor away from `1`.
The identity theorem transfers the product formula from `1 < s.re`. -/
private theorem dedekind_continuation_zero {F : Type} [Field F] [NumberField F] {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) {Z H : ℂ → ℂ} (hZ : Differentiable ℂ Z)
    (hcont : ∀ s : ℂ, 1 < s.re → Z s = (s - 1) * NumberField.dedekindZeta F s)
    (hH : DifferentiableOn ℂ H ({1}ᶜ : Set ℂ))
    (hfactor : ∀ s : ℂ, 1 < s.re → NumberField.dedekindZeta F s = χ.LFunction s * H s) {s : ℂ}
    (hs : s ≠ 1) (hz : χ.LFunction s = 0) : Z s = 0 := by
  have hL : DifferentiableOn ℂ χ.LFunction ({1}ᶜ : Set ℂ) := fun z hz ↦
    (χ.differentiableAt_LFunction z (.inl hz)).differentiableWithinAt
  have hprod :=
    ((differentiable_id.sub (differentiable_const (c := (1 : ℂ)))).differentiableOn (s :=
          ({1}ᶜ : Set ℂ))).mul
      (hL.mul hH)
  have heq :=
    eqOn_punctured_of_re_gt_one hZ.differentiableOn hprod fun z hz ↦
      (hcont z hz).trans (congrArg ((z - 1) * ·) (hfactor z hz))
  refine (heq hs).trans ?_
  change (s - 1) * (χ.LFunction s * H s) = 0
  rw [hz, zero_mul, mul_zero]

/-- ERH transfers positive-real-part zeros of Riemann zeta away from `1` to Dedekind zeta
zeros using the rational field. This handles the primitive principal character. -/
private theorem zeta_zero_on_line_of_erh (h : NumberField.ExtendedRiemannHypothesis) {s : ℂ}
    (hs : 0 < s.re) (hne : s ≠ 1) (hz : riemannZeta s = 0) : s.re = 1 / 2 := by
  obtain ⟨Z, hZ, hcont, hzero⟩ := h ℚ
  have hfac (z : ℂ) (hz : 1 < z.re) :
    NumberField.dedekindZeta ℚ z = (1 : DirichletCharacter ℂ 1).LFunction z * 1 := by
    rw [NumberField.rat_dedekindZeta_eq hz, DirichletCharacter.LFunction_modOne_eq, mul_one]
  exact
    hzero s hs
      (dedekind_continuation_zero 1 hZ hcont (differentiable_const (c := (1 : ℂ))).differentiableOn
        hfac hne (DirichletCharacter.LFunction_modOne_eq.symm ▸ hz))

/-- The primitive principal character has modulus one, so its strip zeros transfer to the
rational Dedekind zeta function. This needs no nonprincipal factorization input. -/
private theorem principal_strip_of_erh (h : NumberField.ExtendedRiemannHypothesis) (q : ℕ)
    [NeZero q] (hprim : (1 : DirichletCharacter ℂ q).IsPrimitive) {s : ℂ} (hs : 0 < s.re)
    (hlt : s.re < 1) (hz : (1 : DirichletCharacter ℂ q).LFunction s = 0) : s.re = 1 / 2 := by
  have hq : q = 1 := hprim.symm.trans DirichletCharacter.conductor_one
  subst q
  exact
    zeta_zero_on_line_of_erh h hs (fun e ↦ (ne_of_lt hlt) (congrArg Complex.re e))
      (DirichletCharacter.LFunction_modOne_eq ▸ hz)

/-- Given the Dedekind zeta factorization input for nonprincipal primitive characters, ERH
implies Dirichlet GRH. The factorization transfers a primitive zero in the open strip to a
Dedekind zeta zero. ERH puts it on the critical line, and the open-strip equivalence gives GRH. -/
theorem grh_of_erh_of_dedekind_factors (h : NumberField.ExtendedRiemannHypothesis)
    (hfactor : DedekindZetaDirichletFactors) : GeneralizedRiemannHypothesis := by
  refine primitive_zeros_on_line_iff_grh.mp ?_
  intro q _ χ hχ s hs hs₁ hz
  by_cases hprincipal : χ = 1
  · subst χ
    exact principal_strip_of_erh h q hχ hs hs₁ hz
  obtain ⟨F, _, _, H, hH, hfac⟩ := hfactor q χ hχ hprincipal
  obtain ⟨Z, hZ, hcont, hzero⟩ := h F
  have hne : s ≠ 1 := fun e ↦ (ne_of_lt hs₁) (congrArg Complex.re e)
  exact hzero s hs (dedekind_continuation_zero χ hZ hcont hH hfac hne hz)

/-- The product over the characters modulo `q` of the L-functions of their primitive
characters. Using primitive factors retains the local contributions at primes dividing `q`. -/
noncomputable def cyclotomicDirichletProduct (q : ℕ) [NeZero q] (s : ℂ) : ℂ :=
  letI := Fintype.ofFinite (DirichletCharacter ℂ q)
  Finset.univ.prod fun χ : DirichletCharacter ℂ q ↦
    @DirichletCharacter.LFunction χ.conductor ⟨χ.conductor_ne_zero⟩ χ.primitiveCharacter s

/-- On the half-plane of convergence, the Dedekind zeta function of each rational cyclotomic
field equals the product of the primitive Dirichlet factors at its modulus. This proposition
specifies the arithmetic input for the ERH transfer. -/
def CyclotomicZetaFactorization : Prop :=
  ∀ (q : ℕ) [NeZero q] (s : ℂ),
    1 < s.re → NumberField.dedekindZeta (CyclotomicField q ℚ) s = cyclotomicDirichletProduct q s

/-- Each primitive factor, and hence the cyclotomic Dirichlet product, is holomorphic away
from `1`. The excluded point accounts for the character of conductor one. -/
private theorem differentiableOn_cyclotomic_product (q : ℕ) [NeZero q] :
    DifferentiableOn ℂ (cyclotomicDirichletProduct q) ({1}ᶜ : Set ℂ) := by
  classical
  unfold cyclotomicDirichletProduct
  refine DifferentiableOn.fun_finsetProd fun χ _ s hs ↦ ?_
  let _ : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  exact (χ.primitiveCharacter.differentiableAt_LFunction s (.inl hs)).differentiableWithinAt

/-- A zero of a nonprincipal Dirichlet L-function with positive real part is a zero of
the cyclotomic Dirichlet product. Transfer it to the primitive factor indexed by the character. -/
private theorem cyclotomic_product_zero {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hne : χ ≠ 1) {s : ℂ} (hs : 0 < s.re) (hz : χ.LFunction s = 0) :
    cyclotomicDirichletProduct q s = 0 := by
  classical
  unfold cyclotomicDirichletProduct
  let _ := Fintype.ofFinite (DirichletCharacter ℂ q)
  exact
    Finset.prod_eq_zero (Finset.mem_univ χ)
      ((DirichletLFunction.L_zero_iff_primitive_of_re_pos hne hs).mp hz)

/-- In the critical strip, a nonprincipal Dirichlet zero transfers to the pole-removed
cyclotomic zeta continuation. The identity theorem moves the product formula into the strip. -/
private theorem cyclotomic_continuation_zero {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ ≠ 1) (hf : CyclotomicZetaFactorization) {Z : ℂ → ℂ} (hZ : Differentiable ℂ Z)
    (hcont : ∀ s : ℂ, 1 < s.re → Z s = (s - 1) * NumberField.dedekindZeta (CyclotomicField q ℚ) s)
    {s : ℂ} (hs : 0 < s.re) (hne : s ≠ 1) (hz : χ.LFunction s = 0) : Z s = 0 := by
  have hprod :
    DifferentiableOn ℂ (fun z ↦ (z - 1) * cyclotomicDirichletProduct q z) ({1}ᶜ : Set ℂ) :=
    (differentiable_id.sub (differentiable_const (c := (1 : ℂ)))).differentiableOn.mul
      (differentiableOn_cyclotomic_product q)
  have heq :=
    eqOn_punctured_of_re_gt_one hZ.differentiableOn hprod fun z hz ↦
      (hcont z hz).trans (congrArg ((z - 1) * ·) (hf q z hz))
  refine (heq hne).trans ?_
  change (s - 1) * cyclotomicDirichletProduct q s = 0
  rw [cyclotomic_product_zero hχ hs hz, mul_zero]

/-- ERH implies Dirichlet GRH given the cyclotomic zeta product formula on the half-plane of
convergence. The proof transfers a zero to the primitive factor of the product and applies
ERH to the cyclotomic field. The principal case uses the rational field. -/
theorem grh_of_erh_of_cyclotomic (h : NumberField.ExtendedRiemannHypothesis)
    (hf : CyclotomicZetaFactorization) : GeneralizedRiemannHypothesis := by
  refine primitive_zeros_on_line_iff_grh.mp ?_
  intro q _ χ hprim s hs hlt hz
  by_cases hχ : χ = 1
  · subst χ
    exact principal_strip_of_erh h q hprim hs hlt hz
  obtain ⟨Z, hZ, hcont, hzero⟩ := h (CyclotomicField q ℚ)
  have hne : s ≠ 1 := fun e ↦ (ne_of_lt hlt) (congrArg Complex.re e)
  exact hzero s hs (cyclotomic_continuation_zero hχ hf hZ hcont hs hne hz)

end PseudoPrime.AnalyticNumberTheory.GRH
