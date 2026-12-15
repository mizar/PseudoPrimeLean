/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTest.MillerRabin.AGP.LarsenResonance
public import PseudoPrime.PrimeTest.MillerRabin.AGP.LarsenLogSpacing
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
public import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
import PseudoPrime.AnalyticNumberTheory.AGP.LarsenPrimeSupply
import PseudoPrime.PrimeTest.MillerRabin.AGP.ShortIntervalProducts
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.FiniteAbelian.Duality
import Mathlib.Data.Nat.Log

/-! # Gaussian-weighted Fourier sums for Larsen subset products -/

@[expose] public section

namespace PseudoPrime.PrimeTest.MillerRabin.AGP

/-- The normalized Fourier product over the choices of including or
omitting each endpoint. The phase may encode a multiplicative character. -/
noncomputable def larsenFourierProduct {ι : Type*} (Q : Finset ι) (weight phase : ι → ℝ) (u : ℝ) :
    ℂ :=
  ∏ q ∈ Q, (1 + Complex.exp ((↑(u * weight q + phase q) : ℂ) * Complex.I)) / 2

/-- Expanding the normalized product assigns one term to each subset.
For logarithmic weights, the sum of weights is the logarithm of the
corresponding subset product. -/
theorem larsen_fourier_powerset {ι : Type*} (Q : Finset ι) (weight phase : ι → ℝ) (u : ℝ) :
    larsenFourierProduct Q weight phase u =
      (∑ T ∈ Q.powerset,
          Complex.exp ((↑(u * ∑ q ∈ T, weight q) + ↑(∑ q ∈ T, phase q)) * Complex.I)) /
        (2 : ℂ) ^ Q.card := by
  classical
  rw [larsenFourierProduct, Finset.prod_div_distrib, Finset.prod_const, Finset.prod_one_add]
  congr 1
  apply Finset.sum_congr rfl
  intro T _
  rw [← Complex.exp_sum, ← Finset.sum_mul, ← Complex.ofReal_sum, Finset.sum_add_distrib, ←
    Finset.mul_sum, Complex.ofReal_add, Complex.ofReal_mul]

/-- Multiplying by the translated Gaussian kernel produces a sum of
integrable Gaussian terms with the subset weight measured from the center. -/
private theorem larsen_gaussian_integrand {ι : Type*} (Q : Finset ι) (weight phase : ι → ℝ)
    (b center u : ℝ) :
    Complex.exp (-(b : ℂ) * (u : ℂ) ^ 2 - (center : ℂ) * Complex.I * u) *
        larsenFourierProduct Q weight phase u =
      ((2 : ℂ) ^ Q.card)⁻¹ *
        ∑ T ∈ Q.powerset,
          Complex.exp
            (-(b : ℂ) * (u : ℂ) ^ 2 + ((∑ q ∈ T, weight q) - center : ℝ) * Complex.I * u +
              (↑(∑ q ∈ T, phase q) : ℂ) * Complex.I) := by
  classical
  rw [larsen_fourier_powerset, div_eq_mul_inv, ← mul_assoc, mul_comm _ (((2 : ℂ) ^ Q.card)⁻¹)]
  rw [Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro T _
  rw [← Complex.exp_add, Complex.ofReal_sub, Complex.ofReal_mul]
  congr 1
  ring

/-- Integrating the centered Fourier product against the Gaussian gives
a Gaussian-weighted subset sum, including each subset's character phase.
The formula is valid for any positive Gaussian parameter `b`. -/
theorem larsen_gaussian_subset_integral {ι : Type*} (Q : Finset ι) (weight phase : ι → ℝ) {b : ℝ}
    (hb : 0 < b) (center : ℝ) :
    (∫ u : ℝ,
        Complex.exp (-(b : ℂ) * (u : ℂ) ^ 2 - (center : ℂ) * Complex.I * u) *
          larsenFourierProduct Q weight phase u) =
      ((2 : ℂ) ^ Q.card)⁻¹ * (Real.pi / (b : ℂ)) ^ (1 / 2 : ℂ) *
        ∑ T ∈ Q.powerset,
          Complex.exp
            ((↑(∑ q ∈ T, phase q) : ℂ) * Complex.I -
              ((∑ q ∈ T, weight q) - center : ℝ) ^ 2 / (4 * (b : ℂ))) := by
  classical
  simp_rw [larsen_gaussian_integrand]
  have hb' : (-(b : ℂ)).re < 0 := by
    simpa only [Complex.neg_re, Complex.ofReal_re] using neg_lt_zero.mpr hb
  rw [MeasureTheory.integral_const_mul,
    MeasureTheory.integral_finsetSum _ (fun T _ ↦ integrable_cexp_quadratic' hb' _ _), mul_assoc]
  congr 1
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro T _
  rw [integral_cexp_quadratic hb', neg_neg]
  congr 2
  simp only [mul_pow, Complex.I_sq, mul_neg, div_neg, sub_neg_eq_add]
  ring

/-- A Gaussian-weighted lower bound yields a count in the prescribed
interval after subtracting the worst contribution of the terms outside it.
The finite family may already impose a congruence on the subset product. -/
theorem larsen_local_count {ι : Type*} (S : Finset ι) (weight : ι → ℝ) {b radius center mass : ℝ}
    (hb : 0 < b) (hr : 0 ≤ radius)
    (hmass : mass ≤ ∑ q ∈ S, Real.exp (-((weight q - center) ^ 2 / (4 * b)))) :
    let inside (q : ι) := |weight q - center| ≤ radius
    letI : DecidablePred inside := Classical.decPred _
    mass - (S.card : ℝ) * Real.exp (-(radius ^ 2 / (4 * b))) ≤ ((S.filter inside).card : ℝ) := by
  let inside (q : ι) := |weight q - center| ≤ radius
  let : DecidablePred inside := Classical.decPred _
  let f (q : ι) := Real.exp (-((weight q - center) ^ 2 / (4 * b)))
  let tail := Real.exp (-(radius ^ 2 / (4 * b)))
  have hb' := mul_pos (by norm_num only : (0 : ℝ) < 4) hb
  have hinside (q : ι) : f q ≤ 1 := by
    rw [← Real.exp_zero]
    exact Real.exp_le_exp.mpr (neg_nonpos.mpr (div_nonneg (sq_nonneg _) hb'.le))
  have houtside (q : ι) (hq : ¬inside q) : f q ≤ tail := by
    have hsq := pow_le_pow_left₀ hr (lt_of_not_ge hq).le 2
    rw [sq_abs] at hsq
    exact Real.exp_le_exp.mpr (neg_le_neg (div_le_div_of_nonneg_right hsq hb'.le))
  have hi : (∑ q ∈ S.filter inside, f q) ≤ ((S.filter inside).card : ℝ) := by
    simpa only [Finset.sum_const, nsmul_eq_mul, mul_one] using
      Finset.sum_le_sum (fun q (_ : q ∈ S.filter inside) ↦ hinside q)
  have ho : (∑ q ∈ S.filter (fun q ↦ ¬inside q), f q) ≤ (S.card : ℝ) * tail := by
    have h :=
      Finset.sum_le_sum
        (fun q (hq : q ∈ S.filter (fun q ↦ ¬inside q)) ↦ houtside q (Finset.mem_filter.mp hq).2)
    rw [Finset.sum_const, nsmul_eq_mul] at h
    exact
      h.trans
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.card_filter_le _ _))
          (Real.exp_pos _).le)
  change mass ≤ ∑ q ∈ S, f q at hmass
  rw [← Finset.sum_filter_add_sum_filter_not S inside] at hmass
  exact sub_le_iff_le_add.mpr (hmass.trans (add_le_add hi ho))

/-- The phase of a Dirichlet character evaluated at a unit endpoint. -/
noncomputable def larsenCharacterPhase {ι : Type*} {D : ℕ} (χ : DirichletCharacter ℂ D)
    (g : ι → (ZMod D)ˣ) (q : ι) : ℝ :=
  Complex.arg (χ (g q : ZMod D))

/-- A character takes values of norm one on the units, so its argument
recovers its value as a complex exponential. -/
private theorem larsen_character_exp {D : ℕ} [NeZero D] (χ : DirichletCharacter ℂ D)
    (g : (ZMod D)ˣ) :
    Complex.exp ((Complex.arg (χ (g : ZMod D)) : ℂ) * Complex.I) = χ (g : ZMod D) := by
  have hg := pow_card_eq_one' (x := g)
  have hpow : χ (g : ZMod D) ^ Nat.card (ZMod D)ˣ = 1 := by
    rw [← map_pow, ← Units.val_pow_eq_pow_val, hg, Units.val_one, map_one]
  have hnorm := congrArg (fun z : ℂ ↦ ‖z‖) hpow
  rw [norm_pow, norm_one] at hnorm
  have h := (pow_eq_one_iff_of_nonneg (norm_nonneg _) Nat.card_pos.ne').mp hnorm
  have harg := Complex.norm_mul_exp_arg_mul_I (χ (g : ZMod D))
  simpa only [h, Complex.ofReal_one, one_mul] using harg

/-- Summing endpoint phases and exponentiating is the character evaluated
at the product of the corresponding residues. -/
private theorem larsen_character_exp_sum {ι : Type*} {D : ℕ} [NeZero D] (T : Finset ι)
    (χ : DirichletCharacter ℂ D) (g : ι → (ZMod D)ˣ) :
    Complex.exp ((↑(∑ q ∈ T, larsenCharacterPhase χ g q) : ℂ) * Complex.I) =
      χ (↑(∏ q ∈ T, g q) : ZMod D) := by
  change _ = χ ((Units.coeHom (ZMod D)) (∏ q ∈ T, g q))
  rw [Complex.ofReal_sum, Finset.sum_mul, Complex.exp_sum, map_prod, map_prod]
  simp only [Units.coeHom_apply]
  apply Finset.prod_congr rfl
  intro q _
  exact larsen_character_exp χ (g q)

/-- Summing the Gaussian Fourier integrals over all Dirichlet characters
keeps exactly the subsets whose residue product is one. The factor
`D.totient` is the number of characters contributing to those terms. -/
theorem larsen_gaussian_congruent_integral {ι : Type*} {D : ℕ} [NeZero D] (Q : Finset ι)
    (weight : ι → ℝ) (g : ι → (ZMod D)ˣ) {b : ℝ} (hb : 0 < b) (center : ℝ) :
    (∑ χ : DirichletCharacter ℂ D,
        ∫ u : ℝ,
          Complex.exp (-(b : ℂ) * (u : ℂ) ^ 2 - (center : ℂ) * Complex.I * u) *
            larsenFourierProduct Q weight (larsenCharacterPhase χ g) u) =
      ((2 : ℂ) ^ Q.card)⁻¹ * (Real.pi / (b : ℂ)) ^ (1 / 2 : ℂ) * D.totient *
        ∑ T ∈ Q.powerset.filter (fun T ↦ ∏ q ∈ T, g q = 1),
          Complex.exp (-(((∑ q ∈ T, weight q) - center : ℝ) : ℂ) ^ 2 / (4 * (b : ℂ))) := by
  classical
  simp_rw [larsen_gaussian_subset_integral _ _ _ hb, sub_eq_add_neg, Complex.exp_add,
    larsen_character_exp_sum]
  rw [← Finset.mul_sum, Finset.sum_comm]
  simp only [mul_assoc]
  congr 2
  rw [Finset.mul_sum, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro T _
  rw [← Finset.sum_mul, DirichletCharacter.sum_characters_eq]
  have he : (↑(∏ q ∈ T, g q) : ZMod D) = 1 ↔ (∏ q ∈ T, g q) = 1 :=
    (Units.ext_iff (u := ∏ q ∈ T, g q) (v := 1)).symm
  rw [if_congr he rfl rfl]
  split_ifs <;> simp only [zero_mul, neg_div]

/-- The real Gaussian mass extracted from the sum of the character
integrals, with the common Gaussian and counting factors removed. -/
noncomputable def larsenCongruentMass {ι : Type*} {D : ℕ} [NeZero D] (Q : Finset ι) (weight : ι → ℝ)
    (g : ι → (ZMod D)ˣ) (b center : ℝ) : ℝ :=
  ((∑ χ : DirichletCharacter ℂ D,
        ∫ u : ℝ,
          Complex.exp (-(b : ℂ) * (u : ℂ) ^ 2 - (center : ℂ) * Complex.I * u) *
            larsenFourierProduct Q weight (larsenCharacterPhase χ g) u) /
      (((2 : ℂ) ^ Q.card)⁻¹ * (Real.pi / (b : ℂ)) ^ (1 / 2 : ℂ) * D.totient)).re

/-- The normalized character integral is the real Gaussian mass of
precisely the subsets with residue product one. -/
theorem larsen_congruent_mass_eq {ι : Type*} {D : ℕ} [NeZero D] (Q : Finset ι) (weight : ι → ℝ)
    (g : ι → (ZMod D)ˣ) {b : ℝ} (hb : 0 < b) (center : ℝ) :
    larsenCongruentMass Q weight g b center =
      ∑ T ∈ Q.powerset.filter (fun T ↦ ∏ q ∈ T, g q = 1),
        Real.exp (-(((∑ q ∈ T, weight q) - center) ^ 2 / (4 * b))) := by
  have hπb : (Real.pi / (b : ℂ)) ≠ 0 :=
    div_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero) (Complex.ofReal_ne_zero.mpr hb.ne')
  have hpow : (Real.pi / (b : ℂ)) ^ (1 / 2 : ℂ) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl hπb)
  have ht : (D.totient : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (NeZero.pos D)).ne'
  have hden :=
    mul_ne_zero
      (mul_ne_zero (inv_ne_zero (pow_ne_zero Q.card (by norm_num only : (2 : ℂ) ≠ 0))) hpow) ht
  rw [larsenCongruentMass, larsen_gaussian_congruent_integral _ _ _ hb, mul_comm _ (∑ T ∈ _, _),
    mul_div_cancel_right₀ _ hden]
  simp only [Complex.re_sum, ← Complex.ofReal_ofNat, ← Complex.ofReal_mul, ← Complex.ofReal_pow,
    ← Complex.ofReal_div, ← Complex.ofReal_neg, ← Complex.ofReal_exp, Complex.ofReal_re, neg_div]

/-- A lower estimate for the normalized character integral gives a lower
bound on the number of subsets satisfying both residue and interval
conditions, after subtracting the outside Gaussian contribution. -/
theorem larsen_congruent_local_count {ι : Type*} {D : ℕ} [NeZero D] (Q : Finset ι) (weight : ι → ℝ)
    (g : ι → (ZMod D)ˣ) {b radius center mass : ℝ} (hb : 0 < b) (hr : 0 ≤ radius)
    (hmass : mass ≤ larsenCongruentMass Q weight g b center) :
    let S := Q.powerset.filter (fun T ↦ ∏ q ∈ T, g q = 1)
    let inside (T : Finset ι) := |(∑ q ∈ T, weight q) - center| ≤ radius
    letI : DecidablePred inside := Classical.decPred _
    mass - (S.card : ℝ) * Real.exp (-(radius ^ 2 / (4 * b))) ≤ ((S.filter inside).card : ℝ) := by
  rw [larsen_congruent_mass_eq Q weight g hb center] at hmass
  exact larsen_local_count _ (fun T ↦ ∑ q ∈ T, weight q) hb hr hmass

/-- Exponentiating the argument recovers a root of unity of positive order. -/
private theorem larsen_root_exp {l : ℕ} {z : ℂ} (hl : 0 < l) (hpow : z ^ l = 1) :
    Complex.exp ((Complex.arg z : ℂ) * Complex.I) = z := by
  have hnorm := congrArg (fun z : ℂ ↦ ‖z‖) hpow
  rw [norm_pow, norm_one] at hnorm
  have h := (pow_eq_one_iff_of_nonneg (norm_nonneg _) hl.ne').mp hnorm
  simpa only [h, Complex.ofReal_one, one_mul] using Complex.norm_mul_exp_arg_mul_I z

/-- The argument of a complex `l`-th root of unity lies on the phase lattice. -/
private theorem larsen_root_phase_lattice {l : ℕ} {z : ℂ} (hl : 0 < l) (hpow : z ^ l = 1) :
    ∃ k : ℤ, Complex.arg z = (k : ℝ) * (2 * Real.pi / l) := by
  have hroot := larsen_root_exp hl hpow
  rw [← hroot, ← Complex.exp_natCast_mul] at hpow
  obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp hpow
  have him := congrArg Complex.im hk
  simp only [Complex.mul_im, Complex.mul_re, Complex.natCast_re, Complex.natCast_im,
    Complex.intCast_re, Complex.intCast_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im, (show (2 : ℂ).re = 2 from rfl), mul_zero, zero_mul, mul_one, zero_add, add_zero,
    sub_zero] at him
  refine ⟨k, ?_⟩
  rw [← mul_div_assoc, eq_div_iff (Nat.cast_ne_zero.mpr hl.ne')]
  linarith only [him]

/-- A residue of order dividing `l` gives a character phase on the
lattice of spacing `2π / l`. -/
theorem larsen_character_phase_lattice {D l : ℕ} [NeZero D] (χ : DirichletCharacter ℂ D)
    (g : (ZMod D)ˣ) (hl : 0 < l) (hg : g ^ l = 1) :
    ∃ k : ℤ, Complex.arg (χ (g : ZMod D)) = (k : ℝ) * (2 * Real.pi / l) := by
  apply larsen_root_phase_lattice hl
  rw [← map_pow, ← Units.val_pow_eq_pow_val, hg, Units.val_one, map_one]

/-- Apply the half-count decay to an actual Dirichlet character, using
the lattice of phases supplied by the common unit exponent. -/
theorem larsen_character_prod_decay {D l : ℕ} [NeZero D] (χ : DirichletCharacter ℂ D) (Q : Finset ℕ)
    (g : ℕ → (ZMod D)ˣ) (hl : 0 < l) (hg : ∀ q, g q ^ l = 1) {ω ε : ℝ} (hε : 0 ≤ ε)
    (hhalf :
      let bad (q : ℕ) := ∃ j : ℤ, |ω * Real.log q - (j : ℝ) * (2 * Real.pi / l)| < ε
      letI : DecidablePred bad := Classical.decPred _
      2 * (Q.filter bad).card ≤ Q.card) :
    ‖larsenFourierProduct Q (fun q ↦ Real.log q) (larsenCharacterPhase χ g) ω‖ ≤
      Real.exp (-((Q.card : ℝ) * ε ^ 2 / (4 * Real.pi ^ 2))) := by
  classical
  choose phase hphase using fun q ↦ larsen_character_phase_lattice χ (g q) hl (hg q)
  simpa only [larsenFourierProduct, larsenCharacterPhase, hphase] using
    larsen_fourier_prod_decay Q phase hl hε hhalf

/-- The translated Gaussian factor has the same absolute value as the
untranslated real Gaussian. -/
private theorem larsen_gaussian_kernel_norm (b center u : ℝ) :
    ‖Complex.exp (-(b : ℂ) * (u : ℂ) ^ 2 - (center : ℂ) * Complex.I * u)‖ =
      Real.exp (-b * u ^ 2) := by
  rw [Complex.norm_exp]
  simp only [Complex.sub_re, ← Complex.ofReal_neg, ← Complex.ofReal_pow, ← Complex.ofReal_mul,
    Complex.ofReal_re, Complex.mul_re, Complex.mul_im, Complex.ofReal_im, Complex.I_re,
    Complex.I_im, mul_zero, zero_mul, sub_zero]

/-- Each normalized two-term Fourier factor has norm at most one, and
so does the product, without a nonresonance hypothesis. -/
theorem larsen_fourier_norm_le_one {ι : Type*} (Q : Finset ι) (weight phase : ι → ℝ) (u : ℝ) :
    ‖larsenFourierProduct Q weight phase u‖ ≤ 1 := by
  rw [larsenFourierProduct, norm_prod]
  calc
    _ ≤ ∏ _q ∈ Q, (1 : ℝ) := by
      apply Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _)
      intro q _
      rw [norm_div, Complex.norm_two]
      apply (div_le_iff₀ (by norm_num only)).mpr
      simpa only [norm_one, Complex.norm_exp_ofReal_mul_I, one_mul, one_add_one_eq_two] using
        norm_add_le (1 : ℂ) (Complex.exp ((↑(u * weight q + phase q) : ℂ) * Complex.I))
    _ = _ := Finset.prod_const_one

/-- A uniform pointwise bound on the Fourier product over a measurable
frequency band bounds its contribution to the Gaussian integral by that
constant times the full Gaussian integral. -/
theorem larsen_gaussian_band_bound {ι : Type*} (Q : Finset ι) (weight phase : ι → ℝ) {b B : ℝ}
    (hb : 0 < b) (hB : 0 ≤ B) (center : ℝ) (S : Set ℝ) (hS : MeasurableSet S)
    (hprod : ∀ u ∈ S, ‖larsenFourierProduct Q weight phase u‖ ≤ B) :
    ‖∫ u in S,
          Complex.exp (-(b : ℂ) * (u : ℂ) ^ 2 - (center : ℂ) * Complex.I * u) *
            larsenFourierProduct Q weight phase u‖ ≤
      B * Real.sqrt (Real.pi / b) := by
  have hi := (integrable_exp_neg_mul_sq hb).const_mul B
  calc
    _ ≤ ∫ u in S, B * Real.exp (-b * u ^ 2) := by
      apply MeasureTheory.norm_integral_le_of_norm_le hi.integrableOn
      apply (MeasureTheory.ae_restrict_iff' hS).mpr
      apply Filter.Eventually.of_forall
      intro u hu
      rw [norm_mul, larsen_gaussian_kernel_norm, mul_comm B]
      exact mul_le_mul_of_nonneg_left (hprod u hu) (Real.exp_pos _).le
    _ ≤ ∫ u : ℝ, B * Real.exp (-b * u ^ 2) :=
      MeasureTheory.setIntegral_le_integral hi
        (Filter.Eventually.of_forall (fun u ↦ mul_nonneg hB (Real.exp_pos _).le))
    _ = _ := by rw [MeasureTheory.integral_const_mul, integral_gaussian]

/-- Over the middle band, the half-count at Larsen's radius bounds each
character's integral contribution by the full Gaussian mass divided by
`Φ`. The size parameter in the radius is the actual endpoint count. -/
theorem larsen_character_band_bound {D l : ℕ} [NeZero D] (χ : DirichletCharacter ℂ D) (Q : Finset ℕ)
    (g : ℕ → (ZMod D)ˣ) (hl : 0 < l) (hg : ∀ q, g q ^ l = 1) (hQ : 0 < Q.card) {b Φ : ℝ}
    (hb : 0 < b) (hΦ : 1 ≤ Φ) (center : ℝ) (S : Set ℝ) (hS : MeasurableSet S)
    (hhalf :
      ∀ u ∈ S,
        let ε := 8 * Real.sqrt (Real.log Φ / Q.card)
        let bad (q : ℕ) := ∃ j : ℤ, |u * Real.log q - (j : ℝ) * (2 * Real.pi / l)| < ε
        letI : DecidablePred bad := Classical.decPred _
        2 * (Q.filter bad).card ≤ Q.card) :
    ‖∫ u in S,
          Complex.exp (-(b : ℂ) * (u : ℂ) ^ 2 - (center : ℂ) * Complex.I * u) *
            larsenFourierProduct Q (fun q ↦ Real.log q) (larsenCharacterPhase χ g) u‖ ≤
      Φ⁻¹ * Real.sqrt (Real.pi / b) := by
  refine larsen_gaussian_band_bound Q _ _ hb (inv_nonneg.mpr (zero_le_one.trans hΦ)) center S hS ?_
  intro u hu
  exact
    (larsen_character_prod_decay χ Q g hl hg (mul_nonneg (by norm_num only) (Real.sqrt_nonneg _))
          (hhalf u hu)).trans
      (larsen_fourier_decay_le_inv (Nat.cast_pos.mpr hQ) hΦ)

/-- Beyond a symmetric frequency cutoff, half the Gaussian exponent
bounds the tail uniformly, leaving the other half to integrate. -/
theorem larsen_gaussian_tail_bound {ι : Type*} (Q : Finset ι) (weight phase : ι → ℝ) {b T : ℝ}
    (hb : 0 < b) (hT : 0 ≤ T) (center : ℝ) :
    ‖∫ u in (Set.Icc (-T) T)ᶜ,
          Complex.exp (-(b : ℂ) * (u : ℂ) ^ 2 - (center : ℂ) * Complex.I * u) *
            larsenFourierProduct Q weight phase u‖ ≤
      Real.exp (-(b / 2) * T ^ 2) * Real.sqrt (Real.pi / (b / 2)) := by
  let C := Real.exp (-(b / 2) * T ^ 2)
  have hi := (integrable_exp_neg_mul_sq (half_pos hb)).const_mul C
  calc
    _ ≤ ∫ u in (Set.Icc (-T) T)ᶜ, C * Real.exp (-(b / 2) * u ^ 2) := by
      apply MeasureTheory.norm_integral_le_of_norm_le hi.integrableOn
      apply (MeasureTheory.ae_restrict_iff' measurableSet_Icc.compl).mpr
      apply Filter.Eventually.of_forall
      intro u hu
      have hu' : T < |u| := lt_of_not_ge (fun h ↦ hu (abs_le.mp h))
      have hsq := pow_le_pow_left₀ hT hu'.le 2
      rw [sq_abs] at hsq
      rw [norm_mul, larsen_gaussian_kernel_norm]
      calc
        _ ≤ Real.exp (-b * u ^ 2) * 1 :=
          mul_le_mul_of_nonneg_left (larsen_fourier_norm_le_one Q weight phase u)
            (Real.exp_pos _).le
        _ ≤ C * Real.exp (-(b / 2) * u ^ 2) := by
          dsimp only [C]
          rw [mul_one, ← Real.exp_add]
          apply Real.exp_le_exp.mpr
          have hm := mul_le_mul_of_nonneg_left hsq (half_pos hb).le
          nlinarith only [hm]
    _ ≤ ∫ u : ℝ, C * Real.exp (-(b / 2) * u ^ 2) :=
      MeasureTheory.setIntegral_le_integral hi
        (Filter.Eventually.of_forall (fun u ↦ mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le))
    _ = _ := by rw [MeasureTheory.integral_const_mul, integral_gaussian]

/-- The centered Gaussian times the Fourier product is integrable on the
whole line, by domination by the untranslated real Gaussian. -/
theorem larsen_gaussian_product_integrable {ι : Type*} (Q : Finset ι) (weight phase : ι → ℝ) {b : ℝ}
    (hb : 0 < b) (center : ℝ) :
    MeasureTheory.Integrable
      (fun u : ℝ ↦
        Complex.exp (-(b : ℂ) * (u : ℂ) ^ 2 - (center : ℂ) * Complex.I * u) *
          larsenFourierProduct Q weight phase u) := by
  simp_rw [larsen_gaussian_integrand]
  have hb' : (-(b : ℂ)).re < 0 := by
    simpa only [Complex.neg_re, Complex.ofReal_re] using neg_lt_zero.mpr hb
  exact
    (MeasureTheory.integrable_finsetSum _ (fun _ _ ↦ integrable_cexp_quadratic' hb' _ _)).const_mul
      _

/-- Split an integrable function into a central interval, the rest of a
larger interval, and its complement. -/
private theorem larsen_integral_split (f : ℝ → ℂ) (hf : MeasureTheory.Integrable f) {t T : ℝ}
    (htT : t ≤ T) :
    (∫ u, f u) =
      (∫ u in Set.Icc (-t) t, f u) + (∫ u in Set.Icc (-T) T \ Set.Icc (-t) t, f u) +
        (∫ u in (Set.Icc (-T) T)ᶜ, f u) := by
  have hsub : Set.Icc (-t) t ⊆ Set.Icc (-T) T := Set.Icc_subset_Icc (neg_le_neg htT) htT
  rw [MeasureTheory.setIntegral_sdiff measurableSet_Icc hf.integrableOn hsub, ←
    MeasureTheory.integral_add_compl (s := Set.Icc (-T) T) measurableSet_Icc hf]
  abel

/-- A lower estimate for the real part on the central band extends to
the whole integral after subtracting the bounds on the middle band and
the Gaussian tail, whose estimate is supplied separately. -/
private theorem larsen_gaussian_real_of_tail {ι : Type*} (Q : Finset ι) (weight phase : ι → ℝ)
    {b B t T tail : ℝ} (hb : 0 < b) (hB : 0 ≤ B) (htT : t ≤ T) (center : ℝ)
    (hprod : ∀ u ∈ Set.Icc (-T) T \ Set.Icc (-t) t, ‖larsenFourierProduct Q weight phase u‖ ≤ B)
    (htail :
      ‖∫ u in (Set.Icc (-T) T)ᶜ,
            Complex.exp (-(b : ℂ) * (u : ℂ) ^ 2 - (center : ℂ) * Complex.I * u) *
              larsenFourierProduct Q weight phase u‖ ≤
        tail) :
    let f (u : ℝ) :=
      Complex.exp (-(b : ℂ) * (u : ℂ) ^ 2 - (center : ℂ) * Complex.I * u) *
        larsenFourierProduct Q weight phase u
    (∫ u in Set.Icc (-t) t, f u).re - B * Real.sqrt (Real.pi / b) - tail ≤ (∫ u, f u).re := by
  dsimp only
  let f (u : ℝ) :=
    Complex.exp (-(b : ℂ) * (u : ℂ) ^ 2 - (center : ℂ) * Complex.I * u) *
      larsenFourierProduct Q weight phase u
  let low := Set.Icc (-t) t
  let high := Set.Icc (-T) T
  have hf : MeasureTheory.Integrable f :=
    larsen_gaussian_product_integrable Q weight phase hb center
  have hsplit := larsen_integral_split f hf htT
  have hmid :=
    larsen_gaussian_band_bound Q weight phase hb hB center (high \ low)
      (measurableSet_Icc.diff measurableSet_Icc) hprod
  have hreal (z : ℂ) : -z.re ≤ ‖z‖ := (neg_le_abs _).trans (Complex.abs_re_le_norm _)
  have hm := (hreal (∫ u in high \ low, f u)).trans hmid
  have hh := (hreal (∫ u in highᶜ, f u)).trans htail
  change (∫ u in low, f u).re - _ - _ ≤ (∫ u, f u).re
  rw [hsplit, Complex.add_re, Complex.add_re]
  linarith only [hm, hh]

/-- A lower estimate for the real part on the central band extends to
the whole integral after subtracting the bounds on the middle band and
the Gaussian tail. The two error regions are disjoint. -/
theorem larsen_gaussian_real_lower {ι : Type*} (Q : Finset ι) (weight phase : ι → ℝ) {b B t T : ℝ}
    (hb : 0 < b) (hB : 0 ≤ B) (ht : 0 ≤ t) (htT : t ≤ T) (center : ℝ)
    (hprod : ∀ u ∈ Set.Icc (-T) T \ Set.Icc (-t) t, ‖larsenFourierProduct Q weight phase u‖ ≤ B) :
    let f (u : ℝ) :=
      Complex.exp (-(b : ℂ) * (u : ℂ) ^ 2 - (center : ℂ) * Complex.I * u) *
        larsenFourierProduct Q weight phase u
    (∫ u in Set.Icc (-t) t, f u).re - B * Real.sqrt (Real.pi / b) -
        Real.exp (-(b / 2) * T ^ 2) * Real.sqrt (Real.pi / (b / 2)) ≤
      (∫ u, f u).re := by
  exact
    larsen_gaussian_real_of_tail Q weight phase hb hB htT center hprod
      (larsen_gaussian_tail_bound Q weight phase hb (ht.trans htT) center)

/-- Bound the whole character integral by the sum of the three band estimates.
The supplied low-band bound can come from the pruned character support. -/
theorem larsen_gaussian_norm_of_tail {ι : Type*} (Q : Finset ι) (weight phase : ι → ℝ)
    {b B t T low tail : ℝ} (hb : 0 < b) (hB : 0 ≤ B) (htT : t ≤ T) (center : ℝ)
    (hprod : ∀ u ∈ Set.Icc (-T) T \ Set.Icc (-t) t, ‖larsenFourierProduct Q weight phase u‖ ≤ B)
    (hlow :
      ‖∫ u in Set.Icc (-t) t,
            Complex.exp (-(b : ℂ) * (u : ℂ) ^ 2 - (center : ℂ) * Complex.I * u) *
              larsenFourierProduct Q weight phase u‖ ≤
        low)
    (htail :
      ‖∫ u in (Set.Icc (-T) T)ᶜ,
            Complex.exp (-(b : ℂ) * (u : ℂ) ^ 2 - (center : ℂ) * Complex.I * u) *
              larsenFourierProduct Q weight phase u‖ ≤
        tail) :
    ‖∫ u : ℝ,
          Complex.exp (-(b : ℂ) * (u : ℂ) ^ 2 - (center : ℂ) * Complex.I * u) *
            larsenFourierProduct Q weight phase u‖ ≤
      low + B * Real.sqrt (Real.pi / b) + tail := by
  let f (u : ℝ) :=
    Complex.exp (-(b : ℂ) * (u : ℂ) ^ 2 - (center : ℂ) * Complex.I * u) *
      larsenFourierProduct Q weight phase u
  have hf := larsen_gaussian_product_integrable Q weight phase hb center
  have hm :=
    larsen_gaussian_band_bound Q weight phase hb hB center _
      (measurableSet_Icc.diff measurableSet_Icc) hprod
  change ‖∫ u, f u‖ ≤ _
  rw [larsen_integral_split f hf htT]
  exact (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add hlow hm)) htail)

/-- Add the three norm bounds to control the whole character integral.
The supplied low-band bound can come from the pruned character support. -/
theorem larsen_gaussian_norm_upper {ι : Type*} (Q : Finset ι) (weight phase : ι → ℝ)
    {b B t T low : ℝ} (hb : 0 < b) (hB : 0 ≤ B) (ht : 0 ≤ t) (htT : t ≤ T) (center : ℝ)
    (hprod : ∀ u ∈ Set.Icc (-T) T \ Set.Icc (-t) t, ‖larsenFourierProduct Q weight phase u‖ ≤ B)
    (hlow :
      ‖∫ u in Set.Icc (-t) t,
            Complex.exp (-(b : ℂ) * (u : ℂ) ^ 2 - (center : ℂ) * Complex.I * u) *
              larsenFourierProduct Q weight phase u‖ ≤
        low) :
    ‖∫ u : ℝ,
          Complex.exp (-(b : ℂ) * (u : ℂ) ^ 2 - (center : ℂ) * Complex.I * u) *
            larsenFourierProduct Q weight phase u‖ ≤
      low + B * Real.sqrt (Real.pi / b) +
        Real.exp (-(b / 2) * T ^ 2) * Real.sqrt (Real.pi / (b / 2)) := by
  exact
    larsen_gaussian_norm_of_tail Q weight phase hb hB htT center hprod hlow
      (larsen_gaussian_tail_bound Q weight phase hb (ht.trans htT) center)

/-- For a Dirichlet character satisfying the half-count on the middle
band, a central-band lower bound extends to the whole real integral with
explicit middle-band and tail errors. -/
theorem larsen_character_integral_lower {D l : ℕ} [NeZero D] (χ : DirichletCharacter ℂ D)
    (Q : Finset ℕ) (g : ℕ → (ZMod D)ˣ) (hl : 0 < l) (hg : ∀ q, g q ^ l = 1) (hQ : 0 < Q.card)
    {b Φ t T : ℝ} (hb : 0 < b) (hΦ : 1 ≤ Φ) (ht : 0 ≤ t) (htT : t ≤ T) (center : ℝ)
    (hhalf :
      ∀ u ∈ Set.Icc (-T) T \ Set.Icc (-t) t,
        let ε := 8 * Real.sqrt (Real.log Φ / Q.card)
        let bad (q : ℕ) := ∃ j : ℤ, |u * Real.log q - (j : ℝ) * (2 * Real.pi / l)| < ε
        letI : DecidablePred bad := Classical.decPred _
        2 * (Q.filter bad).card ≤ Q.card) :
    let f (u : ℝ) :=
      Complex.exp (-(b : ℂ) * (u : ℂ) ^ 2 - (center : ℂ) * Complex.I * u) *
        larsenFourierProduct Q (fun q ↦ Real.log q) (larsenCharacterPhase χ g) u
    (∫ u in Set.Icc (-t) t, f u).re - Φ⁻¹ * Real.sqrt (Real.pi / b) -
        Real.exp (-(b / 2) * T ^ 2) * Real.sqrt (Real.pi / (b / 2)) ≤
      (∫ u, f u).re := by
  refine
    larsen_gaussian_real_lower Q _ _ hb (inv_nonneg.mpr (zero_le_one.trans hΦ)) ht htT center ?_
  intro u hu
  exact
    (larsen_character_prod_decay χ Q g hl hg (mul_nonneg (by norm_num only) (Real.sqrt_nonneg _))
          (hhalf u hu)).trans
      (larsen_fourier_decay_le_inv (Nat.cast_pos.mpr hQ) hΦ)

/-- Centering each principal Fourier factor extracts a cosine and a
linear phase equal to half the weight. -/
private theorem larsen_principal_factor (x : ℝ) :
    (1 + Complex.exp ((x : ℂ) * Complex.I)) / 2 =
      Complex.exp ((↑(x / 2) : ℂ) * Complex.I) * (Real.cos (x / 2) : ℂ) := by
  rw [Complex.ofReal_cos, Complex.cos, ← mul_div_assoc, mul_add, ← Complex.exp_add, ←
    Complex.exp_add, Complex.ofReal_div, Complex.ofReal_ofNat]
  rw [show (x : ℂ) / 2 * Complex.I + (x : ℂ) / 2 * Complex.I = (x : ℂ) * Complex.I by ring,
    show (x : ℂ) / 2 * Complex.I + -((x : ℂ) / 2) * Complex.I = 0 by ring, Complex.exp_zero,
    add_comm]

/-- In the principal term, the real part of the centered Fourier integrand
is a real Gaussian times the cosines of the displacement and individual weights. -/
theorem larsen_principal_integrand_re {ι : Type*} (Q : Finset ι) (weight : ι → ℝ) (b center u : ℝ) :
    (Complex.exp (-(b : ℂ) * (u : ℂ) ^ 2 - (center : ℂ) * Complex.I * u) *
          larsenFourierProduct Q weight (fun _ ↦ 0) u).re =
      Real.exp (-b * u ^ 2) * Real.cos (u * ((∑ q ∈ Q, weight q) / 2 - center)) *
        ∏ q ∈ Q, Real.cos (u * weight q / 2) := by
  rw [larsenFourierProduct]
  simp_rw [add_zero, larsen_principal_factor]
  rw [Finset.prod_mul_distrib, ← Complex.exp_sum, ← mul_assoc, ← Complex.exp_add, ←
    Complex.ofReal_prod, ← Finset.sum_mul, ← Complex.ofReal_sum, ← Finset.sum_div, ← Finset.mul_sum]
  have he :
    -(b : ℂ) * (u : ℂ) ^ 2 - (center : ℂ) * Complex.I * u +
        ((↑(u * (∑ q ∈ Q, weight q) / 2) : ℂ) * Complex.I) =
      (↑(-b * u ^ 2) : ℂ) + (↑(u * ((∑ q ∈ Q, weight q) / 2 - center)) : ℂ) * Complex.I := by
    simp only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_ofNat, Complex.ofReal_sub,
      Complex.ofReal_neg, Complex.ofReal_pow]
    ring
  rw [he, Complex.exp_add, ← Complex.ofReal_exp]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_mul, sub_zero,
    Complex.exp_ofReal_mul_I_re]

/-- For factors in `[0,1]`, the deficit of their finite product is at
most the sum of the deficits. -/
private theorem larsen_prod_one_sub {ι : Type*} (Q : Finset ι) (a : ι → ℝ) (h₀ : ∀ q ∈ Q, 0 ≤ a q)
    (h₁ : ∀ q ∈ Q, a q ≤ 1) : 1 - ∑ q ∈ Q, a q ≤ ∏ q ∈ Q, (1 - a q) := by
  classical
    induction Q using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, sub_zero, Finset.prod_empty, le_refl]
  | insert q Q hq
    ih =>
    have hin (r : ι) (hr : r ∈ Q) : r ∈ insert q Q := Finset.mem_insert_of_mem hr
    have hq₀ := h₀ q (Finset.mem_insert_self _ _)
    have hq₁ := h₁ q (Finset.mem_insert_self _ _)
    have hsum := Finset.sum_nonneg (fun r hr ↦ h₀ r (hin r hr))
    rw [Finset.sum_insert hq, Finset.prod_insert hq]
    refine
      le_trans ?_
        (mul_le_mul_of_nonneg_left (ih (fun r hr ↦ h₀ r (hin r hr)) (fun r hr ↦ h₁ r (hin r hr)))
          (sub_nonneg.mpr hq₁))
    nlinarith only [mul_nonneg hq₀ hsum]

/-- Lower-bound the principal product and displacement cosine separately
using the quadratic weight budget and the squared displacement angle. -/
private theorem larsen_principal_point_of_budget {ι : Type*} (Q : Finset ι) (weight : ι → ℝ)
    {b center t u P C : ℝ} (hb : 0 ≤ b) (hu : |u| ≤ t) (hP : 0 ≤ P) (hC : 0 ≤ C)
    (hvar : t ^ 2 * (∑ q ∈ Q, weight q ^ 2) ≤ 8 * (1 - P))
    (hshift : (t * |(∑ q ∈ Q, weight q) / 2 - center|) ^ 2 ≤ 2 * (1 - C)) :
    Real.exp (-b * t ^ 2) * C * P ≤
      (Complex.exp (-(b : ℂ) * (u : ℂ) ^ 2 - (center : ℂ) * Complex.I * u) *
          larsenFourierProduct Q weight (fun _ ↦ 0) u).re := by
  rw [larsen_principal_integrand_re]
  let a (q : ι) := (u * weight q / 2) ^ 2 / 2
  have h₀ (q : ι) : 0 ≤ a q := div_nonneg (sq_nonneg _) zero_le_two
  have hs := pow_le_pow_left₀ (abs_nonneg u) hu 2
  rw [sq_abs] at hs
  have hv₀ := Finset.sum_nonneg (fun q (_ : q ∈ Q) ↦ sq_nonneg (weight q))
  have hsum : (∑ q ∈ Q, a q) ≤ 1 - P := by
    have he : (∑ q ∈ Q, a q) = (u ^ 2 / 8) * ∑ q ∈ Q, weight q ^ 2 := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro q _
      dsimp only [a]
      ring
    rw [he]
    have hh := mul_le_mul_of_nonneg_right hs hv₀
    nlinarith only [hh, hvar]
  have h₁ (q : ι) (hq : q ∈ Q) : a q ≤ 1 :=
    (Finset.single_le_sum (fun r _ ↦ h₀ r) hq).trans (hsum.trans (sub_le_self _ hP))
  have hprod : P ≤ ∏ q ∈ Q, Real.cos (u * weight q / 2) := by
    refine (show P ≤ 1 - ∑ q ∈ Q, a q by linarith only [hsum]).trans ?_
    exact
      (larsen_prod_one_sub Q a (fun q _ ↦ h₀ q) h₁).trans
        (Finset.prod_le_prod₀ (fun q hq ↦ sub_nonneg.mpr (h₁ q hq))
          (fun _ _ ↦ Real.one_sub_sq_div_two_le_cos))
  have hz : |u * ((∑ q ∈ Q, weight q) / 2 - center)| ≤ t * |(∑ q ∈ Q, weight q) / 2 - center| := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right hu (abs_nonneg _)
  have hzsq := (pow_le_pow_left₀ (abs_nonneg _) hz 2).trans hshift
  rw [sq_abs] at hzsq
  have hcos := Real.one_sub_sq_div_two_le_cos (x := u * ((∑ q ∈ Q, weight q) / 2 - center))
  have hcos' : C ≤ Real.cos (u * ((∑ q ∈ Q, weight q) / 2 - center)) := by
    linarith only [hzsq, hcos]
  have hG := Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hs (neg_nonpos.mpr hb))
  have hm := mul_le_mul hG hcos' hC (Real.exp_pos _).le
  have hm₀ := mul_nonneg (Real.exp_pos (-b * u ^ 2)).le (hC.trans hcos')
  exact mul_le_mul hm hprod hP hm₀

/-- Integrate the separate pointwise budgets for the principal product
and the displacement cosine over the symmetric central interval. -/
theorem larsen_principal_low_budget {ι : Type*} (Q : Finset ι) (weight : ι → ℝ) {b center t P C : ℝ}
    (hb : 0 < b) (ht : 0 ≤ t) (hP : 0 ≤ P) (hC : 0 ≤ C)
    (hvar : t ^ 2 * (∑ q ∈ Q, weight q ^ 2) ≤ 8 * (1 - P))
    (hshift : (t * |(∑ q ∈ Q, weight q) / 2 - center|) ^ 2 ≤ 2 * (1 - C)) :
    2 * t * (Real.exp (-b * t ^ 2) * C * P) ≤
      (∫ u in Set.Icc (-t) t,
          Complex.exp (-(b : ℂ) * (u : ℂ) ^ 2 - (center : ℂ) * Complex.I * u) *
            larsenFourierProduct Q weight (fun _ ↦ 0) u).re := by
  have hf :=
    (larsen_gaussian_product_integrable Q weight (fun _ ↦ 0) hb center).integrableOn (s :=
      Set.Icc (-t) t)
  let f (u : ℝ) :=
    Complex.exp (-(b : ℂ) * (u : ℂ) ^ 2 - (center : ℂ) * Complex.I * u) *
      larsenFourierProduct Q weight (fun _ ↦ 0) u
  change _ ≤ RCLike.re (∫ u in Set.Icc (-t) t, f u)
  rw [← integral_re hf]
  calc
    _ = ∫ _u in Set.Icc (-t) t, Real.exp (-b * t ^ 2) * C * P := by
      rw [MeasureTheory.setIntegral_const, MeasureTheory.measureReal_def, Real.volume_Icc,
        ENNReal.toReal_ofReal (by linarith only [ht]), smul_eq_mul]
      ring
    _ ≤ _ :=
      MeasureTheory.setIntegral_mono_on
        (MeasureTheory.integrableOn_const
          (by
            rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top))
        hf.re measurableSet_Icc
        (fun _ hu ↦
          larsen_principal_point_of_budget Q weight hb.le (abs_le.mpr hu) hP hC hvar hshift)

/-- On a central interval with small quadratic weight and small center
shift, the principal integrand has real part at least a quarter of the
Gaussian value at the interval's endpoint. -/
theorem larsen_principal_low_point {ι : Type*} (Q : Finset ι) (weight : ι → ℝ) {b center t u : ℝ}
    (hb : 0 ≤ b) (hu : |u| ≤ t) (hvar : t ^ 2 * (∑ q ∈ Q, weight q ^ 2) ≤ 4)
    (hshift : t * |(∑ q ∈ Q, weight q) / 2 - center| ≤ 1) :
    Real.exp (-b * t ^ 2) / 4 ≤
      (Complex.exp (-(b : ℂ) * (u : ℂ) ^ 2 - (center : ℂ) * Complex.I * u) *
          larsenFourierProduct Q weight (fun _ ↦ 0) u).re := by
  have hv : t ^ 2 * (∑ q ∈ Q, weight q ^ 2) ≤ 8 * (1 - (1 / 2 : ℝ)) := by
    norm_num only at ⊢
    linarith only [hvar]
  have hs := pow_le_pow_left₀ (mul_nonneg ((abs_nonneg _).trans hu) (abs_nonneg _)) hshift 2
  have hi :=
    larsen_principal_point_of_budget Q weight hb hu (by norm_num only : (0 : ℝ) ≤ 1 / 2)
      (by norm_num only : (0 : ℝ) ≤ 1 / 2) hv
      (show _ ≤ 2 * (1 - (1 / 2 : ℝ)) by
        norm_num only at hs ⊢; exact hs)
  linarith only [hi]

/-- Integrate the principal pointwise bound on the symmetric central
frequency interval. -/
theorem larsen_principal_low_integral {ι : Type*} (Q : Finset ι) (weight : ι → ℝ) {b center t : ℝ}
    (hb : 0 < b) (ht : 0 ≤ t) (hvar : t ^ 2 * (∑ q ∈ Q, weight q ^ 2) ≤ 4)
    (hshift : t * |(∑ q ∈ Q, weight q) / 2 - center| ≤ 1) :
    t * Real.exp (-b * t ^ 2) / 2 ≤
      (∫ u in Set.Icc (-t) t,
          Complex.exp (-(b : ℂ) * (u : ℂ) ^ 2 - (center : ℂ) * Complex.I * u) *
            larsenFourierProduct Q weight (fun _ ↦ 0) u).re := by
  have hv : t ^ 2 * (∑ q ∈ Q, weight q ^ 2) ≤ 8 * (1 - (1 / 2 : ℝ)) := by
    norm_num only at ⊢
    linarith only [hvar]
  have hs := pow_le_pow_left₀ (mul_nonneg ht (abs_nonneg _)) hshift 2
  have hi :=
    larsen_principal_low_budget Q weight hb ht (by norm_num only : (0 : ℝ) ≤ 1 / 2)
      (by norm_num only : (0 : ℝ) ≤ 1 / 2) hv
      (show _ ≤ 2 * (1 - (1 / 2 : ℝ)) by
        norm_num only at hs ⊢; exact hs)
  linarith only [hi]

/-- The principal integrand has nonnegative real part while the centered
displacement and each half-weight angle stay in the nonnegative cosine range. -/
theorem larsen_principal_re_nonneg {ι : Type*} (Q : Finset ι) (weight : ι → ℝ) (b center u : ℝ)
    (hshift : |u * ((∑ q ∈ Q, weight q) / 2 - center)| ≤ Real.pi / 2)
    (hweight : ∀ q ∈ Q, |u * weight q / 2| ≤ Real.pi / 2) :
    0 ≤
      (Complex.exp (-(b : ℂ) * (u : ℂ) ^ 2 - (center : ℂ) * Complex.I * u) *
          larsenFourierProduct Q weight (fun _ ↦ 0) u).re := by
  rw [larsen_principal_integrand_re]
  exact
    mul_nonneg (mul_nonneg (Real.exp_pos _).le (Real.cos_nonneg_of_mem_Icc (abs_le.mp hshift)))
      (Finset.prod_nonneg (fun q hq ↦ Real.cos_nonneg_of_mem_Icc (abs_le.mp (hweight q hq))))

/-- On the first quadrant, the derivative of `exp (x² / 2) * cos x`
is nonpositive by the tangent inequality. -/
private theorem larsen_cos_le_gaussian_pos {x : ℝ} (hx : 0 ≤ x) (hπ : x < Real.pi / 2) :
    Real.cos x ≤ Real.exp (-(x ^ 2 / 2)) := by
  let f (z : ℝ) := Real.exp (z ^ 2 / 2) * Real.cos z
  have hd (z : ℝ) : HasDerivAt f (Real.exp (z ^ 2 / 2) * (z * Real.cos z - Real.sin z)) z := by
    have h := (((hasDerivAt_id z).pow 2).div_const 2).exp.mul (Real.hasDerivAt_cos z)
    change HasDerivAt f _ z at h
    convert h using 1
    simp only [Pi.pow_apply, id_eq, Nat.cast_ofNat, Nat.reduceSub, pow_one]
    ring
  have ha : AntitoneOn f (Set.Icc 0 x) := by
    apply
      antitoneOn_of_deriv_nonpos (convex_Icc _ _) (fun z _ ↦ (hd z).continuousAt.continuousWithinAt)
    · exact fun z _ ↦ (hd z).differentiableAt.differentiableWithinAt
    intro z hz
    have hz' := interior_subset hz
    have hzπ : z < Real.pi / 2 := hz'.2.trans_lt hπ
    have hpos :=
      Real.cos_pos_of_mem_Ioo ⟨(neg_lt_zero.mpr (half_pos Real.pi_pos)).trans_le hz'.1, hzπ⟩
    have ht := Real.le_tan hz'.1 hzπ
    rw [Real.tan_eq_sin_div_cos, le_div_iff₀ hpos] at ht
    rw [(hd z).deriv]
    exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (sub_nonpos.mpr ht)
  have h := ha ⟨le_rfl, hx⟩ ⟨hx, le_rfl⟩ hx
  change Real.exp (x ^ 2 / 2) * Real.cos x ≤ Real.exp (0 ^ 2 / 2) * Real.cos 0 at h
  rw [zero_pow two_ne_zero, zero_div, Real.exp_zero, Real.cos_zero, mul_one] at h
  rw [Real.exp_neg, ← one_div]
  exact (le_div_iff₀ (Real.exp_pos _)).mpr (by simpa only [mul_comm] using h)

/-- For a small real angle, the absolute cosine is bounded by the
Gaussian with quadratic coefficient one half. -/
private theorem larsen_abs_cos_le_gaussian {x : ℝ} (hx : |x| < Real.pi / 2) :
    |Real.cos x| ≤ Real.exp (-(x ^ 2 / 2)) := by
  rw [abs_of_nonneg (Real.cos_nonneg_of_mem_Icc (abs_le.mp hx.le))]
  rw [← Real.cos_abs x, ← sq_abs x]
  exact larsen_cos_le_gaussian_pos (abs_nonneg _) hx

/-- The principal product is bounded by a Gaussian whose quadratic
coefficient is one eighth of the sum of squared endpoint weights.
This estimate controls the principal integral past the positive band. -/
theorem larsen_principal_prod_gaussian {ι : Type*} (Q : Finset ι) (weight : ι → ℝ) (u : ℝ)
    (hangle : ∀ q ∈ Q, |u * weight q / 2| < Real.pi / 2) :
    ‖larsenFourierProduct Q weight (fun _ ↦ 0) u‖ ≤
      Real.exp (-((∑ q ∈ Q, weight q ^ 2) / 8) * u ^ 2) := by
  rw [larsenFourierProduct, norm_prod]
  simp only [add_zero, larsen_principal_factor, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul,
    Complex.norm_real, Real.norm_eq_abs]
  calc
    _ ≤ ∏ q ∈ Q, Real.exp (-((u * weight q / 2) ^ 2 / 2)) :=
      Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _)
        (fun q hq ↦ larsen_abs_cos_le_gaussian (hangle q hq))
    _ = _ := by
      rw [← Real.exp_sum, Finset.sum_neg_distrib, neg_mul]
      apply congrArg (fun x : ℝ ↦ Real.exp (-x))
      rw [div_mul_eq_mul_div, mul_comm, Finset.mul_sum, Finset.sum_div]
      apply Finset.sum_congr rfl
      intro q _
      ring

/-- Extend the central principal lower bound across a larger symmetric
interval on which the centered integrand has nonnegative real part. -/
theorem larsen_principal_positive_band {ι : Type*} (Q : Finset ι) (weight : ι → ℝ)
    {b center t T main : ℝ} (hb : 0 < b) (htT : t ≤ T)
    (hcenter : T * |(∑ q ∈ Q, weight q) / 2 - center| ≤ Real.pi / 2)
    (hweight : ∀ q ∈ Q, T * |weight q / 2| ≤ Real.pi / 2)
    (hmain :
      main ≤
        (∫ u in Set.Icc (-t) t,
            Complex.exp (-(b : ℂ) * (u : ℂ) ^ 2 - (center : ℂ) * Complex.I * u) *
              larsenFourierProduct Q weight (fun _ ↦ 0) u).re) :
    main ≤
      (∫ u in Set.Icc (-T) T,
          Complex.exp (-(b : ℂ) * (u : ℂ) ^ 2 - (center : ℂ) * Complex.I * u) *
            larsenFourierProduct Q weight (fun _ ↦ 0) u).re := by
  let f (u : ℝ) :=
    Complex.exp (-(b : ℂ) * (u : ℂ) ^ 2 - (center : ℂ) * Complex.I * u) *
      larsenFourierProduct Q weight (fun _ ↦ 0) u
  have hf : MeasureTheory.Integrable f := larsen_gaussian_product_integrable Q weight _ hb center
  have hnonneg (u : ℝ) (hu : u ∈ Set.Icc (-T) T) : 0 ≤ (f u).re := by
    have hu' := abs_le.mpr hu
    apply larsen_principal_re_nonneg
    · rw [abs_mul]
      exact (mul_le_mul_of_nonneg_right hu' (abs_nonneg _)).trans hcenter
    · intro q hq
      rw [mul_div_assoc, abs_mul]
      exact (mul_le_mul_of_nonneg_right hu' (abs_nonneg _)).trans (hweight q hq)
  have hsub : Set.Icc (-t) t ⊆ Set.Icc (-T) T := Set.Icc_subset_Icc (neg_le_neg htT) htT
  have hm : (∫ u in Set.Icc (-t) t, (f u).re) ≤ ∫ u in Set.Icc (-T) T, (f u).re :=
    MeasureTheory.setIntegral_mono_set hf.re.integrableOn
      ((MeasureTheory.ae_restrict_iff' measurableSet_Icc).mpr (Filter.Eventually.of_forall hnonneg))
      (Filter.Eventually.of_forall hsub)
  change (∫ u in Set.Icc (-t) t, RCLike.re (f u)) ≤ ∫ u in Set.Icc (-T) T, RCLike.re (f u) at hm
  rw [integral_re hf.integrableOn, integral_re hf.integrableOn] at hm
  exact hmain.trans hm

/-- The one-sided Gaussian tail is bounded by the integral of the
exponential of the tangent to its exponent at the cutoff. -/
private theorem larsen_gaussian_Ioi_le {a s : ℝ} (ha : 0 < a) (hs : 0 < s) :
    (∫ u in Set.Ioi s, Real.exp (-a * u ^ 2)) ≤ Real.exp (-a * s ^ 2) / (2 * a * s) := by
  let m := 2 * a * s
  let C := Real.exp (a * s ^ 2)
  have hm : 0 < m := mul_pos (mul_pos zero_lt_two ha) hs
  have hi := (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hm) s).const_mul C
  calc
    _ ≤ ∫ u in Set.Ioi s, C * Real.exp (-m * u) := by
      apply
        MeasureTheory.setIntegral_mono_on (integrable_exp_neg_mul_sq ha).integrableOn hi
          measurableSet_Ioi
      intro u _
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      dsimp only [m]
      nlinarith only [mul_nonneg ha.le (sq_nonneg (u - s))]
    _ = _ := by
      rw [MeasureTheory.integral_const_mul, integral_exp_mul_Ioi (neg_lt_zero.mpr hm),
        neg_div_neg_eq, ← mul_div_assoc, ← Real.exp_add]
      congr 2
      dsimp only [C, m]
      ring

/-- A Gaussian pointwise majorant on any measurable subset outside the
symmetric cutoff gives a tail integral bound with the full exponent. -/
theorem larsen_gaussian_cutoff_bound {a s : ℝ} (ha : 0 < a) (hs : 0 < s) (f : ℝ → ℂ) (S : Set ℝ)
    (hS : MeasurableSet S) (hsub : S ⊆ (Set.Icc (-s) s)ᶜ)
    (hpoint : ∀ u ∈ S, ‖f u‖ ≤ Real.exp (-a * u ^ 2)) :
    ‖∫ u in S, f u‖ ≤ Real.exp (-a * s ^ 2) / (a * s) := by
  let F (u : ℝ) := Real.exp (-a * u ^ 2)
  have hi : MeasureTheory.Integrable F := integrable_exp_neg_mul_sq ha
  have hnorm : ‖∫ u in S, f u‖ ≤ ∫ u in S, F u :=
    MeasureTheory.norm_integral_le_of_norm_le hi.integrableOn
      ((MeasureTheory.ae_restrict_iff' hS).mpr (Filter.Eventually.of_forall hpoint))
  have hmono : (∫ u in S, F u) ≤ ∫ u in (Set.Icc (-s) s)ᶜ, F u :=
    MeasureTheory.setIntegral_mono_set hi.integrableOn
      (Filter.Eventually.of_forall (fun u ↦ (Real.exp_pos (-a * u ^ 2)).le))
      (Filter.Eventually.of_forall hsub)
  have hneg : (∫ u in Set.Iio (-s), F u) = ∫ u in Set.Ioi s, F u := by
    rw [← MeasureTheory.integral_Iic_eq_integral_Iio, ← integral_comp_neg_Ioi]
    apply MeasureTheory.setIntegral_congr_fun measurableSet_Ioi
    intro u _
    dsimp only [F]
    rw [neg_sq]
  have hdis : Disjoint (Set.Iio (-s)) (Set.Ioi s) :=
    Set.disjoint_left.mpr (fun _ hl hr ↦ (hr.trans hl).not_ge (neg_le_self hs.le))
  refine hnorm.trans (hmono.trans ?_)
  have he : (Set.Icc (-s) s)ᶜ = Set.Iio (-s) ∪ Set.Ioi s := by
    ext u
    simp only [Set.mem_compl_iff, Set.mem_Icc, not_and_or, not_le, Set.mem_union, Set.mem_Iio,
      Set.mem_Ioi]
  rw [he, MeasureTheory.setIntegral_union hdis measurableSet_Ioi hi.integrableOn hi.integrableOn,
    hneg]
  have h := larsen_gaussian_Ioi_le ha hs
  dsimp only [F]
  refine (add_le_add h h).trans_eq ?_
  rw [← add_div, ← two_mul, mul_assoc, mul_div_mul_left _ _ two_ne_zero]

/-- Retain the full Gaussian exponent in the high-frequency tail bound.
The Fourier product has norm at most one and the cutoff is positive. -/
theorem larsen_gaussian_tail_full {ι : Type*} (Q : Finset ι) (weight phase : ι → ℝ) {b T : ℝ}
    (hb : 0 < b) (hT : 0 < T) (center : ℝ) :
    ‖∫ u in (Set.Icc (-T) T)ᶜ,
          Complex.exp (-(b : ℂ) * (u : ℂ) ^ 2 - (center : ℂ) * Complex.I * u) *
            larsenFourierProduct Q weight phase u‖ ≤
      Real.exp (-b * T ^ 2) / (b * T) := by
  apply larsen_gaussian_cutoff_bound hb hT _ _ measurableSet_Icc.compl (fun _ hu ↦ hu)
  intro u _
  rw [norm_mul, larsen_gaussian_kernel_norm]
  exact mul_le_of_le_one_right (Real.exp_pos _).le (larsen_fourier_norm_le_one Q weight phase u)

/-- At the chosen Gaussian scale the exponent at the cutoff is
`log Φ` and the tail denominator has reciprocal `4A`. -/
private theorem larsen_tail_factor {A Φ : ℝ} (hA : 0 < A) (hΦ : 1 < Φ) :
    let b : ℝ := (16 * A ^ 2 * Real.log Φ)⁻¹
    let T : ℝ := 4 * A * Real.log Φ
    Real.exp (-b * T ^ 2) / (b * T) = 4 * A / Φ := by
  intro b T
  have hlog := Real.log_pos hΦ
  have hA4 : 0 < 4 * A := mul_pos (by norm_num only) hA
  have hden : 0 < 16 * A ^ 2 * Real.log Φ :=
    mul_pos (mul_pos (by norm_num only) (sq_pos_of_pos hA)) hlog
  have hbt : b * T = (4 * A)⁻¹ := by
    rw [← one_div]
    apply (eq_div_iff hA4.ne').mpr
    calc
      b * T * (4 * A) = b * (16 * A ^ 2 * Real.log Φ) := by
        dsimp only [T]
        ring
      _ = 1 := inv_mul_cancel₀ hden.ne'
  have hbt2 : b * T ^ 2 = Real.log Φ := by
    rw [sq, ← mul_assoc, hbt]
    change (4 * A)⁻¹ * (4 * A * Real.log Φ) = _
    rw [← mul_assoc, inv_mul_cancel₀ hA4.ne', one_mul]
  rw [neg_mul, hbt2, hbt, Real.exp_neg, Real.exp_log (zero_lt_one.trans hΦ), div_inv_eq_mul]
  rw [div_eq_mul_inv, mul_comm]

/-- For the Fourier Gaussian coefficient and upper cutoff in Larsen's
counting argument the full-exponent tail bound simplifies to `4A/Φ`. -/
theorem larsen_gaussian_tail_config {ι : Type*} (Q : Finset ι) (weight phase : ι → ℝ) {A Φ : ℝ}
    (hA : 0 < A) (hΦ : 1 < Φ) (center : ℝ) :
    let b : ℝ := (16 * A ^ 2 * Real.log Φ)⁻¹
    let T : ℝ := 4 * A * Real.log Φ
    ‖∫ u in (Set.Icc (-T) T)ᶜ,
          Complex.exp (-(b : ℂ) * (u : ℂ) ^ 2 - (center : ℂ) * Complex.I * u) *
            larsenFourierProduct Q weight phase u‖ ≤
      4 * A / Φ := by
  intro b T
  have hlog := Real.log_pos hΦ
  have hb : 0 < b := inv_pos.mpr (mul_pos (mul_pos (by norm_num only) (sq_pos_of_pos hA)) hlog)
  have hT : 0 < T := mul_pos (mul_pos (by norm_num only) hA) hlog
  exact (larsen_gaussian_tail_full Q weight phase hb hT center).trans_eq (larsen_tail_factor hA hΦ)

/-- At Larsen's Gaussian scale the middle-band factor is at most
`8A / sqrt Φ`. This uses the full Gaussian mass with the inverse-`Φ`
Fourier-product bound. -/
theorem larsen_middle_error_config {A Φ : ℝ} (hA : 0 < A) (hΦ : 1 < Φ) :
    Φ⁻¹ * Real.sqrt (Real.pi / (16 * A ^ 2 * Real.log Φ)⁻¹) ≤ 8 * A / Real.sqrt Φ := by
  have hΦ' : 0 < Φ := zero_lt_one.trans hΦ
  have hlog := Real.log_pos hΦ
  have hlogΦ : Real.log Φ ≤ Φ := (Real.log_le_sub_one_of_pos hΦ').trans (sub_le_self _ zero_le_one)
  have hπ : Real.pi * Real.log Φ ≤ 4 * Φ :=
    (mul_le_mul_of_nonneg_right Real.pi_lt_four.le hlog.le).trans
      (mul_le_mul_of_nonneg_left hlogΦ (by norm_num only))
  have hsq : Real.pi / (16 * A ^ 2 * Real.log Φ)⁻¹ ≤ (8 * A * Real.sqrt Φ) ^ 2 := by
    rw [div_inv_eq_mul, mul_pow, Real.sq_sqrt hΦ'.le]
    have h := mul_le_mul_of_nonneg_right hπ (sq_nonneg A)
    nlinarith only [h]
  have hs :=
    (Real.sqrt_le_iff).mpr
      ⟨mul_nonneg (mul_nonneg (by norm_num only) hA.le) (Real.sqrt_nonneg _), hsq⟩
  refine (mul_le_mul_of_nonneg_left hs (inv_nonneg.mpr hΦ'.le)).trans_eq ?_
  rw [← div_eq_inv_mul]
  apply (div_eq_div_iff hΦ'.ne' (Real.sqrt_pos.mpr hΦ').ne').mpr
  rw [mul_assoc, ← sq, Real.sq_sqrt hΦ'.le]

/-- Between the positive principal band and the start of nonresonance,
the product's Gaussian decay adds to the Gaussian in the Fourier kernel. -/
theorem larsen_principal_gap_bound {ι : Type*} (Q : Finset ι) (weight : ι → ℝ) {b center s t : ℝ}
    (hb : 0 < b) (hs : 0 < s) (hangle : ∀ q ∈ Q, t * |weight q / 2| < Real.pi / 2) :
    let a := b + (∑ q ∈ Q, weight q ^ 2) / 8
    ‖∫ u in Set.Icc (-t) t \ Set.Icc (-s) s,
          Complex.exp (-(b : ℂ) * (u : ℂ) ^ 2 - (center : ℂ) * Complex.I * u) *
            larsenFourierProduct Q weight (fun _ ↦ 0) u‖ ≤
      Real.exp (-a * s ^ 2) / (a * s) := by
  intro a
  have ha : 0 < a :=
    add_pos_of_pos_of_nonneg hb
      (div_nonneg (Finset.sum_nonneg (fun q _ ↦ sq_nonneg (weight q))) (by norm_num only))
  apply
    larsen_gaussian_cutoff_bound ha hs _ _ (measurableSet_Icc.diff measurableSet_Icc)
      (fun _ hu ↦ hu.2)
  intro u hu
  have hp :=
    larsen_principal_prod_gaussian Q weight u
      (fun q hq ↦ by
        rw [mul_div_assoc, abs_mul]
        exact (mul_le_mul_of_nonneg_right (abs_le.mpr hu.1) (abs_nonneg _)).trans_lt (hangle q hq))
  rw [norm_mul, larsen_gaussian_kernel_norm]
  refine (mul_le_mul_of_nonneg_left hp (Real.exp_pos _).le).trans_eq ?_
  rw [← Real.exp_add]
  congr 1
  dsimp only [a]
  ring

/-- Combine a lower bound on the positive principal band with the
intervening Gaussian error, the middle-band bound and the high-frequency tail. -/
theorem larsen_principal_four_bands {ι : Type*} (Q : Finset ι) (weight : ι → ℝ)
    {b center s t T B main : ℝ} (hb : 0 < b) (hs : 0 < s) (hst : s ≤ t) (htT : t ≤ T) (hB : 0 ≤ B)
    (hangle : ∀ q ∈ Q, t * |weight q / 2| < Real.pi / 2)
    (hprod :
      ∀ u ∈ Set.Icc (-T) T \ Set.Icc (-t) t, ‖larsenFourierProduct Q weight (fun _ ↦ 0) u‖ ≤ B)
    (hmain :
      main ≤
        (∫ u in Set.Icc (-s) s,
            Complex.exp (-(b : ℂ) * (u : ℂ) ^ 2 - (center : ℂ) * Complex.I * u) *
              larsenFourierProduct Q weight (fun _ ↦ 0) u).re) :
    let a := b + (∑ q ∈ Q, weight q ^ 2) / 8
    main - Real.exp (-a * s ^ 2) / (a * s) - B * Real.sqrt (Real.pi / b) -
        Real.exp (-b * T ^ 2) / (b * T) ≤
      (∫ u : ℝ,
          Complex.exp (-(b : ℂ) * (u : ℂ) ^ 2 - (center : ℂ) * Complex.I * u) *
            larsenFourierProduct Q weight (fun _ ↦ 0) u).re := by
  intro a
  let f (u : ℝ) :=
    Complex.exp (-(b : ℂ) * (u : ℂ) ^ 2 - (center : ℂ) * Complex.I * u) *
      larsenFourierProduct Q weight (fun _ ↦ 0) u
  have hf := larsen_gaussian_product_integrable Q weight (fun _ ↦ 0) hb center
  have hst' : Set.Icc (-s) s ⊆ Set.Icc (-t) t := Set.Icc_subset_Icc (neg_le_neg hst) hst
  have hgap : ‖∫ u in Set.Icc (-t) t \ Set.Icc (-s) s, f u‖ ≤ Real.exp (-a * s ^ 2) / (a * s) :=
    larsen_principal_gap_bound Q weight hb hs hangle
  have hreal :=
    (neg_le_abs (∫ u in Set.Icc (-t) t \ Set.Icc (-s) s, f u).re).trans
      ((Complex.abs_re_le_norm _).trans hgap)
  rw [MeasureTheory.setIntegral_sdiff measurableSet_Icc hf.integrableOn hst',
    Complex.sub_re] at hreal
  have hall :=
    larsen_gaussian_real_of_tail Q weight (fun _ ↦ 0) hb hB htT center hprod
      (larsen_gaussian_tail_full Q weight (fun _ ↦ 0) hb ((hs.trans_le hst).trans_le htT) center)
  change main ≤ (∫ u in Set.Icc (-s) s, f u).re at hmain
  change _ ≤ (∫ u, f u).re
  exact le_trans (by linarith only [hmain, hreal]) hall

/-- At the scale `x` set by the largest weight and endpoint count,
keep the product and the displacement losses separate. Integrating up
to `3x/4` supplies a lower bound of `49x/50`. -/
private theorem larsen_principal_scaled_core {ι : Type*} (Q : Finset ι) (weight : ι → ℝ)
    {b center x : ℝ} (hb : 0 < b) (hx : 0 < x) (hvar : x ^ 2 * (∑ q ∈ Q, weight q ^ 2) ≤ 4)
    (hshift : x * |(∑ q ∈ Q, weight q) / 2 - center| ≤ 1 / 2) (hbsmall : b * x ^ 2 ≤ 1 / 100) :
    49 / 50 * x ≤
      (∫ u in Set.Icc (-(3 * x / 4)) (3 * x / 4),
          Complex.exp (-(b : ℂ) * (u : ℂ) ^ 2 - (center : ℂ) * Complex.I * u) *
            larsenFourierProduct Q weight (fun _ ↦ 0) u).re := by
  let t := 3 * x / 4
  have ht : 0 ≤ t := div_nonneg (mul_nonneg (by norm_num only) hx.le) (by norm_num only)
  have hv : t ^ 2 * (∑ q ∈ Q, weight q ^ 2) ≤ 8 * (1 - (23 / 32 : ℝ)) := by
    dsimp only [t]
    nlinarith only [hvar]
  have hd : t * |(∑ q ∈ Q, weight q) / 2 - center| ≤ 3 / 8 := by
    dsimp only [t]
    linarith only [hshift]
  have hd2 : (t * |(∑ q ∈ Q, weight q) / 2 - center|) ^ 2 ≤ 2 * (1 - (119 / 128 : ℝ)) := by
    have h := pow_le_pow_left₀ (mul_nonneg ht (abs_nonneg _)) hd 2
    norm_num only at h ⊢
    exact h
  have hg : (99 / 100 : ℝ) ≤ Real.exp (-b * t ^ 2) := by
    have ht' : t ≤ x := by
      dsimp only [t]; linarith only [hx]
    have hs := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht ht' 2) hb.le
    exact
      (by linarith only [hs, hbsmall] : (99 / 100 : ℝ) ≤ -b * t ^ 2 + 1).trans
        (Real.add_one_le_exp _)
  refine
    le_trans ?_
      (larsen_principal_low_budget Q weight hb ht (by norm_num only : (0 : ℝ) ≤ 23 / 32)
        (by norm_num only : (0 : ℝ) ≤ 119 / 128) hv hd2)
  have hm := mul_le_mul_of_nonneg_left hg hx.le
  dsimp only [t] at hm
  nlinarith only [hm, hx]

/-- The Gaussian gap starting at `3x` costs at most `8x/9` if
the effective quadratic coefficient satisfies `a * x² ≥ 1/8`. -/
private theorem larsen_principal_scaled_gap {a x : ℝ} (ha : 0 < a) (hx : 0 < x)
    (hv : 1 / 8 ≤ a * x ^ 2) : Real.exp (-a * (3 * x) ^ 2) / (a * (3 * x)) ≤ 8 / 9 * x := by
  have he : (3 : ℝ) ≤ Real.exp (9 / 8) := by
    rw [show (9 / 8 : ℝ) = 1 + 1 / 8 by norm_num only, Real.exp_add]
    have h₁ : (8 / 3 : ℝ) ≤ Real.exp 1 :=
      (by norm_num only : (8 / 3 : ℝ) ≤ 2.7182818283).trans Real.exp_one_gt_d9.le
    have h₂ := Real.add_one_le_exp (1 / 8)
    exact
      (by norm_num only : (3 : ℝ) ≤ (8 / 3) * (1 / 8 + 1)).trans
        (mul_le_mul h₁ h₂ (by norm_num only) (Real.exp_pos _).le)
  have hE : Real.exp (-a * (3 * x) ^ 2) ≤ 1 / 3 := by
    calc
      _ ≤ Real.exp (-(9 / 8)) := Real.exp_le_exp.mpr (by nlinarith only [hv])
      _ ≤ _ := by
        rw [Real.exp_neg, ← one_div]
        exact one_div_le_one_div_of_le (by norm_num only) he
  apply (div_le_iff₀ (mul_pos ha (mul_pos (by norm_num only) hx))).mpr
  exact hE.trans (by nlinarith only [hv])

/-- With the scaled central and gap cuts, the principal integral retains
at least `9x/100` before subtracting the middle-band and high-tail errors. -/
theorem larsen_principal_scaled_lower {ι : Type*} (Q : Finset ι) (weight : ι → ℝ)
    {b center x t T B : ℝ} (hb : 0 < b) (hx : 0 < x) (hst : 3 * x ≤ t) (htT : t ≤ T) (hB : 0 ≤ B)
    (hvar : x ^ 2 * (∑ q ∈ Q, weight q ^ 2) ≤ 4) (hvar' : 1 ≤ x ^ 2 * (∑ q ∈ Q, weight q ^ 2))
    (hshift : x * |(∑ q ∈ Q, weight q) / 2 - center| ≤ 1 / 2) (hbsmall : b * x ^ 2 ≤ 1 / 100)
    (hangle : ∀ q ∈ Q, t * |weight q / 2| < Real.pi / 2)
    (hprod :
      ∀ u ∈ Set.Icc (-T) T \ Set.Icc (-t) t, ‖larsenFourierProduct Q weight (fun _ ↦ 0) u‖ ≤ B) :
    9 / 100 * x - B * Real.sqrt (Real.pi / b) - Real.exp (-b * T ^ 2) / (b * T) ≤
      (∫ u : ℝ,
          Complex.exp (-(b : ℂ) * (u : ℂ) ^ 2 - (center : ℂ) * Complex.I * u) *
            larsenFourierProduct Q weight (fun _ ↦ 0) u).re := by
  let a := b + (∑ q ∈ Q, weight q ^ 2) / 8
  have ha : 0 < a :=
    add_pos_of_pos_of_nonneg hb
      (div_nonneg (Finset.sum_nonneg (fun q _ ↦ sq_nonneg (weight q))) (by norm_num only))
  have hax : 1 / 8 ≤ a * x ^ 2 := by
    dsimp only [a]
    nlinarith only [hvar', mul_nonneg hb.le (sq_nonneg x)]
  have hgap := larsen_principal_scaled_gap ha hx hax
  have hcore := larsen_principal_scaled_core Q weight hb hx hvar hshift hbsmall
  have hs : 0 < 3 * x := mul_pos (by norm_num only) hx
  have hcenter : 3 * x * |(∑ q ∈ Q, weight q) / 2 - center| ≤ Real.pi / 2 := by
    linarith only [hshift, Real.pi_gt_three]
  have hp :=
    larsen_principal_positive_band Q weight hb (show 3 * x / 4 ≤ 3 * x by linarith only [hx])
      hcenter
      (fun q hq ↦ ((mul_le_mul_of_nonneg_right hst (abs_nonneg _)).trans_lt (hangle q hq)).le) hcore
  have htotal := larsen_principal_four_bands Q weight hb hs hst htT hB hangle hprod hp
  exact le_trans (by linarith only [hgap, hx]) htotal

/-- Combine the principal central-band lower bound with the middle-band
and Gaussian-tail estimates. This gives a lower bound for the principal
term in the full sum of character integrals. -/
theorem larsen_principal_integral_lower {D l : ℕ} [NeZero D] (Q : Finset ℕ) (g : ℕ → (ZMod D)ˣ)
    (hl : 0 < l) (hg : ∀ q, g q ^ l = 1) (hQ : 0 < Q.card) {b Φ center t T : ℝ} (hb : 0 < b)
    (hΦ : 1 ≤ Φ) (ht : 0 ≤ t) (htT : t ≤ T) (hvar : t ^ 2 * (∑ q ∈ Q, Real.log q ^ 2) ≤ 4)
    (hshift : t * |(∑ q ∈ Q, Real.log q) / 2 - center| ≤ 1)
    (hhalf :
      ∀ u ∈ Set.Icc (-T) T \ Set.Icc (-t) t,
        let ε := 8 * Real.sqrt (Real.log Φ / Q.card)
        let bad (q : ℕ) := ∃ j : ℤ, |u * Real.log q - (j : ℝ) * (2 * Real.pi / l)| < ε
        letI : DecidablePred bad := Classical.decPred _
        2 * (Q.filter bad).card ≤ Q.card) :
    t * Real.exp (-b * t ^ 2) / 2 - Φ⁻¹ * Real.sqrt (Real.pi / b) -
        Real.exp (-(b / 2) * T ^ 2) * Real.sqrt (Real.pi / (b / 2)) ≤
      (∫ u : ℝ,
          Complex.exp (-(b : ℂ) * (u : ℂ) ^ 2 - (center : ℂ) * Complex.I * u) *
            larsenFourierProduct Q (fun q ↦ Real.log q) (larsenCharacterPhase 1 g) u).re := by
  have hlow :
    t * Real.exp (-b * t ^ 2) / 2 ≤
      (∫ u in Set.Icc (-t) t,
          Complex.exp (-(b : ℂ) * (u : ℂ) ^ 2 - (center : ℂ) * Complex.I * u) *
            larsenFourierProduct Q (fun q ↦ Real.log q) (larsenCharacterPhase 1 g) u).re := by
    have hp : larsenCharacterPhase 1 g = fun _ ↦ 0 := by
      funext q
      simp only [larsenCharacterPhase, MulChar.one_apply_coe, Complex.arg_one]
    rw [hp]
    exact larsen_principal_low_integral Q (fun q ↦ Real.log q) hb ht hvar hshift
  exact
    (sub_le_sub_right (sub_le_sub_right hlow _) _).trans
      (larsen_character_integral_lower 1 Q g hl hg hQ hb hΦ ht htT center hhalf)

/-- Each endpoint separated from all full revolutions contributes
an exponential factor to the norm bound for the product. -/
private theorem larsen_prod_decay_on {ι : Type*} (Q P : Finset ι) (hPQ : P ⊆ Q)
    (weight phase : ι → ℝ) {u ε : ℝ} (hε : 0 ≤ ε)
    (hphase : ∀ q ∈ P, ∀ j : ℤ, ε ≤ |u * weight q + phase q - (j : ℝ) * (2 * Real.pi)|) :
    ‖larsenFourierProduct Q weight phase u‖ ≤
      Real.exp (-((P.card : ℝ) * ε ^ 2 / (2 * Real.pi ^ 2))) := by
  let F (q : ι) : ℂ := (1 + Complex.exp ((↑(u * weight q + phase q) : ℂ) * Complex.I)) / 2
  let c := ε ^ 2 / (2 * Real.pi ^ 2)
  have hunit (q : ι) : ‖F q‖ ≤ 1 := by
    simpa only [larsenFourierProduct, Finset.prod_singleton, F] using
      larsen_fourier_norm_le_one {q} weight phase u
  have hdecay (q : ι) (hq : q ∈ P) : ‖F q‖ ≤ Real.exp (-c) := larsen_factor_decay hε (hphase q hq)
  calc
    ‖larsenFourierProduct Q weight phase u‖ = ∏ q ∈ Q, ‖F q‖ := norm_prod _ _
    _ ≤ ∏ q ∈ P, ‖F q‖ :=
      Finset.prod_le_prod_of_subset_of_le_one₀ hPQ (fun _ _ ↦ norm_nonneg _) (fun q _ _ ↦ hunit q)
    _ ≤ ∏ _q ∈ P, Real.exp (-c) := Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) hdecay
    _ = _ := by
      rw [Finset.prod_const, ← Real.exp_natCast_mul]
      congr 1
      dsimp only [c]
      ring

/-- A subset of endpoints whose phases avoid zero modulo `2π` supplies
low-frequency decay. A perturbation of size at most `ε` leaves at least
`ε` of the assumed phase separation. -/
theorem larsen_low_prod_decay {ι : Type*} (Q P : Finset ι) (hPQ : P ⊆ Q) (weight phase : ι → ℝ)
    {u ε : ℝ} (hε : 0 ≤ ε) (hphase : ∀ q ∈ P, ∀ j : ℤ, 2 * ε ≤ |phase q - (j : ℝ) * (2 * Real.pi)|)
    (hshift : ∀ q ∈ P, |u * weight q| ≤ ε) :
    ‖larsenFourierProduct Q weight phase u‖ ≤
      Real.exp (-((P.card : ℝ) * ε ^ 2 / (2 * Real.pi ^ 2))) := by
  apply larsen_prod_decay_on Q P hPQ weight phase hε
  intro q hq j
  have he :
    phase q - (j : ℝ) * (2 * Real.pi) =
      (u * weight q + phase q - (j : ℝ) * (2 * Real.pi)) + -(u * weight q) := by
    ring
  have ha := abs_add_le (u * weight q + phase q - (j : ℝ) * (2 * Real.pi)) (-(u * weight q))
  rw [← he, abs_neg] at ha
  linarith only [ha, hphase q hq j, hshift q hq]

/-- Integrate the low-frequency product bound on a measurable band where
the shifts at the selected endpoints stay below `ε`. -/
theorem larsen_low_integral_bound {ι : Type*} (Q P : Finset ι) (hPQ : P ⊆ Q) (weight phase : ι → ℝ)
    {b ε : ℝ} (hb : 0 < b) (hε : 0 ≤ ε) (center : ℝ) (S : Set ℝ) (hS : MeasurableSet S)
    (hphase : ∀ q ∈ P, ∀ j : ℤ, 2 * ε ≤ |phase q - (j : ℝ) * (2 * Real.pi)|)
    (hshift : ∀ u ∈ S, ∀ q ∈ P, |u * weight q| ≤ ε) :
    ‖∫ u in S,
          Complex.exp (-(b : ℂ) * (u : ℂ) ^ 2 - (center : ℂ) * Complex.I * u) *
            larsenFourierProduct Q weight phase u‖ ≤
      Real.exp (-((P.card : ℝ) * ε ^ 2 / (2 * Real.pi ^ 2))) * Real.sqrt (Real.pi / b) := by
  exact
    larsen_gaussian_band_bound Q weight phase hb (Real.exp_pos _).le center S hS
      (fun u hu ↦ larsen_low_prod_decay Q P hPQ weight phase hε hphase (hshift u hu))

/-- A nonidentity root of unity stays a full lattice spacing from phase zero. -/
private theorem larsen_root_phase_gap {l : ℕ} {z : ℂ} (hl : 0 < l) (hpow : z ^ l = 1) (hne : z ≠ 1)
    (j : ℤ) : 2 * Real.pi / l ≤ |Complex.arg z - (j : ℝ) * (2 * Real.pi)| := by
  let β := 2 * Real.pi / (l : ℝ)
  have hβ : 0 < β := div_pos (mul_pos zero_lt_two Real.pi_pos) (Nat.cast_pos.mpr hl)
  have hmul : (l : ℝ) * β = 2 * Real.pi := by
    dsimp only [β]
    rw [mul_comm, div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hl.ne')]
  obtain ⟨k, hk⟩ := larsen_root_phase_lattice hl hpow
  change Complex.arg z = (k : ℝ) * β at hk
  have he : Complex.arg z - (j : ℝ) * (2 * Real.pi) = ((k - j * (l : ℤ) : ℤ) : ℝ) * β := by
    rw [hk, ← hmul, Int.cast_sub, Int.cast_mul, Int.cast_natCast]
    ring
  have hn : k - j * (l : ℤ) ≠ 0 := by
    intro hz
    have harg := he
    rw [hz, Int.cast_zero, zero_mul, sub_eq_zero] at harg
    apply hne
    rw [← larsen_root_exp hl hpow, harg]
    apply Complex.exp_eq_one_iff.mpr
    refine ⟨j, ?_⟩
    push_cast
    ring
  have ha : (1 : ℤ) ≤ |k - j * (l : ℤ)| := Int.add_one_le_iff.mpr (abs_pos.mpr hn)
  have hr : (1 : ℝ) ≤ |((k - j * (l : ℤ) : ℤ) : ℝ)| := by exact_mod_cast ha
  rw [he, abs_mul, abs_of_pos hβ]
  simpa only [one_mul] using mul_le_mul_of_nonneg_right hr hβ.le

/-- A unit on which the character is nontrivial has argument at least
one phase lattice spacing from every full revolution. -/
theorem larsen_character_phase_gap {D l : ℕ} [NeZero D] (χ : DirichletCharacter ℂ D) (g : (ZMod D)ˣ)
    (hl : 0 < l) (hg : g ^ l = 1) (hne : χ (g : ZMod D) ≠ 1) (j : ℤ) :
    2 * Real.pi / l ≤ |Complex.arg (χ (g : ZMod D)) - (j : ℝ) * (2 * Real.pi)| := by
  apply larsen_root_phase_gap hl _ hne j
  rw [← map_pow, ← Units.val_pow_eq_pow_val, hg, Units.val_one, map_one]

/-- On a measurable low-frequency band, the endpoints where the
character is nontrivial bound its Gaussian integral contribution. -/
theorem larsen_character_low_bound {D l : ℕ} [NeZero D] (χ : DirichletCharacter ℂ D)
    (Q P : Finset ℕ) (hPQ : P ⊆ Q) (g : ℕ → (ZMod D)ˣ) (hl : 0 < l) (hg : ∀ q ∈ P, g q ^ l = 1)
    (hne : ∀ q ∈ P, χ (g q : ZMod D) ≠ 1) {b : ℝ} (hb : 0 < b) (center : ℝ) (S : Set ℝ)
    (hS : MeasurableSet S) (hshift : ∀ u ∈ S, ∀ q ∈ P, |u * Real.log q| ≤ Real.pi / l) :
    ‖∫ u in S,
          Complex.exp (-(b : ℂ) * (u : ℂ) ^ 2 - (center : ℂ) * Complex.I * u) *
            larsenFourierProduct Q (fun q ↦ Real.log q) (larsenCharacterPhase χ g) u‖ ≤
      Real.exp (-((P.card : ℝ) * (Real.pi / l) ^ 2 / (2 * Real.pi ^ 2))) *
        Real.sqrt (Real.pi / b) := by
  refine
    larsen_low_integral_bound Q P hPQ _ _ hb (div_nonneg Real.pi_nonneg (Nat.cast_nonneg l)) center
      S hS ?_ hshift
  intro q hq j
  rw [← mul_div_assoc]
  exact larsen_character_phase_gap χ (g q) hl (hg q hq) (hne q hq) j

/-- A proper subgroup of a finite subgroup has at most half its cardinality,
so the floor of the binary logarithm drops by at least one. -/
private theorem larsen_subgroup_log_drop {G : Type*} [Group G] [Finite G] {K H : Subgroup G}
    (h : K < H) : Nat.log 2 (Nat.card K) + 1 ≤ Nat.log 2 (Nat.card H) := by
  have hi : 2 ≤ K.relIndex H :=
    Nat.one_lt_iff_ne_zero_and_ne_one.mpr
      ⟨(show (K.subgroupOf H).index ≠ 0 from Subgroup.index_ne_zero_of_finite), fun he ↦
        h.not_ge (Subgroup.relIndex_eq_one.mp he)⟩
  have hc := Subgroup.relIndex_mul_card (H := K) (K := H)
  rw [inf_eq_left.mpr h.le] at hc
  rw [← Nat.log_mul_base Nat.one_lt_two (Nat.card_pos (α := K)).ne']
  apply Nat.log_mono_right
  rw [Nat.mul_comm, ← hc]
  exact Nat.mul_le_mul_right _ hi

/-- Minimize the number of discarded endpoints plus the subgroup's binary
logarithm weighted by `B`. The resulting subgroup loses at most
`B * log₂ |G|` endpoints, and every proper subgroup misses at least `B`
of the retained endpoints. -/
theorem larsen_subgroup_prune {G ι : Type*} [Group G] [Finite G] (Q : Finset ι) (g : ι → G)
    (B : ℕ) :
    letI : DecidableEq ι := Classical.decEq ι
    let keep (H : Subgroup G) := @Finset.filter ι (fun q ↦ g q ∈ H) (Classical.decPred _) Q
    ∃ H : Subgroup G,
      (Q \ keep H).card ≤ B * Nat.log 2 (Nat.card G) ∧
        ∀ K : Subgroup G,
          K < H →
            B ≤ (@Finset.filter ι (fun q ↦ g q ∈ H ∧ g q ∉ K) (Classical.decPred _) Q).card := by
  classical
  let keep (H : Subgroup G) := Q.filter (fun q ↦ g q ∈ H)
  let cost (H : Subgroup G) := (Q \ keep H).card + B * Nat.log 2 (Nat.card H)
  have hex : ∃ n, ∃ H, cost H = n := ⟨cost ⊤, ⊤, rfl⟩
  obtain ⟨H, hH⟩ := Nat.find_spec hex
  have hmin (K : Subgroup G) : cost H ≤ cost K := hH.trans_le (Nat.find_min' hex ⟨K, rfl⟩)
  have htop : cost ⊤ = B * Nat.log 2 (Nat.card G) := by
    simp only [cost, keep, Subgroup.mem_top, Finset.filter_true, Finset.sdiff_self,
      Finset.card_empty, zero_add]
    rw [show Nat.card { x : G // True } = Nat.card G from
        Nat.card_congr (Subgroup.topEquiv (G := G)).toEquiv]
  refine ⟨H, (Nat.le_add_right _ _).trans ((hmin ⊤).trans_eq htop), ?_⟩
  intro K hKH
  have hfilter :
    @Finset.filter ι (fun q ↦ g q ∈ H ∧ g q ∉ K) (Classical.decPred _) Q = keep H \ keep K := by
    ext q
    simp only [keep, Finset.mem_sdiff, Finset.mem_filter]
    exact
      ⟨fun ⟨hQ, hH, hn⟩ ↦ ⟨⟨hQ, hH⟩, fun hk ↦ hn hk.2⟩, fun ⟨⟨hQ, hH⟩, hn⟩ ↦
        ⟨hQ, hH, fun hk ↦ hn ⟨hQ, hk⟩⟩⟩
  rw [hfilter]
  have hsub : keep K ⊆ keep H := by
    intro q hq
    obtain ⟨hqQ, hqK⟩ := Finset.mem_filter.mp hq
    exact Finset.mem_filter.mpr ⟨hqQ, hKH.le hqK⟩
  have hQ (L : Subgroup G) : keep L ⊆ Q := Finset.filter_subset _ _
  have hsplit : (Q \ keep K).card = (Q \ keep H).card + (keep H \ keep K).card := by
    rw [Finset.card_sdiff_of_subset (hQ K), Finset.card_sdiff_of_subset (hQ H),
      Finset.card_sdiff_of_subset hsub]
    exact (Nat.sub_add_sub_cancel (Finset.card_le_card (hQ H)) (Finset.card_le_card hsub)).symm
  have hc := hmin K
  dsimp only [cost] at hc
  rw [hsplit] at hc
  have hd := Nat.mul_le_mul_left B (larsen_subgroup_log_drop hKH)
  rw [Nat.mul_add, Nat.mul_one] at hd
  rw [Nat.add_assoc] at hc
  exact
    Nat.le_of_add_le_add_right
      (by simpa only [Nat.add_comm B] using hd.trans (Nat.le_of_add_le_add_left hc))

/-- For a nontrivial multiplicative character of the retained subgroup,
the endpoints outside its kernel form a subset of size at least `B`.
The result applies to characters defined only on the retained subgroup. -/
theorem larsen_pruned_character_support {G ι M : Type*} [Group G] [Monoid M] (Q : Finset ι)
    (g : ι → G) (B : ℕ) (H : Subgroup G) (f : H →* M) (hf : ∃ x, f x ≠ 1)
    (hH :
      ∀ K : Subgroup G,
        K < H → B ≤ (@Finset.filter ι (fun q ↦ g q ∈ H ∧ g q ∉ K) (Classical.decPred _) Q).card) :
    ∃ P ⊆ Q, B ≤ P.card ∧ ∀ q ∈ P, ∃ hq : g q ∈ H, f ⟨g q, hq⟩ ≠ 1 := by
  classical
  let K := f.ker.map H.subtype
  have hle : K ≤ H := by
    rintro x ⟨y, _, rfl⟩
    exact y.property
  obtain ⟨x, hx⟩ := hf
  have hlt : K < H :=
    lt_of_le_not_ge hle
      (fun h ↦
        hx
          (by
            obtain ⟨y, hy, hyx⟩ := h x.property
            exact (congrArg f (Subtype.ext hyx)).symm.trans hy))
  let P := @Finset.filter ι (fun q ↦ g q ∈ H ∧ g q ∉ K) (Classical.decPred _) Q
  have hsub : P ⊆ Q := by
    intro q hq
    simp only [P, Finset.mem_filter] at hq
    exact hq.1
  refine ⟨P, hsub, hH K hlt, ?_⟩
  intro q hq
  simp only [P, Finset.mem_filter] at hq
  obtain ⟨_, hqH, hqK⟩ := hq
  exact ⟨hqH, fun he ↦ hqK ⟨⟨g q, hqH⟩, he, rfl⟩⟩

/-- Each nontrivial character of the retained subgroup has a product
bound determined by the pruning threshold and the common exponent. -/
theorem larsen_pruned_low_decay {G ι : Type*} [Group G] (Q : Finset ι) (g : ι → G) (B : ℕ)
    (H : Subgroup G) (f : H →* ℂ) (hf : ∃ x, f x ≠ 1) (r : ι → H)
    (hr : ∀ q, g q ∈ H → (r q : G) = g q)
    (hH :
      ∀ K : Subgroup G,
        K < H → B ≤ (@Finset.filter ι (fun q ↦ g q ∈ H ∧ g q ∉ K) (Classical.decPred _) Q).card)
    (weight : ι → ℝ) {l : ℕ} (hl : 0 < l) (hexp : ∀ x : H, x ^ l = 1) (u : ℝ)
    (hshift : ∀ q ∈ Q, g q ∈ H → |u * weight q| ≤ Real.pi / l) :
    let R := @Finset.filter ι (fun q ↦ g q ∈ H) (Classical.decPred _) Q
    ‖larsenFourierProduct R weight (fun q ↦ Complex.arg (f (r q))) u‖ ≤
      Real.exp (-((B : ℝ) / (2 * (l : ℝ) ^ 2))) := by
  classical
  intro R
  obtain ⟨P, hPQ, hB, hP⟩ := larsen_pruned_character_support Q g B H f hf hH
  have hPR : P ⊆ R := by
    intro q hq
    obtain ⟨hqH, _⟩ := hP q hq
    simpa only [R, Finset.mem_filter] using And.intro (hPQ hq) hqH
  have hphase (q : ι) (hq : q ∈ P) (j : ℤ) :
    2 * (Real.pi / l) ≤ |Complex.arg (f (r q)) - (j : ℝ) * (2 * Real.pi)| := by
    obtain ⟨hqH, hne⟩ := hP q hq
    have he : r q = ⟨g q, hqH⟩ := Subtype.ext (hr q hqH)
    have hp : f (r q) ^ l = 1 := by rw [← map_pow, hexp, map_one]
    rw [← mul_div_assoc]
    exact larsen_root_phase_gap hl hp (he ▸ hne) j
  have hi :=
    larsen_low_prod_decay R P hPR weight _ (u := u) (div_nonneg Real.pi_nonneg (Nat.cast_nonneg l))
      hphase (fun q hq ↦ hshift q (hPQ hq) (hP q hq).choose)
  refine hi.trans (Real.exp_le_exp.mpr (neg_le_neg ?_))
  have he :
    ((P.card : ℝ) * (Real.pi / l) ^ 2 / (2 * Real.pi ^ 2)) = (P.card : ℝ) / (2 * (l : ℝ) ^ 2) := by
    rw [div_pow, ← mul_div_assoc, div_div]
    apply
      (div_eq_div_iff
          (mul_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.mpr hl.ne'))
            (mul_ne_zero two_ne_zero (pow_ne_zero _ Real.pi_ne_zero)))
          (mul_ne_zero two_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.mpr hl.ne')))).mpr
    ring
  rw [he]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hB) (mul_nonneg zero_le_two (sq_nonneg _))

/-- On the retained endpoints, a nontrivial character has low-frequency
Gaussian integral bounded using the subgroup pruning threshold `B`. The
map `r` gives the retained endpoints as elements of the subgroup. -/
theorem larsen_pruned_low_bound {G ι : Type*} [Group G] (Q : Finset ι) (g : ι → G) (B : ℕ)
    (H : Subgroup G) (f : H →* ℂ) (hf : ∃ x, f x ≠ 1) (r : ι → H)
    (hr : ∀ q, g q ∈ H → (r q : G) = g q)
    (hH :
      ∀ K : Subgroup G,
        K < H → B ≤ (@Finset.filter ι (fun q ↦ g q ∈ H ∧ g q ∉ K) (Classical.decPred _) Q).card)
    (weight : ι → ℝ) {b : ℝ} (hb : 0 < b) {l : ℕ} (hl : 0 < l) (hexp : ∀ x : H, x ^ l = 1)
    (center : ℝ) (S : Set ℝ) (hS : MeasurableSet S)
    (hshift : ∀ u ∈ S, ∀ q ∈ Q, g q ∈ H → |u * weight q| ≤ Real.pi / l) :
    let R := @Finset.filter ι (fun q ↦ g q ∈ H) (Classical.decPred _) Q
    ‖∫ u in S,
          Complex.exp (-(b : ℂ) * (u : ℂ) ^ 2 - (center : ℂ) * Complex.I * u) *
            larsenFourierProduct R weight (fun q ↦ Complex.arg (f (r q))) u‖ ≤
      Real.exp (-((B : ℝ) / (2 * (l : ℝ) ^ 2))) * Real.sqrt (Real.pi / b) := by
  intro R
  exact
    larsen_gaussian_band_bound R weight _ hb (Real.exp_pos _).le center S hS
      (fun u hu ↦ larsen_pruned_low_decay Q g B H f hf r hr hH weight hl hexp u (hshift u hu))

/-- On a symmetric finite band the Gaussian kernel has norm at most one.
Integrating a product bound over the band therefore costs only its width. -/
theorem larsen_gaussian_band_length {ι : Type*} (Q : Finset ι) (weight phase : ι → ℝ) {b t M : ℝ}
    (hb : 0 ≤ b) (ht : 0 ≤ t) (center : ℝ)
    (hprod : ∀ u ∈ Set.Icc (-t) t, ‖larsenFourierProduct Q weight phase u‖ ≤ M) :
    ‖∫ u in Set.Icc (-t) t,
          Complex.exp (-(b : ℂ) * (u : ℂ) ^ 2 - (center : ℂ) * Complex.I * u) *
            larsenFourierProduct Q weight phase u‖ ≤
      2 * t * M := by
  calc
    _ ≤ ∫ _u in Set.Icc (-t) t, M := by
      apply MeasureTheory.norm_integral_le_of_norm_le
      · exact
          MeasureTheory.integrableOn_const
            (by
              rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
      · apply (MeasureTheory.ae_restrict_iff' measurableSet_Icc).mpr
        apply Filter.Eventually.of_forall
        intro u hu
        rw [norm_mul, larsen_gaussian_kernel_norm]
        have hG : Real.exp (-b * u ^ 2) ≤ 1 := by
          exact
            Real.exp_le_one_iff.mpr
              (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hb) (sq_nonneg _))
        have hm :=
          mul_le_mul_of_nonneg_right hG (norm_nonneg (larsenFourierProduct Q weight phase u))
        rw [one_mul] at hm
        exact hm.trans (hprod u hu)
    _ = _ := by
      rw [MeasureTheory.setIntegral_const, MeasureTheory.measureReal_def, Real.volume_Icc,
        ENNReal.toReal_ofReal (by linarith only [ht]), smul_eq_mul]
      ring

/-- Choosing a pruning threshold at least `2 l² log M` gives a low-band
integral error of at most its width divided by `M`. -/
theorem larsen_pruned_low_short_band {G ι : Type*} [Group G] (Q : Finset ι) (g : ι → G) (B : ℕ)
    (H : Subgroup G) (f : H →* ℂ) (hf : ∃ x, f x ≠ 1) (r : ι → H)
    (hr : ∀ q, g q ∈ H → (r q : G) = g q)
    (hH :
      ∀ K : Subgroup G,
        K < H → B ≤ (@Finset.filter ι (fun q ↦ g q ∈ H ∧ g q ∉ K) (Classical.decPred _) Q).card)
    (weight : ι → ℝ) {b : ℝ} (hb : 0 ≤ b) {l : ℕ} (hl : 0 < l) (hexp : ∀ x : H, x ^ l = 1)
    (center : ℝ) {t M : ℝ} (ht : 0 ≤ t) (hM : 0 < M) (hB : 2 * (l : ℝ) ^ 2 * Real.log M ≤ B)
    (hshift : ∀ q ∈ Q, g q ∈ H → t * |weight q| ≤ Real.pi / l) :
    let R := @Finset.filter ι (fun q ↦ g q ∈ H) (Classical.decPred _) Q
    ‖∫ u in Set.Icc (-t) t,
          Complex.exp (-(b : ℂ) * (u : ℂ) ^ 2 - (center : ℂ) * Complex.I * u) *
            larsenFourierProduct R weight (fun q ↦ Complex.arg (f (r q))) u‖ ≤
      2 * t * M⁻¹ := by
  intro R
  apply larsen_gaussian_band_length R weight _ hb ht center
  intro u hu
  have hp :=
    larsen_pruned_low_decay Q g B H f hf r hr hH weight hl hexp u
      (fun q hq hqH ↦ by
        rw [abs_mul]
        exact (mul_le_mul_of_nonneg_right (abs_le.mpr hu) (abs_nonneg _)).trans (hshift q hq hqH))
  refine hp.trans ?_
  rw [← Real.exp_log hM, ← Real.exp_neg]
  apply Real.exp_le_exp.mpr
  apply neg_le_neg
  exact
    (le_div_iff₀ (mul_pos zero_lt_two (sq_pos_of_pos (Nat.cast_pos.mpr hl)))).mpr
      (by simpa only [mul_comm (Real.log M)] using hB)

/-- Summing all complex characters of a finite abelian group extracts
the identity, with weight equal to the order of the group. -/
private theorem larsen_dual_sum {G : Type*} [CommGroup G] [Finite G] [DecidableEq G]
    [Fintype (G →* ℂˣ)] (x : G) :
    (∑ χ : G →* ℂˣ, (χ x : ℂ)) = if x = 1 then (Nat.card G : ℂ) else 0 := by
  classical
  split_ifs with hx
  · rw [hx]
    simp only [map_one, Units.val_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
      ← Nat.card_eq_fintype_card, CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity]
  · obtain ⟨χ, hχ⟩ := CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity G ℂ hx
    refine eq_zero_of_mul_eq_self_left (fun h : (χ x : ℂ) = 1 ↦ hχ (Units.ext h)) ?_
    simp only [Finset.mul_sum, ← Units.val_mul, ← MonoidHom.mul_apply]
    exact Fintype.sum_bijective _ (Group.mulLeft_bijective χ) _ _ fun _ ↦ rfl

/-- The exponential of the sum of endpoint phases evaluates the
character on the product of the chosen endpoints. -/
private theorem larsen_dual_exp_sum {ι G : Type*} [CommGroup G] [Finite G] (T : Finset ι)
    (χ : G →* ℂˣ) (g : ι → G) :
    Complex.exp ((↑(∑ q ∈ T, Complex.arg (χ (g q) : ℂ)) : ℂ) * Complex.I) =
      (χ (∏ q ∈ T, g q) : ℂ) := by
  change _ = (Units.coeHom ℂ).comp χ (∏ q ∈ T, g q)
  rw [Complex.ofReal_sum, Finset.sum_mul, Complex.exp_sum, map_prod]
  apply Finset.prod_congr rfl
  intro q _
  apply larsen_root_exp (l := Nat.card G) Nat.card_pos
  change ((Units.coeHom ℂ).comp χ (g q)) ^ Nat.card G = 1
  rw [← map_pow, pow_card_eq_one', map_one]

/-- Sum the Gaussian Fourier integrals over the dual of any finite abelian
group. Only subsets with product one contribute. In particular the group
can be the retained subgroup, with no extension of its characters. -/
theorem larsen_dual_gaussian_integral {ι G : Type*} [CommGroup G] [Finite G] [DecidableEq G]
    [Fintype (G →* ℂˣ)] (Q : Finset ι) (weight : ι → ℝ) (g : ι → G) {b : ℝ} (hb : 0 < b)
    (center : ℝ) :
    (∑ χ : G →* ℂˣ,
        ∫ u : ℝ,
          Complex.exp (-(b : ℂ) * (u : ℂ) ^ 2 - (center : ℂ) * Complex.I * u) *
            larsenFourierProduct Q weight (fun q ↦ Complex.arg (χ (g q) : ℂ)) u) =
      ((2 : ℂ) ^ Q.card)⁻¹ * (Real.pi / (b : ℂ)) ^ (1 / 2 : ℂ) * Nat.card G *
        ∑ T ∈ Q.powerset.filter (fun T ↦ ∏ q ∈ T, g q = 1),
          Complex.exp (-(((∑ q ∈ T, weight q) - center : ℝ) : ℂ) ^ 2 / (4 * (b : ℂ))) := by
  classical
  simp_rw [larsen_gaussian_subset_integral _ _ _ hb, sub_eq_add_neg, Complex.exp_add,
    larsen_dual_exp_sum]
  rw [← Finset.mul_sum, Finset.sum_comm]
  simp only [mul_assoc]
  congr 2
  rw [Finset.mul_sum, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro T _
  rw [← Finset.sum_mul, larsen_dual_sum]
  split_ifs <;> simp only [zero_mul, neg_div]

/-- A lower bound for the normalized character integral gives a lower
bound for the number of subsets with product one and weight in the chosen
interval, after subtracting the outside Gaussian contribution. -/
theorem larsen_dual_local_count {ι G : Type*} [CommGroup G] [Finite G] [DecidableEq G]
    [Fintype (G →* ℂˣ)] (Q : Finset ι) (weight : ι → ℝ) (g : ι → G) {b radius center mass : ℝ}
    (hb : 0 < b) (hr : 0 ≤ radius)
    (hmass :
      mass ≤
        ((∑ χ : G →* ℂˣ,
              ∫ u : ℝ,
                Complex.exp (-(b : ℂ) * (u : ℂ) ^ 2 - (center : ℂ) * Complex.I * u) *
                  larsenFourierProduct Q weight (fun q ↦ Complex.arg (χ (g q) : ℂ)) u) /
            (((2 : ℂ) ^ Q.card)⁻¹ * (Real.pi / (b : ℂ)) ^ (1 / 2 : ℂ) * Nat.card G)).re) :
    let S := Q.powerset.filter (fun T ↦ ∏ q ∈ T, g q = 1)
    let inside (T : Finset ι) := |(∑ q ∈ T, weight q) - center| ≤ radius
    letI : DecidablePred inside := Classical.decPred _
    mass - (S.card : ℝ) * Real.exp (-(radius ^ 2 / (4 * b))) ≤ ((S.filter inside).card : ℝ) := by
  have hπb : (Real.pi / (b : ℂ)) ≠ 0 :=
    div_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero) (Complex.ofReal_ne_zero.mpr hb.ne')
  have hpow : (Real.pi / (b : ℂ)) ^ (1 / 2 : ℂ) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl hπb)
  have hcard : (Nat.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have hden :=
    mul_ne_zero
      (mul_ne_zero (inv_ne_zero (pow_ne_zero Q.card (by norm_num only : (2 : ℂ) ≠ 0))) hpow) hcard
  rw [larsen_dual_gaussian_integral _ _ _ hb, mul_comm _ (∑ T ∈ _, _),
    mul_div_cancel_right₀ _ hden] at hmass
  simp only [Complex.re_sum, ← Complex.ofReal_ofNat, ← Complex.ofReal_mul, ← Complex.ofReal_pow,
    ← Complex.ofReal_div, ← Complex.ofReal_neg, ← Complex.ofReal_exp, Complex.ofReal_re,
    neg_div] at hmass
  exact larsen_local_count _ (fun T ↦ ∑ q ∈ T, weight q) hb hr hmass

/-- The real part of a character sum is bounded below by the principal
contribution minus an error for each nonprincipal character. -/
private theorem larsen_dual_sum_lower {G : Type*} [CommGroup G] [Finite G] [Fintype (G →* ℂˣ)]
    (I : (G →* ℂˣ) → ℂ) {main err : ℝ} (hmain : main ≤ (I 1).re) (herr : 0 ≤ err)
    (hother : ∀ χ ≠ 1, ‖I χ‖ ≤ err) : main - (Nat.card G : ℝ) * err ≤ (∑ χ, I χ).re := by
  classical
  let S := (Finset.univ : Finset (G →* ℂˣ)).erase 1
  have hs : ∑ χ ∈ S, I χ + I 1 = ∑ χ, I χ := Finset.sum_erase_add _ _ (Finset.mem_univ _)
  have hsum : ∑ χ ∈ S, -err ≤ ∑ χ ∈ S, (I χ).re := by
    apply Finset.sum_le_sum
    intro χ hχ
    exact
      (neg_le_neg (hother χ (Finset.mem_erase.mp hχ).1)).trans
        ((abs_le.mp (Complex.abs_re_le_norm (I χ))).1)
  have hcard : (S.card : ℝ) ≤ (Nat.card G : ℝ) := by
    rw [← CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity G ℂ, Nat.card_eq_fintype_card]
    exact Nat.cast_le.mpr (Finset.card_le_univ S)
  rw [Finset.sum_const, nsmul_eq_mul, mul_neg] at hsum
  rw [← hs, Complex.add_re, Complex.re_sum]
  linarith only [hmain, hsum, mul_le_mul_of_nonneg_right hcard herr]

/-- Convert the principal integral lower bound and a uniform upper bound
for the norm of the other character integrals into a count of subsets.
The product must be one and the sum of weights must lie within `radius`
of `center`. The error includes the Gaussian mass outside that interval. -/
theorem larsen_dual_count_of_bounds {ι G : Type*} [CommGroup G] [Finite G] [DecidableEq G]
    (Q : Finset ι) (weight : ι → ℝ) (g : ι → G) {b radius center main err : ℝ} (hb : 0 < b)
    (hr : 0 ≤ radius) (herr : 0 ≤ err)
    (hmain :
      main ≤
        (∫ u : ℝ,
            Complex.exp (-(b : ℂ) * (u : ℂ) ^ 2 - (center : ℂ) * Complex.I * u) *
              larsenFourierProduct Q weight (fun _ ↦ 0) u).re)
    (hother :
      ∀ χ : G →* ℂˣ,
        χ ≠ 1 →
          ‖∫ u : ℝ,
                Complex.exp (-(b : ℂ) * (u : ℂ) ^ 2 - (center : ℂ) * Complex.I * u) *
                  larsenFourierProduct Q weight (fun q ↦ Complex.arg (χ (g q) : ℂ)) u‖ ≤
            err) :
    let S := Q.powerset.filter (fun T ↦ ∏ q ∈ T, g q = 1)
    let inside (T : Finset ι) := |(∑ q ∈ T, weight q) - center| ≤ radius
    letI : DecidablePred inside := Classical.decPred _
    (main - (Nat.card G : ℝ) * err) /
          (((2 : ℝ) ^ Q.card)⁻¹ * Real.sqrt (Real.pi / b) * Nat.card G) -
        (S.card : ℝ) * Real.exp (-(radius ^ 2 / (4 * b))) ≤
      ((S.filter inside).card : ℝ) := by
  let : Fintype (G →* ℂˣ) := Fintype.ofFinite _
  let I (χ : G →* ℂˣ) : ℂ :=
    ∫ u : ℝ,
      Complex.exp (-(b : ℂ) * (u : ℂ) ^ 2 - (center : ℂ) * Complex.I * u) *
        larsenFourierProduct Q weight (fun q ↦ Complex.arg (χ (g q) : ℂ)) u
  have hp : main ≤ (I 1).re := by
    simpa only [I, MonoidHom.one_apply, Units.val_one, Complex.arg_one] using hmain
  have hs := larsen_dual_sum_lower I hp herr hother
  let C : ℝ := ((2 : ℝ) ^ Q.card)⁻¹ * Real.sqrt (Real.pi / b) * Nat.card G
  have hC : 0 < C :=
    mul_pos
      (mul_pos (inv_pos.mpr (pow_pos zero_lt_two _)) (Real.sqrt_pos.mpr (div_pos Real.pi_pos hb)))
      (Nat.cast_pos.mpr Nat.card_pos)
  have hcast : (C : ℂ) = ((2 : ℂ) ^ Q.card)⁻¹ * (Real.pi / (b : ℂ)) ^ (1 / 2 : ℂ) * Nat.card G := by
    dsimp only [C]
    rw [Real.sqrt_eq_rpow, Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_inv,
      Complex.ofReal_pow, Complex.ofReal_ofNat, Complex.ofReal_natCast,
      Complex.ofReal_cpow (div_nonneg Real.pi_nonneg hb.le), Complex.ofReal_div, Complex.ofReal_div,
      Complex.ofReal_one, Complex.ofReal_ofNat]
  apply larsen_dual_local_count Q weight g hb hr
  change _ / C ≤ ((∑ χ, I χ) / _).re
  rw [← hcast, Complex.div_ofReal_re]
  exact div_le_div_of_nonneg_right hs hC.le

/-- If at most half of the original endpoints resonate and at most
one sixth are discarded, the retained nonresonant endpoints number
at least one third of the original endpoint count. -/
private theorem larsen_retained_good_card {ι : Type*} [DecidableEq ι] (Q R : Finset ι) (hRQ : R ⊆ Q)
    (bad : ι → Prop) [DecidablePred bad] (hhalf : 2 * (Q.filter bad).card ≤ Q.card)
    (hcut : 6 * (Q \ R).card ≤ Q.card) : (Q.card : ℝ) ≤ 3 * (R.filter (fun q ↦ ¬bad q)).card := by
  have hb : (R.filter bad).card ≤ (Q.filter bad).card :=
    Finset.card_le_card
      (fun _ hq ↦
        Finset.mem_filter.mpr ⟨hRQ (Finset.mem_filter.mp hq).1, (Finset.mem_filter.mp hq).2⟩)
  have hr := Finset.card_filter_add_card_filter_not (s := R) bad
  have hd := Finset.card_sdiff_add_card_eq_card hRQ
  have hb' : ((R.filter bad).card : ℝ) ≤ (Q.filter bad).card := Nat.cast_le.mpr hb
  have hr' : ((R.filter bad).card : ℝ) + (R.filter (fun q ↦ ¬bad q)).card = R.card := by
    exact_mod_cast hr
  have hd' : ((Q \ R).card : ℝ) + R.card = Q.card := by exact_mod_cast hd
  have hhalf' : (2 : ℝ) * (Q.filter bad).card ≤ Q.card := by exact_mod_cast hhalf
  have hcut' : (6 : ℝ) * (Q \ R).card ≤ Q.card := by exact_mod_cast hcut
  linarith only [hb', hr', hd', hhalf', hcut']

/-- The middle-band product retains inverse-`Φ` decay after pruning.
The radius is computed from the original count, and the phases may
come from any character whose values are `l`-th roots of unity. -/
theorem larsen_pruned_middle_decay {ι : Type*} [DecidableEq ι] (Q R : Finset ι) (hRQ : R ⊆ Q)
    (hQ : 0 < Q.card) (hcut : 6 * (Q \ R).card ≤ Q.card) (weight : ι → ℝ) (z : ι → ℂ) {l : ℕ}
    (hl : 0 < l) (hz : ∀ q ∈ R, z q ^ l = 1) {u Φ : ℝ} (hΦ : 1 ≤ Φ)
    (hhalf :
      let ε := 8 * Real.sqrt (Real.log Φ / Q.card)
      let bad (q : ι) := ∃ j : ℤ, |u * weight q - (j : ℝ) * (2 * Real.pi / l)| < ε
      letI : DecidablePred bad := Classical.decPred _
      2 * (Q.filter bad).card ≤ Q.card) :
    ‖larsenFourierProduct R weight (fun q ↦ Complex.arg (z q)) u‖ ≤ Φ⁻¹ := by
  let ε := 8 * Real.sqrt (Real.log Φ / Q.card)
  let β := 2 * Real.pi / (l : ℝ)
  let bad (q : ι) := ∃ j : ℤ, |u * weight q - (j : ℝ) * β| < ε
  let : DecidablePred bad := Classical.decPred _
  let P := R.filter (fun q ↦ ¬bad q)
  have he : 0 ≤ ε := mul_nonneg (by norm_num only) (Real.sqrt_nonneg _)
  have hp : (Q.card : ℝ) ≤ 3 * P.card := larsen_retained_good_card Q R hRQ bad hhalf hcut
  have hβ : (l : ℝ) * β = 2 * Real.pi := by
    dsimp only [β]
    rw [mul_comm, div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hl.ne')]
  have hsep (q : ι) (hq : q ∈ P) (j : ℤ) :
    ε ≤ |u * weight q + Complex.arg (z q) - (j : ℝ) * (2 * Real.pi)| := by
    obtain ⟨hqR, hbad⟩ := Finset.mem_filter.mp hq
    obtain ⟨k, hk⟩ := larsen_root_phase_lattice hl (hz q hqR)
    change Complex.arg (z q) = (k : ℝ) * β at hk
    have hid :
      u * weight q + Complex.arg (z q) - (j : ℝ) * (2 * Real.pi) =
        u * weight q - ((j * (l : ℤ) - k : ℤ) : ℝ) * β := by
      rw [hk, ← hβ, Int.cast_sub, Int.cast_mul, Int.cast_natCast]
      ring
    rw [hid]
    exact le_of_not_gt (fun hj ↦ hbad ⟨_, hj⟩)
  refine (larsen_prod_decay_on R P (Finset.filter_subset _ _) weight _ he hsep).trans ?_
  have hlog := Real.log_nonneg hΦ
  have hN : (0 : ℝ) < Q.card := Nat.cast_pos.mpr hQ
  have hs : ε ^ 2 * (Q.card : ℝ) = 64 * Real.log Φ := by
    dsimp only [ε]
    rw [mul_pow, Real.sq_sqrt (div_nonneg hlog hN.le), mul_assoc, div_mul_cancel₀ _ hN.ne']
    norm_num only
  have hc := mul_le_mul_of_nonneg_right hp (sq_nonneg ε)
  have hpi : 6 * Real.pi ^ 2 ≤ 64 := by
    have h := pow_le_pow_left₀ Real.pi_nonneg Real.pi_lt_d2.le 2
    nlinarith only [h]
  rw [← Real.exp_log (zero_lt_one.trans_le hΦ), ← Real.exp_neg]
  apply Real.exp_le_exp.mpr
  apply neg_le_neg
  apply (le_div_iff₀ (mul_pos zero_lt_two (sq_pos_of_pos Real.pi_pos))).mpr
  nlinarith only [hc, hs, mul_le_mul_of_nonneg_right hpi hlog]

/-- Integrate the pruned middle-band decay against the Gaussian kernel.
The bound is uniform in the phase twists and translates of the kernel. -/
theorem larsen_pruned_middle_bound {ι : Type*} [DecidableEq ι] (Q R : Finset ι) (hRQ : R ⊆ Q)
    (hQ : 0 < Q.card) (hcut : 6 * (Q \ R).card ≤ Q.card) (weight : ι → ℝ) (z : ι → ℂ) {l : ℕ}
    (hl : 0 < l) (hz : ∀ q ∈ R, z q ^ l = 1) {b Φ : ℝ} (hb : 0 < b) (hΦ : 1 ≤ Φ) (center : ℝ)
    (S : Set ℝ) (hS : MeasurableSet S)
    (hhalf :
      ∀ u ∈ S,
        let ε := 8 * Real.sqrt (Real.log Φ / Q.card)
        let bad (q : ι) := ∃ j : ℤ, |u * weight q - (j : ℝ) * (2 * Real.pi / l)| < ε
        letI : DecidablePred bad := Classical.decPred _
        2 * (Q.filter bad).card ≤ Q.card) :
    ‖∫ u in S,
          Complex.exp (-(b : ℂ) * (u : ℂ) ^ 2 - (center : ℂ) * Complex.I * u) *
            larsenFourierProduct R weight (fun q ↦ Complex.arg (z q)) u‖ ≤
      Φ⁻¹ * Real.sqrt (Real.pi / b) := by
  exact
    larsen_gaussian_band_bound R weight _ hb (inv_nonneg.mpr (zero_le_one.trans hΦ)) center S hS
      (fun _ hu ↦ larsen_pruned_middle_decay Q R hRQ hQ hcut weight z hl hz hΦ (hhalf _ hu))

/-- The Gaussian and interval scalings give outside mass at most
`Φ⁻¹` per subset. -/
private theorem larsen_outside_gaussian {A Φ : ℝ} (hA : 0 < A) (hΦ : 1 < Φ) :
    Real.exp (-((1 / (2 * A)) ^ 2 / (4 * (16 * A ^ 2 * Real.log Φ)⁻¹))) = Φ⁻¹ := by
  have hAn := hA.ne'
  have he : (1 / (2 * A)) ^ 2 / (4 * (16 * A ^ 2 * Real.log Φ)⁻¹) = Real.log Φ := by
    have h4 : (4 : ℝ) ≠ 0 := by norm_num only
    rw [div_pow, one_pow, div_eq_mul_inv, mul_inv_rev, inv_inv, ← mul_assoc, ← div_eq_mul_inv]
    apply (div_eq_iff h4).mpr
    rw [one_div_mul_eq_div]
    apply (div_eq_iff (pow_ne_zero _ (mul_ne_zero two_ne_zero hAn))).mpr
    ring
  rw [he, Real.exp_neg, Real.exp_log (zero_lt_one.trans hΦ)]

/-- Count retained subsets with product one and total weight within
`1/(2A)` of the given center. The hypotheses are the pruning and
nonresonance conditions and the bounds for the principal frequency scale.
The three other band errors are expressed in the counting parameters. -/
theorem larsen_pruned_local_count {G ι : Type*} [CommGroup G] [Finite G] [DecidableEq ι]
    (Q : Finset ι) (g : ι → G) (B : ℕ) (H : Subgroup G) (r : ι → H)
    (hr : ∀ q, g q ∈ H → (r q : G) = g q) (hQ : 0 < Q.card)
    (hH :
      ∀ K : Subgroup G,
        K < H → B ≤ (@Finset.filter ι (fun q ↦ g q ∈ H ∧ g q ∉ K) (Classical.decPred _) Q).card)
    (weight : ι → ℝ) {l : ℕ} (hl : 0 < l) (hexp : ∀ y : H, y ^ l = 1) {A Φ center x t M : ℝ}
    (hA : 0 < A) (hΦ : 1 < Φ) (hM : 0 < M) (hB : 2 * (l : ℝ) ^ 2 * Real.log M ≤ B) (hx : 0 < x)
    (hxt : 3 * x ≤ t) (htT : t ≤ 4 * A * Real.log Φ)
    (hshift : ∀ q ∈ Q, g q ∈ H → t * |weight q| ≤ Real.pi / l)
    (hangle : ∀ q ∈ Q, g q ∈ H → t * |weight q / 2| < Real.pi / 2)
    (hhalf :
      ∀ u ∈ Set.Icc (-(4 * A * Real.log Φ)) (4 * A * Real.log Φ) \ Set.Icc (-t) t,
        let ε := 8 * Real.sqrt (Real.log Φ / Q.card)
        let bad (q : ι) := ∃ j : ℤ, |u * weight q - (j : ℝ) * (2 * Real.pi / l)| < ε
        letI : DecidablePred bad := Classical.decPred _
        2 * (Q.filter bad).card ≤ Q.card) :
    let R := @Finset.filter ι (fun q ↦ g q ∈ H) (Classical.decPred _) Q
    let b := (16 * A ^ 2 * Real.log Φ)⁻¹
    let E := 8 * A / Real.sqrt Φ + 4 * A / Φ
    letI : DecidableEq H := Classical.decEq _
    let S := R.powerset.filter (fun U ↦ ∏ q ∈ U, r q = 1)
    let inside (U : Finset ι) := |(∑ q ∈ U, weight q) - center| ≤ 1 / (2 * A)
    letI : DecidablePred inside := Classical.decPred _
    6 * (Q \ R).card ≤ Q.card →
      1 ≤ x ^ 2 * (∑ q ∈ R, weight q ^ 2) →
      x ^ 2 * (∑ q ∈ R, weight q ^ 2) ≤ 4 →
      x * |(∑ q ∈ R, weight q) / 2 - center| ≤ 1 / 2 →
      b * x ^ 2 ≤ 1 / 100 →
      (9 / 100 * x - E - (Nat.card H : ℝ) * (2 * t / M + E)) /
            (((2 : ℝ) ^ R.card)⁻¹ * Real.sqrt (Real.pi / b) * Nat.card H) -
          (S.card : ℝ) * Φ⁻¹ ≤
        ((S.filter inside).card : ℝ) := by
  intro R b E S inside hcut hvar' hvar hcenter hbsmall
  let : DecidableEq H := Classical.decEq _
  let T := 4 * A * Real.log Φ
  have hb : 0 < b :=
    inv_pos.mpr (mul_pos (mul_pos (by norm_num only) (sq_pos_of_pos hA)) (Real.log_pos hΦ))
  have ht : 0 ≤ t := (mul_nonneg (by norm_num only) hx.le).trans hxt
  have hRQ : R ⊆ Q := @Finset.filter_subset _ (fun q ↦ g q ∈ H) (Classical.decPred _) Q
  have hmem : ∀ q ∈ R, g q ∈ H := fun q hq ↦ by
    simp only [R, Finset.mem_filter] at hq
    exact hq.2
  have hinv : 0 ≤ Φ⁻¹ := inv_nonneg.mpr (zero_lt_one.trans hΦ).le
  have hE : 0 ≤ E :=
    add_nonneg (div_nonneg (mul_nonneg (by norm_num only) hA.le) (Real.sqrt_nonneg _))
      (div_nonneg (mul_nonneg (by norm_num only) hA.le) (zero_lt_one.trans hΦ).le)
  have hpt :
    ∀ u ∈ Set.Icc (-T) T \ Set.Icc (-t) t, ‖larsenFourierProduct R weight (fun _ ↦ 0) u‖ ≤ Φ⁻¹ := by
    intro u hu
    simpa only [Complex.arg_one] using
      larsen_pruned_middle_decay Q R hRQ hQ hcut weight (fun _ ↦ (1 : ℂ)) hl (fun _ _ ↦ one_pow _)
        hΦ.le (hhalf u hu)
  have hmid := larsen_middle_error_config hA hΦ
  have htailEq : Real.exp (-b * T ^ 2) / (b * T) ≤ 4 * A / Φ := by
    exact le_of_eq (larsen_tail_factor hA hΦ)
  have hmain :=
    larsen_principal_scaled_lower R weight hb hx hxt htT hinv hvar hvar' hcenter hbsmall
      (fun q hq ↦ hangle q (hRQ hq) (hmem q hq)) hpt
  rw [← larsen_outside_gaussian hA hΦ]
  apply
    larsen_dual_count_of_bounds R weight r hb
      (div_nonneg zero_le_one (mul_nonneg zero_le_two hA.le))
      (add_nonneg (div_nonneg (mul_nonneg zero_le_two ht) hM.le) hE)
  · exact (by linarith only [hmid, htailEq] : 9 / 100 * x - E ≤ _).trans hmain
  · intro χ hχ
    let f : H →* ℂ := (Units.coeHom ℂ).comp χ
    let phase (q : ι) := Complex.arg (f (r q))
    have hne : ∃ y, f y ≠ 1 := by
      by_contra hn
      apply hχ
      ext y
      change f y = 1
      exact not_ne_iff.mp (not_exists.mp hn y)
    have hf : ∀ q ∈ R, f (r q) ^ l = 1 := by
      intro q _
      rw [← map_pow, hexp, map_one]
    have hlo :=
      larsen_pruned_low_short_band Q g B H f hne r hr hH weight hb.le hl hexp center ht hM hB hshift
    have hhi := larsen_gaussian_tail_config R weight phase hA hΦ center
    have hpr :
      ∀ u ∈ Set.Icc (-T) T \ Set.Icc (-t) t, ‖larsenFourierProduct R weight phase u‖ ≤ Φ⁻¹ :=
      fun u hu ↦
      larsen_pruned_middle_decay Q R hRQ hQ hcut weight (fun q ↦ f (r q)) hl hf hΦ.le (hhalf u hu)
    have hall := larsen_gaussian_norm_of_tail R weight phase hb hinv htT center hpr hlo hhi
    change
      ‖∫ u : ℝ,
            Complex.exp (-(b : ℂ) * (u : ℂ) ^ 2 - (center : ℂ) * Complex.I * u) *
              larsenFourierProduct R weight phase u‖ ≤
        _
    exact
      hall.trans
        (by
          rw [← div_eq_mul_inv]; linarith only [hmid])

/-- The center associated with the original endpoints equals the center
associated with the retained endpoints plus half the discarded weight. -/
theorem larsen_center_after_prune {ι : Type*} [DecidableEq ι] (Q R : Finset ι) (hRQ : R ⊆ Q)
    (weight : ι → ℝ) (β : ℝ) :
    (∑ q ∈ Q, weight q) / 2 + β = (∑ q ∈ R, weight q) / 2 + (β + (∑ q ∈ Q \ R, weight q) / 2) := by
  rw [← Finset.sum_sdiff hRQ]
  ring

/-- Removing endpoints increases the absolute centered shift by at most
half the number removed times the maximum weight. -/
theorem larsen_center_shift_bound {ι : Type*} [DecidableEq ι] (Q R : Finset ι) (weight : ι → ℝ)
    (β W : ℝ) (hw : ∀ q ∈ Q, 0 ≤ weight q ∧ weight q ≤ W) :
    |β + (∑ q ∈ Q \ R, weight q) / 2| ≤ |β| + (Q \ R).card * W / 2 := by
  have h₀ : 0 ≤ ∑ q ∈ Q \ R, weight q :=
    Finset.sum_nonneg (fun q hq ↦ (hw q (Finset.mem_sdiff.mp hq).1).1)
  have h₁ : (∑ q ∈ Q \ R, weight q) ≤ (Q \ R).card * W := by
    simpa only [Finset.sum_const, nsmul_eq_mul] using
      (Finset.sum_le_sum (s := Q \ R) (g := fun _ ↦ W)
        (fun q hq ↦ (hw q (Finset.mem_sdiff.mp hq).1).2))
  apply (abs_add_le _ _).trans
  rw [abs_of_nonneg (div_nonneg h₀ zero_le_two)]
  exact add_le_add le_rfl (div_le_div_of_nonneg_right h₁ zero_le_two)

/-- The subgroup product-one condition descends to the corresponding
residue product when the chosen units represent the primes. -/
private theorem larsen_subgroup_prod_mod {D : ℕ} (A : Finset ℕ) (H : Subgroup (ZMod D)ˣ) (g : ℕ → H)
    (hg : ∀ q ∈ A, ((g q : (ZMod D)ˣ) : ZMod D) = q) (hprod : (∏ q ∈ A, g q) = 1) :
    (∏ q ∈ A, (q : ZMod D)) = 1 := by
  let f : H →* ZMod D := (Units.coeHom (ZMod D)).comp H.subtype
  rw [← map_one f, ← hprod, map_prod]
  exact Finset.prod_congr rfl (fun q hq ↦ (hg q hq).symm)

/-- The log of a product over a prime set is the sum of its endpoint logs. -/
private theorem larsen_log_prime_prod (A : Finset ℕ) (hA : ∀ q ∈ A, q.Prime) :
    Real.log (↑(∏ p ∈ A, p : ℕ) : ℝ) = ∑ p ∈ A, Real.log p := by
  rw [Nat.cast_prod, Real.log_prod]
  exact fun p hp ↦ Nat.cast_ne_zero.mpr (hA p hp).ne_zero

/-- Distinct retained subsets of primes yield distinct divisors of the
original prime product. Their subgroup product-one condition gives
congruence to one, and the log interval is centered on the original product. -/
theorem larsen_prime_product_transport {D : ℕ} (Q R : Finset ℕ) (hRQ : R ⊆ Q)
    (hQ : ∀ q ∈ Q, q.Prime) (H : Subgroup (ZMod D)ˣ) (r : ℕ → H)
    (hr : ∀ q ∈ R, ((r q : (ZMod D)ˣ) : ZMod D) = q) (F : Finset (Finset ℕ)) {β radius : ℝ}
    (hF :
      ∀ U ∈ F,
        U ⊆ R ∧
          (∏ q ∈ U, r q) = 1 ∧
          |(∑ q ∈ U, Real.log q) -
                ((∑ q ∈ R, Real.log q) / 2 + (β + (∑ q ∈ Q \ R, Real.log q) / 2))| ≤
            radius) :
    ∃ V : Finset ℕ,
      V.card = F.card ∧
        ∀ d ∈ V,
          d ∣ (∏ q ∈ Q, q) ∧
            (d : ZMod D) = 1 ∧
            |Real.log d - Real.log (↑(∏ q ∈ Q, q : ℕ) : ℝ) / 2 - β| ≤ radius := by
  let prod (U : Finset ℕ) := ∏ q ∈ U, q
  have hprime (U : Finset ℕ) (hU : U ∈ F) (q : ℕ) (hq : q ∈ U) : q.Prime :=
    hQ q (hRQ ((hF U hU).1 hq))
  refine
    ⟨F.image prod,
      Finset.card_image_of_injOn
        (fun U hU W hW he ↦ prime_finset_prod_injective (hprime U hU) (hprime W hW) he),
      ?_⟩
  intro d hd
  obtain ⟨U, hU, rfl⟩ := Finset.mem_image.mp hd
  obtain ⟨hUR, hprod, hwin⟩ := hF U hU
  have hUQ := hUR.trans hRQ
  refine ⟨Finset.prod_dvd_prod_of_subset _ _ _ hUQ, ?_, ?_⟩
  · change ((∏ q ∈ U, q : ℕ) : ZMod D) = 1
    rw [Nat.cast_prod]
    exact larsen_subgroup_prod_mod U H r (fun q hq ↦ hr q (hUR hq)) hprod
  · change |Real.log (↑(∏ q ∈ U, q : ℕ) : ℝ) - _ - _| ≤ _
    rw [larsen_log_prime_prod U (fun q hq ↦ hQ q (hUQ hq)), larsen_log_prime_prod Q hQ, sub_sub,
      larsen_center_after_prune Q R hRQ (fun q ↦ Real.log q) β]
    exact hwin

/-- Transfer a lower bound for the retained Gaussian count to distinct
congruent divisors of the original prime product with the same interval. -/
theorem larsen_count_to_prime_products {D : ℕ} (Q R : Finset ℕ) (hRQ : R ⊆ Q)
    (hQ : ∀ q ∈ Q, q.Prime) (H : Subgroup (ZMod D)ˣ) (r : ℕ → H)
    (hr : ∀ q ∈ R, ((r q : (ZMod D)ˣ) : ZMod D) = q) (β radius lower : ℝ)
    (hcount :
      letI : DecidableEq H := Classical.decEq _
      let S := R.powerset.filter (fun U ↦ ∏ q ∈ U, r q = 1)
      let center := (∑ q ∈ R, Real.log q) / 2 + (β + (∑ q ∈ Q \ R, Real.log q) / 2)
      let inside (U : Finset ℕ) := |(∑ q ∈ U, Real.log q) - center| ≤ radius
      letI : DecidablePred inside := Classical.decPred _
      lower ≤ ((S.filter inside).card : ℝ)) :
    ∃ V : Finset ℕ,
      lower ≤ (V.card : ℝ) ∧
        ∀ d ∈ V,
          d ∣ (∏ q ∈ Q, q) ∧
            (d : ZMod D) = 1 ∧
            |Real.log d - Real.log (↑(∏ q ∈ Q, q : ℕ) : ℝ) / 2 - β| ≤ radius := by
  let : DecidableEq H := Classical.decEq _
  let S := R.powerset.filter (fun U ↦ ∏ q ∈ U, r q = 1)
  let center := (∑ q ∈ R, Real.log q) / 2 + (β + (∑ q ∈ Q \ R, Real.log q) / 2)
  let inside (U : Finset ℕ) := |(∑ q ∈ U, Real.log q) - center| ≤ radius
  let : DecidablePred inside := Classical.decPred _
  let F := S.filter inside
  have hF (U : Finset ℕ) (hU : U ∈ F) : U ⊆ R ∧ (∏ q ∈ U, r q) = 1 ∧ inside U := by
    obtain ⟨hU, hWin⟩ := Finset.mem_filter.mp hU
    obtain ⟨hSub, hProd⟩ := Finset.mem_filter.mp hU
    exact ⟨Finset.mem_powerset.mp hSub, hProd, hWin⟩
  obtain ⟨V, hV, hp⟩ := larsen_prime_product_transport Q R hRQ hQ H r hr F hF
  exact ⟨V, hV.symm ▸ hcount, hp⟩

/-- A subset with log sum exceeding a nonnegative upper bound for a
single endpoint contains at least two elements, by summing the bound. -/
private theorem larsen_card_ge_two_of_log (A : Finset ℕ) {W : ℝ} (hW : 0 ≤ W)
    (hw : ∀ p ∈ A, Real.log p ≤ W) (hlarge : W < ∑ p ∈ A, Real.log p) : 2 ≤ A.card := by
  by_contra h
  have hcard : (A.card : ℝ) ≤ 1 := Nat.cast_le_one.mpr (Nat.le_of_lt_succ (lt_of_not_ge h))
  have hs : (∑ p ∈ A, Real.log p) ≤ (A.card : ℝ) * W := by
    simpa only [Finset.sum_const, nsmul_eq_mul] using (Finset.sum_le_sum hw)
  exact (hlarge.trans_le (hs.trans (mul_le_of_le_one_left hW hcard))).false

/-- A centered subset above the single-endpoint bound yields the local
certificate and the centered bound on its natural-number product. -/
private theorem larsen_cert_of_centered_subset {D k B : ℕ} (Q R A : Finset ℕ) (hRQ : R ⊆ Q)
    (hAR : A ⊆ R) (H : Subgroup (ZMod D)ˣ) (g : ℕ → H)
    (hg : ∀ q ∈ R, ((g q : (ZMod D)ˣ) : ZMod D) = q) (hprod : (∏ q ∈ A, g q) = 1) {β r W : ℝ}
    (hW : 0 ≤ W) (hw : ∀ p ∈ Q, Real.log p ≤ W) (hlarge : W + r < (∑ p ∈ Q, Real.log p) / 2 + β)
    (hwin :
      |(∑ p ∈ A, Real.log p) - ((∑ p ∈ R, Real.log p) / 2 + (β + (∑ p ∈ Q \ R, Real.log p) / 2))| ≤
        r)
    (hcert : 2 ≤ A.card → (∏ q ∈ A, (q : ZMod D)) = 1 → ShortProductCert D k B A) :
    ShortProductCert D k B A ∧
      |Real.log (↑(∏ p ∈ A, p : ℕ) : ℝ) - (∑ p ∈ Q, Real.log p) / 2 - β| ≤ r := by
  have hcenter := larsen_center_after_prune Q R hRQ (fun p ↦ Real.log p) β
  rw [← hcenter] at hwin
  have hbig : W < ∑ p ∈ A, Real.log p := by linarith only [hlarge, (abs_le.mp hwin).1]
  have hcard := larsen_card_ge_two_of_log A hW (fun p hp ↦ hw p (hRQ (hAR hp))) hbig
  have hA := hcert hcard (larsen_subgroup_prod_mod A H g (fun q hq ↦ hg q (hAR hq)) hprod)
  refine ⟨hA, ?_⟩
  rw [larsen_log_prime_prod A hA.prime, sub_sub]
  exact hwin

/-- Convert a lower count for centered subgroup-product-one subsets into a
finite family of short product certificates. The lower log bound removes
empty and one-prime subsets, and the subgroup equation supplies the product
congruence needed by the arithmetic certificate constructor. -/
theorem larsen_short_certs_of_count {D k B m : ℕ} (Q R : Finset ℕ) (hRQ : R ⊆ Q)
    (H : Subgroup (ZMod D)ˣ) (g : ℕ → H) (hg : ∀ q ∈ R, ((g q : (ZMod D)ˣ) : ZMod D) = q)
    {β r W : ℝ} (hW : 0 ≤ W) (hw : ∀ p ∈ Q, Real.log p ≤ W)
    (hlarge : W + r < (∑ p ∈ Q, Real.log p) / 2 + β)
    (hcert :
      ∀ A : Finset ℕ, A ⊆ Q → 2 ≤ A.card → (∏ q ∈ A, (q : ZMod D)) = 1 → ShortProductCert D k B A)
    (hcount :
      letI : DecidableEq H := Classical.decEq _
      let center := (∑ q ∈ R, Real.log q) / 2 + (β + (∑ q ∈ Q \ R, Real.log q) / 2)
      let inside (A : Finset ℕ) := |(∑ q ∈ A, Real.log q) - center| ≤ r
      letI : DecidablePred inside := Classical.decPred _
      m ≤ ((R.powerset.filter (fun A ↦ ∏ q ∈ A, g q = 1)).filter inside).card) :
    ∃ F : Finset (Finset ℕ),
      m ≤ F.card ∧
        (∀ A ∈ F, ShortProductCert D k B A) ∧
        ∀ A ∈ F, |Real.log (↑(∏ p ∈ A, p : ℕ) : ℝ) - (∑ p ∈ Q, Real.log p) / 2 - β| ≤ r := by
  let : DecidableEq H := Classical.decEq _
  let center := (∑ q ∈ R, Real.log q) / 2 + (β + (∑ q ∈ Q \ R, Real.log q) / 2)
  let inside (A : Finset ℕ) := |(∑ q ∈ A, Real.log q) - center| ≤ r
  let : DecidablePred inside := Classical.decPred _
  let F := (R.powerset.filter (fun A ↦ ∏ q ∈ A, g q = 1)).filter inside
  have hresult (A : Finset ℕ) (hA : A ∈ F) :
    ShortProductCert D k B A ∧
      |Real.log (↑(∏ p ∈ A, p : ℕ) : ℝ) - (∑ p ∈ Q, Real.log p) / 2 - β| ≤ r := by
    obtain ⟨hMem, hWin⟩ := Finset.mem_filter.mp hA
    obtain ⟨hSub, hProd⟩ := Finset.mem_filter.mp hMem
    have hAR := Finset.mem_powerset.mp hSub
    exact
      larsen_cert_of_centered_subset Q R A hRQ hAR H g hg hProd hW hw hlarge hWin
        (hcert A (hAR.trans hRQ))
  exact ⟨F, hcount, fun A hA ↦ (hresult A hA).1, fun A hA ↦ (hresult A hA).2⟩

/-- Five endpoint logs at least `L` make the half sum exceed the
single-endpoint upper bound plus the radius when `r ≤ L` and `β ≥ 0`. -/
private theorem larsen_center_gt_of_card (Q : Finset ℕ) {L W r β : ℝ} (hL : 0 < L)
    (hcard : 5 ≤ Q.card) (hlog : ∀ p ∈ Q, L ≤ Real.log p) (hW : W ≤ (5 / 4) * L) (hr : r ≤ L)
    (hβ : 0 ≤ β) : W + r < (∑ p ∈ Q, Real.log p) / 2 + β := by
  have hC : (5 : ℝ) ≤ Q.card := Nat.ofNat_le_cast.mpr hcard
  have hsum : (Q.card : ℝ) * L ≤ ∑ p ∈ Q, Real.log p := by
    simpa only [Finset.sum_const, nsmul_eq_mul] using (Finset.sum_le_sum hlog)
  have ht := mul_le_mul_of_nonneg_right hC hL.le
  linarith only [hL, hsum, ht, hW, hr, hβ]

/-- Turn the pruned Gaussian lower count into a family of short product
certificates at the original center shifted by `β`. Five endpoints with
comparable positive logs guarantee that every counted subset contains at
least two primes. The arithmetic constructor supplies the remaining
Miller–Rabin certificate fields for such subsets. -/
theorem larsen_pruned_short_certs {D k C m : ℕ} (Q : Finset ℕ) (g : ℕ → (ZMod D)ˣ) (B : ℕ)
    (H : Subgroup (ZMod D)ˣ) (z : ℕ → H) (hz : ∀ q, g q ∈ H → (z q : (ZMod D)ˣ) = g q)
    (hg : ∀ q ∈ Q, ((g q : (ZMod D)ˣ) : ZMod D) = q)
    (hH :
      ∀ K : Subgroup (ZMod D)ˣ,
        K < H → B ≤ (@Finset.filter ℕ (fun q ↦ g q ∈ H ∧ g q ∉ K) (Classical.decPred _) Q).card)
    {l : ℕ} (hl : 0 < l) (hexp : ∀ h : H, h ^ l = 1) {A Φ x t M L W β : ℝ} (hA : 0 < A) (hΦ : 1 < Φ)
    (hM : 0 < M) (hB : 2 * (l : ℝ) ^ 2 * Real.log M ≤ B) (hx : 0 < x) (hxt : 3 * x ≤ t)
    (htT : t ≤ 4 * A * Real.log Φ) (hshift : ∀ q ∈ Q, g q ∈ H → t * |Real.log q| ≤ Real.pi / l)
    (hangle : ∀ q ∈ Q, g q ∈ H → t * |Real.log q / 2| < Real.pi / 2)
    (hhalf :
      ∀ u ∈ Set.Icc (-(4 * A * Real.log Φ)) (4 * A * Real.log Φ) \ Set.Icc (-t) t,
        let ε := 8 * Real.sqrt (Real.log Φ / Q.card)
        let bad (q : ℕ) := ∃ j : ℤ, |u * Real.log q - (j : ℝ) * (2 * Real.pi / l)| < ε
        let : DecidablePred bad := Classical.decPred _
        2 * (Q.filter bad).card ≤ Q.card)
    (hL : 0 < L) (hcard : 5 ≤ Q.card) (hw : ∀ p ∈ Q, L ≤ Real.log p ∧ Real.log p ≤ W)
    (hW : W ≤ (5 / 4) * L) (hr : 1 / (2 * A) ≤ L) (hβ : 0 ≤ β)
    (hcert :
      ∀ U : Finset ℕ, U ⊆ Q → 2 ≤ U.card → (∏ q ∈ U, (q : ZMod D)) = 1 → ShortProductCert D k C U) :
    let R := @Finset.filter ℕ (fun q ↦ g q ∈ H) (Classical.decPred _) Q
    let b := (16 * A ^ 2 * Real.log Φ)⁻¹
    let E := 8 * A / Real.sqrt Φ + 4 * A / Φ
    let center := (∑ q ∈ R, Real.log q) / 2 + (β + (∑ q ∈ Q \ R, Real.log q) / 2)
    letI : DecidableEq H := Classical.decEq _
    let S := R.powerset.filter (fun U ↦ ∏ q ∈ U, z q = 1)
    6 * (Q \ R).card ≤ Q.card →
      1 ≤ x ^ 2 * (∑ q ∈ R, (Real.log q) ^ 2) →
      x ^ 2 * (∑ q ∈ R, (Real.log q) ^ 2) ≤ 4 →
      x * |(∑ q ∈ R, Real.log q) / 2 - center| ≤ 1 / 2 →
      b * x ^ 2 ≤ 1 / 100 →
      (m : ℝ) ≤
        (9 / 100 * x - E - (Nat.card H : ℝ) * (2 * t / M + E)) /
            (((2 : ℝ) ^ R.card)⁻¹ * Real.sqrt (Real.pi / b) * Nat.card H) -
          (S.card : ℝ) * Φ⁻¹ →
      ∃ F : Finset (Finset ℕ),
        m ≤ F.card ∧
          (∀ U ∈ F, ShortProductCert D k C U) ∧
          ∀ U ∈ F,
            |Real.log (↑(∏ p ∈ U, p : ℕ) : ℝ) - (∑ p ∈ Q, Real.log p) / 2 - β| ≤ 1 / (2 * A) := by
  intro R b E center S hcut hvar' hvar hcenter hbsmall hm
  let : DecidablePred (fun q ↦ g q ∈ H) := Classical.decPred _
  have hQ : 0 < Q.card := (by decide : 0 < 5).trans_le hcard
  have hRQ : R ⊆ Q := Finset.filter_subset _ _
  have hzq (q : ℕ) (hq : q ∈ R) : ((z q : (ZMod D)ˣ) : ZMod D) = q :=
    (congrArg (fun a : (ZMod D)ˣ ↦ (a : ZMod D)) (hz q (Finset.mem_filter.mp hq).2)).trans
      (hg q (hRQ hq))
  obtain ⟨p, hp⟩ := Finset.card_pos.mp hQ
  have hW₀ : 0 ≤ W := (hL.le.trans (hw p hp).1).trans (hw p hp).2
  have hlarge := larsen_center_gt_of_card Q hL hcard (fun p hp ↦ (hw p hp).1) hW hr hβ
  have hc :=
    larsen_pruned_local_count Q g B H z hz hQ hH (fun q ↦ Real.log q) hl hexp hA hΦ hM hB hx hxt htT
      hshift hangle hhalf hcut hvar' hvar hcenter hbsmall
  apply larsen_short_certs_of_count Q R hRQ H z hzq hW₀ (fun p hp ↦ (hw p hp).2) hlarge hcert
  exact Nat.cast_le.mp (hm.trans hc)

/-- The frequency scale from the retained count and the original maximum
weight puts the scaled sum of squares between one and four. -/
theorem larsen_scaled_variance {ι : Type*} (R : Finset ι) (weight : ι → ℝ) {W : ℝ} (hW : 0 < W)
    (hR : 0 < R.card) (hw : ∀ q ∈ R, W / 2 ≤ weight q ∧ weight q ≤ W) :
    let x := 2 / (Real.sqrt R.card * W)
    1 ≤ x ^ 2 * (∑ q ∈ R, weight q ^ 2) ∧ x ^ 2 * (∑ q ∈ R, weight q ^ 2) ≤ 4 := by
  intro x
  have hn : (0 : ℝ) < R.card := Nat.cast_pos.mpr hR
  have hlo : (R.card : ℝ) * (W / 2) ^ 2 ≤ ∑ q ∈ R, weight q ^ 2 := by
    simpa only [Finset.sum_const, nsmul_eq_mul] using
      (Finset.sum_le_sum (s := R) (f := fun _ ↦ (W / 2) ^ 2)
        (fun q hq ↦ pow_le_pow_left₀ (half_pos hW).le (hw q hq).1 2))
  have hhi : (∑ q ∈ R, weight q ^ 2) ≤ (R.card : ℝ) * W ^ 2 := by
    simpa only [Finset.sum_const, nsmul_eq_mul] using
      (Finset.sum_le_sum (s := R) (g := fun _ ↦ W ^ 2)
        (fun q hq ↦ pow_le_pow_left₀ ((half_pos hW).le.trans (hw q hq).1) (hw q hq).2 2))
  dsimp only [x]
  rw [div_pow, mul_pow, Real.sq_sqrt hn.le, div_mul_eq_mul_div]
  constructor
  · apply (le_div_iff₀ (mul_pos hn (sq_pos_of_pos hW))).mpr
    nlinarith only [hlo]
  · apply (div_le_iff₀ (mul_pos hn (sq_pos_of_pos hW))).mpr
    linarith only [hhi]

/-- A loss of at most one sixth of the square root of the initial count
preserves the displacement budget when the initial shift is at most
one thirty-sixth of that square root times the maximum weight. -/
theorem larsen_scaled_center {ι : Type*} [DecidableEq ι] (Q R : Finset ι) (weight : ι → ℝ) {β W : ℝ}
    (hW : 0 < W) (hR : 0 < R.card) (hkeep : (Q.card : ℝ) ≤ 2 * R.card)
    (hw : ∀ q ∈ Q, 0 ≤ weight q ∧ weight q ≤ W) (hloss : ((Q \ R).card : ℝ) ≤ Real.sqrt Q.card / 6)
    (hβ : |β| ≤ Real.sqrt Q.card * W / 36) :
    let x := 2 / (Real.sqrt R.card * W)
    x * |β + (∑ q ∈ Q \ R, weight q) / 2| ≤ 1 / 2 := by
  intro x
  have hn : (0 : ℝ) < R.card := Nat.cast_pos.mpr hR
  have hs : 0 < Real.sqrt R.card * W := mul_pos (Real.sqrt_pos.mpr hn) hW
  have hroot : Real.sqrt Q.card ≤ 2 * Real.sqrt R.card := by
    apply (Real.sqrt_le_iff).mpr
    constructor
    · exact mul_nonneg zero_le_two (Real.sqrt_nonneg _)
    · rw [mul_pow, Real.sq_sqrt hn.le]
      nlinarith only [hkeep, hn]
  have hshift := larsen_center_shift_bound Q R weight β W hw
  have hcut := mul_le_mul_of_nonneg_right hloss hW.le
  have hmul := mul_le_mul_of_nonneg_right hroot hW.le
  dsimp only [x]
  rw [div_mul_eq_mul_div]
  apply (div_le_iff₀ hs).mpr
  nlinarith only [hshift, hβ, hcut, hmul, hs]

/-- The square-root pruning budget implies the middle-band loss bound
and leaves at least half of the original endpoints. -/
theorem larsen_retained_count {ι : Type*} [DecidableEq ι] (Q R : Finset ι) (hRQ : R ⊆ Q)
    (hQ : 0 < Q.card) (hloss : ((Q \ R).card : ℝ) ≤ Real.sqrt Q.card / 6) :
    6 * (Q \ R).card ≤ Q.card ∧ (Q.card : ℝ) ≤ 2 * R.card ∧ 0 < R.card := by
  have hN : (1 : ℝ) ≤ Q.card := Nat.one_le_cast.mpr hQ
  have hs : Real.sqrt Q.card ≤ (Q.card : ℝ) :=
    (Real.sqrt_le_iff).mpr
      ⟨zero_le_one.trans hN, by
        nlinarith only [mul_le_mul_of_nonneg_left hN (zero_le_one.trans hN)]⟩
  have hd : ((Q \ R).card : ℝ) + R.card = Q.card := by
    exact_mod_cast Finset.card_sdiff_add_card_eq_card hRQ
  have hc : (6 : ℝ) * (Q \ R).card ≤ Q.card := by linarith only [hloss, hs]
  have hk : (Q.card : ℝ) ≤ 2 * R.card := by linarith only [hd, hc, hN]
  exact ⟨by exact_mod_cast hc, hk, Nat.cast_pos.mp (by linarith only [hk, hN] : (0 : ℝ) < R.card)⟩

/-- The natural low-band cutoff and principal scale satisfy the angle
bounds once the retained count exceeds nine times the squared exponent. -/
private theorem larsen_low_band_scales {N W : ℝ} {l : ℕ} (hl : 0 < l) (hW : 0 < W)
    (hN : 9 * (l : ℝ) ^ 2 ≤ N) :
    let x := 2 / (Real.sqrt N * W)
    let t := 2 / ((l : ℝ) * W)
    3 * x ≤ t ∧ ∀ w : ℝ, 0 ≤ w → w ≤ W → t * |w| ≤ Real.pi / l ∧ t * |w / 2| < Real.pi / 2 := by
  intro x t
  have hl' : (0 : ℝ) < l := Nat.cast_pos.mpr hl
  have hN₀ : 0 < N := (mul_pos (by norm_num only) (sq_pos_of_pos hl')).trans_le hN
  have h3 : 3 * (l : ℝ) ≤ Real.sqrt N := by
    apply (Real.le_sqrt (mul_nonneg (by norm_num only) hl'.le) hN₀.le).mpr
    nlinarith only [hN]
  have htW : t * W = 2 / (l : ℝ) := by
    dsimp only [t]
    rw [← div_div, div_mul_cancel₀ _ hW.ne']
  refine ⟨?_, fun w hw hwW ↦ ?_⟩
  · dsimp only [x, t]
    rw [← mul_div_assoc]
    apply (div_le_div_iff₀ (mul_pos (Real.sqrt_pos.mpr hN₀) hW) (mul_pos hl' hW)).mpr
    nlinarith only [mul_le_mul_of_nonneg_right h3 hW.le]
  · have htw : t * w ≤ 2 / (l : ℝ) :=
      (mul_le_mul_of_nonneg_left hwW (div_nonneg zero_le_two (mul_nonneg hl'.le hW.le))).trans_eq
        htW
    have hlt : t * w < Real.pi := by
      have hle : 2 / (l : ℝ) ≤ 2 := by
        apply (div_le_iff₀ hl').mpr
        have h₁ : 1 ≤ (l : ℝ) := Nat.one_le_cast.mpr hl
        linarith only [h₁]
      exact (htw.trans hle).trans_lt (by linarith only [Real.pi_gt_three])
    rw [abs_of_nonneg hw, abs_of_nonneg (div_nonneg hw zero_le_two), ← mul_div_assoc]
    exact
      ⟨htw.trans (div_le_div_of_nonneg_right (by linarith only [Real.pi_gt_three]) hl'.le),
        div_lt_div_of_pos_right hlt zero_lt_two⟩

/-- With the retained-count Gaussian scale and cutoff `2 / (l * W)`,
the pruning-loss budget and endpoint log bounds supply the variance,
center displacement, and low-band angle conditions. Given middle-band
nonresonance and the scalar error bounds, the resulting count gives the
claimed number of short product certificates. -/
theorem larsen_scaled_short_certs {D k C m : ℕ} (Q : Finset ℕ) (g : ℕ → (ZMod D)ˣ) (B : ℕ)
    (H : Subgroup (ZMod D)ˣ) (z : ℕ → H) (hz : ∀ q, g q ∈ H → (z q : (ZMod D)ˣ) = g q)
    (hg : ∀ q ∈ Q, ((g q : (ZMod D)ˣ) : ZMod D) = q)
    (hH :
      ∀ K : Subgroup (ZMod D)ˣ,
        K < H → B ≤ (@Finset.filter ℕ (fun q ↦ g q ∈ H ∧ g q ∉ K) (Classical.decPred _) Q).card)
    {l : ℕ} (hl : 0 < l) (hexp : ∀ h : H, h ^ l = 1) {A Φ M L W β : ℝ} (hA : 0 < A) (hΦ : 1 < Φ)
    (hM : 0 < M) (hB : 2 * (l : ℝ) ^ 2 * Real.log M ≤ B) (hL : 0 < L)
    (hw : ∀ p ∈ Q, L ≤ Real.log p ∧ Real.log p ≤ W) (hW : W ≤ (5 / 4) * L) (hr : 1 / (2 * A) ≤ L)
    (hβ₀ : 0 ≤ β) (hβ : β ≤ Real.sqrt Q.card * W / 36) (hN : 18 * (l : ℝ) ^ 2 ≤ Q.card)
    (hcert :
      ∀ U : Finset ℕ, U ⊆ Q → 2 ≤ U.card → (∏ q ∈ U, (q : ZMod D)) = 1 → ShortProductCert D k C U) :
    let R := @Finset.filter ℕ (fun q ↦ g q ∈ H) (Classical.decPred _) Q
    let x := 2 / (Real.sqrt R.card * W)
    let t := 2 / ((l : ℝ) * W)
    let b := (16 * A ^ 2 * Real.log Φ)⁻¹
    let E := 8 * A / Real.sqrt Φ + 4 * A / Φ
    letI : DecidableEq H := Classical.decEq _
    let S := R.powerset.filter (fun U ↦ ∏ q ∈ U, z q = 1)
    ((Q \ R).card : ℝ) ≤ Real.sqrt Q.card / 6 →
      t ≤ 4 * A * Real.log Φ →
        (∀ u ∈ Set.Icc (-(4 * A * Real.log Φ)) (4 * A * Real.log Φ) \ Set.Icc (-t) t,
            let ε := 8 * Real.sqrt (Real.log Φ / Q.card)
            let bad (q : ℕ) := ∃ j : ℤ, |u * Real.log q - (j : ℝ) * (2 * Real.pi / l)| < ε
            let : DecidablePred bad := Classical.decPred _
            2 * (Q.filter bad).card ≤ Q.card) →
          b * x ^ 2 ≤ 1 / 100 →
          (m : ℝ) ≤
            (9 / 100 * x - E - (Nat.card H : ℝ) * (2 * t / M + E)) /
                (((2 : ℝ) ^ R.card)⁻¹ * Real.sqrt (Real.pi / b) * Nat.card H) -
              (S.card : ℝ) * Φ⁻¹ →
          ∃ F : Finset (Finset ℕ),
            m ≤ F.card ∧
              (∀ U ∈ F, ShortProductCert D k C U) ∧
              ∀ U ∈ F,
                |Real.log (↑(∏ p ∈ U, p : ℕ) : ℝ) - (∑ p ∈ Q, Real.log p) / 2 - β| ≤
                  1 / (2 * A) := by
  intro R x t b E S hloss htT hhalf hbsmall hm
  have hl₂ : (1 : ℝ) ≤ (l : ℝ) ^ 2 := one_le_pow₀ (Nat.one_le_cast.mpr hl)
  have hcard' : (5 : ℝ) ≤ Q.card := by linarith only [hN, hl₂]
  have hcard : 5 ≤ Q.card := Nat.ofNat_le_cast.mp hcard'
  have hQ : 0 < Q.card := (by decide : 0 < 5).trans_le hcard
  have hRQ : R ⊆ Q := @Finset.filter_subset ℕ (fun q ↦ g q ∈ H) (Classical.decPred _) Q
  obtain ⟨hcut, hkeep, hR⟩ := larsen_retained_count Q R hRQ hQ hloss
  obtain ⟨p, hp⟩ := Finset.card_pos.mp hQ
  have hW₀ : 0 < W := hL.trans_le ((hw p hp).1.trans (hw p hp).2)
  have hx : 0 < x := div_pos zero_lt_two (mul_pos (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hR)) hW₀)
  have hNR : 9 * (l : ℝ) ^ 2 ≤ R.card := by linarith only [hN, hkeep]
  obtain ⟨hxt, hfreq⟩ := larsen_low_band_scales hl hW₀ hNR
  have hf (q : ℕ) (hq : q ∈ Q) := hfreq (Real.log q) (hL.le.trans (hw q hq).1) (hw q hq).2
  have hv : W / 2 ≤ L := by linarith only [hW, hL]
  obtain ⟨hvlo, hvhi⟩ :=
    larsen_scaled_variance R (fun q ↦ Real.log q) hW₀ hR
      (fun q hq ↦ ⟨hv.trans (hw q (hRQ hq)).1, (hw q (hRQ hq)).2⟩)
  have hc :=
    larsen_scaled_center Q R (fun q ↦ Real.log q) hW₀ hR hkeep
      (fun q hq ↦ ⟨hL.le.trans (hw q hq).1, (hw q hq).2⟩) hloss ((abs_of_nonneg hβ₀).symm ▸ hβ)
  have hcenter :
    x *
        |(∑ q ∈ R, Real.log q) / 2 -
            ((∑ q ∈ R, Real.log q) / 2 + (β + (∑ q ∈ Q \ R, Real.log q) / 2))| ≤
      1 / 2 := by
    rw [sub_add_eq_sub_sub, sub_self, zero_sub, abs_neg]
    exact hc
  exact
    larsen_pruned_short_certs Q g B H z hz hg hH hl hexp hA hΦ hM hB hx hxt htT
      (fun q hq _ ↦ (hf q hq).1) (fun q hq _ ↦ (hf q hq).2) hhalf hL hcard hw hW hr hβ₀ hcert hcut
      hvlo hvhi hcenter hbsmall hm

/-- The Gaussian main term yields `2^N / Φ` after subtracting the outer
error when the numerator and denominator have the stated scalar bounds. -/
private theorem larsen_gaussian_error_count {x E H t M b Φ : ℝ} {N : ℕ} {S : ℝ} (hΦ : 0 < Φ)
    (hb : 0 < b) (hH : 0 < H) (hS : S ≤ (2 : ℝ) ^ N) (herror : E + H * (2 * t / M + E) ≤ x / 100)
    (hden : Real.sqrt (Real.pi / b) * H ≤ x * Φ / 25) :
    (2 : ℝ) ^ N / Φ ≤
      (9 / 100 * x - E - H * (2 * t / M + E)) / (((2 : ℝ) ^ N)⁻¹ * Real.sqrt (Real.pi / b) * H) -
        S * Φ⁻¹ := by
  let P := (2 : ℝ) ^ N
  let T := Real.sqrt (Real.pi / b) * H
  let num := 9 / 100 * x - E - H * (2 * t / M + E)
  have hP : 0 < P := pow_pos zero_lt_two _
  have hT : 0 < T := mul_pos (Real.sqrt_pos.mpr (div_pos Real.pi_pos hb)) hH
  have hn : (2 / 25 : ℝ) * x ≤ num := by
    dsimp only [num]
    linarith only [herror]
  have hm : 2 * (P / Φ) ≤ num / (P⁻¹ * T) := by
    apply (le_div_iff₀ (mul_pos (inv_pos.mpr hP) hT)).mpr
    rw [show 2 * (P / Φ) * (P⁻¹ * T) = (2 * T) / Φ by
        calc
          _ = (P * P⁻¹) * (2 * T * Φ⁻¹) := by
            rw [div_eq_mul_inv]; ring
          _ = _ := by rw [mul_inv_cancel₀ hP.ne', one_mul, ← div_eq_mul_inv]]
    apply (div_le_iff₀ hΦ).mpr
    nlinarith only [hden, mul_le_mul_of_nonneg_right hn hΦ.le]
  have hloss := mul_le_mul_of_nonneg_right hS (inv_nonneg.mpr hΦ.le)
  change P / Φ ≤ num / (P⁻¹ * Real.sqrt (Real.pi / b) * H) - S * Φ⁻¹
  rw [mul_assoc]
  rw [div_eq_mul_inv P Φ] at hm ⊢
  exact (by linarith only [hm, hloss])

/-- Retaining at least half the endpoints and losing at most a quarter of
the original logarithmic count to `Φ` leaves an exponential lower bound. -/
private theorem larsen_exponential_retained_count {Q R : ℕ} {Φ : ℝ} (hΦ : 0 < Φ)
    (hkeep : (Q : ℝ) ≤ 2 * R) (hlogΦ : Real.log Φ ≤ Real.log 2 * Q / 4) :
    Real.exp (Real.log 2 * Q / 4) ≤ (2 : ℝ) ^ R / Φ := by
  have hlog2 := Real.log_nonneg (by norm_num only : (1 : ℝ) ≤ 2)
  have h := mul_le_mul_of_nonneg_left hkeep hlog2
  calc
    _ ≤ Real.exp ((R : ℝ) * Real.log 2 - Real.log Φ) := by
      apply Real.exp_monotone
      nlinarith only [hlogΦ, h]
    _ = _ := by
      rw [Real.exp_sub, ← Real.log_pow, Real.exp_log (pow_pos zero_lt_two _), Real.exp_log hΦ]

/-- Convert the scalar Gaussian error and normalization estimates to a
certified count of at least any natural number below `exp (log 2 * Q.card / 4)`.
The pruning budget retains at least half the endpoints. -/
theorem larsen_exponential_short_certs {D k C m : ℕ} (Q : Finset ℕ) (g : ℕ → (ZMod D)ˣ) (B : ℕ)
    (H : Subgroup (ZMod D)ˣ) (z : ℕ → H) (hz : ∀ q, g q ∈ H → (z q : (ZMod D)ˣ) = g q)
    (hg : ∀ q ∈ Q, ((g q : (ZMod D)ˣ) : ZMod D) = q)
    (hH :
      ∀ K : Subgroup (ZMod D)ˣ,
        K < H → B ≤ (@Finset.filter ℕ (fun q ↦ g q ∈ H ∧ g q ∉ K) (Classical.decPred _) Q).card)
    {l : ℕ} (hl : 0 < l) (hexp : ∀ h : H, h ^ l = 1) {A Φ M L W β : ℝ} (hA : 0 < A) (hΦ : 1 < Φ)
    (hM : 0 < M) (hB : 2 * (l : ℝ) ^ 2 * Real.log M ≤ B) (hL : 0 < L)
    (hw : ∀ p ∈ Q, L ≤ Real.log p ∧ Real.log p ≤ W) (hW : W ≤ (5 / 4) * L) (hr : 1 / (2 * A) ≤ L)
    (hβ₀ : 0 ≤ β) (hβ : β ≤ Real.sqrt Q.card * W / 36) (hN : 18 * (l : ℝ) ^ 2 ≤ Q.card)
    (hlogΦ : Real.log Φ ≤ Real.log 2 * Q.card / 4)
    (hcert :
      ∀ U : Finset ℕ, U ⊆ Q → 2 ≤ U.card → (∏ q ∈ U, (q : ZMod D)) = 1 → ShortProductCert D k C U) :
    let R := @Finset.filter ℕ (fun q ↦ g q ∈ H) (Classical.decPred _) Q
    let x := 2 / (Real.sqrt R.card * W)
    let t := 2 / ((l : ℝ) * W)
    let b := (16 * A ^ 2 * Real.log Φ)⁻¹
    let E := 8 * A / Real.sqrt Φ + 4 * A / Φ
    ((Q \ R).card : ℝ) ≤ Real.sqrt Q.card / 6 →
      t ≤ 4 * A * Real.log Φ →
        (∀ u ∈ Set.Icc (-(4 * A * Real.log Φ)) (4 * A * Real.log Φ) \ Set.Icc (-t) t,
            let ε := 8 * Real.sqrt (Real.log Φ / Q.card)
            let bad (q : ℕ) := ∃ j : ℤ, |u * Real.log q - (j : ℝ) * (2 * Real.pi / l)| < ε
            let : DecidablePred bad := Classical.decPred _
            2 * (Q.filter bad).card ≤ Q.card) →
          b * x ^ 2 ≤ 1 / 100 →
          E + (Nat.card H : ℝ) * (2 * t / M + E) ≤ x / 100 →
          Real.sqrt (Real.pi / b) * Nat.card H ≤ x * Φ / 25 →
          (m : ℝ) ≤ Real.exp (Real.log 2 * Q.card / 4) →
          ∃ F : Finset (Finset ℕ),
            m ≤ F.card ∧
              (∀ U ∈ F, ShortProductCert D k C U) ∧
              ∀ U ∈ F,
                |Real.log (↑(∏ p ∈ U, p : ℕ) : ℝ) - (∑ p ∈ Q, Real.log p) / 2 - β| ≤
                  1 / (2 * A) := by
  intro R x t b E hloss htT hhalf hbsmall herror hden hm
  have hl₂ : (1 : ℝ) ≤ (l : ℝ) ^ 2 := one_le_pow₀ (Nat.one_le_cast.mpr hl)
  have hQ' : (1 : ℝ) ≤ Q.card := by linarith only [hN, hl₂]
  have hQ : 0 < Q.card := Nat.one_le_cast.mp hQ'
  have hRQ : R ⊆ Q := @Finset.filter_subset ℕ (fun q ↦ g q ∈ H) (Classical.decPred _) Q
  have hkeep := (larsen_retained_count Q R hRQ hQ hloss).2.1
  have hΦ₀ : 0 < Φ := zero_lt_one.trans hΦ
  have hb : 0 < b :=
    inv_pos.mpr (mul_pos (mul_pos (by norm_num only) (sq_pos_of_pos hA)) (Real.log_pos hΦ))
  have hH₀ : (0 : ℝ) < Nat.card H := Nat.cast_pos.mpr Nat.card_pos
  let : DecidableEq H := Classical.decEq _
  let S := R.powerset.filter (fun U ↦ ∏ q ∈ U, z q = 1)
  have hScard : (S.card : ℝ) ≤ (2 : ℝ) ^ R.card := by
    have hS : S.card ≤ R.powerset.card := Finset.card_filter_le _ _
    rw [Finset.card_powerset] at hS
    exact_mod_cast hS
  apply
    larsen_scaled_short_certs Q g B H z hz hg hH hl hexp hA hΦ hM hB hL hw hW hr hβ₀ hβ hN hcert
      hloss htT hhalf hbsmall
  exact
    (hm.trans (larsen_exponential_retained_count hΦ₀ hkeep hlogΦ)).trans
      (larsen_gaussian_error_count hΦ₀ hb hH₀ hScard herror hden)

/-- Cancelling an upper bound for a group order in a nonnegative quotient
bounds the contribution of a subgroup of that order. -/
private theorem larsen_div_by_group {u G d c : ℝ} (hu : u ≤ G) (hG : 0 < G) (hd : 0 < d)
    (hc : 0 ≤ c) : u * (c / (G * d)) ≤ c / d := by
  refine (mul_le_mul_of_nonneg_right hu (div_nonneg hc (mul_pos hG hd).le)).trans_eq ?_
  rw [← mul_div_assoc, mul_div_mul_left _ _ hG.ne']

/-- With `Φ = (A * G * N * W)^2` and `M = N * G`, the combined
Gaussian and character error is at most one hundredth of the principal
scale once `N ≥ 1960000`. The retained count `n` is at most `N` and the
subgroup order `H` is at most `G`. -/
private theorem larsen_gaussian_error_of_scale {N n G H A W : ℝ} {l : ℕ} (hl : 0 < l)
    (hN : 1960000 ≤ N) (hn : 0 < n) (hnN : n ≤ N) (hG : 1 ≤ G) (hH : H ≤ G) (hA : 0 < A)
    (hW : 0 < W) (hAW : 1 ≤ A * W) :
    let P := A * (G * (N * W))
    let Φ := P ^ 2
    let E := 8 * A / Real.sqrt Φ + 4 * A / Φ
    let t := 2 / ((l : ℝ) * W)
    let M := N * G
    let x := 2 / (Real.sqrt n * W)
    E + H * (2 * t / M + E) ≤ x / 100 := by
  intro P Φ E t M x
  have hN₁ : 1 ≤ N := (by norm_num only : (1 : ℝ) ≤ 1960000).trans hN
  have hN₀ : 0 < N := zero_lt_one.trans_le hN₁
  have hG₀ : 0 < G := zero_lt_one.trans_le hG
  have hNW : 0 < N * W := mul_pos hN₀ hW
  have hM : 0 < M := mul_pos hN₀ hG₀
  have hP : 1 ≤ P := by
    change 1 ≤ A * (G * (N * W))
    rw [show A * (G * (N * W)) = (A * W) * (N * G) by ring]
    exact one_le_mul_of_one_le_of_one_le hAW (one_le_mul_of_one_le_of_one_le hN₁ hG)
  have hP₀ : 0 < P := zero_lt_one.trans_le hP
  have hP₂ : P ≤ P ^ 2 := by
    rw [pow_two]
    exact le_mul_of_one_le_left hP₀.le hP
  have hE : E ≤ 12 / (G * (N * W)) := by
    dsimp only [E, Φ]
    rw [Real.sqrt_sq_eq_abs, abs_of_nonneg hP₀.le]
    calc
      _ ≤ 8 * A / P + 4 * A / P :=
        add_le_add le_rfl (div_le_div_of_nonneg_left (mul_nonneg (by norm_num only) hA.le) hP₀ hP₂)
      _ = 12 * A / P := by
        rw [← add_div]; ring
      _ = _ := by
        dsimp only [P]; rw [mul_comm 12 A, mul_div_mul_left _ _ hA.ne']
  have hEtot : E + H * E ≤ 24 / (N * W) := by
    have he : E ≤ 12 / (N * W) :=
      hE.trans
        (by
          simpa only [one_mul] using (larsen_div_by_group (c := 12) hG hG₀ hNW (by norm_num only)))
    have hHE : H * E ≤ 12 / (N * W) := by
      have hE₀ : 0 ≤ E :=
        add_nonneg (div_nonneg (mul_nonneg (by norm_num only) hA.le) (Real.sqrt_nonneg Φ))
          (div_nonneg (mul_nonneg (by norm_num only) hA.le) (sq_nonneg P))
      exact
        ((mul_le_mul_of_nonneg_right hH hE₀).trans (mul_le_mul_of_nonneg_left hE hG₀.le)).trans
          (larsen_div_by_group le_rfl hG₀ hNW (by norm_num only))
    rw [show (24 : ℝ) = 12 + 12 by norm_num only, add_div]
    exact add_le_add he hHE
  have ht₀ : 0 ≤ t := div_nonneg zero_le_two (mul_nonneg (Nat.cast_nonneg l) hW.le)
  have ht : t ≤ 2 / W :=
    div_le_div_of_nonneg_left zero_le_two hW (le_mul_of_one_le_left hW.le (Nat.one_le_cast.mpr hl))
  have htM : 2 * t / M ≤ 4 / (G * (N * W)) := by
    refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ht zero_le_two) hM.le).trans_eq ?_
    rw [← mul_div_assoc (2 : ℝ) 2 W, div_div]
    norm_num only [show (2 : ℝ) * 2 = 4 by norm_num only]
    congr 1
    dsimp only [M]
    ring
  have hHt : H * (2 * t / M) ≤ 4 / (N * W) :=
    ((mul_le_mul_of_nonneg_right hH (div_nonneg (mul_nonneg zero_le_two ht₀) hM.le)).trans
          (mul_le_mul_of_nonneg_left htM hG₀.le)).trans
      (larsen_div_by_group le_rfl hG₀ hNW (by norm_num only))
  have htotal : E + H * (2 * t / M + E) ≤ 28 / (N * W) := by
    rw [mul_add, add_left_comm E, add_comm (H * (2 * t / M)),
      show (28 : ℝ) = 24 + 4 by norm_num only, add_div]
    exact add_le_add hEtot hHt
  refine htotal.trans ?_
  dsimp only [x]
  rw [div_div]
  apply (div_le_div_iff₀ hNW (mul_pos (mul_pos (Real.sqrt_pos.mpr hn) hW) (by norm_num only))).mpr
  have hroot : 1400 ≤ Real.sqrt N :=
    (Real.le_sqrt (by norm_num only) hN₀.le).mpr
      (by
        norm_num only [pow_two]; exact hN)
  have hmul := mul_le_mul_of_nonneg_right hroot (Real.sqrt_nonneg N)
  rw [← pow_two, Real.sq_sqrt hN₀.le] at hmul
  have hfin :=
    mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hnN) (by norm_num only : (0 : ℝ) ≤ 1400)).trans
        hmul)
      hW.le
  nlinarith only [hfin]

/-- The explicit square scale controls the Gaussian denominator when the
logarithm of `Φ` is at most the original endpoint count. -/
private theorem larsen_gaussian_den_of_scale {N n G H A W : ℝ} (hN : 100 ≤ N) (hn : 0 < n)
    (hnN : n ≤ N) (hG : 1 ≤ G) (hH₀ : 0 ≤ H) (hH : H ≤ G) (hA : 0 < A) (hW : 0 < W)
    (hAW : 1 ≤ A * W) :
    let P := A * (G * (N * W))
    let Φ := P ^ 2
    let b := (16 * A ^ 2 * Real.log Φ)⁻¹
    let x := 2 / (Real.sqrt n * W)
    0 ≤ Real.log Φ → Real.log Φ ≤ N → Real.sqrt (Real.pi / b) * H ≤ x * Φ / 25 := by
  intro P Φ b x hlog₀ hlog
  have hN₀ : 0 < N := (by norm_num only : (0 : ℝ) < 100).trans_le hN
  have hG₀ : 0 < G := zero_lt_one.trans_le hG
  have hP₀ : 0 < P := mul_pos hA (mul_pos hG₀ (mul_pos hN₀ hW))
  have hNP : N ≤ P := by
    change N ≤ A * (G * (N * W))
    rw [show A * (G * (N * W)) = (A * W) * (N * G) by ring]
    exact
      (le_mul_of_one_le_right hN₀.le hG).trans
        (le_mul_of_one_le_left (mul_nonneg hN₀.le hG₀.le) hAW)
  have hπ : Real.pi ≤ 4 := Real.pi_lt_four.le
  have hπlog : Real.pi * Real.log Φ ≤ 4 * N := mul_le_mul hπ hlog hlog₀ (by norm_num only)
  have hroot : Real.sqrt (Real.pi * Real.log Φ) ≤ 2 * Real.sqrt N := by
    apply (Real.sqrt_le_iff).mpr
    refine ⟨mul_nonneg zero_le_two (Real.sqrt_nonneg N), ?_⟩
    rw [mul_pow, Real.sq_sqrt hN₀.le]
    nlinarith only [hπlog]
  have hd : Real.sqrt (Real.pi / b) = 4 * A * Real.sqrt (Real.pi * Real.log Φ) := by
    dsimp only [b]
    rw [div_eq_mul_inv, inv_inv,
      show Real.pi * (16 * A ^ 2 * Real.log Φ) = (4 * A) ^ 2 * (Real.pi * Real.log Φ) by ring,
      Real.sqrt_mul (sq_nonneg (4 * A)), Real.sqrt_sq_eq_abs,
      abs_of_nonneg (mul_nonneg (by norm_num only) hA.le)]
  have hmain : 8 * A * Real.sqrt N * G ≤ (2 / (Real.sqrt N * W)) * Φ / 25 := by
    rw [div_mul_eq_mul_div, div_div]
    apply (le_div_iff₀ (mul_pos (mul_pos (Real.sqrt_pos.mpr hN₀) hW) (by norm_num only))).mpr
    calc
      _ = (200 * A * G * W) * (Real.sqrt N) ^ 2 := by ring
      _ = 200 * P := by
        rw [Real.sq_sqrt hN₀.le]; dsimp only [P]; ring
      _ ≤ 2 * Φ := by
        dsimp only [Φ]
        nlinarith only [mul_le_mul_of_nonneg_right (hN.trans hNP) hP₀.le]
  have hx : 2 / (Real.sqrt N * W) ≤ x :=
    div_le_div_of_nonneg_left zero_le_two (mul_pos (Real.sqrt_pos.mpr hn) hW)
      (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hnN) hW.le)
  calc
    _ ≤ (4 * A * (2 * Real.sqrt N)) * G := by
      rw [hd]
      exact
        mul_le_mul (mul_le_mul_of_nonneg_left hroot (mul_nonneg (by norm_num only) hA.le)) hH hH₀
          (mul_nonneg (mul_nonneg (by norm_num only) hA.le)
            (mul_nonneg zero_le_two (Real.sqrt_nonneg N)))
    _ = 8 * A * Real.sqrt N * G := by ring
    _ ≤ (2 / (Real.sqrt N * W)) * Φ / 25 := hmain
    _ ≤ _ :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hx (sq_nonneg P)) (by norm_num only)

/-- The outer frequency and principal scale satisfy their bounds as soon
as the retained count, `A * W`, and `log Φ` are large enough. -/
private theorem larsen_gaussian_scale_limits {n A W Φ : ℝ} {l : ℕ} (hl : 0 < l) (hn : 25 ≤ n)
    (hA : 0 < A) (hW : 0 < W) (hAW : 1 ≤ A * W) (hlog : 1 ≤ Real.log Φ) :
    let t := 2 / ((l : ℝ) * W)
    let x := 2 / (Real.sqrt n * W)
    let b := (16 * A ^ 2 * Real.log Φ)⁻¹
    t ≤ 4 * A * Real.log Φ ∧ b * x ^ 2 ≤ 1 / 100 := by
  intro t x b
  have hn₀ : 0 < n := (by norm_num only : (0 : ℝ) < 25).trans_le hn
  have hlog₀ : 0 < Real.log Φ := zero_lt_one.trans_le hlog
  have ht : t ≤ 2 / W :=
    div_le_div_of_nonneg_left zero_le_two hW (le_mul_of_one_le_left hW.le (Nat.one_le_cast.mpr hl))
  refine ⟨ht.trans ((div_le_iff₀ hW).mpr ?_), ?_⟩
  · have h := one_le_mul_of_one_le_of_one_le hAW hlog
    nlinarith only [h]
  · dsimp only [b, x]
    rw [div_pow, mul_pow, Real.sq_sqrt hn₀.le, inv_mul_eq_div, div_div]
    have hden : 0 < (n * W ^ 2) * (16 * A ^ 2 * Real.log Φ) :=
      mul_pos (mul_pos hn₀ (sq_pos_of_pos hW))
        (mul_pos (mul_pos (by norm_num only) (sq_pos_of_pos hA)) hlog₀)
    apply (div_le_iff₀ hden).mpr
    have hAW₂ : (1 : ℝ) ≤ (A * W) ^ 2 := one_le_pow₀ hAW
    have hprod : 25 ≤ n * (A * W) ^ 2 * Real.log Φ :=
      (hn.trans (le_mul_of_one_le_right hn₀.le hAW₂)).trans
        (le_mul_of_one_le_right (mul_nonneg hn₀.le (sq_nonneg _)) hlog)
    nlinarith only [hprod]

/-- The explicit normalization `Φ = (A * G * N * W)^2`, `M = N * G` supplies
the Gaussian cutoff, small-scale bound, total error, and denominator bound.
The log bounds on `Φ` and the retained count are the remaining size inputs. -/
theorem larsen_gaussian_bounds_of_size {N n G H A W : ℝ} {l : ℕ} (hl : 0 < l) (hN : 1960000 ≤ N)
    (hn : 25 ≤ n) (hnN : n ≤ N) (hG : 1 ≤ G) (hH₀ : 0 ≤ H) (hH : H ≤ G) (hA : 0 < A) (hW : 0 < W)
    (hAW : 1 ≤ A * W) :
    let P := A * (G * (N * W))
    let Φ := P ^ 2
    let b := (16 * A ^ 2 * Real.log Φ)⁻¹
    let x := 2 / (Real.sqrt n * W)
    let t := 2 / ((l : ℝ) * W)
    let E := 8 * A / Real.sqrt Φ + 4 * A / Φ
    let M := N * G
    1 ≤ Real.log Φ →
      Real.log Φ ≤ N →
      1 < Φ ∧
        t ≤ 4 * A * Real.log Φ ∧
        b * x ^ 2 ≤ 1 / 100 ∧
        E + H * (2 * t / M + E) ≤ x / 100 ∧ Real.sqrt (Real.pi / b) * H ≤ x * Φ / 25 := by
  intro P Φ b x t E M hlog hlogN
  have hn₀ := (by norm_num only : (0 : ℝ) < 25).trans_le hn
  have hΦ := (Real.log_pos_iff (sq_nonneg P)).mp (zero_lt_one.trans_le hlog)
  obtain ⟨ht, hb⟩ := larsen_gaussian_scale_limits hl hn hA hW hAW hlog
  exact
    ⟨hΦ, ht, hb, larsen_gaussian_error_of_scale hl hN hn₀ hnN hG hH hA hW hAW,
      larsen_gaussian_den_of_scale ((by norm_num only : (100 : ℝ) ≤ 1960000).trans hN) hn₀ hnN hG
        hH₀ hH hA hW hAW (zero_le_one.trans hlog) hlogN⟩

/-- The unit group of an auxiliary modulus greater than two has order
between two and the modulus. Its Carmichael exponent is positive and
annihilates every subgroup, supplying the finite Fourier inputs. -/
theorem larsen_unit_group_data {D : ℕ} (hD : 2 < D) :
    let l := ArithmeticFunction.carmichael D
    let G := Nat.card (ZMod D)ˣ
    0 < l ∧ 2 ≤ G ∧ G ≤ D ∧ ∀ H : Subgroup (ZMod D)ˣ, ∀ a : H, a ^ l = 1 := by
  intro l G
  have hD₀ : 0 < D := zero_lt_two.trans hD
  let : NeZero D := ⟨hD₀.ne'⟩
  let : Fintype (ZMod D)ˣ := Fintype.ofFinite _
  have hG : G = D.totient :=
    (Fintype.card_eq_nat_card (α := (ZMod D)ˣ)).symm.trans (ZMod.card_units_eq_totient D)
  have hφ := Nat.totient_pos.mpr hD₀
  have h₂ := Nat.le_of_dvd hφ (even_iff_two_dvd.mp (Nat.totient_even hD))
  have hl : 0 < l := Nat.pos_of_dvd_of_pos (ArithmeticFunction.carmichael_dvd_totient D) hφ
  refine ⟨hl, hG ▸ h₂, hG ▸ Nat.totient_le D, fun H a ↦ ?_⟩
  apply Subtype.ext
  exact ArithmeticFunction.pow_carmichael (a : (ZMod D)ˣ)

/-- The binary logarithm of a group order is at most twice its natural
logarithm. This bounds the number of pruning steps charged to the order. -/
private theorem larsen_binary_log_le {m : ℕ} (hm : 0 < m) : (Nat.log 2 m : ℝ) ≤ 2 * Real.log m := by
  have hp : (2 : ℝ) ^ Nat.log 2 m ≤ (m : ℝ) := by exact_mod_cast Nat.pow_log_le_self 2 hm.ne'
  have hl := Real.log_le_log (pow_pos (by norm_num only : (0 : ℝ) < 2) _) hp
  rw [Real.log_pow] at hl
  have h₂ : (1 / 2 : ℝ) ≤ Real.log 2 :=
    (by norm_num only : (1 / 2 : ℝ) ≤ 0.6931471803).trans Real.log_two_gt_d9.le
  have h := mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg (Nat.log 2 m))
  linarith only [h, hl]

/-- Rounding the low-frequency threshold up to an integer costs at most
`24 * (l * log m)^2 * log N` discarded endpoints in the subgroup budget. -/
theorem larsen_pruning_cost {N m l : ℕ} (hN : 2 ≤ N) (hm : 2 ≤ m) (hl : 0 < l) :
    let B := ⌈2 * (l : ℝ) ^ 2 * Real.log ((N : ℝ) * m)⌉₊
    ((B * Nat.log 2 m : ℕ) : ℝ) ≤ 24 * ((l : ℝ) * Real.log m) ^ 2 * Real.log N := by
  intro B
  have hN₂ : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hm₂ : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hN₀ : (0 : ℝ) < N := (by norm_num only : (0 : ℝ) < 2).trans_le hN₂
  have hm₀ : (0 : ℝ) < m := (by norm_num only : (0 : ℝ) < 2).trans_le hm₂
  have hl₁ : (1 : ℝ) ≤ l := Nat.one_le_cast.mpr hl
  have h₂ : (1 / 2 : ℝ) ≤ Real.log 2 :=
    (by norm_num only : (1 / 2 : ℝ) ≤ 0.6931471803).trans Real.log_two_gt_d9.le
  have hn := h₂.trans (Real.log_le_log (by norm_num only) hN₂)
  have hk := h₂.trans (Real.log_le_log (by norm_num only) hm₂)
  have hn₀ : 0 ≤ Real.log (N : ℝ) := by linarith only [hn]
  have hk₀ : 0 ≤ Real.log (m : ℝ) := by linarith only [hk]
  have hp : Real.log N + Real.log m ≤ 4 * Real.log N * Real.log m := by
    nlinarith only [mul_le_mul_of_nonneg_left hn hk₀, mul_le_mul_of_nonneg_left hk hn₀]
  have hnm : (1 / 4 : ℝ) ≤ Real.log N * Real.log m := by
    nlinarith only [mul_le_mul hn hk (by norm_num only : (0 : ℝ) ≤ 1 / 2) hn₀]
  have hl₂ : (1 : ℝ) ≤ (l : ℝ) ^ 2 := by
    simpa only [one_pow] using pow_le_pow_left₀ zero_le_one hl₁ 2
  have hlog : 0 ≤ Real.log ((N : ℝ) * m) := by
    rw [Real.log_mul hN₀.ne' hm₀.ne']
    exact add_nonneg hn₀ hk₀
  have hround := Nat.ceil_lt_add_one (mul_nonneg (mul_nonneg zero_le_two (sq_nonneg (l : ℝ))) hlog)
  change (B : ℝ) < _ at hround
  rw [Real.log_mul hN₀.ne' hm₀.ne'] at hround
  have hB : (B : ℝ) ≤ 12 * (l : ℝ) ^ 2 * (Real.log N * Real.log m) := by
    nlinarith only [hround, mul_le_mul_of_nonneg_left hp (sq_nonneg (l : ℝ)),
      mul_le_mul hnm hl₂ zero_le_one (mul_nonneg hn₀ hk₀)]
  rw [Nat.cast_mul]
  calc
    _ ≤ (12 * (l : ℝ) ^ 2 * (Real.log N * Real.log m)) * (2 * Real.log m) :=
      mul_le_mul hB (larsen_binary_log_le ((by exact_mod_cast hm₀))) (Nat.cast_nonneg _)
        (mul_nonneg (mul_nonneg (by norm_num only) (sq_nonneg _)) (mul_nonneg hn₀ hk₀))
    _ = _ := by ring

/-- For large initial count, the pruning cost is bounded by one sixth
of its square root, uniformly when the fifth power of the exponent
times the logarithm of the group order is bounded by the count. -/
theorem larsen_pruning_loss_eventually :
    ∀ᶠ N : ℝ in Filter.atTop,
      ∀ z : ℝ, 0 ≤ z → z ^ 5 ≤ N → 24 * z ^ 2 * Real.log N ≤ Real.sqrt N / 6 := by
  have hlog :=
    (isLittleO_log_rpow_atTop (by norm_num only : (0 : ℝ) < 1 / 10)).bound
      (by norm_num only : (0 : ℝ) < 1 / 144)
  filter_upwards [Filter.eventually_ge_atTop (1 : ℝ), hlog] with N hN hsmall
  intro z hz hzN
  have hN₀ : 0 ≤ N := zero_le_one.trans hN
  have hpow := Real.rpow_le_rpow (pow_nonneg hz 5) hzN (by norm_num only : (0 : ℝ) ≤ 2 / 5)
  rw [← Real.rpow_natCast_mul hz] at hpow
  norm_num only at hpow
  rw [Real.rpow_two] at hpow
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg hN),
    abs_of_nonneg (Real.rpow_nonneg hN₀ _)] at hsmall
  calc
    _ ≤ 24 * (N ^ (2 / 5 : ℝ)) * ((1 / 144) * N ^ (1 / 10 : ℝ)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hpow (by norm_num only)) hsmall (Real.log_nonneg hN)
        (mul_nonneg (by norm_num only) (Real.rpow_nonneg hN₀ _))
    _ = _ := by
      rw [Real.sqrt_eq_rpow, show (1 / 2 : ℝ) = 2 / 5 + 1 / 10 by norm_num only,
        Real.rpow_add (zero_lt_one.trans_le hN)]
      ring

/-- For sufficiently many endpoints, choose the subgroup at the rounded
low-frequency threshold and lose at most one sixth of the square root
of the original endpoint count. -/
theorem larsen_subgroup_prune_large :
    ∃ N₀ : ℝ,
      ∀ {G ι : Type} [Group G] [Finite G] (Q : Finset ι) (g : ι → G) (l : ℕ),
        N₀ ≤ (Q.card : ℝ) →
          2 ≤ Q.card →
            2 ≤ Nat.card G →
              0 < l →
                ((l : ℝ) * Real.log (Nat.card G)) ^ 5 ≤ Q.card →
                  let B := ⌈2 * (l : ℝ) ^ 2 * Real.log ((Q.card : ℝ) * Nat.card G)⌉₊
                  letI : DecidableEq ι := Classical.decEq _
                  ∃ H : Subgroup G,
                    let R := @Finset.filter ι (fun q ↦ g q ∈ H) (Classical.decPred _) Q
                    ((Q \ R).card : ℝ) ≤ Real.sqrt Q.card / 6 ∧
                      ∀ K : Subgroup G,
                        K < H →
                          B ≤
                            (@Finset.filter ι (fun q ↦ g q ∈ H ∧ g q ∉ K) (Classical.decPred _)
                                Q).card := by
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp larsen_pruning_loss_eventually
  refine ⟨N₀, ?_⟩
  intro G ι _ _ Q g l hN hQ hm hl hz B
  obtain ⟨H, hH, hprop⟩ := larsen_subgroup_prune Q g B
  refine ⟨H, ?_, hprop⟩
  exact
    (Nat.cast_le.mpr hH).trans
      ((larsen_pruning_cost hQ hm hl).trans
        (hN₀ _ hN _
          (mul_nonneg (Nat.cast_nonneg l)
            (Real.log_nonneg (Nat.one_le_cast.mpr (one_le_two.trans hm))))
          hz))

/-- Choose the pruning subgroup and evaluate the Gaussian bounds on the
same prime endpoints. The unit group supplies its exponent. Given the
stated size and middle-band conditions, the interval count gives the
requested number of arithmetic certificates. -/
theorem larsen_unit_short_certs :
    ∃ N₀ : ℝ,
      ∀ {D k C m : ℕ} (Q : Finset ℕ) (g : ℕ → (ZMod D)ˣ) {A L W β : ℝ},
        2 < D →
          N₀ ≤ (Q.card : ℝ) →
            1960000 ≤ (Q.card : ℝ) →
              (∀ q ∈ Q, ((g q : (ZMod D)ˣ) : ZMod D) = q) →
                0 < A →
                  0 < L →
                    (∀ q ∈ Q, L ≤ Real.log q ∧ Real.log q ≤ W) →
                      W ≤ (5 / 4) * L →
                        1 / (2 * A) ≤ L →
                          1 ≤ A * W →
                            0 ≤ β →
                              β ≤ W + 2 * (1 / (2 * A)) →
                                (∀ V : Finset ℕ,
                                    V ⊆ Q →
                                      2 ≤ V.card →
                                      (∏ q ∈ V, (q : ZMod D)) = 1 → ShortProductCert D k C V) →
                                  let l := ArithmeticFunction.carmichael D
                                  let G := Nat.card (ZMod D)ˣ
                                  let Φ := (A * ((G : ℝ) * ((Q.card : ℝ) * W))) ^ 2
                                  let t := 2 / ((l : ℝ) * W)
                                  ((l : ℝ) * Real.log G) ^ 5 ≤ (Q.card : ℝ) →
                                    1 ≤ Real.log Φ →
                                      Real.log Φ ≤ Real.log 2 * Q.card / 4 →
                                        64 * (l : ℝ) ^ 2 * Real.log Φ ≤ Q.card →
                                          (∀
                                              u ∈
                                                Set.Icc (-(4 * A * Real.log Φ))
                                                    (4 * A * Real.log Φ) \
                                                  Set.Icc (-t) t,
                                              let ε := 8 * Real.sqrt (Real.log Φ / Q.card)
                                              let bad (q : ℕ) :=
                                                ∃ j : ℤ,
                                                  |u * Real.log q - (j : ℝ) * (2 * Real.pi / l)| < ε
                                              let : DecidablePred bad := Classical.decPred _
                                              2 * (Q.filter bad).card ≤ Q.card) →
                                            (m : ℝ) ≤ Real.exp (Real.log 2 * Q.card / 4) →
                                            ∃ F : Finset (Finset ℕ),
                                              m ≤ F.card ∧
                                                (∀ V ∈ F, ShortProductCert D k C V) ∧
                                                ∀ V ∈ F,
                                                  |Real.log (↑(∏ p ∈ V, p : ℕ) : ℝ) -
                                                        (∑ p ∈ Q, Real.log p) / 2 -
                                                        β| ≤
                                                    1 / (2 * A) := by
  obtain ⟨N₀, hprune⟩ := larsen_subgroup_prune_large
  refine ⟨N₀, ?_⟩
  intro D k C m Q g A L W β hD hQ₀ hN hg hA hL hw hW hr hAW hβ₀ hβ hcert l G Φ t hpow hlog₁ hlogΦ
    hband hhalf hm
  obtain ⟨hl, hG₂, _, hexp⟩ := larsen_unit_group_data hD
  have hQ₂ : 2 ≤ Q.card := Nat.ofNat_le_cast.mp ((by norm_num only : (2 : ℝ) ≤ 1960000).trans hN)
  have hQ : 0 < Q.card := zero_lt_two.trans_le hQ₂
  obtain ⟨p, hp⟩ := Finset.card_pos.mp hQ
  have hLW : L ≤ W := (hw p hp).1.trans (hw p hp).2
  have hW₀ : 0 < W := hL.trans_le hLW
  let M := (Q.card : ℝ) * G
  let B := ⌈2 * (l : ℝ) ^ 2 * Real.log M⌉₊
  obtain ⟨H, hloss, hH⟩ := hprune Q g l hQ₀ hQ₂ hG₂ hl hpow
  let R := @Finset.filter ℕ (fun q ↦ g q ∈ H) (Classical.decPred _) Q
  have hRQ : R ⊆ Q := @Finset.filter_subset ℕ (fun q ↦ g q ∈ H) (Classical.decPred _) Q
  have hdec : Classical.decEq ℕ = (inferInstance : DecidableEq ℕ) := Subsingleton.elim _ _
  have hdiff : @SDiff.sdiff (Finset ℕ) (@Finset.instSDiff ℕ (Classical.decEq ℕ)) Q R = Q \ R :=
    congrArg (fun dec ↦ @SDiff.sdiff (Finset ℕ) (@Finset.instSDiff ℕ dec) Q R) hdec
  have hloss' : ((Q \ R).card : ℝ) ≤ Real.sqrt Q.card / 6 := by
    rw [← hdiff]
    exact hloss
  have hkeep := (larsen_retained_count Q R hRQ hQ hloss').2.1
  have hret : (25 : ℝ) ≤ R.card := by linarith only [hN, hkeep]
  have hRle : (R.card : ℝ) ≤ Q.card := Nat.cast_le.mpr (Finset.card_le_card hRQ)
  have hG₁ : (1 : ℝ) ≤ G := Nat.one_le_cast.mpr (one_le_two.trans hG₂)
  have hHle : (Nat.card H : ℝ) ≤ G :=
    Nat.cast_le.mpr (Nat.card_le_card_of_injective Subtype.val Subtype.val_injective)
  have hlogN : Real.log Φ ≤ (Q.card : ℝ) := by
    have h₂ := Real.log_le_sub_one_of_pos (by norm_num only : (0 : ℝ) < 2)
    have h := mul_le_mul_of_nonneg_right h₂ (Nat.cast_nonneg Q.card : (0 : ℝ) ≤ Q.card)
    linarith only [hlogΦ, h, Nat.cast_nonneg (α := ℝ) Q.card]
  obtain ⟨hΦ, htT, hb, herror, hden⟩ :=
    larsen_gaussian_bounds_of_size hl hN hret hRle hG₁ (Nat.cast_nonneg _) hHle hA hW₀ hAW hlog₁
      hlogN
  have hN₁ : 18 * (l : ℝ) ^ 2 ≤ (Q.card : ℝ) := by
    have h :=
      mul_le_mul_of_nonneg_left hlog₁
        (mul_nonneg (by norm_num only : (0 : ℝ) ≤ 64) (sq_nonneg (l : ℝ)))
    nlinarith only [hband, h, sq_nonneg (l : ℝ)]
  have hroot : 108 ≤ Real.sqrt Q.card :=
    (Real.le_sqrt (by norm_num only) (Nat.cast_nonneg _)).mpr
      (by
        norm_num only [pow_two]; linarith only [hN])
  have hβ' : β ≤ Real.sqrt Q.card * W / 36 := by
    have h := mul_le_mul_of_nonneg_right hroot hW₀.le
    linarith only [hβ, hr, hLW, h]
  let : DecidablePred (fun q ↦ g q ∈ H) := Classical.decPred _
  let z (q : ℕ) : H := if h : g q ∈ H then ⟨g q, h⟩ else 1
  have hz (q : ℕ) (hq : g q ∈ H) : (z q : (ZMod D)ˣ) = g q := by
    dsimp only [z]
    rw [dite_eq_left hq]
  exact
    larsen_exponential_short_certs Q g B H z hz hg hH hl (hexp H) hA hΦ
      (mul_pos (Nat.cast_pos.mpr hQ) (zero_lt_one.trans_le hG₁)) (Nat.le_ceil _) hL hw hW hr hβ₀ hβ'
      hN₁ hlogΦ hcert hloss' htT hhalf hb herror hden hm

/-- Transport the uniform sieve half-count to the ordered endpoints of one prefix. -/
private theorem larsen_prefix_uniform_band {D R c t n l : ℕ} (hl : 0 < l) (hn : 0 < n)
    (d : ℕ × Bool → ℕ) {L W Ω Φ : ℝ} (hL : 0 < L) (hW : 0 < W) (hWL : W ≤ 2 * L)
    (hclean :
      ∀ i < n,
        ¬LarsenFormResonant D R c (d (i, false)) (d (i, true)) (Ω / (2 * Real.pi / l))
            (8 * Real.sqrt (Real.log Φ / (2 * n : ℕ)) / (2 * Real.pi / l)) t) :
    let J := Finset.range n ×ˢ (Finset.univ : Finset Bool)
    let q := fun i : ℕ × Bool ↦ AnalyticNumberTheory.AGP.larsenForm D R c (d i) t
    let Q := J.image q
    (↑J : Set (ℕ × Bool)).InjOn q →
      (∀ p ∈ Q, L ≤ Real.log p) →
        64 * (l : ℝ) ^ 2 * Real.log Φ ≤ Q.card →
          let low := 2 / ((l : ℝ) * W)
          ∀ u ∈ Set.Icc (-Ω) Ω \ Set.Icc (-low) low,
            let ε := 8 * Real.sqrt (Real.log Φ / Q.card)
            let bad (p : ℕ) := ∃ j : ℤ, |u * Real.log p - (j : ℝ) * (2 * Real.pi / l)| < ε
            let : DecidablePred bad := Classical.decPred _
            2 * (Q.filter bad).card ≤ Q.card := by
  have hn' : (Finset.range n).Nonempty := ⟨0, Finset.mem_range.mpr hn⟩
  have he :
    (fun ib : ℕ × Bool ↦
        AnalyticNumberTheory.AGP.larsenForm D R c (if ib.2 then d (ib.1, true) else d (ib.1, false))
          t) =
      (fun ib : ℕ × Bool ↦ AnalyticNumberTheory.AGP.larsenForm D R c (d ib) t) := by
    funext ib
    obtain ⟨i, b⟩ := ib
    cases b <;> rfl
  have H :=
    larsen_sieve_uniform_band (Finset.range n) D R (fun _ ↦ c) (fun i ↦ d (i, false))
      (fun i ↦ d (i, true)) (fun _ ↦ t) hl hL hW hWL hn'
      (fun i hi ↦ by simpa only [Finset.card_range] using hclean i (Finset.mem_range.mp hi))
  exact he ▸ H

/-- If each rounded prefix meets the Gaussian size and separation bounds, choose one
prefix and produce the required number of certified products inside the open target interval.
Every prefix uses the same upper log bound and the same relative window width. -/
theorem larsen_window_count_of_pairs :
    ∃ N₀ : ℝ,
      ∀ {s α y X A : ℝ} {D R k B c t : ℕ} (d : ℕ × Bool → ℕ) (g : ℕ → (ZMod D)ˣ),
        2 < D →
          1 ≤ A →
            1 ≤ Real.log (larsenSieveLength s y) →
              let T := Real.exp (α * (y / Real.log y))
              60 ≤ T →
                N₀ ≤ T / 2 →
                  X ∈ Set.Icc (larsenWindowLower s α y) (larsenWindowUpper s α y) →
                    let L := Real.log (larsenSieveLength s y)
                    let W := (5 / 4) * L
                    let hi := ⌊T⌋₊
                    let J := Finset.range hi ×ˢ (Finset.univ : Finset Bool)
                    let q := fun i : ℕ × Bool ↦ AnalyticNumberTheory.AGP.larsenForm D R c (d i) t
                    let l := ArithmeticFunction.carmichael D
                    let G := Nat.card (ZMod D)ˣ
                    (↑J : Set (ℕ × Bool)).InjOn q →
                      (∀ i < hi, ∀ b, L ≤ Real.log (q (i, b)) ∧ Real.log (q (i, b)) ≤ W) →
                        (∀ p ∈ J.image q, (g p : ZMod D) = p) →
                          (∀ V : Finset ℕ,
                              V ⊆ J.image q →
                                2 ≤ V.card →
                                (∏ p ∈ V, (p : ZMod D)) = 1 → ShortProductCert D k B V) →
                            (∀ n,
                                ⌈T / 4⌉₊ ≤ n →
                                  n ≤ hi →
                                    let N : ℝ := 2 * n
                                    let Φ := (A * ((G : ℝ) * (N * W))) ^ 2
                                    1960000 ≤ N ∧
                                      ((l : ℝ) * Real.log G) ^ 5 ≤ N ∧
                                      1 ≤ Real.log Φ ∧
                                      Real.log Φ ≤ Real.log 2 * N / 4 ∧
                                      64 * (l : ℝ) ^ 2 * Real.log Φ ≤ N ∧
                                      ∀ i < n,
                                        ¬LarsenFormResonant D R c (d (i, false)) (d (i, true))
                                            ((4 * A * Real.log Φ) / (2 * Real.pi / l))
                                            (8 * Real.sqrt (Real.log Φ / N) / (2 * Real.pi / l))
                                            t) →
                              ∃ F : Finset (Finset ℕ),
                                ⌊Real.exp (Real.log 2 * T / 8)⌋₊ ≤ F.card ∧
                                  (∀ V ∈ F, ShortProductCert D k B V) ∧
                                  ∀ V ∈ F,
                                    X < ((∏ p ∈ V, p : ℕ) : ℝ) ∧
                                      ((∏ p ∈ V, p : ℕ) : ℝ) < X * Real.exp (2 / A) := by
  obtain ⟨N₀, H⟩ := larsen_unit_short_certs
  refine ⟨N₀, ?_⟩
  intro s α y X A D R k B c t d g hD hA hL T hT hN₀ hX L W hi J q l G hinj hlog hg hcert hsize
  have hA₀ := zero_lt_one.trans_le hA
  have hL₀ := zero_lt_one.trans_le hL
  have hLW : L ≤ W := by
    dsimp only [W]; linarith only [hL]
  have hW₀ := hL₀.trans_le hLW
  have hWL : W ≤ 2 * L := by
    dsimp only [W]; linarith only [hL]
  have hAW : 1 ≤ A * W := one_mul (1 : ℝ) ▸ mul_le_mul hA (hL.trans hLW) zero_le_one hA₀.le
  have hr : (1 : ℝ) / (2 * A) ≤ L := by
    apply (div_le_iff₀ (mul_pos (by norm_num only) hA₀)).mpr
    have h := mul_le_mul hL hA zero_le_one hL₀.le
    nlinarith only [h]
  have hwidth : 4 * (1 / (2 * A)) = 2 / A := by
    rw [mul_one_div, div_mul_eq_div_div]
    norm_num only
  rw [← hwidth]
  apply
    larsen_window_pair_products q hL₀.le hW₀.le le_rfl hT
      (one_div_pos.mpr (mul_pos zero_lt_two hA₀)) hX hinj hlog
  intro n hlo hhi β hβ₀ hβ
  let Jn := Finset.range n ×ˢ (Finset.univ : Finset Bool)
  let Q := Jn.image q
  have hsub : Jn ⊆ J := Finset.product_subset_product (Finset.range_mono hhi) (Finset.Subset.refl _)
  have hQsub : Q ⊆ J.image q := Finset.image_subset_image hsub
  obtain ⟨hcard, hcount⟩ := larsen_prefix_pair_count q hlo hhi hinj
  have hcard' : (Q.card : ℝ) = 2 * (n : ℝ) := by exact_mod_cast hcard
  have hQlog (p : ℕ) (hp : p ∈ Q) : L ≤ Real.log p ∧ Real.log p ≤ W := by
    obtain ⟨⟨i, b⟩, hi', rfl⟩ := Finset.mem_image.mp (hQsub hp)
    exact hlog i (Finset.mem_range.mp (Finset.mem_product.mp hi').1) b
  obtain ⟨hN, hpow, hΦ₁, hΦup, hΦband, hc⟩ := hsize n hlo hhi
  have hn : 0 < n := Nat.cast_pos.mp (by linarith only [hN] : (0 : ℝ) < (n : ℝ))
  obtain ⟨hl, _, _, _⟩ := larsen_unit_group_data hD
  let Φ := (A * ((G : ℝ) * ((Q.card : ℝ) * W))) ^ 2
  have hc' :
    ∀ i < n,
      ¬LarsenFormResonant D R c (d (i, false)) (d (i, true))
          ((4 * A * Real.log Φ) / (2 * Real.pi / l))
          (8 * Real.sqrt (Real.log Φ / (2 * n : ℕ)) / (2 * Real.pi / l)) t := by
    simpa only [Φ, hcard', Nat.cast_mul, Nat.cast_ofNat] using hc
  have hband : 64 * (l : ℝ) ^ 2 * Real.log Φ ≤ Q.card := by simpa only [Φ, hcard'] using hΦband
  have hhalf :=
    larsen_prefix_uniform_band hl hn d hL₀ hW₀ hWL hc' (hinj.mono hsub) (fun p hp ↦ (hQlog p hp).1)
      hband
  have hm : (⌊Real.exp (Real.log 2 * T / 8)⌋₊ : ℝ) ≤ Real.exp (Real.log 2 * Q.card / 4) := by
    refine (Nat.floor_le (Real.exp_pos _).le).trans (Real.exp_le_exp.mpr ?_)
    have hlog₂ := Real.log_nonneg (by norm_num only : (1 : ℝ) ≤ 2)
    nlinarith only [mul_le_mul_of_nonneg_left hcount hlog₂]
  exact
    H Q g hD (hN₀.trans hcount) (hcard'.symm ▸ hN) (fun p hp ↦ hg p (hQsub hp)) hA₀ hL₀ hQlog le_rfl
      hr hAW hβ₀ hβ (fun V hV ↦ hcert V (hV.trans hQsub)) (hcard'.symm ▸ hpow)
      (by simpa only [Φ, hcard'] using hΦ₁) (by simpa only [Φ, hcard'] using hΦup) hband hhalf hm

/-- Clean pairs from one sieve index supply the required certified products at every target
in the Larsen window for sufficiently large sieve parameters. The smoothness of the auxiliary
primes supplies the Gaussian size bounds, and a single nonresonance window covers all prefixes. -/
theorem larsen_windows_of_clean_pairs {s α γ δ a ν e u : ℝ} (hs : 2 ≤ s) (hα : 0 < α) (hα₁ : α ≤ 1)
    (hγ : 0 ≤ γ) (hγ₁ : γ ≤ 1) (hδ : 0 < δ) (ha : 0 ≤ a) (ha₁ : a < 1) (hν : γ + δ < ν) (he : ν < e)
    (hdecay : e + δ < α / 2) (hmesh : ν + e < u) (m : ℕ) (hm : s + 1 ≤ (m : ℝ)) :
    ∀ᶠ y : ℝ in Filter.atTop,
      let z := y / Real.log y
      let T := Real.exp (α * z)
      let A := Real.exp (γ * z)
      let mode := Real.exp (((ν + γ + δ) / 2) * z)
      let error := Real.exp (-(e * z)) / 4
      ∀ (P : Finset ℕ),
        let D := P.prod id
        ∀ {R k B c t : ℕ} (d : ℕ × Bool → ℕ) (g : ℕ → (ZMod D)ˣ),
          let hi := ⌊T⌋₊
          let J := Finset.range hi ×ˢ (Finset.univ : Finset Bool)
          let q := fun i : ℕ × Bool ↦ AnalyticNumberTheory.AGP.larsenForm D R c (d i) t
          let L := Real.log (larsenSieveLength s y)
          2 < D →
            (∀ p ∈ P, p.Prime ∧ (p : ℝ) ≤ y) →
            (∀ p ∈ P, ∀ q ∈ (p - 1).primeFactors, (q : ℝ) ≤ y ^ a) →
            (↑J : Set (ℕ × Bool)).InjOn q →
            (∀ i < hi, ∀ b, L ≤ Real.log (q (i, b)) ∧ Real.log (q (i, b)) ≤ (5 / 4) * L) →
            (∀ p ∈ J.image q, (g p : ZMod D) = p) →
            (∀ V : Finset ℕ,
              V ⊆ J.image q → 2 ≤ V.card → (∏ p ∈ V, (p : ZMod D)) = 1 → ShortProductCert D k B V) →
            (∀ i < hi, ¬LarsenFormResonant D R c (d (i, false)) (d (i, true)) mode error t) →
            ∀ X ∈ Set.Icc (larsenWindowLower s α y) (larsenWindowUpper s α y),
              ∃ F : Finset (Finset ℕ),
                ⌊Real.exp (Real.log 2 * T / 8)⌋₊ ≤ F.card ∧
                  (∀ V ∈ F, ShortProductCert D k B V) ∧
                  ∀ V ∈ F,
                    X < ((∏ p ∈ V, p : ℕ) : ℝ) ∧ ((∏ p ∈ V, p : ℕ) : ℝ) < X * Real.exp (2 / A) := by
  obtain ⟨N₀, H⟩ := larsen_window_count_of_pairs
  filter_upwards [Filter.eventually_ge_atTop (64 : ℝ), larsen_pair_budget_ge hα (max 60 (2 * N₀)),
    larsen_prefix_gaussian_bounds hs hα hα₁ hγ hγ₁ m hm,
    larsen_smooth_prefix_exponent hs hα hα₁ hγ hγ₁ ha ha₁ m hm,
    AnalyticNumberTheory.AGP.carmichael_smooth_prod_eventually ha ha₁ hδ,
    larsen_exp_window_eventually hs hγ hδ.le hν he hdecay hmesh m (m + 1) hm] with y hy hT hGaus
    hsmooth hExp hWindow
  intro z T A mode error P D R k B c t d g hi J q L hD hP hp hinj hlogs hg hcert hclean X hX
  have hy₁ : 1 ≤ y := (by norm_num only : (1 : ℝ) ≤ 64).trans hy
  have hA : 1 ≤ A :=
    Real.one_le_exp (mul_nonneg hγ (div_nonneg (zero_le_one.trans hy₁) (Real.log_nonneg hy₁)))
  have hL : 1 ≤ L :=
    (Real.one_le_rpow hy₁ (zero_le_two.trans hs)).trans
      (larsen_sieve_log_bounds (zero_le_one.trans hy₁)).1
  let W : ℝ := (5 / 4) * L
  have hW : 1 ≤ W := by
    dsimp only [W]; linarith only [hL]
  obtain ⟨hl, hG, hGD, _⟩ := larsen_unit_group_data hD
  have hG₁ : 1 ≤ (Nat.card (ZMod D)ˣ : ℝ) := Nat.one_le_cast.mpr (one_le_two.trans hG)
  have hGD' : (Nat.card (ZMod D)ˣ : ℝ) ≤ ∏ p ∈ P, (p : ℝ) := by
    simpa only [D, Nat.cast_prod, id_eq] using (Nat.cast_le.mpr hGD : (_ : ℝ) ≤ (D : ℝ))
  refine H d g hD hA hL ((le_max_left _ _).trans hT) ?_ hX hinj hlogs hg hcert ?_
  · exact
      (le_div_iff₀ (by norm_num only : (0 : ℝ) < 2)).mpr
        (by simpa only [mul_comm N₀ 2] using (le_max_right 60 (2 * N₀)).trans hT)
  · intro n hlo hhi N Φ
    obtain ⟨⟨hN, _, hΦ, hΦup, _⟩, _, hΦpoly⟩ := hGaus P n _ W hP hG₁ hGD' hlo hhi hW le_rfl
    obtain ⟨hpow, hband⟩ := hsmooth P n _ W hP hp hG₁ hGD' hlo hhi hW le_rfl
    have hceil : T / 4 ≤ (n : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr hlo)
    have hNlo : T / 2 ≤ N := by
      dsimp only [N]; linarith only [hceil]
    obtain ⟨_, _, _, _, _, _, _, hcommon⟩ := hWindow
    obtain ⟨hmode, herr⟩ :=
      hcommon (Nat.cast_pos.mpr hl) (hExp P hP hp) hNlo (zero_le_one.trans hΦ) hΦpoly
    exact
      ⟨hN, hpow, hΦ, hΦup, hband, fun i hii hir ↦
        hclean i (hii.trans_le hhi) (larsen_form_resonant_mono hmode herr hir)⟩

/-- The local analytic input for the Larsen window at parameter `y`. It supplies smooth
auxiliary primes, one shared residue and sieve index, and enough disjoint divisor blocks.
Each block gives at least five prime outputs and has no resonant pair at `mode` and `error`. -/
def LarsenWindowBlocks (ι : Type*) (s α a κ y mode error : ℝ) : Prop :=
  ∃ (P : Finset ℕ) (I : Finset ι) (block : ι → Finset ℕ) (e c t : ℕ),
    let B := ⌊κ * y⌋₊
    let D := P.prod id
    let S := ((Nat.primesLE B).erase 2).erase e
    let R := S.prod id
    let U := larsenSieveLength s y
    let q := fun d ↦ AnalyticNumberTheory.AGP.larsenForm D R c d t
    2 < D ∧
      2 ≤ B ∧
      (∀ p ∈ P, p.Prime ∧ B < p ∧ (p : ℝ) ≤ y) ∧
      (∀ p ∈ P, ∀ r ∈ (p - 1).primeFactors, (r : ℝ) ≤ y ^ a) ∧
      Odd c ∧
      c.Coprime D ∧
      c ≤ 2 * D ∧
      t ∈ Finset.Ico U (2 * U) ∧
      4 * ⌊Real.exp (α * (y / Real.log y))⌋₊ ≤ I.card ∧
      (∀ i ∈ I, 5 ≤ (block i).card) ∧
      (↑I : Set ι).PairwiseDisjoint block ∧
      (∀ d ∈ I.biUnion block, d ∣ D ∧ (q d).Prime) ∧
      ∀ i ∈ I, ∀ b ∈ block i, ∀ d ∈ block i, b ≠ d → ¬LarsenFormResonant D R c b d mode error t

/-- An eventual supply of clean sieve blocks implies the Larsen short-interval count
for Carmichael numbers passing every positive integer base up to the moving cutoff.
Select same-color pairs once per sieve window, then use the local count at each target. -/
theorem larsen_mr_bounds_of_clean_blocks {ι : Type*} {s α γ δ a ν e u p K κ : ℝ} (hs : 2 ≤ s)
    (hsp : s < p) (hα : 0 < α) (hα₁ : α ≤ 1) (hγ : α * p⁻¹ < γ) (hγ₁ : γ ≤ 1) (hδ : 0 < δ)
    (ha : 0 ≤ a) (ha₁ : a < 1) (hν : γ + δ < ν) (he : ν < e) (hdecay : e + δ < α / 2)
    (hmesh : ν + e < u) (hK : 0 < K) (hKα : K * α < κ) (hκ₁ : κ ≤ 1) (m : ℕ) (hm : s + 1 ≤ (m : ℝ))
    (hblocks :
      ∀ᶠ y : ℝ in Filter.atTop,
        let z := y / Real.log y
        LarsenWindowBlocks ι s α a κ y (Real.exp (((ν + γ + δ) / 2) * z))
          (Real.exp (-(e * z)) / 4)) :
    ∀ᶠ X : ℝ in Filter.atTop,
      ∃ R : Finset ℕ,
        Real.exp (Real.log X / Real.log (Real.log X) ^ p) ≤ (R.card : ℝ) ∧
          ∀ n ∈ R,
            X < (n : ℝ) ∧
              (n : ℝ) < X + X / (Real.log X) ^ p⁻¹ ∧
              Nat.IsCarmichael n ∧
              ∀ a : ℕ,
                0 < a →
                  (a : ℝ) ≤ K * Real.log (Real.log n) * Real.log (Real.log (Real.log n)) →
                  StrongMillerRabinPass n (a : ZMod n) := by
  have hp₀ : 0 < p := zero_lt_two.trans_le (hs.trans hsp.le)
  have hγ₀ := (mul_nonneg hα.le (inv_nonneg.mpr hp₀.le)).trans hγ.le
  have hκ₀ := (mul_nonneg hK.le hα.le).trans hKα.le
  apply larsen_mr_bounds_of_local hs hsp hα hα₁ hγ hK hKα
  filter_upwards [hblocks, Filter.eventually_ge_atTop (64 : ℝ),
    larsen_windows_of_clean_pairs hs hα hα₁ hγ₀ hγ₁ hδ ha ha₁ hν he hdecay hmesh m hm] with y hb hy
    hw
  intro T A X hX
  obtain ⟨P, I, block, j, c, t, hD, hB, hP, hp, hoc, hcop, hc, ht, hI, hsize, hd, hprime, hgood⟩ :=
    hb
  let D := P.prod id
  let B := ⌊κ * y⌋₊
  let R := (((Nat.primesLE B).erase 2).erase j).prod id
  let k := 2 * R * (2 * D * t + c)
  let hi := ⌊T⌋₊
  have hp' : ∀ p ∈ P, p.Prime ∧ (p : ℝ) ≤ y := fun p hp ↦ ⟨(hP p hp).1, (hP p hp).2.2⟩
  obtain ⟨d, g, hR, hk, hinj, hdiv, hclean, hg, hlogs, hcert⟩ :=
    larsen_sieve_cert_pairs hs hy hκ₀ hκ₁ P I block _ j c t hi hp' hI hsize hd hgood hB
      (fun p hp ↦ (hP p hp).2.1) hoc hcop hc ht (fun d hd ↦ (hprime d hd).1)
      (fun d hd ↦ (hprime d hd).2)
  let J := Finset.range hi ×ˢ (Finset.univ : Finset Bool)
  let q := fun i : ℕ × Bool ↦ AnalyticNumberTheory.AGP.larsenForm D R c (d i) t
  have hq : (↑J : Set (ℕ × Bool)).InjOn q :=
    AnalyticNumberTheory.AGP.larsen_forms_injOn (fun _ ↦ c) d (fun _ ↦ t) hR
      (fun i hi ↦ (hdiv i hi).2) (fun _ _ ↦ hcop) hinj
  have hlog (i : ℕ) (hii : i < hi) (b : Bool) :
    Real.log (larsenSieveLength s y) ≤ Real.log (q (i, b)) ∧
      Real.log (q (i, b)) ≤ (5 / 4) * Real.log (larsenSieveLength s y) :=
    hlogs _
      (Finset.mem_image_of_mem _
        (Finset.mem_product.mpr ⟨Finset.mem_range.mpr hii, Finset.mem_univ _⟩))
  exact ⟨D, k, hk, hw P d g hD hp' hp hq hlog hg hcert hclean X hX⟩

/-- Residue-wise lower bounds on the available clean sieve indices give enough blocks
sharing one residue and one index. The selected blocks retain five prime outputs,
their pairwise nonresonance, and the smoothness of the auxiliary primes. -/
theorem larsen_clean_blocks_of_residues {ι : Type*} {s α β a κ ξ : ℝ} (d : ℕ) (hα : 0 < α)
    (hβ : α < β) (hξ : 0 < ξ) (mode error : ℝ → ℝ)
    (hlen : ∀ᶠ y : ℝ in Filter.atTop, Real.exp (β * (y / Real.log y)) ≤ larsenSieveLength s y)
    (hdata :
      ∀ᶠ y : ℝ in Filter.atTop,
        ∃ (P : Finset ℕ) (I : Finset ι) (block G : ι → Finset ℕ) (F : ι → ℕ → Finset ℕ) (e : ℕ),
          let B := ⌊κ * y⌋₊
          let D := P.prod id
          let R := (((Nat.primesLE B).erase 2).erase e).prod id
          let U := larsenSieveLength s y
          4 ≤ D ∧
            2 ≤ B ∧
            (∀ p ∈ P, p.Prime ∧ B < p ∧ (p : ℝ) ≤ y) ∧
            (∀ p ∈ P, ∀ q ∈ (p - 1).primeFactors, (q : ℝ) ≤ y ^ a) ∧
            Real.exp (β * (y / Real.log y)) ≤ I.card ∧
            (∀ i ∈ I, 5 ≤ (block i).card) ∧
            (↑I : Set ι).PairwiseDisjoint block ∧
            (∀ b ∈ I.biUnion block, b ∣ D) ∧
            (∀ i ∈ I, G i ⊆ Finset.range (2 * D) ∧ (D : ℝ) / 2 ≤ (G i).card) ∧
            ∀ i ∈ I,
              ∀ c ∈ G i,
                Odd c ∧
                  c.Coprime D ∧
                  F i c ⊆ Finset.Ico U (2 * U) ∧
                  ξ * U / (2 * y ^ d) ≤ (F i c).card ∧
                  ∀ t ∈ F i c,
                    (∀ b ∈ block i, (AnalyticNumberTheory.AGP.larsenForm D R c b t).Prime) ∧
                      ∀ b ∈ block i,
                        ∀ b' ∈ block i,
                          b ≠ b' → ¬LarsenFormResonant D R c b b' (mode y) (error y) t) :
    ∀ᶠ y : ℝ in Filter.atTop, LarsenWindowBlocks ι s α a κ y (mode y) (error y) := by
  filter_upwards [hdata, larsen_common_sieve_eventually hα hβ hξ d (larsenSieveLength s) hlen,
    Filter.eventually_ge_atTop (2 : ℝ)] with y hy hcommon hy₂
  obtain ⟨P, I, block, G, F, e, hD, hB, hP, hsmooth, hcount, hsize, hd, hdiv, hG, hF⟩ := hy
  obtain ⟨c, hc, t, ht, J, hJI, hJ, hmem⟩ :=
    hcommon I G F (P.prod id) hD hcount hG
      (fun i hi c hc ↦ ⟨(hF i hi c hc).2.2.1, (hF i hi c hc).2.2.2.1⟩)
  have hJ₀ : J.Nonempty := by
    have hy₁ := (by norm_num only : (1 : ℝ) ≤ 2).trans hy₂
    have hT : 1 ≤ Real.exp (α * (y / Real.log y)) :=
      Real.one_le_exp (mul_nonneg hα.le (div_nonneg (zero_le_one.trans hy₁) (Real.log_nonneg hy₁)))
    exact Finset.card_pos.mp ((Nat.mul_pos (by decide) (Nat.floor_pos.mpr hT)).trans_le hJ)
  obtain ⟨i, hi⟩ := hJ₀
  obtain ⟨hoc, hcop, _, _, _⟩ := hF i (hJI hi) c (hmem i hi).1
  refine
    ⟨P, J, block, e, c, t, (by decide : 2 < 4).trans_le hD, hB, hP, hsmooth, hoc, hcop, hc.le, ht,
      hJ, fun i hi ↦ hsize i (hJI hi), hd.subset hJI, ?_, ?_⟩
  · intro b hb
    obtain ⟨i, hi, hbi⟩ := Finset.mem_biUnion.mp hb
    exact
      ⟨hdiv b (Finset.mem_biUnion.mpr ⟨i, hJI hi, hbi⟩),
        ((hF i (hJI hi) c (hmem i hi).1).2.2.2.2 t (hmem i hi).2).1 b hbi⟩
  · intro i hi
    exact ((hF i (hJI hi) c (hmem i hi).1).2.2.2.2 t (hmem i hi).2).2

/-- The uniform five-prime sieve input at an integer length `U`. For any admissible
block of `M` divisors of `D` and a usable residue, it bounds below the number of indices
in `[U, 2 * U)` that give five prime values. The factor `ξ` is uniform across blocks. -/
def LarsenFiveSieveAt (M : ℕ) (ξ : ℝ) (U D R : ℕ) : Prop :=
  ∀ (block : Finset ℕ) (c : ℕ),
    block.card = M →
      (∀ b ∈ block, b ∣ D) →
      c < 2 * D →
      Odd c →
      c.Coprime D →
      (∀ b ∈ block, (2 * R * b * c + 1).Coprime D) →
      ξ * U / Real.log U ^ M ≤
        ((Finset.Ico U (2 * U)).filter
            (fun t ↦
              5 ≤
                (block.filter
                    (fun b ↦ (AnalyticNumberTheory.AGP.larsenForm D R c b t).Prime)).card)).card

/-- For sufficiently large parameters, a supply of smooth auxiliary primes and a five-prime
sieve at every usable residue give clean blocks sharing one residue and sieve index.
Retain the prime outputs only after selecting the common index, so disjointness is preserved. -/
theorem larsen_clean_blocks_of_five {s α β γ δ a κ η ν e u ξ : ℝ} (M m : ℕ) (hs : 2 ≤ s)
    (hα : 0 < α) (hβ : α < β) (hη : 0 < η) (hβη : β ≤ η * Real.log 2 / 2) (hγ : 0 ≤ γ) (hδ : 0 ≤ δ)
    (hν : γ + δ < ν) (he : ν < e) (hdecay : e + δ < α / 2) (hmesh : ν + e < u) (hξ : 0 < ξ)
    (hm : s + 1 ≤ (m : ℝ)) (hκ : 0 < κ) (hκ₁ : κ ≤ 1)
    (hdata :
      ∀ᶠ y : ℝ in Filter.atTop,
        ∃ (P : Finset ℕ) (j : ℕ),
          let B := ⌊κ * y⌋₊
          let D := P.prod id
          let R := (((Nat.primesLE B).erase 2).erase j).prod id
          (∀ p ∈ P, p.Prime ∧ 2 * κ * y < (p : ℝ) ∧ (p : ℝ) ≤ y) ∧
            η * (y / Real.log y) ≤ P.card ∧
            (∀ p ∈ P, ∀ q ∈ (p - 1).primeFactors, (q : ℝ) ≤ y ^ a) ∧
            LarsenFiveSieveAt M ξ (larsenSieveLength s y) D R) :
    ∀ᶠ y : ℝ in Filter.atTop,
      let z := y / Real.log y
      LarsenWindowBlocks (Finset ℕ) s α a κ y (Real.exp (((ν + γ + δ) / 2) * z))
        (Real.exp (-(e * z)) / 4) := by
  classical
  have hlen :
    ∀ᶠ y : ℝ in Filter.atTop, Real.exp (β * (y / Real.log y)) ≤ larsenSieveLength s y := by
    filter_upwards [larsen_sieve_length_bounds (α := β) hs m hm] with y hy using hy.1
  filter_upwards [hdata, Filter.eventually_ge_atTop (max 2 (4 / κ)),
    AnalyticNumberTheory.AGP.larsen_divisor_supply_eventually hκ hη M,
    larsen_filter_five_eventually M m hs hγ hδ hν he hdecay hmesh hξ hm,
    larsen_common_sieve_eventually (ι := Finset ℕ) hα hβ hξ (m * M) (larsenSieveLength s) hlen,
    larsen_pair_budget_eventually hα] with y hy hy₀ Hblock Hfilter Hcommon hT
  intro z
  obtain ⟨P, j, hP, hPc, hsmooth, hfive⟩ := hy
  let B := ⌊κ * y⌋₊
  let S := ((Nat.primesLE B).erase 2).erase j
  let R := S.prod id
  let D := P.prod id
  let U := larsenSieveLength s y
  let mode := Real.exp (((ν + γ + δ) / 2) * z)
  let error := Real.exp (-(e * z)) / 4
  let q (c b t : ℕ) := AnalyticNumberTheory.AGP.larsenForm D R c b t
  have hy₂ : 2 ≤ y := (le_max_left _ _).trans hy₀
  have hypos : 0 < y := zero_lt_two.trans_le hy₂
  have hz : 0 < z := div_pos hypos (Real.log_pos (one_lt_two.trans_le hy₂))
  have hκy : 4 ≤ κ * y := by
    rw [mul_comm]
    exact (div_le_iff₀ hκ).mp ((le_max_right _ _).trans hy₀)
  have hky₀ : 0 ≤ κ * y := mul_nonneg hκ.le hypos.le
  have hB : 2 ≤ B := Nat.le_floor ((by norm_num only : (2 : ℝ) ≤ 4).trans hκy)
  have hBup : (B : ℝ) ≤ y := (Nat.floor_le hky₀).trans (mul_le_of_le_one_left hypos.le hκ₁)
  have hP' (p : ℕ) (hp : p ∈ P) : p.Prime ∧ (p : ℝ) ≤ y := ⟨(hP p hp).1, (hP p hp).2.2⟩
  have hS (p : ℕ) (hp : p ∈ S) : p.Prime ∧ (p : ℝ) ≤ y := by
    have h := Nat.mem_primesLE.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hp))
    exact ⟨h.2, (Nat.cast_le.mpr h.1).trans hBup⟩
  obtain ⟨I, block, G, hcount, hdisj, hdata⟩ := Hblock P R hP hPc
  have hD₀ : 0 < D := Finset.prod_pos (fun p hp ↦ (hP p hp).1.pos)
  have hD : 4 ≤ D := by
    obtain ⟨p, hp⟩ := Finset.card_pos.mp (Nat.cast_pos.mp ((mul_pos hη hz).trans_le hPc))
    have h₁ : (4 : ℝ) ≤ p := by linarith only [hκy, (hP p hp).2.1]
    exact (Nat.ofNat_le_cast.mp h₁).trans (Nat.le_of_dvd hD₀ (Finset.dvd_prod_of_mem id hp))
  have hP'' (p : ℕ) (hp : p ∈ P) : p.Prime ∧ B < p ∧ (p : ℝ) ≤ y := by
    have h := (Nat.floor_le hky₀).trans_lt (by linarith only [(hP p hp).2.1, hky₀] : κ * y < p)
    exact ⟨(hP p hp).1, Nat.cast_lt.mp h, (hP p hp).2.2⟩
  have hG (i : Finset ℕ) (hi : i ∈ I) : G i ⊆ Finset.range (2 * D) ∧ (D : ℝ) / 2 ≤ (G i).card :=
    ⟨fun c hc ↦ Finset.mem_range.mpr ((hdata i hi).2.2.2.2 c hc).1, (hdata i hi).2.2.2.1⟩
  have hF (i : Finset ℕ) (c : ℕ) :
    ∃ F : Finset ℕ,
      i ∈ I →
        c ∈ G i →
        F ⊆ Finset.Ico U (2 * U) ∧
          ξ * U / (2 * y ^ (m * M)) ≤ (F.card : ℝ) ∧
          ∀ t ∈ F,
            5 ≤ ((block i).filter (fun b ↦ (q c b t).Prime)).card ∧
              ∀ b ∈ block i,
                ∀ b' ∈ block i, b ≠ b' → ¬LarsenFormResonant D R c b b' mode error t := by
    by_cases h : i ∈ I ∧ c ∈ G i
    · obtain ⟨hM, hdiv, hgap, _, hres⟩ := hdata i h.1
      obtain ⟨hc, hoc, hcop, hgood⟩ := hres c h.2
      let A :=
        (Finset.Ico U (2 * U)).filter
          (fun t ↦ 5 ≤ ((block i).filter (fun b ↦ (q c b t).Prime)).card)
      obtain ⟨F, hFI, hn, hclean⟩ :=
        Hfilter P S (block i) A c hP' hS hc.le hM (fun b hb ↦ (hdiv b hb).2)
          (fun b hb b' hb' h ↦ (hgap b' hb' b hb h).le) (Finset.filter_subset _ _)
          (hfive (block i) c hM (fun b hb ↦ (hdiv b hb).2) hc hoc hcop hgood)
          (fun _ ht ↦ (Finset.mem_filter.mp ht).2)
      exact ⟨F, fun _ _ ↦ ⟨hFI, hn, hclean⟩⟩
    · exact ⟨∅, fun hi hc ↦ (h ⟨hi, hc⟩).elim⟩
  choose F hF using hF
  obtain ⟨c, hc, t, ht, J, hJI, hJ, hmem⟩ :=
    Hcommon I G F D hD ((Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hβη hz.le)).trans hcount)
      hG (fun i hi c hc ↦ ⟨(hF i c hi hc).1, (hF i c hi hc).2.1⟩)
  let primes := fun i ↦ (block i).filter (fun b ↦ (q c b t).Prime)
  have hT₁ := (by norm_num only : (1 : ℝ) ≤ 60).trans hT
  have hJpos : 0 < J.card := (Nat.mul_pos (by decide) (Nat.floor_pos.mpr hT₁)).trans_le hJ
  obtain ⟨i, hi⟩ := Finset.card_pos.mp hJpos
  obtain ⟨_, hoc, hcop, _⟩ := (hdata i (hJI hi)).2.2.2.2 c (hmem i hi).1
  refine
    ⟨P, J, primes, j, c, t, (by decide : 2 < 4).trans_le hD, hB, hP'', hsmooth, hoc, hcop, hc.le,
      ht, hJ, ?_, ?_, ?_, ?_⟩
  · intro i hi
    exact ((hF i c (hJI hi) (hmem i hi).1).2.2 t (hmem i hi).2).1
  · exact (hdisj.subset hJI).mono (fun i ↦ Finset.filter_subset _ _)
  · intro b hb
    obtain ⟨i, hi, hb⟩ := Finset.mem_biUnion.mp hb
    have hb' := Finset.mem_filter.mp hb
    exact ⟨((hdata i (hJI hi)).2.1 b hb'.1).2, hb'.2⟩
  · intro i hi b hb b' hb' hne
    exact
      ((hF i c (hJI hi) (hmem i hi).1).2.2 t (hmem i hi).2).2 b (Finset.mem_filter.mp hb).1 b'
        (Finset.mem_filter.mp hb').1 hne

/-- Given an eventual supply of smooth auxiliary primes and a five-prime sieve that
works after excluding the designated exceptional factor, obtain the Larsen short-interval
Miller–Rabin count. Trim the small primes and the exceptional factor before applying the sieve. -/
theorem larsen_mr_bounds_of_five {s α β γ δ a κ η ν e u ξ p K : ℝ} (M m : ℕ) (hs : 2 ≤ s)
    (hsp : s < p) (hα : 0 < α) (hα₁ : α ≤ 1) (hβ : α < β) (hη : 0 < η)
    (hβη : β ≤ (η / 2) * Real.log 2 / 2) (hγ : α * p⁻¹ < γ) (hγ₁ : γ ≤ 1) (hδ : 0 < δ) (ha : 0 ≤ a)
    (ha₁ : a < 1) (hν : γ + δ < ν) (he : ν < e) (hdecay : e + δ < α / 2) (hmesh : ν + e < u)
    (hξ : 0 < ξ) (hm : s + 1 ≤ (m : ℝ)) (hK : 0 < K) (hKα : K * α < κ) (hκ₁ : κ ≤ 1)
    (hκsmall : κ ≤ η / 64)
    (hdata :
      ∀ᶠ y : ℝ in Filter.atTop,
        ∃ (P : Finset ℕ) (j : ℕ),
          let B := ⌊κ * y⌋₊
          let R := (((Nat.primesLE B).erase 2).erase j).prod id
          (∀ p ∈ P, p.Prime ∧ (p : ℝ) ≤ y) ∧
            η * (y / Real.log y) ≤ P.card ∧
            (∀ p ∈ P, ∀ q ∈ (p - 1).primeFactors, (q : ℝ) ≤ y ^ a) ∧
            ∀ Q ⊆ P, j ∉ Q → LarsenFiveSieveAt M ξ (larsenSieveLength s y) (Q.prod id) R) :
    ∀ᶠ X : ℝ in Filter.atTop,
      ∃ R : Finset ℕ,
        Real.exp (Real.log X / Real.log (Real.log X) ^ p) ≤ (R.card : ℝ) ∧
          ∀ n ∈ R,
            X < (n : ℝ) ∧
              (n : ℝ) < X + X / (Real.log X) ^ p⁻¹ ∧
              Nat.IsCarmichael n ∧
              ∀ a : ℕ,
                0 < a →
                  (a : ℝ) ≤ K * Real.log (Real.log n) * Real.log (Real.log (Real.log n)) →
                  StrongMillerRabinPass n (a : ZMod n) := by
  have hκ := (mul_pos hK hα).trans hKα
  have hp : 0 < p := zero_lt_two.trans_le (hs.trans hsp.le)
  have hγ₀ := (mul_pos hα (inv_pos.mpr hp)).trans hγ
  apply
    larsen_mr_bounds_of_clean_blocks hs hsp hα hα₁ hγ hγ₁ hδ ha ha₁ hν he hdecay hmesh hK hKα hκ₁ m
      hm
  apply
    larsen_clean_blocks_of_five M m hs hα hβ (half_pos hη) hβη hγ₀.le hδ.le hν he hdecay hmesh hξ hm
      hκ hκ₁
  filter_upwards [hdata,
    AnalyticNumberTheory.AGP.larsen_smooth_primes_trim_eventually ha ha₁ hη hκ hκsmall hδ] with y hy
    H
  obtain ⟨P, j, hP, hPcard, hPsm, hsieve⟩ := hy
  obtain ⟨Q, hQP, hj, hcard, hQ, hQsm, _⟩ := H P hP hPsm hPcard j
  exact ⟨Q, j, hQ, hcard, hQsm, hsieve Q hQP hj⟩

end PseudoPrime.PrimeTest.MillerRabin.AGP
