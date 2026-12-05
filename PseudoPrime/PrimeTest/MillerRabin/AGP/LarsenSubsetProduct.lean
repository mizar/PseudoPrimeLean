/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTest.MillerRabin.AGP.LarsenResonance
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
public import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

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

/-- A residue of order dividing `l` gives a character phase on the
lattice of spacing `2π / l`. -/
theorem larsen_character_phase_lattice {D l : ℕ} [NeZero D] (χ : DirichletCharacter ℂ D)
    (g : (ZMod D)ˣ) (hl : 0 < l) (hg : g ^ l = 1) :
    ∃ k : ℤ, Complex.arg (χ (g : ZMod D)) = (k : ℝ) * (2 * Real.pi / l) := by
  have hpow : χ (g : ZMod D) ^ l = 1 := by
    rw [← map_pow, ← Units.val_pow_eq_pow_val, hg, Units.val_one, map_one]
  rw [← larsen_character_exp χ g, ← Complex.exp_natCast_mul] at hpow
  obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp hpow
  have him := congrArg Complex.im hk
  simp only [Complex.mul_im, Complex.mul_re, Complex.natCast_re, Complex.natCast_im,
    Complex.intCast_re, Complex.intCast_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im, (show (2 : ℂ).re = 2 from rfl), mul_zero, zero_mul, mul_one, zero_add, add_zero,
    sub_zero] at him
  refine ⟨k, ?_⟩
  rw [← mul_div_assoc, eq_div_iff (Nat.cast_ne_zero.mpr hl.ne')]
  linarith only [him]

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
  dsimp only
  let f (u : ℝ) :=
    Complex.exp (-(b : ℂ) * (u : ℂ) ^ 2 - (center : ℂ) * Complex.I * u) *
      larsenFourierProduct Q weight phase u
  let low := Set.Icc (-t) t
  let high := Set.Icc (-T) T
  have hsub : low ⊆ high := Set.Icc_subset_Icc (neg_le_neg htT) htT
  have hf : MeasureTheory.Integrable f :=
    larsen_gaussian_product_integrable Q weight phase hb center
  have hsplit :
    (∫ u, f u) = (∫ u in low, f u) + (∫ u in high \ low, f u) + (∫ u in highᶜ, f u) := by
    have hlow : MeasurableSet low := measurableSet_Icc
    rw [MeasureTheory.setIntegral_sdiff hlow hf.integrableOn hsub, ←
      MeasureTheory.integral_add_compl (s := high) measurableSet_Icc hf]
    abel
  have hmid :=
    larsen_gaussian_band_bound Q weight phase hb hB center (high \ low)
      (measurableSet_Icc.diff measurableSet_Icc) hprod
  have htail := larsen_gaussian_tail_bound Q weight phase hb (ht.trans htT) center
  have hreal (z : ℂ) : -z.re ≤ ‖z‖ := (neg_le_abs _).trans (Complex.abs_re_le_norm _)
  have hm := (hreal (∫ u in high \ low, f u)).trans hmid
  have hh := (hreal (∫ u in highᶜ, f u)).trans htail
  change (∫ u in low, f u).re - _ - _ ≤ (∫ u, f u).re
  rw [hsplit, Complex.add_re, Complex.add_re]
  linarith only [hm, hh]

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

/-- On a central interval with small quadratic weight and small center
shift, the principal integrand has real part at least a quarter of the
Gaussian value at the interval's endpoint. -/
theorem larsen_principal_low_point {ι : Type*} (Q : Finset ι) (weight : ι → ℝ) {b center t u : ℝ}
    (hb : 0 ≤ b) (hu : |u| ≤ t) (hvar : t ^ 2 * (∑ q ∈ Q, weight q ^ 2) ≤ 4)
    (hshift : t * |(∑ q ∈ Q, weight q) / 2 - center| ≤ 1) :
    Real.exp (-b * t ^ 2) / 4 ≤
      (Complex.exp (-(b : ℂ) * (u : ℂ) ^ 2 - (center : ℂ) * Complex.I * u) *
          larsenFourierProduct Q weight (fun _ ↦ 0) u).re := by
  rw [larsen_principal_integrand_re]
  let a (q : ι) := (u * weight q / 2) ^ 2 / 2
  have h₀ (q : ι) : 0 ≤ a q := div_nonneg (sq_nonneg _) zero_le_two
  have hs := pow_le_pow_left₀ (abs_nonneg u) hu 2
  rw [sq_abs] at hs
  have hv₀ := Finset.sum_nonneg (fun q (_ : q ∈ Q) ↦ sq_nonneg (weight q))
  have hsum : (∑ q ∈ Q, a q) ≤ 1 / 2 := by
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
    (Finset.single_le_sum (fun r _ ↦ h₀ r) hq).trans (hsum.trans (by norm_num only))
  have hprod : 1 / 2 ≤ ∏ q ∈ Q, Real.cos (u * weight q / 2) := by
    refine (show (1 : ℝ) / 2 ≤ 1 - ∑ q ∈ Q, a q by linarith only [hsum]).trans ?_
    exact
      (larsen_prod_one_sub Q a (fun q _ ↦ h₀ q) h₁).trans
        (Finset.prod_le_prod₀ (fun q hq ↦ sub_nonneg.mpr (h₁ q hq))
          (fun _ _ ↦ Real.one_sub_sq_div_two_le_cos))
  have hz : |u * ((∑ q ∈ Q, weight q) / 2 - center)| ≤ 1 := by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_right hu (abs_nonneg _)).trans hshift
  have hzsq := pow_le_pow_left₀ (abs_nonneg _) hz 2
  rw [sq_abs, one_pow] at hzsq
  have hcos := Real.one_sub_sq_div_two_le_cos (x := u * ((∑ q ∈ Q, weight q) / 2 - center))
  have hhalf : 1 / 2 ≤ Real.cos (u * ((∑ q ∈ Q, weight q) / 2 - center)) := by
    linarith only [hzsq, hcos]
  have hG := Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hs (neg_nonpos.mpr hb))
  have hm := mul_le_mul hG hhalf (by norm_num only : (0 : ℝ) ≤ 1 / 2) (Real.exp_pos _).le
  have hm₀ := mul_nonneg (Real.exp_pos (-b * u ^ 2)).le (hhalf.trans' (by norm_num only))
  have hfinal := mul_le_mul hm hprod (by norm_num only : (0 : ℝ) ≤ 1 / 2) hm₀
  nlinarith only [hfinal]

/-- Integrate the principal pointwise bound on the symmetric central
frequency interval. -/
theorem larsen_principal_low_integral {ι : Type*} (Q : Finset ι) (weight : ι → ℝ) {b center t : ℝ}
    (hb : 0 < b) (ht : 0 ≤ t) (hvar : t ^ 2 * (∑ q ∈ Q, weight q ^ 2) ≤ 4)
    (hshift : t * |(∑ q ∈ Q, weight q) / 2 - center| ≤ 1) :
    t * Real.exp (-b * t ^ 2) / 2 ≤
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
    _ = ∫ _u in Set.Icc (-t) t, Real.exp (-b * t ^ 2) / 4 := by
      rw [MeasureTheory.setIntegral_const, MeasureTheory.measureReal_def, Real.volume_Icc,
        ENNReal.toReal_ofReal (by linarith only [ht]), smul_eq_mul]
      ring
    _ ≤ _ :=
      MeasureTheory.setIntegral_mono_on
        (MeasureTheory.integrableOn_const
          (by
            rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top))
        hf.re measurableSet_Icc
        (fun _ hu ↦ larsen_principal_low_point Q weight hb.le (abs_le.mpr hu) hvar hshift)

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

end PseudoPrime.PrimeTest.MillerRabin.AGP
