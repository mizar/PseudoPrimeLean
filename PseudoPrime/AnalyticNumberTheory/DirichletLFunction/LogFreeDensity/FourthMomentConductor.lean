/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.DirichletLFunction.LogFreeDensity.SmoothModulusSubdivision

import PseudoPrime.AnalyticNumberTheory.Arithmetic.PrimitiveCharacterLabels

/-! # Conductor reduction for the critical-line fourth moment -/

public section

namespace PseudoPrime.AnalyticNumberTheory.DirichletLFunction.LogFreeDensity

private theorem cgl_prime_count_divisors {q : ℕ} (hq : q ≠ 0) :
    2 ^ q.primeFactors.card ≤ q.divisors.card := by
  rw [Nat.card_divisors hq, ← Finset.prod_const]
  apply Finset.prod_le_prod
  intro p hp
  exact
    Nat.succ_le_succ
      ((Nat.prime_of_mem_primeFactors hp).factorization_pos_of_dvd hq
        (Nat.dvd_of_mem_primeFactors hp))

/-- On the nonnegative half-plane, lifting a nonprincipal primitive character
to level q costs at most the divisor count of q in the ordinary L-value. -/
theorem cgl_lifted_L_norm_le {d q : ℕ} [NeZero d] [NeZero q] (hd : d ∣ q)
    (χ : DirichletCharacter ℂ d) (hχ : χ ≠ 1) {s : ℂ} (hs : 0 ≤ s.re) :
    ‖(DirichletCharacter.changeLevel hd χ).LFunction s‖ ≤
      (q.divisors.card : ℝ) * ‖χ.LFunction s‖ := by
  rw [DirichletCharacter.LFunction_changeLevel hd χ (Or.inl hχ), norm_mul, norm_prod, mul_comm]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  calc
    _ ≤ ∏ _ ∈ q.primeFactors, (2 : ℝ) := by
      refine
        Finset.prod_le_prod₀ (fun (p : ℕ) _ ↦ norm_nonneg (1 - χ (p : ZMod d) * (p : ℂ) ^ (-s)))
          (fun p hp ↦ ?_)
      have hp₁ : 1 ≤ (p : ℝ) := Nat.one_le_cast.mpr (Nat.prime_of_mem_primeFactors hp).pos
      have hcp : ‖(p : ℂ) ^ (-s)‖ ≤ 1 := by
        rw [← Complex.ofReal_natCast,
          Complex.norm_cpow_eq_rpow_re_of_pos (zero_lt_one.trans_le hp₁), Complex.neg_re]
        exact Real.rpow_le_one_of_one_le_of_nonpos hp₁ (neg_nonpos.mpr hs)
      refine (norm_sub_le _ _).trans ?_
      rw [norm_one, norm_mul]
      have hmul := mul_le_of_le_one_left (norm_nonneg ((p : ℂ) ^ (-s))) (χ.norm_le_one (p : ZMod d))
      linarith only [hmul, hcp]
    _ ≤ _ := by
      rw [Finset.prod_const]
      exact_mod_cast cgl_prime_count_divisors (NeZero.ne q)

private theorem cgl_fourth_continuous {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) :
    Continuous (fun t : ℝ ↦ ‖χ.LFunction ⟨1 / 2, t⟩‖ ^ 4) := by
  let z (t : ℝ) : ℂ := ⟨1 / 2, t⟩
  have hz : Continuous z := by
    have he (t : ℝ) : z t = (1 / 2 : ℂ) + Complex.I * (t : ℂ) := by
      apply Complex.ext
      · norm_num [z, Complex.add_re, Complex.mul_re, Complex.div_re]
      · norm_num [z, Complex.add_im, Complex.mul_im, Complex.div_im]
    rw [funext he]
    fun_prop
  exact ((DirichletCharacter.differentiable_LFunction hχ).continuous.comp hz).norm.pow 4

/-- The fourth moment of a lifted nonprincipal character is bounded by the
primitive moment times the fourth power of the divisor count. -/
theorem cgl_lifted_fourth_le {d q : ℕ} [NeZero d] [NeZero q] (hd : d ∣ q)
    (χ : DirichletCharacter ℂ d) (hχ : χ ≠ 1) (T : ℝ) :
    (∫ t in Set.Icc (-T) T, ‖(DirichletCharacter.changeLevel hd χ).LFunction ⟨1 / 2, t⟩‖ ^ 4) ≤
      (q.divisors.card : ℝ) ^ 4 * ∫ t in Set.Icc (-T) T, ‖χ.LFunction ⟨1 / 2, t⟩‖ ^ 4 := by
  have hχ' : DirichletCharacter.changeLevel hd χ ≠ 1 := fun h ↦
    hχ ((DirichletCharacter.changeLevel_eq_one_iff hd).mp h)
  have hI :=
    (cgl_fourth_continuous χ hχ).continuousOn.integrableOn_compact (μ := MeasureTheory.volume)
      (isCompact_Icc : IsCompact (Set.Icc (-T) T))
  rw [← MeasureTheory.integral_const_mul]
  refine
    MeasureTheory.setIntegral_mono_on
      ((cgl_fourth_continuous _ hχ').continuousOn.integrableOn_compact isCompact_Icc)
      (hI.const_mul _) measurableSet_Icc (fun t _ ↦ ?_)
  rw [← mul_pow]
  exact
    pow_le_pow_left₀ (norm_nonneg _)
      (cgl_lifted_L_norm_le hd χ hχ (show 0 ≤ (1 : ℝ) / 2 by norm_num only)) 4

/-- Sum the fourth moments at a fixed level using the primitive characters
at its divisor levels. The label by conductor and primitive character is
injective, so this step costs only the Euler factor and the divisor sum. -/
theorem cgl_fourth_of_conductor_moments {q : ℕ} [NeZero q] (T B : ℝ)
    (hB :
      ∀ {d : ℕ} [NeZero d],
        d ∣ q →
          let P : Finset (DirichletCharacter ℂ d) := by
            classical exact (primitiveCharacters d).erase 1
          (∑ χ ∈ P, ∫ t in Set.Icc (-T) T, ‖χ.LFunction ⟨1 / 2, t⟩‖ ^ 4) ≤ B) :
    let H : Finset (DirichletCharacter ℂ q) := by classical exact Finset.univ.erase 1
    (∑ χ ∈ H, ∫ t in Set.Icc (-T) T, ‖χ.LFunction ⟨1 / 2, t⟩‖ ^ 4) ≤
      (q.divisors.card : ℝ) ^ 5 * B := by
  classical
  intro H
  let F (χ : DirichletCharacter ℂ q) := ∫ t in Set.Icc (-T) T, ‖χ.LFunction ⟨1 / 2, t⟩‖ ^ 4
  let K := (q.divisors.card : ℝ) ^ 4
  have hK : 0 ≤ K := by
    dsimp only [K]; positivity
  have hmap (χ : DirichletCharacter ℂ q) (_ : χ ∈ H) : χ.conductor ∈ q.divisors :=
    Nat.mem_divisors.mpr ⟨χ.conductor_dvd_level, NeZero.ne q⟩
  change (∑ χ ∈ H, F χ) ≤ _
  rw [← Finset.sum_fiberwise_of_maps_to hmap]
  calc
    _ ≤ ∑ _ ∈ q.divisors, K * B := by
      apply Finset.sum_le_sum
      intro d hd
      let hd₀ : NeZero d := ⟨(Nat.pos_of_mem_divisors hd).ne'⟩
      let J := H.filter (fun χ ↦ χ.conductor = d)
      let G (ψ : DirichletCharacter ℂ d) := ∫ t in Set.Icc (-T) T, ‖ψ.LFunction ⟨1 / 2, t⟩‖ ^ 4
      let φ (χ : DirichletCharacter ℂ q) : DirichletCharacter ℂ d :=
        if h : χ.conductor = d then h ▸ χ.primitiveCharacter else 1
      have hφ (χ : DirichletCharacter ℂ q) (hχ : χ ∈ J) :
        Arithmetic.primitiveCharacterLabel χ = ⟨d, φ χ⟩ := by
        have he := (Finset.mem_filter.mp hχ).2
        subst d
        simp only [Arithmetic.primitiveCharacterLabel, φ, dite_eq_left rfl]
      have hinj : Set.InjOn φ (↑J : Set (DirichletCharacter ℂ q)) := by
        intro χ hχ ψ hψ h
        apply Arithmetic.primitiveCharacterLabel_injective q
        rw [hφ χ hχ, hφ ψ hψ, h]
      have hprops (χ : DirichletCharacter ℂ q) (hχ : χ ∈ J) :
        (φ χ).IsPrimitive ∧
          φ χ ≠ 1 ∧ DirichletCharacter.changeLevel (Nat.dvd_of_mem_divisors hd) (φ χ) = χ := by
        have he := (Finset.mem_filter.mp hχ).2
        have hne := (Finset.mem_erase.mp (Finset.mem_filter.mp hχ).1).1
        subst d
        exact
          ⟨by simpa only [φ, dite_eq_left rfl] using χ.primitiveCharacter_isPrimitive, by
            simpa only [φ, dite_eq_left rfl] using
              Arithmetic.primitiveCharacter_ne_one_of_ne_one hne,
            by simpa only [φ, dite_eq_left rfl] using χ.changeLevel_primitiveCharacter⟩
      have hsub : J.image φ ⊆ (primitiveCharacters d).erase 1 := by
        intro ψ hψ
        obtain ⟨χ, hχ, rfl⟩ := Finset.mem_image.mp hψ
        exact
          Finset.mem_erase.mpr
            ⟨(hprops χ hχ).2.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hprops χ hχ).1⟩⟩
      have hlocal (χ : DirichletCharacter ℂ q) (hχ : χ ∈ J) : F χ ≤ K * G (φ χ) := by
        have hp := hprops χ hχ
        have h := cgl_lifted_fourth_le (Nat.dvd_of_mem_divisors hd) (φ χ) hp.2.1 T
        rwa [hp.2.2] at h
      calc
        _ ≤ ∑ χ ∈ J, K * G (φ χ) := Finset.sum_le_sum hlocal
        _ = K * ∑ ψ ∈ J.image φ, G ψ := by
          rw [Finset.mul_sum, Finset.sum_image (fun _ hχ _ hψ h ↦ hinj hχ hψ h)]
        _ ≤ _ :=
          mul_le_mul_of_nonneg_left
            ((Finset.sum_le_sum_of_subset_of_nonneg hsub
                  (fun _ _ _ ↦ MeasureTheory.integral_nonneg (fun _ ↦ by positivity))).trans
              (hB (Nat.dvd_of_mem_divisors hd)))
            hK
    _ = _ := by
      rw [Finset.sum_const, nsmul_eq_mul]
      dsimp only [K]
      ring

/-- A near-linear primitive fourth moment transfers to all nonprincipal
characters at a fixed level, with any positive additional power loss.
The uniform divisor-power bound absorbs both the Euler factors and the
number of divisor levels. -/
theorem cgl_nonprincipal_fourth_of_primitive {δ η A : ℝ} (hδ : 0 ≤ δ) (hη : 0 < η) (hA : 0 ≤ A)
    (hprim :
      ∀ {d : ℕ} [NeZero d] {T : ℝ},
        1 ≤ T →
          let P : Finset (DirichletCharacter ℂ d) := by
            classical exact (primitiveCharacters d).erase 1
          (∑ χ ∈ P, ∫ t in Set.Icc (-T) T, ‖χ.LFunction ⟨1 / 2, t⟩‖ ^ 4) ≤
            A * ((d : ℝ) * T) ^ (1 + δ)) :
    ∃ C : ℝ,
      0 ≤ C ∧
        ∀ {q : ℕ} [NeZero q] {T : ℝ},
          1 ≤ T →
            let H : Finset (DirichletCharacter ℂ q) := by classical exact Finset.univ.erase 1
            (∑ χ ∈ H, ∫ t in Set.Icc (-T) T, ‖χ.LFunction ⟨1 / 2, t⟩‖ ^ 4) ≤
              C * ((q : ℝ) * T) ^ (1 + δ + η) := by
  obtain ⟨m, hm⟩ := exists_nat_gt (5 / η)
  have hm₀ : 0 < m := Nat.cast_pos.mp ((div_pos (by norm_num only) hη).trans hm)
  have hmη : (5 : ℝ) / m ≤ η := by
    apply (div_le_iff₀ (Nat.cast_pos.mpr hm₀)).mpr
    rw [mul_comm]
    exact (div_le_iff₀ hη).mp hm.le
  let B : ℝ := NumberTheory.Heilbronn.divisorPowerBoundConstant m
  let D := B ^ (1 / (m : ℝ))
  have hB : 0 ≤ B := Nat.cast_nonneg _
  have hD : 0 ≤ D := Real.rpow_nonneg hB _
  refine ⟨D ^ 5 * A, mul_nonneg (pow_nonneg hD _) hA, ?_⟩
  intro q _ T hT H
  let Q := (q : ℝ) * T
  have hq₀ : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  have hq₁ : 1 ≤ (q : ℝ) := Nat.one_le_cast.mpr hq₀
  have hqQ : (q : ℝ) ≤ Q := le_mul_of_one_le_right (Nat.cast_nonneg _) hT
  have hQ := hq₁.trans hqQ
  have hconst : (q.divisors.card : ℝ) ≤ D * Q ^ (1 / (m : ℝ)) := by
    have h := divisors_card_le_at_cutoff hq₀ (le_refl q) hm₀
    change (q.divisors.card : ℝ) ≤ (B * (q : ℝ)) ^ (1 / (m : ℝ)) at h
    rw [Real.mul_rpow hB (Nat.cast_nonneg _)] at h
    exact
      h.trans
        (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (Nat.cast_nonneg _) hqQ (one_div_nonneg.mpr (Nat.cast_nonneg _))) hD)
  have hcount :=
    cgl_fourth_of_conductor_moments (q := q) T (A * Q ^ (1 + δ))
      (fun {d} _ hd ↦ by
        have hdq : (d : ℝ) * T ≤ Q :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.le_of_dvd hq₀ hd)) (zero_le_one.trans hT)
        exact
          (hprim hT).trans
            (mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow (by positivity) hdq (by linarith only [hδ])) hA))
  have hdiv : (q.divisors.card : ℝ) ^ 5 ≤ D ^ 5 * Q ^ η := by
    refine (pow_le_pow_left₀ (Nat.cast_nonneg _) hconst _).trans ?_
    rw [mul_pow]
    conv_lhs =>
      arg 2; rw [← Real.rpow_natCast, ← Real.rpow_mul (zero_le_one.trans hQ)]
    apply mul_le_mul_of_nonneg_left _ (pow_nonneg hD _)
    exact
      Real.rpow_le_rpow_of_exponent_le hQ
        (by
          rw [Nat.cast_ofNat, mul_comm, mul_one_div]
          exact hmη)
  refine
    hcount.trans
      ((mul_le_mul_of_nonneg_right hdiv
            (mul_nonneg hA (Real.rpow_nonneg (zero_le_one.trans hQ) _))).trans_eq
        ?_)
  change D ^ 5 * Q ^ η * (A * Q ^ (1 + δ)) = D ^ 5 * A * Q ^ (1 + δ + η)
  simp only [Real.rpow_add (zero_lt_one.trans_le hQ)]
  ring

end PseudoPrime.AnalyticNumberTheory.DirichletLFunction.LogFreeDensity
