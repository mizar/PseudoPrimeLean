/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

import all PseudoPrime.Analysis.GammaResolventTail
public import PseudoPrime.Analysis.PolynomialNodalCertificate
public import PseudoPrime.AnalyticNumberTheory.Gamma.RationalResolventApproximation

/-! # Exact nodal certificate for the eight Gamma resolvent poles -/

public section

namespace PseudoPrime.Analysis

/-- The eight distinct poles after shifting the squared ordinate by 256. -/
private def tailNodes : Fin 8 → ℚ :=
  ![-102521 / 400, -6416 / 25, -257, -25889 / 100, -26129 / 100, -6656 / 25, -1105 / 4, -305]

/-- The residues of the unscaled resolvent, ordered by the shifted poles. -/
private def tailWeights : Fin 8 → ℚ :=
  ![56157519 / 100000000 * (11 / 20), 16846179 / 100000000 * (16 / 20), 52329992 / 100000000,
    144548748 / 100000000 * (34 / 20), -206770197 / 100000000 * (46 / 20),
    -10561870 / 100000000 * (64 / 20), 50028438 / 100000000 * (90 / 20),
    -8311425 / 100000000 * (140 / 20)]

/-- Coefficients, in ascending order, of the explicit positive tail numerator. -/
private def tailCoeffs : Fin 9 → ℚ :=
  ![76277113601902963304763227788093 / 390625000000000,
    1402441690973268381882593965912179 / 250000000000000000,
    69008322389729256463867772080547 / 1000000000000000000,
    58900955600711549955978995219 / 125000000000000000,
    385798506767837936856371163 / 200000000000000000, 18941040900330114070871 / 4000000000000000,
    129163008438599753 / 20000000000000, 1514907016671 / 400000000000, 50023 / 2000000000]

/-- Remove exactly the factor indexed by the pole when forming its residue polynomial. -/
private noncomputable def tailFactorExcept (i : Fin 8) : Polynomial ℚ :=
  ∏ j ∈ Finset.univ.erase i, (Polynomial.X - Polynomial.C (tailNodes j))

/-- Product of the eight linear factors at the shifted poles. -/
private noncomputable def tailDen : Polynomial ℚ :=
  ∏ j : Fin 8, (Polynomial.X - Polynomial.C (tailNodes j))

/-- After separating the constant polynomial part, the remaining residues
are the unscaled residues times `257 + tailNodes i`. -/
private noncomputable def tailNodalNumerator : Polynomial ℚ :=
  Polynomial.C ((∑ i, tailWeights i) - 1 / 40000) * tailDen +
    ∑ i : Fin 8, Polynomial.C (tailWeights i * (257 + tailNodes i)) * tailFactorExcept i

/-- The target numerator as a polynomial over the rationals. -/
private noncomputable def tailExplicitNumerator : Polynomial ℚ :=
  ∑ i : Fin 9, Polynomial.monomial i.val (tailCoeffs i)

/-- Each residue polynomial has degree at most seven after multiplying by its scalar. -/
private theorem tail_residue_degree (i : Fin 8) :
    (Polynomial.C (tailWeights i * (257 + tailNodes i)) * tailFactorExcept i).natDegree ≤ 7 := by
  have h := Polynomial.natDegree_C_mul_le (tailWeights i * (257 + tailNodes i)) (tailFactorExcept i)
  exact
    h.trans
      (by
        simp only [tailFactorExcept, Polynomial.natDegree_finsetProd_X_sub_C_eq_card,
          Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin,
          Nat.reduceSub, le_refl])

/-- The nodal numerator has no terms above degree eight. -/
private theorem tail_nodal_degree : tailNodalNumerator.natDegree ≤ 8 := by
  apply (Polynomial.natDegree_add_le _ _).trans
  apply max_le
  · exact
      (Polynomial.natDegree_C_mul_le _ _).trans
        (by
          simp only [tailDen, Polynomial.natDegree_finsetProd_X_sub_C_eq_card, Finset.card_univ,
            Fintype.card_fin, le_refl])
  · exact
      Polynomial.natDegree_sum_le_of_forall_le _ _
        (fun i _ ↦ (tail_residue_degree i).trans (by decide))

/-- Every displayed power of the target numerator has degree at most eight. -/
private theorem tail_explicit_degree : tailExplicitNumerator.natDegree ≤ 8 := by
  exact
    Polynomial.natDegree_sum_le_of_forall_le _ _
      (fun i _ ↦ (Polynomial.natDegree_monomial_le _).trans (Nat.le_of_lt_succ i.isLt))

/-- The degree-eight coefficient of the nodal numerator is its polynomial part. -/
private theorem tail_nodal_top : tailNodalNumerator.coeff 8 = (∑ i, tailWeights i) - 1 / 40000 := by
  have hd : tailDen.natDegree = 8 := by
    simp only [tailDen, Polynomial.natDegree_finsetProd_X_sub_C_eq_card, Finset.card_univ,
      Fintype.card_fin]
  have hm : tailDen.Monic := Polynomial.monic_prod_X_sub_C tailNodes Finset.univ
  have h₈ : tailDen.coeff 8 = 1 := hd ▸ hm.coeff_natDegree
  simp only [tailNodalNumerator, Polynomial.coeff_add, Polynomial.coeff_C_mul, h₈, mul_one]
  have hr :
    (∑ i : Fin 8,
          Polynomial.C (tailWeights i * (257 + tailNodes i)) * tailFactorExcept i).natDegree ≤
      7 :=
    Polynomial.natDegree_sum_le_of_forall_le _ _ (fun i _ ↦ tail_residue_degree i)
  rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hr.trans_lt (by decide)), add_zero]

/-- The target coefficient of degree eight agrees with the sum of the original residues
minus the constant cutoff. Evaluate the nine coefficients and the eight residues exactly. -/
private theorem tail_explicit_top :
    tailExplicitNumerator.coeff 8 = (∑ i, tailWeights i) - 1 / 40000 := by
  rw [tailExplicitNumerator, Polynomial.finsetSum_coeff, Finset.sum_eq_single (8 : Fin 9)]
  · change (Polynomial.monomial 8 (tailCoeffs 8)).coeff 8 = _
    rw [Polynomial.coeff_monomial_same]
    decide +kernel
  · intro j _ hj
    apply Polynomial.coeff_monomial_of_ne
    intro he
    apply hj
    exact Fin.ext he.symm
  · exact fun h ↦ False.elim (h (Finset.mem_univ _))

/-- At its own pole, an excluded-factor product evaluates to a product of node differences. -/
private theorem tail_except_eval_self (i : Fin 8) :
    (tailFactorExcept i).eval (tailNodes i) =
      ∏ j ∈ Finset.univ.erase i, (tailNodes i - tailNodes j) := by
  simp only [tailFactorExcept, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X,
    Polynomial.eval_C]

/-- At a different pole, a residue polynomial vanishes because it still contains that factor. -/
private theorem tail_except_eval_other {i j : Fin 8} (h : i ≠ j) :
    (tailFactorExcept j).eval (tailNodes i) = 0 := by
  simp only [tailFactorExcept, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X,
    Polynomial.eval_C]
  exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨h, Finset.mem_univ _⟩) (sub_self _)

/-- At a pole, the full denominator vanishes and only the corresponding residue remains. -/
private theorem tail_nodal_eval (i : Fin 8) :
    tailNodalNumerator.eval (tailNodes i) =
      tailWeights i * (257 + tailNodes i) *
        ∏ j ∈ Finset.univ.erase i, (tailNodes i - tailNodes j) := by
  have hd : tailDen.eval (tailNodes i) = 0 := by
    simp only [tailDen, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (sub_self _)
  simp only [tailNodalNumerator, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, hd,
    mul_zero, zero_add, Polynomial.eval_finsetSum]
  rw [Finset.sum_eq_single i]
  · rw [tail_except_eval_self]
  · intro j _ hj
    rw [tail_except_eval_other hj.symm, mul_zero]
  · exact fun hi ↦ False.elim (hi (Finset.mem_univ _))

/-- Check the eight residues by evaluating the explicit numerator at every shifted pole. -/
private theorem tail_eval_check (i : Fin 8) :
    (∑ j : Fin 9, tailCoeffs j * (tailNodes i) ^ j.val) =
      tailWeights i * (257 + tailNodes i) *
        ∏ j ∈ Finset.univ.erase i, (tailNodes i - tailNodes j) := by
  fin_cases i <;> decide +kernel

/-- Eight distinct nodal values and the top coefficient certify the displayed tail polynomial. -/
private theorem tail_nodal_correct : tailNodalNumerator = tailExplicitNumerator := by
  have hinj : Function.Injective tailNodes := by decide +kernel
  refine
    polynomial_eq_of_nodes_top (Finset.univ : Finset (Fin 8)) tailNodes hinj.injOn
      (by simpa only [Finset.card_univ, Fintype.card_fin] using tail_nodal_degree)
      (by simpa only [Finset.card_univ, Fintype.card_fin] using tail_explicit_degree) ?_ ?_
  · simp only [Finset.card_univ, Fintype.card_fin, tail_nodal_top, tail_explicit_top]
  · intro i _
    rw [tail_nodal_eval]
    simpa only [tailExplicitNumerator, Polynomial.eval_finsetSum, Polynomial.eval_monomial] using
      (tail_eval_check i).symm

/-- Evaluate a rational certificate polynomial at a real shifted ordinate. -/
private noncomputable def tailAt (v : ℝ) : Polynomial ℚ →+* ℝ :=
  Polynomial.eval₂RingHom (Rat.castHom ℝ) v

/-- Evaluating the full nodal denominator gives the original shifted denominator. -/
private theorem tail_at_den (v : ℝ) : tailAt v tailDen = gammaResolventTailDenominator v := by
  rw [tailDen, map_prod]
  norm_num only [tailAt, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_sub, Polynomial.eval₂_X,
    Polynomial.eval₂_C, Rat.coe_castHom, Fin.prod_univ_succ, tailNodes, Matrix.cons_val_zero,
    Matrix.cons_val_succ, Fin.prod_univ_zero, mul_one, Rat.cast_neg, Rat.cast_div, Rat.cast_ofNat,
    gammaResolventTailDenominator]
  ring

/-- Evaluating the coefficient certificate recovers the original positive real polynomial. -/
private theorem tail_at_explicit (v : ℝ) :
    tailAt v tailExplicitNumerator = gammaResolventTailPolynomial v := by
  rw [tailExplicitNumerator, map_sum]
  norm_num only [tailAt, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_monomial, Rat.coe_castHom,
    Fin.sum_univ_succ, tailCoeffs, Matrix.cons_val_zero, Matrix.cons_val_succ, Fin.sum_univ_zero,
    Fin.val_zero, Fin.val_succ, Rat.cast_div, Rat.cast_ofNat, gammaResolventTailPolynomial]
  ring

/-- Every shifted pole is negative, so its factor is nonzero at nonnegative shifts. -/
private theorem tail_node_factor_ne {v : ℝ} (hv : 0 ≤ v) (i : Fin 8) :
    v - (tailNodes i : ℝ) ≠ 0 := by
  have hi : tailNodes i < 0 := by fin_cases i <;> decide +kernel
  exact (sub_pos.mpr ((Rat.cast_lt_zero.mpr hi).trans_le hv)).ne'

/-- Cancelling a pole factor in the evaluated denominator gives the
evaluated product of all its other factors. -/
private theorem tail_at_except {v : ℝ} (hv : 0 ≤ v) (i : Fin 8) :
    tailAt v (tailFactorExcept i) = tailAt v tailDen / (v - (tailNodes i : ℝ)) := by
  have he : (Polynomial.X - Polynomial.C (tailNodes i)) * tailFactorExcept i = tailDen :=
    Finset.mul_prod_erase Finset.univ (fun j : Fin 8 ↦ Polynomial.X - Polynomial.C (tailNodes j))
      (Finset.mem_univ i)
  have he' := congrArg (tailAt v) he
  rw [map_mul] at he'
  have hi : tailAt v (Polynomial.X - Polynomial.C (tailNodes i)) = v - (tailNodes i : ℝ) := by
    simp only [tailAt, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_sub, Polynomial.eval₂_X,
      Polynomial.eval₂_C, Rat.coe_castHom]
  rw [hi] at he'
  rw [← he', mul_comm, mul_div_cancel_right₀ _ (tail_node_factor_ne hv i)]

/-- The original signed resolvent equals the sum of the eight nonzero
residues over their shifted linear factors. -/
private theorem tail_majorant_eq {t v : ℝ} (ht : t ^ 2 = 256 + v) :
    AnalyticNumberTheory.Gamma.gammaResolventMajorant t =
      ∑ i : Fin 8, (tailWeights i : ℝ) / (v - (tailNodes i : ℝ)) := by
  rw [AnalyticNumberTheory.Gamma.gammaResolventMajorant]
  norm_num only [AnalyticNumberTheory.Gamma.gammaResolventCoefficients, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, Fin.sum_univ_succ, Fin.sum_univ_zero, tailNodes, tailWeights,
    Matrix.cons_val_zero, Matrix.cons_val_succ, Rat.cast_mul, Rat.cast_div, Rat.cast_ofNat,
    Rat.cast_neg, Rat.cast_zero, ht]
  ring

/-- Evaluate the separated polynomial part and residue sum. Each cancellation
uses its individual nonvanishing linear factor. -/
private theorem tail_at_nodal {v : ℝ} (hv : 0 ≤ v) :
    tailAt v tailNodalNumerator =
      tailAt v tailDen *
        ((257 + v) * (∑ i : Fin 8, (tailWeights i : ℝ) / (v - (tailNodes i : ℝ))) - 1 / 40000) := by
  rw [tailNodalNumerator, map_add, map_mul, map_sum]
  have hC (q : ℚ) : tailAt v (Polynomial.C q) = (q : ℝ) := by
    simp only [tailAt, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C, Rat.coe_castHom]
  rw [hC]
  simp only [Rat.cast_sub, Rat.cast_sum, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat]
  have hr (i : Fin 8) :
    tailAt v (Polynomial.C (tailWeights i * (257 + tailNodes i)) * tailFactorExcept i) =
      tailAt v tailDen *
        ((257 + v) * ((tailWeights i : ℝ) / (v - (tailNodes i : ℝ))) - tailWeights i) := by
    rw [map_mul, hC, tail_at_except hv]
    simp only [Rat.cast_mul, Rat.cast_add, Rat.cast_ofNat]
    field_simp (discharger := exact tail_node_factor_ne hv i)
    ring
  simp only [hr, Finset.sum_sub_distrib, ← Finset.mul_sum]
  ring

/-- Reprove the exact cleared tail identity by evaluating the polynomial
equality certified at the poles and the degree-eight coefficient. -/
private theorem gamma_tail_nodal_identity (t v : ℝ) (he : t ^ 2 = 256 + v) (hv : 0 ≤ v) :
    gammaResolventTailDenominator v *
        ((1 + t ^ 2) * AnalyticNumberTheory.Gamma.gammaResolventMajorant t - 1 / 40000) =
      gammaResolventTailPolynomial v := by
  have hh := congrArg (tailAt v) tail_nodal_correct
  rw [tail_at_nodal hv, tail_at_den, tail_at_explicit, ← tail_majorant_eq he,
    show (257 : ℝ) + v = 1 + t ^ 2 by
      rw [he]; ring] at hh
  exact hh

/-- On the shifted tail, the Gamma resolvent exceeds the known rational
cutoff by a positive numerator over a positive denominator. Prove the
numerator identity using the eight nodal checks and its top coefficient. -/
theorem gammaResolvent_scaled_gt_nodal {t : ℝ} (ht : 256 ≤ t ^ 2) :
    (1 / 40000 : ℝ) < (1 + t ^ 2) * AnalyticNumberTheory.Gamma.gammaResolventMajorant t := by
  let v := t ^ 2 - 256
  have hv : 0 ≤ v := sub_nonneg.mpr ht
  have he : t ^ 2 = 256 + v := by
    dsimp only [v]; ring
  have hh := gamma_tail_nodal_identity t v he hv
  have hp := gammaResolvent_tail_polynomial_pos hv
  exact
    sub_pos.mp
      ((mul_pos_iff_of_pos_left (gammaResolvent_tail_denominator_pos hv)).mp (hh.symm ▸ hp))

end PseudoPrime.Analysis
