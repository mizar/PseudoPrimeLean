/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.GaussianK141GammaEndpoints
public import PseudoPrime.PrimeTestBounds.MillerRabin.GaussianK141GammaCurvature
public import PseudoPrime.PrimeTestBounds.MillerRabin.GaussianDecayCellUpper
import Mathlib.Tactic.FinCases

/-! # Uniform middle Gamma bounds from the checked cells -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Unit-width curvature in a translated rational row is the physical curvature. -/
private theorem translated_curv (P : Polynomial ℚ) (o : ℚ) (r t : ℝ) :
    (gaussianLocalCurv ((P.comp (Polynomial.X + Polynomial.C o)).map (Rat.castHom ℝ)) r 1).eval t =
      (gaussianDecayDeriv r (gaussianDecayDeriv r (P.map (Rat.castHom ℝ)))).eval (t + (o : ℝ)) := by
  simpa only [Polynomial.map_comp, Polynomial.map_add, Polynomial.map_X, Polynomial.map_C,
    Rat.coe_castHom, Polynomial.C_1, mul_one] using
    gaussian_local_curv_eval (P.map (Rat.castHom ℝ)) r (o : ℝ) 1 t one_ne_zero

/-- Bound the normalized K141 Gamma term by the cell containing its physical cutoff. -/
public noncomputable def k141GammaCap (z : ℝ) : ℝ :=
  if z < 26 then 23 / 100 else 6 / 1000

/-- Both Gamma cell caps fit the original uniform allowance. -/
public theorem k141_gamma_cap_le (z : ℝ) : k141GammaCap z ≤ 23 / 100 := by
  unfold k141GammaCap
  split <;> norm_num only

/-- The normalized K141 upper Gamma term satisfies the cap for its cell. -/
public theorem middle_k141_gamma_uniform_le {z : ℝ} (hz : z ∈ Set.Icc (47 / 2) (57 / 2)) :
    (middleK141Norm : ℝ) * Real.exp (-2 * z) *
        ((middleGammaUpperPoly middleK141Profile middleK141GammaRow).map (Rat.castHom ℝ)).eval z ≤
      k141GammaCap z := by
  let P := middleGammaUpperPoly middleK141Profile middleK141GammaRow
  have hκ : 0 ≤ (middleK141Norm : ℝ) := Rat.cast_nonneg.mpr (by decide +kernel)
  have hcurv (i : Fin 2) (w : ℝ) (hl : (5 / 2) * (i.val : ℝ) ≤ w - 47 / 2)
    (hr : w - 47 / 2 ≤ middleK141LocalRight i) :
    (middleK141Norm : ℝ) * Real.exp (-2 * w) *
        |(gaussianDecayDeriv 2 (gaussianDecayDeriv 2 (P.map (Rat.castHom ℝ)))).eval w| ≤
      (middleK141GammaCurvCap i : ℝ) / 10 ^ 6 := by
    have h := middle_k141_gamma_curv_le i hl hr
    dsimp only [P] at ⊢
    simp only [translated_curv, Rat.cast_div, Rat.cast_ofNat, sub_add_cancel, add_sub_cancel] at h
    exact h
  have h₀ := middle_k141_gamma_endpoint_le 0
  have h₁ := middle_k141_gamma_endpoint_le 1
  have h₂ := middle_k141_gamma_endpoint_le 2
  change
    (middleK141Norm : ℝ) * Real.exp (-2 * (47 / 2)) * (P.map (Rat.castHom ℝ)).eval (47 / 2) ≤
      12502 / 10 ^ 6 at h₀
  have h₁' :
    (middleK141Norm : ℝ) * Real.exp (-2 * 26) * (P.map (Rat.castHom ℝ)).eval 26 ≤ 69 / 10 ^ 6 := by
    change
      (middleK141Norm : ℝ) * Real.exp (-2 * (52 / 2)) * (P.map (Rat.castHom ℝ)).eval (52 / 2) ≤
        69 / 10 ^ 6 at h₁
    norm_num only at h₁ ⊢
    exact h₁
  change
    (middleK141Norm : ℝ) * Real.exp (-2 * (57 / 2)) * (P.map (Rat.castHom ℝ)).eval (57 / 2) ≤
      6 / 10 ^ 6 at h₂
  by_cases hz' : z < 26
  · have h :=
      gaussian_decay_cell_upper (P.map (Rat.castHom ℝ)) (r := 2) (a := 47 / 2) (b := 26) (M :=
        266046 / 10 ^ 6) (m := 12502 / 10 ^ 6) ⟨hz.1, hz'.le⟩ hκ (by norm_num only) h₀
        (h₁'.trans (show (69 : ℝ) / 10 ^ 6 ≤ 12502 / 10 ^ 6 by norm_num only))
        (fun w hw ↦ by
          have hc :=
            hcurv 0 w
              (by
                change (5 / 2 : ℝ) * (0 : ℕ) ≤ w - 47 / 2
                norm_num only [Nat.cast_zero, mul_zero]
                linarith only [hw.1])
              (by
                change w - 47 / 2 ≤ 5 / 2; linarith only [hw.2])
          simpa only [middleK141GammaCurvCap, Matrix.cons_val_zero, Nat.cast_ofNat] using hc)
    exact
      h.trans
        (by
          rw [k141GammaCap, ite_eq_left hz']; norm_num only)
  · have h :=
      gaussian_decay_cell_upper (P.map (Rat.castHom ℝ)) (r := 2) (a := 26) (b := 57 / 2) (M :=
        6411 / 10 ^ 6) (m := 69 / 10 ^ 6) ⟨le_of_not_gt hz', hz.2⟩ hκ (by norm_num only) h₁'
        (h₂.trans (by norm_num only))
        (fun w hw ↦ by
          have hc :=
            hcurv 1 w
              (by
                norm_num only [Fin.val_one, Nat.cast_one, mul_one]; linarith only [hw.1])
              (by
                change w - 47 / 2 ≤ 5; linarith only [hw.2])
          simpa only [middleK141GammaCurvCap, Matrix.cons_val_one, Matrix.cons_val_zero,
            Nat.cast_ofNat] using hc)
    exact
      h.trans
        (by
          rw [k141GammaCap, ite_eq_right hz']; norm_num only)

end PseudoPrime.PrimeTestBounds.MillerRabin
