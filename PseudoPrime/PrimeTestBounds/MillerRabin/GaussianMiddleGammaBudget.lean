/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.GaussianMiddleGammaPoly
public import PseudoPrime.PrimeTestBounds.MillerRabin.GaussianMiddleGammaUniform

/-! # Constant Gamma budgets for the direct middle contours -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The K141 Gamma contour is bounded by its uniform polynomial budget,
the explicit low-pole terms, and the certified approximation allowance. -/
public theorem middle_k141_gamma_contour_cap {x : ℝ} (hx : 20 ≤ x) (hx' : x ≤ 25) :
    let a : ℝ := 2
    let b : ℝ := 7 / 2
    let ha : 1 / 2 < a := by norm_num only [a]
    let r := fun t : ℝ ↦ ((9 / 16 : ℝ) : ℂ) + Complex.I * t
    let l := fun t : ℝ ↦ ((-(9 / 16) : ℝ) : ℂ) + Complex.I * t
    let F := fun s ↦
      ∑ i ∈ Finset.Ico 3 32,
        ((middleK141Kernel ^ 2).coeff (31 - i) : ℂ) *
          (LLS.PaperStatements.shiftedPoleKernel (max 1 i) a b (le_max_left _ _) ha).function s
    let W := fun s : ℂ ↦ F s * Complex.exp (s * (x : ℂ))
    let z := b + x
    let D := ((1 / (2 * Real.pi) : ℝ) : ℂ)
    let κ := (middleK141Norm : ℝ)
    κ *
        ((D * (∫ t : ℝ, logDeriv Complex.Gammaℝ (r t + 1 / 2) * W (r t))).re +
          (D * (∫ t : ℝ, logDeriv Complex.Gammaℝ (1 / 2 - l t) * W (l t))).re) ≤
      k141GammaCap z -
          κ *
            (Real.exp (-(1 / 2) * z) * (middleK141Kernel.eval₂ (Rat.castHom ℝ) (a - 1 / 2)) ^ 2 /
              (a - 1 / 2) ^ 32) -
          κ *
            (Real.exp (-(5 / 2) * z) * (middleK141Kernel.eval₂ (Rat.castHom ℝ) (-(1 / 2))) ^ 2 /
              (-(1 / 2) : ℝ) ^ 32) +
        1 / 10 ^ 6 := by
  intro a b ha r l F W z D κ
  have hz : z ∈ Set.Icc (47 / 2) (57 / 2) := by
    dsimp only [z, b]
    exact ⟨by linarith only [hx], by linarith only [hx']⟩
  have h := middle_k141_gamma_upper_le hx hx'
  have hcap := middle_k141_gamma_uniform_le hz
  dsimp only [r, l, F, W, z, D, κ, a, b] at h hcap ⊢
  linarith only [h, hcap]

end PseudoPrime.PrimeTestBounds.MillerRabin
