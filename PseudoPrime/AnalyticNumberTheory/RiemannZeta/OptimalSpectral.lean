/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalBandSaving
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalExactMoments
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSignedAverage
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalMediumBudget
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalHighSieve
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalWindowBudget

/-! # Five phase bands and the signed spectral estimate -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- The five finite certificates needed for the optimal estimate.
Each existential hides the internal zero list and grid representation.
The first certificate also covers the low triangular window. -/
@[expose]
def OptimalGrids : Prop :=
  (∃ g : Fin 3500 → ℝ, BandData g 21 200 6.612 1.25 15373000) ∧
    (∃ g : Fin 5500 → ℝ, BandData g 200 700 7.426 1.26 35279000) ∧
    (∃ g : Fin 3500 → ℝ, BandData g 700 1200 6.612 1.25 15373000) ∧
    (∃ g : Fin 1335 → ℝ, BandData g 1200 1600 5.059 1.29 2659000) ∧
    (∃ g : Fin 480 → ℝ, BandData g 1600 2120 3.677 1.17 426000)

/-- Select the appropriate certificate at the actual logarithmic
height. Each row pays for the full 0.001 in phase drift, and the
last interval requires no grid once log x reaches 2120. -/
theorem grid_saving_eventually (hRH : RiemannHypothesis) (hg : OptimalGrids) {x K σ : ℝ}
    (hx : 0 < x) (hl : 43 ≤ Real.log x) (hk : K ∈ Set.Icc (0.38 : ℝ) 0.4) (hs : σ = 1 ∨ σ = -1) :
    let H := Real.log x / (2 * Real.pi * K) / Real.sqrt x
    ∀ᶠ R in Filter.atTop,
      gridSaving (Real.log x) ≤ ∑ ρ ∈ zerosUpTo R, windowSaving (Real.log x) H σ ρ := by
  intro H
  have h {n : ℕ} {A B M P D G : ℝ} (hn : n ≤ 5500) (hc : ∃ g : Fin n → ℝ, BandData g A B M P D)
    (ha : A ≤ Real.log x) (hb : Real.log x ≤ B) (he : G ≤ M - P - 0.001) :
    ∀ᶠ R in Filter.atTop, G ≤ ∑ ρ ∈ zerosUpTo R, windowSaving (Real.log x) H σ ρ := by
    obtain ⟨g, hd⟩ := hc
    exact (band_saving_eventually hRH hd hn hx hl hk hs ha hb).mono fun _ hu ↦ he.trans hu
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := hg
  by_cases hu : 2120 ≤ Real.log x
  · exact high_saving_eventually hRH (kernel_scale_range hx hl hk).1.1 hs hu
  rw [gridSaving]
  split
  next ha => exact h (by decide) h₁ (by linarith only [hl]) ha (by norm_num only)
  next ha =>
    split
    next hb => exact h (by decide) h₂ (le_of_not_ge ha) hb.le (by norm_num only)
    next hb =>
      split
      next hc => exact h (by decide) h₃ (le_of_not_gt hb) hc.le (by norm_num only)
      next hc =>
        split
        next hd => exact h (by decide) h₄ (le_of_not_gt hc) hd.le (by norm_num only)
        next hd =>
          rw [ite_eq_left (lt_of_not_ge hu)]
          exact h (by decide) h₅ (le_of_not_gt hd) (le_of_not_ge hu) (by norm_num only)

/-- Combine the finite signed formula and the certified saving at
one common cutoff. The reciprocal anchor improvement is retained. -/
theorem window_formula_bound (hRH : RiemannHypothesis) {x K σ : ℝ} (hx : 0 < x)
    (hl : 43 ≤ Real.log x) (hk : K ∈ Set.Icc (0.38 : ℝ) 0.4) (hs : σ = 1 ∨ σ = -1)
    (hg :
      ∀ᶠ R in Filter.atTop,
        gridSaving (Real.log x) ≤
          ∑ ρ ∈ zerosUpTo R,
            windowSaving (Real.log x) (Real.log x / (2 * Real.pi * K) / Real.sqrt x) σ ρ) :
    densityAverage (windowError x (Real.log x / (2 * Real.pi * K)) σ) ≤
      spectralMain (Real.log x) K + 0.00999 - gridSaving (Real.log x) - 0.0307 := by
  obtain ⟨R, hr, he, hu⟩ :=
    ((Filter.eventually_ge_atTop (0 : ℝ)).and
        ((signed_density_bound hRH hx hl hk hs).and hg)).exists
  have hb :=
    window_phase_bound hRH exact_kernel_moments hx hl hk hr hs (Finset.Subset.refl (zerosUpTo R))
  dsimp only at hb
  simp only [signedPhases] at he
  linarith only [he, hb, hu]

/-- The two Mellin identities, finite grids and signed formula
supply the spectral estimate for both window scales. -/
theorem window_spectral_of_formula (hRH : RiemannHypothesis) (hg : OptimalGrids) {x K : ℝ}
    (hx : 0 < x) (hl : 43 ≤ Real.log x) (hk : K ∈ Set.Icc (0.38 : ℝ) 0.4) : WindowSpectral x K := by
  intro σ hs
  exact
    (window_formula_bound hRH hx hl hk hs (grid_saving_eventually hRH hg hx hl hk hs)).trans
      (sub_le_self _ (by norm_num only))

/-- Above the last grid endpoint the formula and the two Mellin
identities suffice for the spectral side without any grid hypothesis. -/
theorem window_spectral_high (hRH : RiemannHypothesis) {x : ℝ} (hx : 0 < x)
    (hl : 2120 ≤ Real.log x) : WindowSpectral x 0.38 := by
  have ha : 43 ≤ Real.log x := by linarith only [hl]
  have hk : (0.38 : ℝ) ∈ Set.Icc (0.38 : ℝ) 0.4 := ⟨le_rfl, by norm_num only⟩
  intro σ hs
  exact
    (window_formula_bound hRH hx ha hk hs
          (high_saving_eventually hRH (kernel_scale_range hx ha hk).1.1 hs hl)).trans
      (sub_le_self _ (by norm_num only))

/-- For x ≥ 101 with log x ≥ 2120 the two optimal bounds follow
from RH alone. The spectral estimate needs no selected zero pairs,
and the high sieve follows from the dyadic rectangle estimates. -/
theorem psi_optimal_high (hRH : RiemannHypothesis) {x : ℝ} (hx : 101 ≤ x) (hl : 2120 ≤ Real.log x) :
    |Chebyshev.psi x - x| / Real.sqrt x ≤
      min (leeNosalPsiLog (Real.log x) - psiOptimalMargin)
        (sincLogBound psiSincOptimal (Real.log x)) := by
  have hp : 0 < x := by linarith only [hx]
  have ht : 280 ≤ Real.log x := by linarith only [hl]
  refine le_min (psi_optimal_of_RH hRH hx) ?_
  exact
    (window_absolute hp (by linarith only [ht]) le_rfl (high_eta_lower ht)
          (high_backward_sieve hp ht) (window_spectral_high hRH hp hl)).trans
      (high_averaged_le optimal_moments ht)

/-- Under RH the five finite grids suffice for the two optimal
bounds for all x ≥ 101. Both backward sieve estimates are proved
independently of the grids and RH. -/
theorem psi_optimal_of_formula (hRH : RiemannHypothesis) (hg : OptimalGrids) {x : ℝ}
    (hx : 101 ≤ x) :
    |Chebyshev.psi x - x| / Real.sqrt x ≤
      min (leeNosalPsiLog (Real.log x) - psiOptimalMargin)
        (sincLogBound psiSincOptimal (Real.log x)) := by
  obtain ⟨g, hfirst⟩ := hg.1
  have hp : 0 < x := by linarith only [hx]
  apply psi_optimal_of_windows hRH hx hfirst
  · intro hl _
    exact
      ⟨medium_backward_sieve hp hl,
        window_spectral_of_formula hRH hg hp hl ⟨by norm_num only, le_rfl⟩⟩
  · intro hl
    exact
      ⟨high_backward_sieve hp hl,
        window_spectral_of_formula hRH hg hp (by linarith only [hl]) ⟨le_rfl, by norm_num only⟩⟩

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
