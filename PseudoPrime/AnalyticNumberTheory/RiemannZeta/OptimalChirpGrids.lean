/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalChirpBand
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSpectral

/-! # Five compact transform grids for the optimal sinc estimate -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- The five compact grids cover logarithmic heights 21 through 2120
with 1100 independent blocks. Only the numerical contracts are exposed. -/
@[expose]
def ChirpGrids : Prop :=
  ChirpBand 3500 112 2562 20600 899 21 6.612 15373000 ∧
    ChirpBand 5500 465 3809 19300 950 200 7.426 35279000 ∧
    ChirpBand 3500 347 2842 18200 1003 700 6.612 15373000 ∧
    ChirpBand 1335 112 1146 20400 905 1200 5.059 2659000 ∧
    ChirpBand 480 64 504 19600 938 1600 3.677 426000

/-- The explicit sample ceilings leave room for the interpolation
and zero displacement errors in every band. -/
theorem optimal_grids_of_chirp (h : ChirpGrids) : OptimalGrids := by
  obtain ⟨ha, hb, hc, hd, he⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact
      band_of_chirp ha (by decide) (by decide) (by norm_num only [Nat.cast_ofNat]) 458598
        (by decide) (by norm_num only) (by decide) (by norm_num only)
        (by norm_num only [Nat.cast_ofNat]) (by norm_num only [Nat.cast_ofNat])
  · exact
      band_of_chirp hb (by decide) (by decide) (by norm_num only [Nat.cast_ofNat]) 1904500
        (by decide) (by norm_num only) (by decide) (by norm_num only)
        (by norm_num only [Nat.cast_ofNat]) (by norm_num only [Nat.cast_ofNat])
  · exact
      band_of_chirp hc (by decide) (by decide) (by norm_num only [Nat.cast_ofNat]) 1421000
        (by decide) (by norm_num only) (by decide) (by norm_num only)
        (by norm_num only [Nat.cast_ofNat]) (by norm_num only [Nat.cast_ofNat])
  · exact
      band_of_chirp hd (by decide) (by decide) (by norm_num only [Nat.cast_ofNat]) 458400
        (by decide) (by norm_num only) (by decide) (by norm_num only)
        (by norm_num only [Nat.cast_ofNat]) (by norm_num only [Nat.cast_ofNat])
  · exact
      band_of_chirp he (by decide) (by decide) (by norm_num only [Nat.cast_ofNat]) 262080
        (by decide) (by norm_num only) (by decide) (by norm_num only)
        (by norm_num only [Nat.cast_ofNat]) (by norm_num only [Nat.cast_ofNat])

/-- The two optimal bounds for x ≥ 101 follow under RH from the
five finite transform certificates with the stated numerical parameters. -/
theorem psi_optimal_of_chirp (hRH : RiemannHypothesis) (h : ChirpGrids) {x : ℝ} (hx : 101 ≤ x) :
    |Chebyshev.psi x - x| / Real.sqrt x ≤
      min (leeNosalPsiLog (Real.log x) - psiOptimalMargin)
        (sincLogBound psiSincOptimal (Real.log x)) := by
  exact psi_optimal_of_formula hRH (optimal_grids_of_chirp h) hx

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
