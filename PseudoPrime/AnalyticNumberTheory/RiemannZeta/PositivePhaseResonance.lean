/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.PositiveSineMass
public import PseudoPrime.Analysis.PhaseLagEstimate
public import PseudoPrime.Analysis.PhaseMassEstimate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Large values of the positive zeta phase without separation -/

@[expose] public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- Under RH and log T ≥ 20 the top-band inequality makes the
total sine mass strictly positive. Every individual weight is
nonnegative, so the moment inequality applies. -/
private theorem positiveSineMass_pos (hRH : RiemannHypothesis) {T : ℝ} (ht : 0 < T)
    (hu : 20 ≤ Real.log T) : 0 < positiveSineMass T := by
  have hw := mul_pos ht (show 0 < Real.log T by linarith only [hu])
  have he := div_nonneg (div_nonneg zero_le_two ht.le) zero_le_two
  exact
    lt_of_lt_of_le
      (mul_pos (mul_pos (by norm_num only) hw) (add_pos_of_pos_of_nonneg zero_lt_one he))
      (positiveSineMass_lower hRH ht hu)

/-- Use the distinct positive zeros up to T with their analytic
multiplicities. Under RH, at log T ≥ 20 the centered secant yields
an actual phase sum near dq, with no separate correction term. -/
private theorem exists_phase_moment (hRH : RiemannHypothesis) {T : ℝ} (ht : 0 < T)
    (hu : 20 ≤ Real.log T) (q : ℝ) (k : ℕ) :
    ∃ d : ℕ,
      1 ≤ d ∧
        d ≤ Analysis.phaseLagLimit (2 * (positiveZeros T).card) k ∧
        ∃ z ∈ Set.Icc (d * q - 2 / T) (d * q + 2 / T),
          positiveSineMass T ^ (k * 2) <
            (Analysis.phaseLagLimit (2 * (positiveZeros T).card) k : ℝ) *
              ((1 + 2 / T / 2) * |positivePhaseSum (Real.exp z) T|) ^ (k * 2) := by
  have hs := positiveSineMass_pos hRH ht hu
  rw [positiveSineMass, ← Finset.sum_coe_sort] at hs
  have ho :=
    Analysis.exists_phaseWaveSum_power
      (fun ρ : positiveZeros T => (riemannZetaZeroMultiplicity ρ.val : ℝ)) (fun ρ => ρ.val.im) q
      (div_pos zero_lt_two ht) (fun ρ => positiveSine_nonneg ht ρ.property) hs k
  rw [Fintype.card_coe] at ho
  obtain ⟨d, hd, hb, z, hz, hm⟩ := ho
  refine ⟨d, hd, hb, z, hz, ?_⟩
  rw [positivePhaseSum_exp hRH ht.le, positiveSineMass, ← Finset.sum_coe_sort]
  exact hm

/-- For positive T with log T ≥ 20 set W = T log T. On RH, for
any real step q and integer 1 ≤ k ≤ W/32, some integer d between
1 and 2(W/k)^k has a z within 2/T of dq where the positive phase
at exp z exceeds √(Wk)/25 in magnitude. The binomial lag and mass
bounds allow coincident ordinates and arbitrary multiplicities. -/
theorem exists_positivePhase_large (hRH : RiemannHypothesis) {T : ℝ} (ht : 0 < T)
    (hu : 20 ≤ Real.log T) (q : ℝ) {k : ℕ} (hk : 0 < k) (hs : 32 * (k : ℝ) ≤ T * Real.log T) :
    ∃ d : ℕ,
      1 ≤ d ∧
        (d : ℝ) ≤ 2 * (T * Real.log T / k) ^ k ∧
        ∃ z ∈ Set.Icc (d * q - 2 / T) (d * q + 2 / T),
          Real.sqrt (T * Real.log T * k) / 25 < |positivePhaseSum (Real.exp z) T| := by
  have hn : ((2 * (positiveZeros T).card : ℕ) : ℝ) ≤ T * Real.log T / 3 := by
    rw [Nat.cast_mul, Nat.cast_two]
    linarith only [positiveZeros_card_six hRH ht hu]
  have hl := Analysis.phaseLagLimit_le hn hk hs
  obtain ⟨d, hd, hb, z, hz, hm⟩ := exists_phase_moment hRH ht hu q k
  refine ⟨d, hd, (Nat.cast_le.mpr hb).trans hl, z, hz, ?_⟩
  have hw := mul_nonneg ht.le (show 0 ≤ Real.log T by linarith only [hu])
  exact
    Analysis.phase_mass_lt hw
      (add_nonneg zero_le_one (div_nonneg (div_nonneg zero_le_two ht.le) zero_le_two))
      (abs_nonneg _) hk hl (positiveSineMass_lower hRH ht hu) hm

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
