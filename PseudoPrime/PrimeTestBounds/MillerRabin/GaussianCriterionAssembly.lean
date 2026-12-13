/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.GaussianBridgeAffine
public import PseudoPrime.PrimeTestBounds.MillerRabin.GaussianCompressedCutoff
public import PseudoPrime.PrimeTestBounds.MillerRabin.GaussianUniformCells
public import PseudoPrime.PrimeTestBounds.MillerRabin.QuarterCriterion
public import PseudoPrime.PrimeTestBounds.MillerRabin.QuarterNonuniformLog8
public import PseudoPrime.PrimeTestBounds.MillerRabin.QuarterUniformTo663
import all PseudoPrime.PrimeTestBounds.MillerRabin.GaussianCompressedCutoff

/-! # Assembly of the Gaussian Miller–Rabin criterion -/

public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

private theorem quarter_max_le_gaussian (L : ℝ) :
    max 2 ((1 / 4 : ℝ) * L ^ 2) ≤ gaussianWitnessCutoff L := by
  exact max_le_max_left _ (le_max_left _ _)

/-- The quarter bound supplies the Gaussian witness below log 663 and for
all nonuniform odd composites. -/
theorem gaussian_quarter_witness {n : ℕ} (hn : 1 < n) (ho : Odd n) (hc : ¬n.Prime)
    (hGRH : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis)
    (hrange : Real.log n ≤ 663 ∨ ¬UniformKorseltTriple n) :
    HasRejectingPrime n (gaussianWitnessCutoff (Real.log n)) :=
  (quarter_witness_of_ukt hn ho hc hGRH fun hu ↦
        quarter_ukt_witness_to663 hn ho hc hu hGRH (hrange.resolve_right (not_not_intro hu))).mono
    (quarter_max_le_gaussian (Real.log n))

private theorem gaussian_prime_pass {n p : ℕ} (ho : Odd n) (hn : n.Prime) (hp : p.Prime)
    (hb : (p : ℝ) ≤ gaussianWitnessCutoff (Real.log n)) :
    PrimeTest.StrongMillerRabinPass n (p : ZMod n) := by
  exact
    prime_pass_of_log_sq ho hn hp
      (hb.trans
        ((gaussianCutoff_le_threeEleven (Real.log_natCast_nonneg n)).trans
          (max_le_max_left _ (by nlinarith only [sq_nonneg (Real.log n)]))))

/-- The Gaussian criterion implies the quadratic criterion with coefficient
9090/33659 by monotonicity of the cutoff. -/
theorem criterion_027007_of_gaussian {n : ℕ} (ho : Odd n)
    (hG :
      (∀ p : ℕ,
          p.Prime →
            (p : ℝ) ≤ gaussianWitnessCutoff (Real.log n) →
            PrimeTest.StrongMillerRabinPass n (p : ZMod n)) ↔
        n.Prime) :
    (∀ p : ℕ,
        p.Prime →
          (p : ℝ) ≤ max 2 ((9090 / 33659 : ℝ) * Real.log n ^ 2) →
          PrimeTest.StrongMillerRabinPass n (p : ZMod n)) ↔
      n.Prime := by
  refine ⟨fun h ↦ hG.mp (fun p hp hb ↦ h p hp (hb.trans ?_)), fun hn p hp hb ↦ ?_⟩
  · apply max_le_max_left
    apply max_le
    · nlinarith only [sq_nonneg (Real.log n)]
    · exact
        sub_le_self _
          (mul_nonneg (mul_nonneg (by norm_num only) (Real.log_natCast_nonneg n))
            (Real.exp_pos _).le)
  · exact
      prime_pass_of_log_sq ho hn hp
        (hb.trans (max_le_max_left _ (by nlinarith only [sq_nonneg (Real.log n)])))

/-- Under GRH, join the Gaussian witness ranges for an odd uniform Korselt
triple above log 663. The compressed prefix is supplied under GRH. Each tail uses its own cutoff,
which is then bounded by the target Gaussian cutoff. -/
theorem uniform_gaussian_witness_of_cutoff {n : ℕ} (hn : 1 < n) (ho : Odd n)
    (hu : UniformKorseltTriple n) (hL : 663 ≤ Real.log n)
    (hGRH : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis)
    (hbridge :
      UniformKorseltTriple n →
        9055 / 4 ≤ Real.log n →
        Real.log n ≤ 8000 → HasRejectingPrime n (gaussianBridgeScale (Real.log n) ^ 2))
    (htail :
      UniformKorseltTriple n →
        8000 ≤ Real.log n → HasRejectingPrime n (gaussianWitnessCutoff (Real.log n))) :
    HasRejectingPrime n (gaussianWitnessCutoff (Real.log n)) := by
  by_cases hLow : Real.log n ≤ 2657 / 4
  · exact gaussian_k137_witness hn ho hu hGRH ⟨hL, hLow⟩
  by_cases hHigh : Real.log n ≤ 9055 / 4
  · exact
      uniform_gaussian_cells hn ho hu hGRH (lt_of_not_ge hLow) hHigh
        (fun i hi ↦ gaussian_compressed_cutoff i hi.le)
  by_cases hb : Real.log n ≤ 8000
  · have ha := le_of_not_ge hHigh
    exact (hbridge hu ha hb).mono (gaussian_bridge_bound ha le_rfl)
  have ha := le_of_not_ge hb
  exact htail hu ha

/-- Reuse a tail already proved with the old Gaussian cutoff. -/
theorem uniform_gaussian_witness_of_tails {n : ℕ} (hn : 1 < n) (ho : Odd n)
    (hu : UniformKorseltTriple n) (hL : 663 ≤ Real.log n)
    (hGRH : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis)
    (hbridge :
      UniformKorseltTriple n →
        9055 / 4 ≤ Real.log n →
        Real.log n ≤ 8000 → HasRejectingPrime n (gaussianBridgeScale (Real.log n) ^ 2))
    (htail :
      UniformKorseltTriple n →
        8000 ≤ Real.log n →
        HasRejectingPrime n
          (max 2
            (max ((1 / 4 : ℝ) * Real.log n ^ 2)
              ((9090 / 33659 : ℝ) * Real.log n ^ 2 -
                8 * Real.log n * Real.exp (-(Real.log n / 1000000) ^ 2))))) :
    HasRejectingPrime n (gaussianWitnessCutoff (Real.log n)) := by
  apply uniform_gaussian_witness_of_cutoff hn ho hu hL hGRH hbridge
  intro h ha
  exact (htail h ha).mono (gaussian_old_cutoff_le ha)

/-- Compatibility form of the Gaussian range assembly with the compressed prefix supplied. -/
theorem uniform_gaussian_witness_of_ranges {n : ℕ} (hn : 1 < n) (ho : Odd n)
    (hu : UniformKorseltTriple n) (hL : 663 ≤ Real.log n)
    (hGRH : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis)
    (_hcell :
      UniformKorseltTriple n →
        2657 / 4 < Real.log n →
        ∀ i : Fin 166,
          gaussianCompressedLeft i ≤ Real.log n →
            Real.log n ≤ gaussianCompressedRight i →
            HasRejectingPrime n ((gaussianCompressedScale i * Real.log n / 2) ^ 2))
    (hbridge :
      UniformKorseltTriple n →
        9055 / 4 ≤ Real.log n →
        Real.log n ≤ 8000 → HasRejectingPrime n (gaussianBridgeScale (Real.log n) ^ 2))
    (htail :
      UniformKorseltTriple n →
        8000 ≤ Real.log n →
        HasRejectingPrime n
          (max 2
            (max ((1 / 4 : ℝ) * Real.log n ^ 2)
              ((9090 / 33659 : ℝ) * Real.log n ^ 2 -
                8 * Real.log n * Real.exp (-(Real.log n / 1000000) ^ 2))))) :
    HasRejectingPrime n (gaussianWitnessCutoff (Real.log n)) := by
  exact uniform_gaussian_witness_of_tails hn ho hu hL hGRH hbridge htail

/-- Combine a Gaussian witness for uniform triples above log 663 with
the quarter bound for the low and nonuniform cases. -/
theorem gaussian_criterion_of_uniform_witness {n : ℕ} (hn : 1 < n) (ho : Odd n)
    (hGRH : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis)
    (hu :
      UniformKorseltTriple n →
        663 ≤ Real.log n → HasRejectingPrime n (gaussianWitnessCutoff (Real.log n))) :
    (∀ p : ℕ,
        p.Prime →
          (p : ℝ) ≤ gaussianWitnessCutoff (Real.log n) →
          PrimeTest.StrongMillerRabinPass n (p : ZMod n)) ↔
      n.Prime := by
  refine ⟨fun hpass ↦ ?_, fun hp _ hprime hb ↦ gaussian_prime_pass ho hp hprime hb⟩
  by_contra hc
  have hw : HasRejectingPrime n (gaussianWitnessCutoff (Real.log n)) := by
    by_cases hlow : Real.log n ≤ 663 ∨ ¬UniformKorseltTriple n
    · exact gaussian_quarter_witness hn ho hc hGRH hlow
    exact
      hu (Classical.not_not.mp (fun h ↦ hlow (Or.inr h))) (le_of_not_ge (fun h ↦ hlow (Or.inl h)))
  obtain ⟨p, hp, hb, hf⟩ := hw
  exact hf (hpass p hp hb)

/-- The Gaussian criterion follows from the remaining compressed cells, the
affine K131 interval and the old Gaussian envelope on the final half-line.
The quarter bounds and the three K137 cells are supplied unconditionally under GRH. -/
theorem gaussian_criterion_of_uniform {n : ℕ} (hn : 1 < n) (ho : Odd n)
    (hGRH : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis)
    (hcell :
      UniformKorseltTriple n →
        2657 / 4 < Real.log n →
        ∀ i : Fin 166,
          gaussianCompressedLeft i ≤ Real.log n →
            Real.log n ≤ gaussianCompressedRight i →
            HasRejectingPrime n ((gaussianCompressedScale i * Real.log n / 2) ^ 2))
    (hbridge :
      UniformKorseltTriple n →
        9055 / 4 ≤ Real.log n →
        Real.log n ≤ 8000 → HasRejectingPrime n (gaussianBridgeScale (Real.log n) ^ 2))
    (htail :
      UniformKorseltTriple n →
        8000 ≤ Real.log n →
        HasRejectingPrime n
          (max 2
            (max ((1 / 4 : ℝ) * Real.log n ^ 2)
              ((9090 / 33659 : ℝ) * Real.log n ^ 2 -
                8 * Real.log n * Real.exp (-(Real.log n / 1000000) ^ 2))))) :
    (∀ p : ℕ,
        p.Prime →
          (p : ℝ) ≤ gaussianWitnessCutoff (Real.log n) →
          PrimeTest.StrongMillerRabinPass n (p : ZMod n)) ↔
      n.Prime := by
  exact
    gaussian_criterion_of_uniform_witness hn ho hGRH
      (fun hu hL ↦ uniform_gaussian_witness_of_ranges hn ho hu hL hGRH hcell hbridge htail)

end PseudoPrime.PrimeTestBounds.MillerRabin
