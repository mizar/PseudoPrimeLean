/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.GaussianBridgeAffine
public import PseudoPrime.PrimeTestBounds.MillerRabin.GaussianCompressedCutoff
public import PseudoPrime.PrimeTestBounds.MillerRabin.GaussianK197LateWitness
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

set_option linter.longDeclaration.maxLines 1820 in
/-- For a uniform Korselt triple in the compressed interval above the K137 cells, use the
certified witness at the scale of its cell. The cutoff comparison is needed only for cells
whose left endpoint is strictly below the input logarithm. The right endpoint of each cell
is handled by that cell before proceeding to the next. -/
theorem uniform_gaussian_cells {n : ℕ} {X : ℝ} (hn : 1 < n) (ho : Odd n)
    (hu : UniformKorseltTriple n) (hGRH : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis)
    (hLow : 2657 / 4 < Real.log n) (hHigh : Real.log n ≤ 9055 / 4)
    (hcell :
      ∀ i : Fin 166,
        gaussianCompressedLeft i < Real.log n →
          (gaussianCompressedScale i * Real.log n / 2) ^ 2 ≤ X) :
    HasRejectingPrime n X := by
  by_cases hk197 : Real.log n ≤ 2659 / 4
  · have hw := gaussian_k197_first_witness hn ho hu hGRH ⟨hLow.le, hk197⟩
    have hcut :=
      hcell 3
        (by
          change ((2657 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) < Real.log n
          simpa only [Nat.cast_ofNat, Nat.cast_one, div_one] using (hLow))
    exact HasRejectingPrime.mono hw hcut
  by_cases hk197₂ : Real.log n ≤ 2661 / 4
  · have hw := gaussian_k197_second_witness hn ho hu hGRH ⟨le_of_not_ge hk197, hk197₂⟩
    have hcut :=
      hcell 4
        (by
          change ((2659 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) < Real.log n
          simpa only [Nat.cast_ofNat, Nat.cast_one, div_one] using (lt_of_not_ge hk197))
    exact HasRejectingPrime.mono hw hcut
  by_cases hk197₃ : Real.log n ≤ 2665 / 4
  · have hw := gaussian_k197_third_witness hn ho hu hGRH ⟨le_of_not_ge hk197₂, hk197₃⟩
    have hcut :=
      hcell 5
        (by
          change ((2661 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) < Real.log n
          simpa only [Nat.cast_ofNat, Nat.cast_one, div_one] using (lt_of_not_ge hk197₂))
    exact HasRejectingPrime.mono hw hcut
  by_cases hk197₄ : Real.log n ≤ 2669 / 4
  · have hw := gaussian_k197_fourth_witness hn ho hu hGRH ⟨le_of_not_ge hk197₃, hk197₄⟩
    have hcut :=
      hcell 6
        (by
          change ((2665 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) < Real.log n
          simpa only [Nat.cast_ofNat, Nat.cast_one, div_one] using (lt_of_not_ge hk197₃))
    exact HasRejectingPrime.mono hw hcut
  by_cases hk197₅ : Real.log n ≤ 2671 / 4
  · have hw := gaussian_k197_cell5_witness hn ho hu hGRH ⟨le_of_not_ge hk197₄, hk197₅⟩
    have hcut :=
      hcell 7
        (by
          change ((2669 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) < Real.log n
          simpa only [Nat.cast_ofNat, Nat.cast_one, div_one] using (lt_of_not_ge hk197₄))
    exact HasRejectingPrime.mono hw hcut
  by_cases hk197₆ : Real.log n ≤ 2675 / 4
  · have hw := gaussian_k197_cell6_witness hn ho hu hGRH ⟨le_of_not_ge hk197₅, hk197₆⟩
    have hcut :=
      hcell 8
        (by
          change ((2671 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) < Real.log n
          simpa only [Nat.cast_ofNat, Nat.cast_one, div_one] using (lt_of_not_ge hk197₅))
    exact HasRejectingPrime.mono hw hcut
  by_cases hk197₇ : Real.log n ≤ 2679 / 4
  · have hw := gaussian_k197_cell7_witness hn ho hu hGRH ⟨le_of_not_ge hk197₆, hk197₇⟩
    have hcut :=
      hcell 9
        (by
          change ((2675 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) < Real.log n
          simpa only [Nat.cast_ofNat, Nat.cast_one, div_one] using (lt_of_not_ge hk197₆))
    exact HasRejectingPrime.mono hw hcut
  by_cases hk197₈ : Real.log n ≤ 2683 / 4
  · have hw := gaussian_k197_cell8_witness hn ho hu hGRH ⟨le_of_not_ge hk197₇, hk197₈⟩
    have hcut :=
      hcell 10
        (by
          change ((2679 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) < Real.log n
          simpa only [Nat.cast_ofNat, Nat.cast_one, div_one] using (lt_of_not_ge hk197₇))
    exact HasRejectingPrime.mono hw hcut
  by_cases hk197₉ : Real.log n ≤ 2685 / 4
  · have hw := gaussian_k197_cell9_witness hn ho hu hGRH ⟨le_of_not_ge hk197₈, hk197₉⟩
    have hcut :=
      hcell 11
        (by
          change ((2683 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) < Real.log n
          simpa only [Nat.cast_ofNat, Nat.cast_one, div_one] using (lt_of_not_ge hk197₈))
    exact HasRejectingPrime.mono hw hcut
  by_cases hk197₁₀ : Real.log n ≤ 2686 / 4
  · have hw := gaussian_k197_cell10_witness hn ho hu hGRH ⟨le_of_not_ge hk197₉, hk197₁₀⟩
    have hcut :=
      hcell 12
        (by
          change ((2685 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) < Real.log n
          simpa only [Nat.cast_ofNat, Nat.cast_one, div_one] using (lt_of_not_ge hk197₉))
    exact HasRejectingPrime.mono hw hcut
  by_cases hk197₁₁ : Real.log n ≤ 672
  · have hlo : (1343 / 2 : ℝ) ≤ Real.log n := by linarith only [le_of_not_ge hk197₁₀]
    have hw := gaussian_k197_cell11_witness hn ho hu hGRH ⟨hlo, hk197₁₁⟩
    have hcut :=
      hcell 13
        (by
          change ((1343 : ℕ) : ℝ) / ((2 : ℕ) : ℝ) < Real.log n
          linarith only [lt_of_not_ge hk197₁₀])
    exact HasRejectingPrime.mono hw hcut
  by_cases hk197₁₂ : Real.log n ≤ 673
  · have hw := gaussian_k197_cell12_witness hn ho hu hGRH ⟨le_of_not_ge hk197₁₁, hk197₁₂⟩
    have hcut :=
      hcell 14
        (by
          change ((672 : ℕ) : ℝ) / ((1 : ℕ) : ℝ) < Real.log n
          simpa only [Nat.cast_ofNat, Nat.cast_one, div_one] using (lt_of_not_ge hk197₁₁))
    exact HasRejectingPrime.mono hw hcut
  by_cases hk197₁₃ : Real.log n ≤ (1347 / 2)
  · have hlo : (673 : ℝ) / 1 ≤ Real.log n := by linarith only [le_of_not_ge hk197₁₂]
    have hw := gaussian_k197_cell13_witness hn ho hu hGRH ⟨by linarith only [hlo], hk197₁₃⟩
    have hcut :=
      hcell 15
        (by
          change ((673 : ℕ) : ℝ) / ((1 : ℕ) : ℝ) < Real.log n
          simpa only [Nat.cast_ofNat, Nat.cast_one, div_one] using (lt_of_not_ge hk197₁₂))
    exact HasRejectingPrime.mono hw hcut
  by_cases hk197₁₄ : Real.log n ≤ 674
  · have hlo : (1347 : ℝ) / 2 ≤ Real.log n := by linarith only [le_of_not_ge hk197₁₃]
    have hw := gaussian_k197_cell14_witness hn ho hu hGRH ⟨by linarith only [hlo], hk197₁₄⟩
    have hcut :=
      hcell 16
        (by
          change ((1347 : ℕ) : ℝ) / ((2 : ℕ) : ℝ) < Real.log n
          simpa only [Nat.cast_ofNat, Nat.cast_one, div_one] using (lt_of_not_ge hk197₁₃))
    exact HasRejectingPrime.mono hw hcut
  by_cases hk197₁₅ : Real.log n ≤ (1349 / 2)
  · have hlo : (674 : ℝ) / 1 ≤ Real.log n := by linarith only [le_of_not_ge hk197₁₄]
    have hw := gaussian_k197_cell15_witness hn ho hu hGRH ⟨by linarith only [hlo], hk197₁₅⟩
    have hcut :=
      hcell 17
        (by
          change ((674 : ℕ) : ℝ) / ((1 : ℕ) : ℝ) < Real.log n
          simpa only [Nat.cast_ofNat, Nat.cast_one, div_one] using (lt_of_not_ge hk197₁₄))
    exact HasRejectingPrime.mono hw hcut
  by_cases hk197₁₆ : Real.log n ≤ (1351 / 2)
  · have hlo : (1349 : ℝ) / 2 ≤ Real.log n := by linarith only [le_of_not_ge hk197₁₅]
    have hw := gaussian_k197_cell16_witness hn ho hu hGRH ⟨by linarith only [hlo], hk197₁₆⟩
    have hcut :=
      hcell 18
        (by
          change ((1349 : ℕ) : ℝ) / ((2 : ℕ) : ℝ) < Real.log n
          simpa only [Nat.cast_ofNat, Nat.cast_one, div_one] using (lt_of_not_ge hk197₁₅))
    exact HasRejectingPrime.mono hw hcut
  by_cases hk197₁₇ : Real.log n ≤ 676
  · have hlo : (1351 : ℝ) / 2 ≤ Real.log n := by linarith only [le_of_not_ge hk197₁₆]
    have hw := gaussian_k197_cell17_witness hn ho hu hGRH ⟨by linarith only [hlo], hk197₁₇⟩
    have hcut :=
      hcell 19
        (by
          change ((1351 : ℕ) : ℝ) / ((2 : ℕ) : ℝ) < Real.log n
          simpa only [Nat.cast_ofNat, Nat.cast_one, div_one] using (lt_of_not_ge hk197₁₆))
    exact HasRejectingPrime.mono hw hcut
  by_cases hk197₁₈ : Real.log n ≤ (2705 / 4)
  · have hlo : (676 : ℝ) / 1 ≤ Real.log n := by linarith only [le_of_not_ge hk197₁₇]
    have hw := gaussian_k197_cell18_witness hn ho hu hGRH ⟨by linarith only [hlo], hk197₁₈⟩
    have hcut :=
      hcell 20
        (by
          change ((676 : ℕ) : ℝ) / ((1 : ℕ) : ℝ) < Real.log n
          simpa only [Nat.cast_ofNat, Nat.cast_one, div_one] using (lt_of_not_ge hk197₁₇))
    exact HasRejectingPrime.mono hw hcut
  by_cases hk197₁₉ : Real.log n ≤ (1353 / 2)
  · have hlo : (2705 : ℝ) / 4 ≤ Real.log n := by linarith only [le_of_not_ge hk197₁₈]
    have hw := gaussian_k197_cell19_witness hn ho hu hGRH ⟨by linarith only [hlo], hk197₁₉⟩
    have hcut :=
      hcell 21
        (by
          change ((2705 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) < Real.log n
          simpa only [Nat.cast_ofNat, Nat.cast_one, div_one] using (lt_of_not_ge hk197₁₈))
    exact HasRejectingPrime.mono hw hcut
  by_cases hk197₂₀ : Real.log n ≤ 677
  · have hlo : (1353 : ℝ) / 2 ≤ Real.log n := by linarith only [le_of_not_ge hk197₁₉]
    have hw := gaussian_k197_cell20_witness hn ho hu hGRH ⟨by linarith only [hlo], hk197₂₀⟩
    have hcut :=
      hcell 22
        (by
          change ((1353 : ℕ) : ℝ) / ((2 : ℕ) : ℝ) < Real.log n
          simpa only [Nat.cast_ofNat, Nat.cast_one, div_one] using (lt_of_not_ge hk197₁₉))
    exact HasRejectingPrime.mono hw hcut
  by_cases h21 : Real.log n ≤ (1355 / 2)
  · have hlo := le_of_not_ge hk197₂₀
    have hw := gaussian_k197_cell21_witness hn ho hu hGRH ⟨by linarith only [hlo], h21⟩
    have hcut :=
      hcell 23
        (by
          change ((677 : ℕ) : ℝ) / ((1 : ℕ) : ℝ) < Real.log n
          simpa only [Nat.cast_ofNat, Nat.cast_one, div_one] using (lt_of_not_ge hk197₂₀))
    exact HasRejectingPrime.mono hw hcut
  by_cases h22 : Real.log n ≤ 678
  · have hlo := le_of_not_ge h21
    have hw := gaussian_k197_cell22_witness hn ho hu hGRH ⟨by linarith only [hlo], h22⟩
    have hcut :=
      hcell 24
        (by
          change ((1355 : ℕ) : ℝ) / ((2 : ℕ) : ℝ) < Real.log n
          simpa only [Nat.cast_ofNat, Nat.cast_one, div_one] using (lt_of_not_ge h21))
    exact HasRejectingPrime.mono hw hcut
  by_cases h23 : Real.log n ≤ (1357 / 2)
  · have hlo := le_of_not_ge h22
    have hw := gaussian_k197_cell23_witness hn ho hu hGRH ⟨hlo, h23⟩
    have hcut :=
      hcell 25
        (by
          change ((678 : ℕ) : ℝ) / ((1 : ℕ) : ℝ) < Real.log n
          simpa only [Nat.cast_ofNat, Nat.cast_one, div_one] using (lt_of_not_ge h22))
    exact HasRejectingPrime.mono hw hcut
  by_cases h24 : Real.log n ≤ (2715 / 4)
  · have hlo := le_of_not_ge h23
    have hw := gaussian_k197_cell24_witness hn ho hu hGRH ⟨hlo, h24⟩
    have hcut :=
      hcell 26
        (by
          change ((1357 : ℕ) : ℝ) / ((2 : ℕ) : ℝ) < Real.log n
          simpa only [Nat.cast_ofNat, Nat.cast_one, div_one] using (lt_of_not_ge h23))
    exact HasRejectingPrime.mono hw hcut
  by_cases h25 : Real.log n ≤ 679
  · have hlo := le_of_not_ge h24
    have hw := gaussian_k197_cell25_witness hn ho hu hGRH ⟨hlo, h25⟩
    have hcut :=
      hcell 27
        (by
          change ((2715 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) < Real.log n
          simpa only [Nat.cast_ofNat, Nat.cast_one, div_one] using (lt_of_not_ge h24))
    exact HasRejectingPrime.mono hw hcut
  by_cases h26 : Real.log n ≤ 5433 / 8
  · have hlo := le_of_not_ge h25
    have hcut :=
      hcell 28
        (by
          change ((679 : ℕ) : ℝ) / ((1 : ℕ) : ℝ) < Real.log n
          simpa only [Nat.cast_ofNat, Nat.cast_one, div_one] using (lt_of_not_ge h25))
    by_cases hm : Real.log n ≤ 679.011
    · exact HasRejectingPrime.mono (gaussian_k197_cell26_left_witness hn ho hu hGRH ⟨hlo, hm⟩) hcut
    · exact
        HasRejectingPrime.mono
          (gaussian_k197_cell26_right_witness hn ho hu hGRH ⟨le_of_not_ge hm, h26⟩) hcut
  by_cases h27 : Real.log n ≤ 2717 / 4
  · have hlo := le_of_not_ge h26
    have hw := gaussian_k197_cell27_witness hn ho hu hGRH ⟨hlo, h27⟩
    have hcut :=
      hcell 29
        (by
          change ((5433 : ℕ) : ℝ) / ((8 : ℕ) : ℝ) < Real.log n
          simpa only [Nat.cast_ofNat, Nat.cast_one, div_one] using (lt_of_not_ge h26))
    exact HasRejectingPrime.mono hw hcut
  by_cases h28 : Real.log n ≤ (1359 / 2)
  · have hlo := le_of_not_ge h27
    have hw := gaussian_k197_cell28_witness hn ho hu hGRH ⟨hlo, h28⟩
    have hcut :=
      hcell 30
        (by
          change ((2717 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) < Real.log n
          simpa only [Nat.cast_ofNat, Nat.cast_one, div_one] using (lt_of_not_ge h27))
    exact HasRejectingPrime.mono hw hcut
  by_cases h29 : Real.log n ≤ 5437 / 8
  · have hlo := le_of_not_ge h28
    have hcut :=
      hcell 31
        (by
          change ((1359 : ℕ) : ℝ) / ((2 : ℕ) : ℝ) < Real.log n
          simpa only [Nat.cast_ofNat, Nat.cast_one, div_one] using (lt_of_not_ge h28))
    by_cases hm : Real.log n ≤ 679.52
    · exact HasRejectingPrime.mono (gaussian_k197_cell29_left_witness hn ho hu hGRH ⟨hlo, hm⟩) hcut
    · exact
        HasRejectingPrime.mono
          (gaussian_k197_cell29_right_witness hn ho hu hGRH ⟨le_of_not_ge hm, h29⟩) hcut
  by_cases h30 : Real.log n ≤ (2719 / 4)
  · have hlo := le_of_not_ge h29
    have hw := gaussian_k197_cell30_witness hn ho hu hGRH ⟨hlo, h30⟩
    have hcut :=
      hcell 32
        (by
          change ((5437 : ℕ) : ℝ) / ((8 : ℕ) : ℝ) < Real.log n
          simpa only [Nat.cast_ofNat, Nat.cast_one, div_one] using (lt_of_not_ge h29))
    exact HasRejectingPrime.mono hw hcut
  by_cases h31 : Real.log n ≤ (2723 / 4)
  · have hlo := le_of_not_ge h30
    have hw := gaussian_k197_cell31_witness hn ho hu hGRH ⟨hlo, h31⟩
    have hcut :=
      hcell 33
        (by
          change ((2719 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) < Real.log n
          simpa only [Nat.cast_ofNat, Nat.cast_one, div_one] using (lt_of_not_ge h30))
    exact HasRejectingPrime.mono hw hcut
  by_cases h32 : Real.log n ≤ (2727 / 4)
  · have hlo := le_of_not_ge h31
    have hw := gaussian_k197_cell32_witness hn ho hu hGRH ⟨hlo, h32⟩
    have hcut :=
      hcell 34
        (by
          change ((2723 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) < Real.log n
          simpa only [Nat.cast_ofNat, Nat.cast_one, div_one] using (lt_of_not_ge h31))
    exact HasRejectingPrime.mono hw hcut
  by_cases h33 : Real.log n ≤ (2729 / 4)
  · have hlo := le_of_not_ge h32
    have hw := gaussian_k197_cell33_witness hn ho hu hGRH ⟨hlo, h33⟩
    have hcut :=
      hcell 35
        (by
          change ((2727 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) < Real.log n
          simpa only [Nat.cast_ofNat, Nat.cast_one, div_one] using (lt_of_not_ge h32))
    exact HasRejectingPrime.mono hw hcut
  by_cases h34 : Real.log n ≤ (2731 / 4)
  · have hlo := le_of_not_ge h33
    have hw := gaussian_k197_cell34_witness hn ho hu hGRH ⟨hlo, h34⟩
    have hcut :=
      hcell 36
        (by
          change ((2729 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) < Real.log n
          simpa only [Nat.cast_ofNat, Nat.cast_one, div_one] using (lt_of_not_ge h33))
    exact HasRejectingPrime.mono hw hcut
  by_cases h35 : Real.log n ≤ (2735 / 4)
  · have hlo := le_of_not_ge h34
    have hw := gaussian_k197_cell35_witness hn ho hu hGRH ⟨hlo, h35⟩
    have hcut :=
      hcell 37
        (by
          change ((2731 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) < Real.log n
          simpa only [Nat.cast_ofNat, Nat.cast_one, div_one] using (lt_of_not_ge h34))
    exact HasRejectingPrime.mono hw hcut
  by_cases h36 : Real.log n ≤ (2739 / 4)
  · have hlo := le_of_not_ge h35
    have hw := gaussian_k197_cell36_witness hn ho hu hGRH ⟨hlo, h36⟩
    have hcut :=
      hcell 38
        (by
          change ((2735 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) < Real.log n
          simpa only [Nat.cast_ofNat, Nat.cast_one, div_one] using (lt_of_not_ge h35))
    exact HasRejectingPrime.mono hw hcut
  by_cases h37 : Real.log n ≤ 2743 / 4
  · have hlo := le_of_not_ge h36
    have hw := gaussian_k197_cell37_witness hn ho hu hGRH ⟨hlo, h37⟩
    have hcut :=
      hcell 39
        (by
          change ((2739 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) < Real.log n
          simpa only [Nat.cast_ofNat, Nat.cast_one, div_one] using (lt_of_not_ge h36))
    exact HasRejectingPrime.mono hw hcut
  by_cases h38 : Real.log n ≤ 2747 / 4
  · have hlo := le_of_not_ge h37
    have hw := gaussian_k197_cell38_witness hn ho hu hGRH ⟨hlo, h38⟩
    have hcut :=
      hcell 40
        (by
          change ((2743 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) < Real.log n
          simpa only [Nat.cast_ofNat, Nat.cast_one, div_one] using (lt_of_not_ge h37))
    exact HasRejectingPrime.mono hw hcut
  by_cases h39 : Real.log n ≤ 2751 / 4
  · have hlo := le_of_not_ge h38
    have hw := gaussian_k197_cell39_witness hn ho hu hGRH ⟨hlo, h39⟩
    have hcut :=
      hcell 41
        (by
          change ((2747 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) < Real.log n
          simpa only [Nat.cast_ofNat, Nat.cast_one, div_one] using (lt_of_not_ge h38))
    exact HasRejectingPrime.mono hw hcut
  by_cases h40 : Real.log n ≤ 2755 / 4
  · have hlo := le_of_not_ge h39
    have hw := gaussian_k197_cell40_witness hn ho hu hGRH ⟨hlo, h40⟩
    have hcut :=
      hcell 42
        (by
          change ((2751 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) < Real.log n
          simpa only [Nat.cast_ofNat, Nat.cast_one, div_one] using (lt_of_not_ge h39))
    exact HasRejectingPrime.mono hw hcut
  by_cases h41 : Real.log n ≤ 2759 / 4
  · have hlo := le_of_not_ge h40
    have hcut :=
      hcell 43
        (by
          change ((2755 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) < Real.log n
          simpa only [Nat.cast_ofNat, Nat.cast_one, div_one] using (lt_of_not_ge h40))
    by_cases hm : Real.log n ≤ 688.804
    · exact HasRejectingPrime.mono (gaussian_k197_cell41_left_witness hn ho hu hGRH ⟨hlo, hm⟩) hcut
    · exact
        HasRejectingPrime.mono
          (gaussian_k197_cell41_right_witness hn ho hu hGRH ⟨le_of_not_ge hm, h41⟩) hcut
  by_cases h42 : Real.log n ≤ 690
  · have hlo := le_of_not_ge h41
    have hw := gaussian_k197_cell42_witness hn ho hu hGRH ⟨hlo, h42⟩
    have hcut :=
      hcell 44
        (by
          change ((2759 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) < Real.log n
          simpa only [Nat.cast_ofNat, Nat.cast_one, div_one] using (lt_of_not_ge h41))
    exact HasRejectingPrime.mono hw hcut
  by_cases h43 : Real.log n ≤ 5521 / 8
  · have hlo := le_of_not_ge h42
    have hw := gaussian_k197_cell43_witness hn ho hu hGRH ⟨hlo, h43⟩
    have hcut :=
      hcell 45
        (by
          change ((690 : ℕ) : ℝ) / ((1 : ℕ) : ℝ) < Real.log n
          simpa only [Nat.cast_ofNat, Nat.cast_one, div_one] using (lt_of_not_ge h42))
    exact HasRejectingPrime.mono hw hcut
  by_cases h44 : Real.log n ≤ 2761 / 4
  · have hlo := le_of_not_ge h43
    have hw := gaussian_k197_cell44_witness hn ho hu hGRH ⟨hlo, h44⟩
    have hcut :=
      hcell 46
        (by
          change ((5521 : ℕ) : ℝ) / ((8 : ℕ) : ℝ) < Real.log n
          simpa only [Nat.cast_ofNat, Nat.cast_one, div_one] using (lt_of_not_ge h43))
    exact HasRejectingPrime.mono hw hcut
  by_cases h45 : Real.log n ≤ 2763 / 4
  · have hlo := le_of_not_ge h44
    have hcut :=
      hcell 47
        (by
          change ((2761 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) < Real.log n
          simpa only [Nat.cast_ofNat, Nat.cast_one, div_one] using (lt_of_not_ge h44))
    by_cases hm : Real.log n ≤ 690.399
    · exact HasRejectingPrime.mono (gaussian_k197_cell45_left_witness hn ho hu hGRH ⟨hlo, hm⟩) hcut
    · exact
        HasRejectingPrime.mono
          (gaussian_k197_cell45_right_witness hn ho hu hGRH ⟨le_of_not_ge hm, h45⟩) hcut
  by_cases h46 : Real.log n ≤ 2767 / 4
  · have hlo := le_of_not_ge h45
    have hw := gaussian_k197_cell46_witness hn ho hu hGRH ⟨hlo, h46⟩
    have hcut :=
      hcell 48
        (by
          change ((2763 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) < Real.log n
          simpa only [Nat.cast_ofNat, Nat.cast_one, div_one] using (lt_of_not_ge h45))
    exact HasRejectingPrime.mono hw hcut
  by_cases h47 : Real.log n ≤ 2771 / 4
  · have hlo := le_of_not_ge h46
    have hw := gaussian_k197_cell47_witness hn ho hu hGRH ⟨hlo, h47⟩
    have hcut :=
      hcell 49
        (by
          change ((2767 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) < Real.log n
          simpa only [Nat.cast_ofNat, Nat.cast_one, div_one] using (lt_of_not_ge h46))
    exact HasRejectingPrime.mono hw hcut
  by_cases h48 : Real.log n ≤ 2773 / 4
  · have hlo := le_of_not_ge h47
    have hw := gaussian_k197_cell48_witness hn ho hu hGRH ⟨hlo, h48⟩
    have hcut :=
      hcell 50
        (by
          change ((2771 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) < Real.log n
          simpa only [Nat.cast_ofNat, Nat.cast_one, div_one] using (lt_of_not_ge h47))
    exact HasRejectingPrime.mono hw hcut
  by_cases h49 : Real.log n ≤ 2775 / 4
  · have hlo := le_of_not_ge h48
    have hw := gaussian_k197_cell49_witness hn ho hu hGRH ⟨hlo, h49⟩
    have hcut :=
      hcell 51
        (by
          change ((2773 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) < Real.log n
          simpa only [Nat.cast_ofNat, Nat.cast_one, div_one] using (lt_of_not_ge h48))
    exact HasRejectingPrime.mono hw hcut
  by_cases h50 : Real.log n ≤ 2779 / 4
  · have hlo := le_of_not_ge h49
    have hw := gaussian_k197_cell50_witness hn ho hu hGRH ⟨hlo, h50⟩
    have hcut :=
      hcell 52
        (by
          change ((2775 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) < Real.log n
          simpa only [Nat.cast_ofNat, Nat.cast_one, div_one] using (lt_of_not_ge h49))
    exact HasRejectingPrime.mono hw hcut
  by_cases h51 : Real.log n ≤ 2783 / 4
  · have hlo := le_of_not_ge h50
    have hw := gaussian_k197_cell51_witness hn ho hu hGRH ⟨hlo, h51⟩
    have hcut :=
      hcell 53
        (by
          change ((2779 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) < Real.log n
          simpa only [Nat.cast_ofNat, Nat.cast_one, div_one] using (lt_of_not_ge h50))
    exact HasRejectingPrime.mono hw hcut
  by_cases h52 : Real.log n ≤ 2791 / 4
  · have hlo := le_of_not_ge h51
    have hw := gaussian_k197_cell52_witness hn ho hu hGRH ⟨hlo, h52⟩
    have hcut :=
      hcell 54
        (by
          change ((2783 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) < Real.log n
          simpa only [Nat.cast_ofNat, Nat.cast_one, div_one] using (lt_of_not_ge h51))
    exact HasRejectingPrime.mono hw hcut
  by_cases h53 : Real.log n ≤ 2799 / 4
  · have hlo := le_of_not_ge h52
    have hw := gaussian_k197_cell53_witness hn ho hu hGRH ⟨hlo, h53⟩
    have hcut :=
      hcell 55
        (by
          change ((2791 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) < Real.log n
          simpa only [Nat.cast_ofNat, Nat.cast_one, div_one] using (lt_of_not_ge h52))
    exact HasRejectingPrime.mono hw hcut
  by_cases h54 : Real.log n ≤ 2807 / 4
  · have hlo := le_of_not_ge h53
    have hw := gaussian_k197_cell54_witness hn ho hu hGRH ⟨hlo, h54⟩
    have hcut :=
      hcell 56
        (by
          change ((2799 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) < Real.log n
          simpa only [Nat.cast_ofNat, Nat.cast_one, div_one] using (lt_of_not_ge h53))
    exact HasRejectingPrime.mono hw hcut
  by_cases h55 : Real.log n ≤ 2815 / 4
  · have hlo := le_of_not_ge h54
    have hw := gaussian_k197_cell55_witness hn ho hu hGRH ⟨hlo, h55⟩
    have hcut :=
      hcell 57
        (by
          change ((2807 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) < Real.log n
          simpa only [Nat.cast_ofNat, Nat.cast_one, div_one] using (lt_of_not_ge h54))
    exact HasRejectingPrime.mono hw hcut
  by_cases h56 : Real.log n ≤ 2823 / 4
  · have hlo := le_of_not_ge h55
    have hw := gaussian_k197_cell56_witness hn ho hu hGRH ⟨hlo, h56⟩
    have hcut :=
      hcell 58
        (by
          change ((2815 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) < Real.log n
          simpa only [Nat.cast_ofNat, Nat.cast_one, div_one] using (lt_of_not_ge h55))
    exact HasRejectingPrime.mono hw hcut
  by_cases h57 : Real.log n ≤ 2839 / 4
  · have hlo := le_of_not_ge h56
    have hw := gaussian_k197_cell57_witness hn ho hu hGRH ⟨hlo, h57⟩
    have hcut :=
      hcell 59
        (by
          change ((2823 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) < Real.log n
          simpa only [Nat.cast_ofNat, Nat.cast_one, div_one] using (lt_of_not_ge h56))
    exact HasRejectingPrime.mono hw hcut
  by_cases h58 : Real.log n ≤ 2847 / 4
  · have hlo := le_of_not_ge h57
    have hw := gaussian_k197_cell58_witness hn ho hu hGRH ⟨hlo, h58⟩
    have hcut :=
      hcell 60
        (by
          change ((2839 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) < Real.log n
          simpa only [Nat.cast_ofNat, Nat.cast_one, div_one] using (lt_of_not_ge h57))
    exact HasRejectingPrime.mono hw hcut
  by_cases h59 : Real.log n ≤ 2855 / 4
  · have hlo := le_of_not_ge h58
    have hw := gaussian_k197_cell59_witness hn ho hu hGRH ⟨hlo, h59⟩
    have hcut :=
      hcell 61
        (by
          change ((2847 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) < Real.log n
          simpa only [Nat.cast_ofNat, Nat.cast_one, div_one] using (lt_of_not_ge h58))
    exact HasRejectingPrime.mono hw hcut
  by_cases h60 : Real.log n ≤ 2863 / 4
  · have hlo := le_of_not_ge h59
    have hw := gaussian_k197_cell60_witness hn ho hu hGRH ⟨hlo, h60⟩
    have hcut :=
      hcell 62
        (by
          change ((2855 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) < Real.log n
          simpa only [Nat.cast_ofNat, Nat.cast_one, div_one] using (lt_of_not_ge h59))
    exact HasRejectingPrime.mono hw hcut
  by_cases h61 : Real.log n ≤ 2879 / 4
  · have hlo := le_of_not_ge h60
    have hw := gaussian_k197_cell61_witness hn ho hu hGRH ⟨hlo, h61⟩
    have hcut :=
      hcell 63
        (by
          change ((2863 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) < Real.log n
          simpa only [Nat.cast_ofNat, Nat.cast_one, div_one] using (lt_of_not_ge h60))
    exact HasRejectingPrime.mono hw hcut
  by_cases h62 : Real.log n ≤ 2895 / 4
  · have hlo := le_of_not_ge h61
    have hw := gaussian_k197_cell62_witness hn ho hu hGRH ⟨hlo, h62⟩
    have hcut :=
      hcell 64
        (by
          change ((2879 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) < Real.log n
          simpa only [Nat.cast_ofNat, Nat.cast_one, div_one] using (lt_of_not_ge h61))
    exact HasRejectingPrime.mono hw hcut
  by_cases h63 : Real.log n ≤ 2911 / 4
  · have hlo := le_of_not_ge h62
    have hw := gaussian_k197_cell63_witness hn ho hu hGRH ⟨hlo, h63⟩
    have hcut :=
      hcell 65
        (by
          change ((2895 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) < Real.log n
          simpa only [Nat.cast_ofNat, Nat.cast_one, div_one] using (lt_of_not_ge h62))
    exact HasRejectingPrime.mono hw hcut
  by_cases h64 : Real.log n ≤ 2927 / 4
  · have hlo := le_of_not_ge h63
    have hw := gaussian_k197_cell64_witness hn ho hu hGRH ⟨hlo, h64⟩
    have hcut :=
      hcell 66
        (by
          change ((2911 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) < Real.log n
          simpa only [Nat.cast_ofNat, Nat.cast_one, div_one] using (lt_of_not_ge h63))
    exact HasRejectingPrime.mono hw hcut
  by_cases h65 : Real.log n ≤ 2943 / 4
  · have hlo := le_of_not_ge h64
    have hw := gaussian_k197_cell65_witness hn ho hu hGRH ⟨hlo, h65⟩
    have hcut :=
      hcell 67
        (by
          change ((2927 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) < Real.log n
          simpa only [Nat.cast_ofNat, Nat.cast_one, div_one] using (lt_of_not_ge h64))
    exact HasRejectingPrime.mono hw hcut
  by_cases h66 : Real.log n ≤ 2959 / 4
  · have hlo := le_of_not_ge h65
    have hw := gaussian_k197_cell66_witness hn ho hu hGRH ⟨hlo, h66⟩
    have hcut :=
      hcell 68
        (by
          change ((2943 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) < Real.log n
          simpa only [Nat.cast_ofNat, Nat.cast_one, div_one] using (lt_of_not_ge h65))
    exact HasRejectingPrime.mono hw hcut
  by_cases h67 : Real.log n ≤ 2975 / 4
  · have hlo := le_of_not_ge h66
    have hw := gaussian_k197_cell67_witness hn ho hu hGRH ⟨hlo, h67⟩
    have hcut :=
      hcell 69
        (by
          change ((2959 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) < Real.log n
          simpa only [Nat.cast_ofNat, Nat.cast_one, div_one] using (lt_of_not_ge h66))
    exact HasRejectingPrime.mono hw hcut
  by_cases h68 : Real.log n ≤ 2991 / 4
  · have hlo := le_of_not_ge h67
    have hw := gaussian_k197_cell68_witness hn ho hu hGRH ⟨hlo, h68⟩
    have hcut :=
      hcell 70
        (by
          change ((2975 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) < Real.log n
          simpa only [Nat.cast_ofNat, Nat.cast_one, div_one] using (lt_of_not_ge h67))
    exact HasRejectingPrime.mono hw hcut
  by_cases h69 : Real.log n ≤ 3007 / 4
  · have hlo := le_of_not_ge h68
    have hw := gaussian_k197_cell69_witness hn ho hu hGRH ⟨hlo, h69⟩
    have hcut :=
      hcell 71
        (by
          change ((2991 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) < Real.log n
          simpa only [Nat.cast_ofNat, Nat.cast_one, div_one] using (lt_of_not_ge h68))
    exact HasRejectingPrime.mono hw hcut
  by_cases h70 : Real.log n ≤ 3023 / 4
  · have hlo := le_of_not_ge h69
    have hw := gaussian_k197_cell70_witness hn ho hu hGRH ⟨hlo, h70⟩
    have hcut :=
      hcell 72
        (by
          change ((3007 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) < Real.log n
          simpa only [Nat.cast_ofNat, Nat.cast_one, div_one] using (lt_of_not_ge h69))
    exact HasRejectingPrime.mono hw hcut
  by_cases h71 : Real.log n ≤ 3039 / 4
  · have hlo := le_of_not_ge h70
    have hw := gaussian_k197_cell71_witness hn ho hu hGRH ⟨hlo, h71⟩
    have hcut :=
      hcell 73
        (by
          change ((3023 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) < Real.log n
          simpa only [Nat.cast_ofNat, Nat.cast_one, div_one] using (lt_of_not_ge h70))
    exact HasRejectingPrime.mono hw hcut
  by_cases h72 : Real.log n ≤ 3055 / 4
  · have hlo := le_of_not_ge h71
    have hw := gaussian_k197_cell72_witness hn ho hu hGRH ⟨hlo, h72⟩
    have hcut :=
      hcell 74
        (by
          change ((3039 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) < Real.log n
          simpa only [Nat.cast_ofNat, Nat.cast_one, div_one] using (lt_of_not_ge h71))
    exact HasRejectingPrime.mono hw hcut
  by_cases h73 : Real.log n ≤ 3071 / 4
  · have hlo := le_of_not_ge h72
    have hw := gaussian_k197_cell73_witness hn ho hu hGRH ⟨hlo, h73⟩
    have hcut :=
      hcell 75
        (by
          change ((3055 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) < Real.log n
          simpa only [Nat.cast_ofNat, Nat.cast_one, div_one] using (lt_of_not_ge h72))
    exact HasRejectingPrime.mono hw hcut
  by_cases h74 : Real.log n ≤ 3087 / 4
  · have hlo := le_of_not_ge h73
    have hw := gaussian_k197_cell74_witness hn ho hu hGRH ⟨hlo, h74⟩
    have hcut :=
      hcell 76
        (by
          change ((3071 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) < Real.log n
          simpa only [Nat.cast_ofNat, Nat.cast_one, div_one] using (lt_of_not_ge h73))
    exact HasRejectingPrime.mono hw hcut
  by_cases h75 : Real.log n ≤ 3103 / 4
  · have hlo := le_of_not_ge h74
    have hw := gaussian_k197_cell75_witness hn ho hu hGRH ⟨hlo, h75⟩
    have hcut :=
      hcell 77
        (by
          change ((3087 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) < Real.log n
          simpa only [Nat.cast_ofNat, Nat.cast_one, div_one] using (lt_of_not_ge h74))
    exact HasRejectingPrime.mono hw hcut
  by_cases h76 : Real.log n ≤ 3135 / 4
  · have hlo := le_of_not_ge h75
    have hw := gaussian_k197_cell76_witness hn ho hu hGRH ⟨hlo, h76⟩
    have hcut :=
      hcell 78
        (by
          change ((3103 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) < Real.log n
          simpa only [Nat.cast_ofNat, Nat.cast_one, div_one] using (lt_of_not_ge h75))
    exact HasRejectingPrime.mono hw hcut
  by_cases h77 : Real.log n ≤ 3167 / 4
  · have hlo := le_of_not_ge h76
    have hw := gaussian_k197_cell77_witness hn ho hu hGRH ⟨hlo, h77⟩
    have hcut :=
      hcell 79
        (by
          change ((3135 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) < Real.log n
          simpa only [Nat.cast_ofNat, Nat.cast_one, div_one] using (lt_of_not_ge h76))
    exact HasRejectingPrime.mono hw hcut
  by_cases h78 : Real.log n ≤ 3199 / 4
  · have hlo := le_of_not_ge h77
    have hw := gaussian_k197_cell78_witness hn ho hu hGRH ⟨hlo, h78⟩
    have hcut :=
      hcell 80
        (by
          change ((3167 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) < Real.log n
          simpa only [Nat.cast_ofNat, Nat.cast_one, div_one] using (lt_of_not_ge h77))
    exact HasRejectingPrime.mono hw hcut
  by_cases h79 : Real.log n ≤ 3231 / 4
  · have hlo := le_of_not_ge h78
    have hw := gaussian_k197_cell79_witness hn ho hu hGRH ⟨hlo, h79⟩
    have hcut :=
      hcell 81
        (by
          change ((3199 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) < Real.log n
          simpa only [Nat.cast_ofNat, Nat.cast_one, div_one] using (lt_of_not_ge h78))
    exact HasRejectingPrime.mono hw hcut
  by_cases h80 : Real.log n ≤ 3247 / 4
  · have hlo := le_of_not_ge h79
    have hw := gaussian_k197_cell80_witness hn ho hu hGRH ⟨hlo, h80⟩
    have hcut :=
      hcell 82
        (by
          change ((3231 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) < Real.log n
          simpa only [Nat.cast_ofNat, Nat.cast_one, div_one] using (lt_of_not_ge h79))
    exact HasRejectingPrime.mono hw hcut
  by_cases h81 : Real.log n ≤ 3263 / 4
  · have hlo := le_of_not_ge h80
    have hw := gaussian_k197_cell81_witness hn ho hu hGRH ⟨hlo, h81⟩
    have hcut :=
      hcell 83
        (by
          change ((3247 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) < Real.log n
          simpa only [Nat.cast_ofNat, Nat.cast_one, div_one] using (lt_of_not_ge h80))
    exact HasRejectingPrime.mono hw hcut
  by_cases h82 : Real.log n ≤ 3279 / 4
  · have hlo := le_of_not_ge h81
    have hw := gaussian_k197_cell82_witness hn ho hu hGRH ⟨hlo, h82⟩
    have hcut :=
      hcell 84
        (by
          change ((3263 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) < Real.log n
          simpa only [Nat.cast_ofNat, Nat.cast_one, div_one] using (lt_of_not_ge h81))
    exact HasRejectingPrime.mono hw hcut
  by_cases h83 : Real.log n ≤ 3295 / 4
  · have hlo := le_of_not_ge h82
    have hw := gaussian_k197_cell83_witness hn ho hu hGRH ⟨hlo, h83⟩
    have hcut :=
      hcell 85
        (by
          change ((3279 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) < Real.log n
          simpa only [Nat.cast_ofNat, Nat.cast_one, div_one] using (lt_of_not_ge h82))
    exact HasRejectingPrime.mono hw hcut
  by_cases h84 : Real.log n ≤ 3311 / 4
  · have hlo := le_of_not_ge h83
    have hw := gaussian_k197_cell84_witness hn ho hu hGRH ⟨hlo, h84⟩
    have hcut :=
      hcell 86
        (by
          change ((3295 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) < Real.log n
          simpa only [Nat.cast_ofNat, Nat.cast_one, div_one] using (lt_of_not_ge h83))
    exact HasRejectingPrime.mono hw hcut
  by_cases h85 : Real.log n ≤ 3327 / 4
  · have hlo := le_of_not_ge h84
    have hw := gaussian_k197_cell85_witness hn ho hu hGRH ⟨hlo, h85⟩
    have hcut :=
      hcell 87
        (by
          change ((3311 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) < Real.log n
          simpa only [Nat.cast_ofNat, Nat.cast_one, div_one] using (lt_of_not_ge h84))
    exact HasRejectingPrime.mono hw hcut
  by_cases h86 : Real.log n ≤ 3343 / 4
  · have hlo := le_of_not_ge h85
    have hw := gaussian_k197_cell86_witness hn ho hu hGRH ⟨hlo, h86⟩
    have hcut :=
      hcell 88
        (by
          change ((3327 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) < Real.log n
          simpa only [Nat.cast_ofNat, Nat.cast_one, div_one] using (lt_of_not_ge h85))
    exact HasRejectingPrime.mono hw hcut
  by_cases h87 : Real.log n ≤ 3359 / 4
  · have hlo := le_of_not_ge h86
    have hw := gaussian_k197_cell87_witness hn ho hu hGRH ⟨hlo, h87⟩
    have hcut :=
      hcell 89
        (by
          change ((3343 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) < Real.log n
          simpa only [Nat.cast_ofNat, Nat.cast_one, div_one] using (lt_of_not_ge h86))
    exact HasRejectingPrime.mono hw hcut
  by_cases h88 : Real.log n ≤ 3375 / 4
  · have hlo := le_of_not_ge h87
    have hw := gaussian_k197_cell88_witness hn ho hu hGRH ⟨hlo, h88⟩
    have hcut :=
      hcell 90
        (by
          change ((3359 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) < Real.log n
          simpa only [Nat.cast_ofNat, Nat.cast_one, div_one] using (lt_of_not_ge h87))
    exact HasRejectingPrime.mono hw hcut
  by_cases h89 : Real.log n ≤ 3407 / 4
  · have hlo := le_of_not_ge h88
    have hw := gaussian_k197_cell89_witness hn ho hu hGRH ⟨hlo, h89⟩
    have hcut :=
      hcell 91
        (by
          change ((3375 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) < Real.log n
          simpa only [Nat.cast_ofNat, Nat.cast_one, div_one] using (lt_of_not_ge h88))
    exact HasRejectingPrime.mono hw hcut
  by_cases h90 : Real.log n ≤ 3439 / 4
  · have hlo := le_of_not_ge h89
    have hw := gaussian_k197_cell90_witness hn ho hu hGRH ⟨hlo, h90⟩
    have hcut :=
      hcell 92
        (by
          change ((3407 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) < Real.log n
          simpa only [Nat.cast_ofNat, Nat.cast_one, div_one] using (lt_of_not_ge h89))
    exact HasRejectingPrime.mono hw hcut
  by_cases h91 : Real.log n ≤ 3471 / 4
  · have hlo := le_of_not_ge h90
    have hw := gaussian_k197_cell91_witness hn ho hu hGRH ⟨hlo, h91⟩
    have hcut :=
      hcell 93
        (by
          change ((3439 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) < Real.log n
          simpa only [Nat.cast_ofNat, Nat.cast_one, div_one] using (lt_of_not_ge h90))
    exact HasRejectingPrime.mono hw hcut
  by_cases h92 : Real.log n ≤ 3503 / 4
  · have hlo := le_of_not_ge h91
    have hw := gaussian_k197_cell92_witness hn ho hu hGRH ⟨hlo, h92⟩
    have hcut :=
      hcell 94
        (by
          change ((3471 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) < Real.log n
          simpa only [Nat.cast_ofNat, Nat.cast_one, div_one] using (lt_of_not_ge h91))
    exact HasRejectingPrime.mono hw hcut
  by_cases h93 : Real.log n ≤ 3535 / 4
  · have hlo := le_of_not_ge h92
    have hw := gaussian_k197_cell93_witness hn ho hu hGRH ⟨hlo, h93⟩
    have hcut :=
      hcell 95
        (by
          change ((3503 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) < Real.log n
          simpa only [Nat.cast_ofNat, Nat.cast_one, div_one] using (lt_of_not_ge h92))
    exact HasRejectingPrime.mono hw hcut
  by_cases h94 : Real.log n ≤ 3567 / 4
  · have hlo := le_of_not_ge h93
    have hw := gaussian_k197_cell94_witness hn ho hu hGRH ⟨hlo, h94⟩
    have hcut :=
      hcell 96
        (by
          change ((3535 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) < Real.log n
          simpa only [Nat.cast_ofNat, Nat.cast_one, div_one] using (lt_of_not_ge h93))
    exact HasRejectingPrime.mono hw hcut
  by_cases h95 : Real.log n ≤ 3599 / 4
  · have hlo := le_of_not_ge h94
    have hw := gaussian_k197_cell95_witness hn ho hu hGRH ⟨hlo, h95⟩
    have hcut :=
      hcell 97
        (by
          change ((3567 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) < Real.log n
          simpa only [Nat.cast_ofNat, Nat.cast_one, div_one] using (lt_of_not_ge h94))
    exact HasRejectingPrime.mono hw hcut
  by_cases h96 : Real.log n ≤ 3631 / 4
  · have hlo := le_of_not_ge h95
    have hw := gaussian_k197_cell96_witness hn ho hu hGRH ⟨hlo, h96⟩
    have hcut :=
      hcell 98
        (by
          change ((3599 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) < Real.log n
          simpa only [Nat.cast_ofNat, Nat.cast_one, div_one] using (lt_of_not_ge h95))
    exact HasRejectingPrime.mono hw hcut
  by_cases h97 : Real.log n ≤ 3663 / 4
  · have hlo := le_of_not_ge h96
    have hw := gaussian_k197_cell97_witness hn ho hu hGRH ⟨hlo, h97⟩
    have hcut :=
      hcell 99
        (by
          change ((3631 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) < Real.log n
          simpa only [Nat.cast_ofNat, Nat.cast_one, div_one] using (lt_of_not_ge h96))
    exact HasRejectingPrime.mono hw hcut
  by_cases h98 : Real.log n ≤ 3695 / 4
  · have hlo := le_of_not_ge h97
    have hw := gaussian_k197_cell98_witness hn ho hu hGRH ⟨hlo, h98⟩
    have hcut :=
      hcell 100
        (by
          change ((3663 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) < Real.log n
          simpa only [Nat.cast_ofNat, Nat.cast_one, div_one] using (lt_of_not_ge h97))
    exact HasRejectingPrime.mono hw hcut
  by_cases h99 : Real.log n ≤ 3727 / 4
  · have hlo := le_of_not_ge h98
    have hw := gaussian_k197_cell99_witness hn ho hu hGRH ⟨hlo, h99⟩
    have hcut :=
      hcell 101
        (by
          change ((3695 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) < Real.log n
          simpa only [Nat.cast_ofNat, Nat.cast_one, div_one] using (lt_of_not_ge h98))
    exact HasRejectingPrime.mono hw hcut
  by_cases h100 : Real.log n ≤ 3791 / 4
  · have hlo := le_of_not_ge h99
    have hw := gaussian_k197_cell100_witness hn ho hu hGRH ⟨hlo, h100⟩
    have hcut :=
      hcell 102
        (by
          change ((3727 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) < Real.log n
          simpa only [Nat.cast_ofNat, Nat.cast_one, div_one] using (lt_of_not_ge h99))
    exact HasRejectingPrime.mono hw hcut
  by_cases h101 : Real.log n ≤ 3823 / 4
  · have hlo := le_of_not_ge h100
    have hw := gaussian_k197_cell101_witness hn ho hu hGRH ⟨hlo, h101⟩
    have hcut :=
      hcell 103
        (by
          change ((3791 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) < Real.log n
          simpa only [Nat.cast_ofNat, Nat.cast_one, div_one] using (lt_of_not_ge h100))
    exact HasRejectingPrime.mono hw hcut
  by_cases h102 : Real.log n ≤ 3855 / 4
  · have hlo := le_of_not_ge h101
    have hw := gaussian_k197_cell102_witness hn ho hu hGRH ⟨hlo, h102⟩
    have hcut :=
      hcell 104
        (by
          change ((3823 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) < Real.log n
          simpa only [Nat.cast_ofNat, Nat.cast_one, div_one] using (lt_of_not_ge h101))
    exact HasRejectingPrime.mono hw hcut
  by_cases h103 : Real.log n ≤ 3919 / 4
  · have hlo := le_of_not_ge h102
    have hw := gaussian_k197_cell103_witness hn ho hu hGRH ⟨hlo, h103⟩
    have hcut :=
      hcell 105
        (by
          change ((3855 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) < Real.log n
          simpa only [Nat.cast_ofNat, Nat.cast_one, div_one] using (lt_of_not_ge h102))
    exact HasRejectingPrime.mono hw hcut
  by_cases h104 : Real.log n ≤ 3983 / 4
  · have hlo := le_of_not_ge h103
    have hw := gaussian_k197_cell104_witness hn ho hu hGRH ⟨hlo, h104⟩
    have hcut :=
      hcell 106
        (by
          change ((3919 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) < Real.log n
          simpa only [Nat.cast_ofNat, Nat.cast_one, div_one] using (lt_of_not_ge h103))
    exact HasRejectingPrime.mono hw hcut
  by_cases h105 : Real.log n ≤ 4047 / 4
  · have hlo := le_of_not_ge h104
    have hw := gaussian_k197_cell105_witness hn ho hu hGRH ⟨hlo, h105⟩
    have hcut :=
      hcell 107
        (by
          change ((3983 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) < Real.log n
          simpa only [Nat.cast_ofNat, Nat.cast_one, div_one] using (lt_of_not_ge h104))
    exact HasRejectingPrime.mono hw hcut
  by_cases h106 : Real.log n ≤ 4111 / 4
  · have hlo := le_of_not_ge h105
    have hw := gaussian_k197_cell106_witness hn ho hu hGRH ⟨hlo, h106⟩
    have hcut :=
      hcell 108
        (by
          change ((4047 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) < Real.log n
          simpa only [Nat.cast_ofNat, Nat.cast_one, div_one] using (lt_of_not_ge h105))
    exact HasRejectingPrime.mono hw hcut
  by_cases h107 : Real.log n ≤ 4175 / 4
  · have hlo := le_of_not_ge h106
    have hw := gaussian_k197_cell107_witness hn ho hu hGRH ⟨hlo, h107⟩
    have hcut :=
      hcell 109
        (by
          change ((4111 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) < Real.log n
          simpa only [Nat.cast_ofNat, Nat.cast_one, div_one] using (lt_of_not_ge h106))
    exact HasRejectingPrime.mono hw hcut
  by_cases h108 : Real.log n ≤ 4239 / 4
  · have hlo := le_of_not_ge h107
    have hw := gaussian_k197_cell108_witness hn ho hu hGRH ⟨hlo, h108⟩
    have hcut :=
      hcell 110
        (by
          change ((4175 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) < Real.log n
          simpa only [Nat.cast_ofNat, Nat.cast_one, div_one] using (lt_of_not_ge h107))
    exact HasRejectingPrime.mono hw hcut
  by_cases h109 : Real.log n ≤ 4303 / 4
  · have hlo := le_of_not_ge h108
    have hw := gaussian_k197_cell109_witness hn ho hu hGRH ⟨hlo, h109⟩
    have hcut :=
      hcell 111
        (by
          change ((4239 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) < Real.log n
          simpa only [Nat.cast_ofNat, Nat.cast_one, div_one] using (lt_of_not_ge h108))
    exact HasRejectingPrime.mono hw hcut
  by_cases h110 : Real.log n ≤ 4367 / 4
  · have hlo := le_of_not_ge h109
    have hw := gaussian_k197_cell110_witness hn ho hu hGRH ⟨hlo, h110⟩
    have hcut :=
      hcell 112
        (by
          change ((4303 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) < Real.log n
          simpa only [Nat.cast_ofNat, Nat.cast_one, div_one] using (lt_of_not_ge h109))
    exact HasRejectingPrime.mono hw hcut
  by_cases h111 : Real.log n ≤ 4431 / 4
  · have hlo := le_of_not_ge h110
    have hw := gaussian_k197_cell111_witness hn ho hu hGRH ⟨hlo, h111⟩
    have hcut :=
      hcell 113
        (by
          change ((4367 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) < Real.log n
          simpa only [Nat.cast_ofNat, Nat.cast_one, div_one] using (lt_of_not_ge h110))
    exact HasRejectingPrime.mono hw hcut
  by_cases h112 : Real.log n ≤ 4495 / 4
  · have hlo := le_of_not_ge h111
    have hw := gaussian_k197_cell112_witness hn ho hu hGRH ⟨hlo, h112⟩
    have hcut :=
      hcell 114
        (by
          change ((4431 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) < Real.log n
          simpa only [Nat.cast_ofNat, Nat.cast_one, div_one] using (lt_of_not_ge h111))
    exact HasRejectingPrime.mono hw hcut
  by_cases h113 : Real.log n ≤ 4623 / 4
  · have hlo := le_of_not_ge h112
    have hw := gaussian_k197_cell113_witness hn ho hu hGRH ⟨hlo, h113⟩
    have hcut :=
      hcell 115
        (by
          change ((4495 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) < Real.log n
          simpa only [Nat.cast_ofNat, Nat.cast_one, div_one] using (lt_of_not_ge h112))
    exact HasRejectingPrime.mono hw hcut
  by_cases h114 : Real.log n ≤ 4751 / 4
  · have hlo := le_of_not_ge h113
    have hw := gaussian_k197_cell114_witness hn ho hu hGRH ⟨hlo, h114⟩
    have hcut :=
      hcell 116
        (by
          change ((4623 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) < Real.log n
          simpa only [Nat.cast_ofNat, Nat.cast_one, div_one] using (lt_of_not_ge h113))
    exact HasRejectingPrime.mono hw hcut
  by_cases h115 : Real.log n ≤ 4815 / 4
  · have hlo := le_of_not_ge h114
    have hw := gaussian_k197_cell115_witness hn ho hu hGRH ⟨hlo, h115⟩
    have hcut :=
      hcell 117
        (by
          change ((4751 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) < Real.log n
          simpa only [Nat.cast_ofNat, Nat.cast_one, div_one] using (lt_of_not_ge h114))
    exact HasRejectingPrime.mono hw hcut
  by_cases h116 : Real.log n ≤ 4879 / 4
  · have hlo := le_of_not_ge h115
    have hw := gaussian_k197_cell116_witness hn ho hu hGRH ⟨hlo, h116⟩
    have hcut :=
      hcell 118
        (by
          change ((4815 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) < Real.log n
          simpa only [Nat.cast_ofNat, Nat.cast_one, div_one] using (lt_of_not_ge h115))
    exact HasRejectingPrime.mono hw hcut
  by_cases h117 : Real.log n ≤ 4943 / 4
  · have hlo := le_of_not_ge h116
    have hw := gaussian_k197_cell117_witness hn ho hu hGRH ⟨hlo, h117⟩
    have hcut :=
      hcell 119
        (by
          change ((4879 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) < Real.log n
          simpa only [Nat.cast_ofNat, Nat.cast_one, div_one] using (lt_of_not_ge h116))
    exact HasRejectingPrime.mono hw hcut
  by_cases h118 : Real.log n ≤ 5007 / 4
  · have hlo := le_of_not_ge h117
    have hw := gaussian_k197_cell118_witness hn ho hu hGRH ⟨hlo, h118⟩
    have hcut :=
      hcell 120
        (by
          change ((4943 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) < Real.log n
          simpa only [Nat.cast_ofNat, Nat.cast_one, div_one] using (lt_of_not_ge h117))
    exact HasRejectingPrime.mono hw hcut
  by_cases h119 : Real.log n ≤ 5071 / 4
  · have hlo := le_of_not_ge h118
    have hw := gaussian_k197_cell119_witness hn ho hu hGRH ⟨hlo, h119⟩
    have hcut :=
      hcell 121
        (by
          change ((5007 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) < Real.log n
          simpa only [Nat.cast_ofNat, Nat.cast_one, div_one] using (lt_of_not_ge h118))
    exact HasRejectingPrime.mono hw hcut
  by_cases h120 : Real.log n ≤ 5135 / 4
  · have hlo := le_of_not_ge h119
    have hw := gaussian_k197_cell120_witness hn ho hu hGRH ⟨hlo, h120⟩
    have hcut :=
      hcell 122
        (by
          change ((5071 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) < Real.log n
          simpa only [Nat.cast_ofNat, Nat.cast_one, div_one] using (lt_of_not_ge h119))
    exact HasRejectingPrime.mono hw hcut
  by_cases h121 : Real.log n ≤ 5199 / 4
  · have hlo := le_of_not_ge h120
    have hw := gaussian_k197_cell121_witness hn ho hu hGRH ⟨hlo, h121⟩
    have hcut :=
      hcell 123
        (by
          change ((5135 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) < Real.log n
          simpa only [Nat.cast_ofNat, Nat.cast_one, div_one] using (lt_of_not_ge h120))
    exact HasRejectingPrime.mono hw hcut
  by_cases h122 : Real.log n ≤ 5263 / 4
  · have hlo := le_of_not_ge h121
    have hw := gaussian_k197_cell122_witness hn ho hu hGRH ⟨hlo, h122⟩
    have hcut :=
      hcell 124
        (by
          change ((5199 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) < Real.log n
          simpa only [Nat.cast_ofNat, Nat.cast_one, div_one] using (lt_of_not_ge h121))
    exact HasRejectingPrime.mono hw hcut
  by_cases h123 : Real.log n ≤ 5327 / 4
  · have hlo := le_of_not_ge h122
    have hw := gaussian_k197_cell123_witness hn ho hu hGRH ⟨hlo, h123⟩
    have hcut :=
      hcell 125
        (by
          change ((5263 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) < Real.log n
          simpa only [Nat.cast_ofNat, Nat.cast_one, div_one] using (lt_of_not_ge h122))
    exact HasRejectingPrime.mono hw hcut
  by_cases h124 : Real.log n ≤ 5391 / 4
  · have hlo := le_of_not_ge h123
    have hw := gaussian_k197_cell124_witness hn ho hu hGRH ⟨hlo, h124⟩
    have hcut :=
      hcell 126
        (by
          change ((5327 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) < Real.log n
          simpa only [Nat.cast_ofNat, Nat.cast_one, div_one] using (lt_of_not_ge h123))
    exact HasRejectingPrime.mono hw hcut
  by_cases h125 : Real.log n ≤ 5519 / 4
  · have hlo := le_of_not_ge h124
    have hw := gaussian_k197_cell125_witness hn ho hu hGRH ⟨hlo, h125⟩
    have hcut :=
      hcell 127
        (by
          change ((5391 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) < Real.log n
          simpa only [Nat.cast_ofNat, Nat.cast_one, div_one] using (lt_of_not_ge h124))
    exact HasRejectingPrime.mono hw hcut
  by_cases h126 : Real.log n ≤ 5647 / 4
  · have hlo := le_of_not_ge h125
    have hw := gaussian_k197_cell126_witness hn ho hu hGRH ⟨hlo, h126⟩
    have hcut :=
      hcell 128
        (by
          change ((5519 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) < Real.log n
          simpa only [Nat.cast_ofNat, Nat.cast_one, div_one] using (lt_of_not_ge h125))
    exact HasRejectingPrime.mono hw hcut
  by_cases h127 : Real.log n ≤ 5775 / 4
  · have hlo := le_of_not_ge h126
    have hw := gaussian_k197_cell127_witness hn ho hu hGRH ⟨hlo, h127⟩
    have hcut :=
      hcell 129
        (by
          change ((5647 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) < Real.log n
          simpa only [Nat.cast_ofNat, Nat.cast_one, div_one] using (lt_of_not_ge h126))
    exact HasRejectingPrime.mono hw hcut
  by_cases h128 : Real.log n ≤ 5903 / 4
  · have hlo := le_of_not_ge h127
    have hw := gaussian_k197_cell128_witness hn ho hu hGRH ⟨hlo, h128⟩
    have hcut :=
      hcell 130
        (by
          change ((5775 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) < Real.log n
          simpa only [Nat.cast_ofNat, Nat.cast_one, div_one] using (lt_of_not_ge h127))
    exact HasRejectingPrime.mono hw hcut
  by_cases h129 : Real.log n ≤ 6031 / 4
  · have hlo := le_of_not_ge h128
    have hw := gaussian_k197_cell129_witness hn ho hu hGRH ⟨hlo, h129⟩
    have hcut :=
      hcell 131
        (by
          change ((5903 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) < Real.log n
          simpa only [Nat.cast_ofNat, Nat.cast_one, div_one] using (lt_of_not_ge h128))
    exact HasRejectingPrime.mono hw hcut
  by_cases h130 : Real.log n ≤ 6159 / 4
  · have hlo := le_of_not_ge h129
    have hw := gaussian_k197_cell130_witness hn ho hu hGRH ⟨hlo, h130⟩
    have hcut :=
      hcell 132
        (by
          change ((6031 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) < Real.log n
          simpa only [Nat.cast_ofNat, Nat.cast_one, div_one] using (lt_of_not_ge h129))
    exact HasRejectingPrime.mono hw hcut
  by_cases h131 : Real.log n ≤ 6287 / 4
  · have hlo := le_of_not_ge h130
    have hw := gaussian_k197_cell131_witness hn ho hu hGRH ⟨hlo, h131⟩
    have hcut :=
      hcell 133
        (by
          change ((6159 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) < Real.log n
          simpa only [Nat.cast_ofNat, Nat.cast_one, div_one] using (lt_of_not_ge h130))
    exact HasRejectingPrime.mono hw hcut
  by_cases h132 : Real.log n ≤ 6415 / 4
  · have hlo := le_of_not_ge h131
    have hw := gaussian_k197_cell132_witness hn ho hu hGRH ⟨hlo, h132⟩
    have hcut :=
      hcell 134
        (by
          change ((6287 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) < Real.log n
          simpa only [Nat.cast_ofNat, Nat.cast_one, div_one] using (lt_of_not_ge h131))
    exact HasRejectingPrime.mono hw hcut
  by_cases h133 : Real.log n ≤ 6543 / 4
  · have hlo := le_of_not_ge h132
    have hw := gaussian_k197_cell133_witness hn ho hu hGRH ⟨hlo, h133⟩
    have hcut :=
      hcell 135
        (by
          change ((6415 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) < Real.log n
          simpa only [Nat.cast_ofNat, Nat.cast_one, div_one] using (lt_of_not_ge h132))
    exact HasRejectingPrime.mono hw hcut
  by_cases h134 : Real.log n ≤ 6671 / 4
  · have hlo := le_of_not_ge h133
    have hw := gaussian_k197_cell134_witness hn ho hu hGRH ⟨hlo, h134⟩
    have hcut :=
      hcell 136
        (by
          change ((6543 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) < Real.log n
          simpa only [Nat.cast_ofNat, Nat.cast_one, div_one] using (lt_of_not_ge h133))
    exact HasRejectingPrime.mono hw hcut
  by_cases h135 : Real.log n ≤ 6799 / 4
  · have hlo := le_of_not_ge h134
    have hw := gaussian_k197_cell135_witness hn ho hu hGRH ⟨hlo, h135⟩
    have hcut :=
      hcell 137
        (by
          change ((6671 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) < Real.log n
          simpa only [Nat.cast_ofNat, Nat.cast_one, div_one] using (lt_of_not_ge h134))
    exact HasRejectingPrime.mono hw hcut
  by_cases h136 : Real.log n ≤ 6927 / 4
  · have hlo := le_of_not_ge h135
    have hw := gaussian_k197_cell136_witness hn ho hu hGRH ⟨hlo, h136⟩
    have hcut :=
      hcell 138
        (by
          change ((6799 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) < Real.log n
          simpa only [Nat.cast_ofNat, Nat.cast_one, div_one] using (lt_of_not_ge h135))
    exact HasRejectingPrime.mono hw hcut
  by_cases h137 : Real.log n ≤ 7055 / 4
  · have hlo := le_of_not_ge h136
    have hw := gaussian_k197_cell137_witness hn ho hu hGRH ⟨hlo, h137⟩
    have hcut :=
      hcell 139
        (by
          change ((6927 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) < Real.log n
          simpa only [Nat.cast_ofNat, Nat.cast_one, div_one] using (lt_of_not_ge h136))
    exact HasRejectingPrime.mono hw hcut
  by_cases h138 : Real.log n ≤ 7183 / 4
  · have hlo := le_of_not_ge h137
    have hw := gaussian_k197_cell138_witness hn ho hu hGRH ⟨hlo, h138⟩
    have hcut :=
      hcell 140
        (by
          change ((7055 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) < Real.log n
          simpa only [Nat.cast_ofNat, Nat.cast_one, div_one] using (lt_of_not_ge h137))
    exact HasRejectingPrime.mono hw hcut
  by_cases h139 : Real.log n ≤ 7311 / 4
  · have hlo := le_of_not_ge h138
    have hw := gaussian_k197_cell139_witness hn ho hu hGRH ⟨hlo, h139⟩
    have hcut :=
      hcell 141
        (by
          change ((7183 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) < Real.log n
          simpa only [Nat.cast_ofNat, Nat.cast_one, div_one] using (lt_of_not_ge h138))
    exact HasRejectingPrime.mono hw hcut
  by_cases h140 : Real.log n ≤ 7439 / 4
  · have hlo := le_of_not_ge h139
    have hw := gaussian_k197_cell140_witness hn ho hu hGRH ⟨hlo, h140⟩
    have hcut :=
      hcell 142
        (by
          change ((7311 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) < Real.log n
          simpa only [Nat.cast_ofNat, Nat.cast_one, div_one] using (lt_of_not_ge h139))
    exact HasRejectingPrime.mono hw hcut
  by_cases h141 : Real.log n ≤ 7567 / 4
  · have hlo := le_of_not_ge h140
    have hw := gaussian_k197_cell141_witness hn ho hu hGRH ⟨hlo, h141⟩
    have hcut :=
      hcell 143
        (by
          change ((7439 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) < Real.log n
          simpa only [Nat.cast_ofNat, Nat.cast_one, div_one] using (lt_of_not_ge h140))
    exact HasRejectingPrime.mono hw hcut
  by_cases h142 : Real.log n ≤ 7695 / 4
  · have hlo := le_of_not_ge h141
    have hw := gaussian_k197_cell142_witness hn ho hu hGRH ⟨hlo, h142⟩
    have hcut :=
      hcell 144
        (by
          change ((7567 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) < Real.log n
          simpa only [Nat.cast_ofNat, Nat.cast_one, div_one] using (lt_of_not_ge h141))
    exact HasRejectingPrime.mono hw hcut
  by_cases h143 : Real.log n ≤ 7759 / 4
  · have hlo := le_of_not_ge h142
    have hw := gaussian_k197_cell143_witness hn ho hu hGRH ⟨hlo, h143⟩
    have hcut :=
      hcell 145
        (by
          change ((7695 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) < Real.log n
          simpa only [Nat.cast_ofNat, Nat.cast_one, div_one] using (lt_of_not_ge h142))
    exact HasRejectingPrime.mono hw hcut
  by_cases h144 : Real.log n ≤ 7823 / 4
  · have hlo := le_of_not_ge h143
    have hw := gaussian_k197_row144_witness hn ho hu hGRH ⟨hlo, h144⟩
    have hcut :=
      hcell 146
        (by
          change ((7759 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) < Real.log n
          simpa only [Nat.cast_ofNat, Nat.cast_one, div_one] using (lt_of_not_ge h143))
    exact HasRejectingPrime.mono hw hcut
  by_cases h145 : Real.log n ≤ 7951 / 4
  · have hlo := le_of_not_ge h144
    have hw := gaussian_k197_row145_witness hn ho hu hGRH ⟨hlo, h145⟩
    have hcut :=
      hcell 147
        (by
          change ((7823 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) < Real.log n
          simpa only [Nat.cast_ofNat, Nat.cast_one, div_one] using (lt_of_not_ge h144))
    exact HasRejectingPrime.mono hw hcut
  by_cases h146 : Real.log n ≤ 8015 / 4
  · have hlo := le_of_not_ge h145
    have hw := gaussian_k197_row146_witness hn ho hu hGRH ⟨hlo, h146⟩
    have hcut :=
      hcell 148
        (by
          change ((7951 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) < Real.log n
          simpa only [Nat.cast_ofNat, Nat.cast_one, div_one] using (lt_of_not_ge h145))
    exact HasRejectingPrime.mono hw hcut
  by_cases h147 : Real.log n ≤ 8079 / 4
  · have hlo := le_of_not_ge h146
    have hw := gaussian_k197_row147_witness hn ho hu hGRH ⟨hlo, h147⟩
    have hcut :=
      hcell 149
        (by
          change ((8015 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) < Real.log n
          simpa only [Nat.cast_ofNat, Nat.cast_one, div_one] using (lt_of_not_ge h146))
    exact HasRejectingPrime.mono hw hcut
  by_cases h148 : Real.log n ≤ 8143 / 4
  · have hlo := le_of_not_ge h147
    have hw := gaussian_k197_row148_witness hn ho hu hGRH ⟨hlo, h148⟩
    have hcut :=
      hcell 150
        (by
          change ((8079 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) < Real.log n
          simpa only [Nat.cast_ofNat, Nat.cast_one, div_one] using (lt_of_not_ge h147))
    exact HasRejectingPrime.mono hw hcut
  by_cases h149 : Real.log n ≤ 8207 / 4
  · have hlo := le_of_not_ge h148
    have hw := gaussian_k197_row149_witness hn ho hu hGRH ⟨hlo, h149⟩
    have hcut :=
      hcell 151
        (by
          change ((8143 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) < Real.log n
          simpa only [Nat.cast_ofNat, Nat.cast_one, div_one] using (lt_of_not_ge h148))
    exact HasRejectingPrime.mono hw hcut
  by_cases h150 : Real.log n ≤ 8271 / 4
  · have hlo := le_of_not_ge h149
    have hw := gaussian_k197_row150_witness hn ho hu hGRH ⟨hlo, h150⟩
    have hcut :=
      hcell 152
        (by
          change ((8207 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) < Real.log n
          simpa only [Nat.cast_ofNat, Nat.cast_one, div_one] using (lt_of_not_ge h149))
    exact HasRejectingPrime.mono hw hcut
  by_cases h151 : Real.log n ≤ 8335 / 4
  · have hlo := le_of_not_ge h150
    have hw := gaussian_k197_row151_witness hn ho hu hGRH ⟨hlo, h151⟩
    have hcut :=
      hcell 153
        (by
          change ((8271 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) < Real.log n
          simpa only [Nat.cast_ofNat, Nat.cast_one, div_one] using (lt_of_not_ge h150))
    exact HasRejectingPrime.mono hw hcut
  by_cases h152 : Real.log n ≤ 8399 / 4
  · have hlo := le_of_not_ge h151
    have hw := gaussian_k197_row152_witness hn ho hu hGRH ⟨hlo, h152⟩
    have hcut :=
      hcell 154
        (by
          change ((8335 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) < Real.log n
          simpa only [Nat.cast_ofNat, Nat.cast_one, div_one] using (lt_of_not_ge h151))
    exact HasRejectingPrime.mono hw hcut
  by_cases h153 : Real.log n ≤ 8527 / 4
  · have hlo := le_of_not_ge h152
    have hw := gaussian_k197_row153_witness hn ho hu hGRH ⟨hlo, h153⟩
    have hcut :=
      hcell 155
        (by
          change ((8399 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) < Real.log n
          simpa only [Nat.cast_ofNat, Nat.cast_one, div_one] using (lt_of_not_ge h152))
    exact HasRejectingPrime.mono hw hcut
  by_cases h154 : Real.log n ≤ 8591 / 4
  · have hlo := le_of_not_ge h153
    have hw := gaussian_k197_row154_witness hn ho hu hGRH ⟨hlo, h154⟩
    have hcut :=
      hcell 156
        (by
          change ((8527 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) < Real.log n
          simpa only [Nat.cast_ofNat, Nat.cast_one, div_one] using (lt_of_not_ge h153))
    exact HasRejectingPrime.mono hw hcut
  by_cases h155 : Real.log n ≤ 8655 / 4
  · have hlo := le_of_not_ge h154
    have hw := gaussian_k197_row155_witness hn ho hu hGRH ⟨hlo, h155⟩
    have hcut :=
      hcell 157
        (by
          change ((8591 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) < Real.log n
          simpa only [Nat.cast_ofNat, Nat.cast_one, div_one] using (lt_of_not_ge h154))
    exact HasRejectingPrime.mono hw hcut
  by_cases h156 : Real.log n ≤ 8719 / 4
  · have hlo := le_of_not_ge h155
    have hw := gaussian_k197_row156_witness hn ho hu hGRH ⟨hlo, h156⟩
    have hcut :=
      hcell 158
        (by
          change ((8655 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) < Real.log n
          simpa only [Nat.cast_ofNat, Nat.cast_one, div_one] using (lt_of_not_ge h155))
    exact HasRejectingPrime.mono hw hcut
  by_cases h157 : Real.log n ≤ 8783 / 4
  · have hlo := le_of_not_ge h156
    have hw := gaussian_k197_row157_witness hn ho hu hGRH ⟨hlo, h157⟩
    have hcut :=
      hcell 159
        (by
          change ((8719 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) < Real.log n
          simpa only [Nat.cast_ofNat, Nat.cast_one, div_one] using (lt_of_not_ge h156))
    exact HasRejectingPrime.mono hw hcut
  by_cases h158 : Real.log n ≤ 8847 / 4
  · have hlo := le_of_not_ge h157
    have hw := gaussian_k197_row158_witness hn ho hu hGRH ⟨hlo, h158⟩
    have hcut :=
      hcell 160
        (by
          change ((8783 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) < Real.log n
          simpa only [Nat.cast_ofNat, Nat.cast_one, div_one] using (lt_of_not_ge h157))
    exact HasRejectingPrime.mono hw hcut
  by_cases h159 : Real.log n ≤ 8911 / 4
  · have hlo := le_of_not_ge h158
    have hw := gaussian_k197_row159_witness hn ho hu hGRH ⟨hlo, h159⟩
    have hcut :=
      hcell 161
        (by
          change ((8847 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) < Real.log n
          simpa only [Nat.cast_ofNat, Nat.cast_one, div_one] using (lt_of_not_ge h158))
    exact HasRejectingPrime.mono hw hcut
  by_cases h160 : Real.log n ≤ 8975 / 4
  · have hlo := le_of_not_ge h159
    have hw := gaussian_k197_row160_witness hn ho hu hGRH ⟨hlo, h160⟩
    have hcut :=
      hcell 162
        (by
          change ((8911 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) < Real.log n
          simpa only [Nat.cast_ofNat, Nat.cast_one, div_one] using (lt_of_not_ge h159))
    exact HasRejectingPrime.mono hw hcut
  by_cases h161 : Real.log n ≤ 9007 / 4
  · have hlo := le_of_not_ge h160
    have hw := gaussian_k197_row161_witness hn ho hu hGRH ⟨hlo, h161⟩
    have hcut :=
      hcell 163
        (by
          change ((8975 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) < Real.log n
          simpa only [Nat.cast_ofNat, Nat.cast_one, div_one] using (lt_of_not_ge h160))
    exact HasRejectingPrime.mono hw hcut
  by_cases h162 : Real.log n ≤ 9039 / 4
  · have hlo := le_of_not_ge h161
    have hw := gaussian_k197_row162_witness hn ho hu hGRH ⟨hlo, h162⟩
    have hcut :=
      hcell 164
        (by
          change ((9007 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) < Real.log n
          simpa only [Nat.cast_ofNat, Nat.cast_one, div_one] using (lt_of_not_ge h161))
    exact HasRejectingPrime.mono hw hcut
  have h163 := hHigh
  have hlo := le_of_not_ge h162
  have hw := gaussian_k197_row163_witness hn ho hu hGRH ⟨hlo, h163⟩
  have hcut :=
    hcell 165
      (by
        change ((9039 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) < Real.log n
        simpa only [Nat.cast_ofNat, Nat.cast_one, div_one] using (lt_of_not_ge h162))
  exact HasRejectingPrime.mono hw hcut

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
