/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.DirichletLFunction.LogFreeDensity.DirectDivisorStrip
public import PseudoPrime.PrimeTest.MillerRabin.AGP.LeastPassingCarmichael

/-! # Analytic inputs for the smooth-modulus Carmichael bound -/

public section

namespace PseudoPrime.PrimeTest.MillerRabin.AGP

/-- Combine a uniform lower-strip count with the remaining upper-strip
count at the scales needed for the least passing Carmichael number. -/
private theorem leastPassing_225088_of_lower (M : ℝ)
    (hlowerInput :
      ∃ K : ℝ,
        0 ≤ K ∧ ∀ {q H : ℕ}, 1 < q → AnalyticNumberTheory.AGP.SmoothLowerDensityBeyond K H q) :
    let θ : ℝ := 433333 / 1000000
    let ρ := (358709 / 1000000) / θ + 1 / 10000000
    ∃ c > (0 : ℝ),
      ∀ C₂ : ℝ,
        (∀ᶠ z : ℕ in Filter.atTop,
            let X := Real.exp (ρ * (z : ℝ))
            let H := ⌈X⌉₊ + 2
            ∀ q : ℕ,
              X ^ c < q →
                q ∣ (NumberTheory.PrimeProducts.primeSetLE z).prod id →
                (q : ℝ) ≤ X ^ θ → AnalyticNumberTheory.AGP.SmoothUpperDensityBeyond M C₂ H q) →
          ∃ C > Real.exp (Real.exp 1),
            ∀ (W : Finset ℕ) (hW : ∀ j ∈ W, 0 < j),
              (leastPassingCarmichael W hW : ℝ) ≤
                Real.exp
                  ((structuralHeight C W) ^
                    ((225088 / 100000) * Real.log (Real.log (structuralHeight C W)))) := by
  intro θ ρ
  obtain ⟨c, hc, hbound⟩ := leastPassingCarmichael_225088_remainders M
  obtain ⟨K, hK, hlower⟩ := hlowerInput
  refine ⟨c, hc, fun C₂ hupper ↦ hbound K C₂ hK ?_⟩
  filter_upwards [hupper] with z hz
  intro X H q hq hd hqX
  have hρ : 0 ≤ ρ := by norm_num only [ρ, θ]
  have hX : 1 ≤ X := Real.one_le_exp (mul_nonneg hρ (Nat.cast_nonneg z))
  have hq₁ : 1 < q :=
    Nat.cast_lt.mp
      (show (↑(1 : ℕ) : ℝ) < q from Nat.cast_one (R := ℝ) ▸ (Real.one_le_rpow hX hc.le).trans_lt hq)
  exact ⟨hlower hq₁, hz q hq hd hqX⟩

/-- The short amplified large-value estimate fills the lower strip in the
coefficient 2.25088 bound. Given the remaining upper-strip count eventually
on the indicated primorial divisors, the bound holds for every positive
finite base set with a common structural-height offset. -/
theorem leastPassing_225088_of_short_energy (M : ℝ)
    (hshort :
      AnalyticNumberTheory.DirichletLFunction.LogFreeDensity.CGLSmoothShortEnergyBound
        ((1 / 100000000 : ℝ) / 2)) :
    let θ : ℝ := 433333 / 1000000
    let ρ := (358709 / 1000000) / θ + 1 / 10000000
    ∃ c > (0 : ℝ),
      ∀ C₂ : ℝ,
        (∀ᶠ z : ℕ in Filter.atTop,
            let X := Real.exp (ρ * (z : ℝ))
            let H := ⌈X⌉₊ + 2
            ∀ q : ℕ,
              X ^ c < q →
                q ∣ (NumberTheory.PrimeProducts.primeSetLE z).prod id →
                (q : ℝ) ≤ X ^ θ → AnalyticNumberTheory.AGP.SmoothUpperDensityBeyond M C₂ H q) →
          ∃ C > Real.exp (Real.exp 1),
            ∀ (W : Finset ℕ) (hW : ∀ j ∈ W, 0 < j),
              (leastPassingCarmichael W hW : ℝ) ≤
                Real.exp
                  ((structuralHeight C W) ^
                    ((225088 / 100000) * Real.log (Real.log (structuralHeight C W)))) := by
  exact
    leastPassing_225088_of_lower M
      (AnalyticNumberTheory.DirichletLFunction.LogFreeDensity.cgl_supply_agp_lower_of_short_energy
        hshort)

/-- Combine a supplied lower-strip count with a compact-band class-I count
and the near-one upper-strip count. -/
private theorem leastPassing_225088_of_lower_and_class {δ Q₁ C₁ : ℝ} (M : ℝ) (hδ : 0 < δ)
    (hδ₁ : δ ≤ 1 / 5) (hQ₁ : 1 ≤ Q₁) (hC₁ : 0 ≤ C₁)
    (hlowerInput :
      ∃ K : ℝ, 0 ≤ K ∧ ∀ {q H : ℕ}, 1 < q → AnalyticNumberTheory.AGP.SmoothLowerDensityBeyond K H q)
    (hclass :
      AnalyticNumberTheory.DirichletLFunction.LogFreeDensity.CGLUpperClassOne δ (δ / 80) Q₁ C₁) :
    let θ : ℝ := 433333 / 1000000
    let ρ := (358709 / 1000000) / θ + 1 / 10000000
    ∃ c > (0 : ℝ),
      ∀ B : ℝ,
        (∀ᶠ z : ℕ in Filter.atTop,
            let X := Real.exp (ρ * (z : ℝ))
            let H := ⌈X⌉₊ + 2
            ∀ q : ℕ,
              X ^ c < q →
                q ∣ (NumberTheory.PrimeProducts.primeSetLE z).prod id →
                (q : ℝ) ≤ X ^ θ →
                AnalyticNumberTheory.DirichletLFunction.LogFreeDensity.CGLUpperDensityNearOne δ M B
                  H q) →
          ∃ C > Real.exp (Real.exp 1),
            ∀ (W : Finset ℕ) (hW : ∀ j ∈ W, 0 < j),
              (leastPassingCarmichael W hW : ℝ) ≤
                Real.exp
                  ((structuralHeight C W) ^
                    ((225088 / 100000) * Real.log (Real.log (structuralHeight C W)))) := by
  intro θ ρ
  obtain ⟨c, hc, hbound⟩ := leastPassing_225088_of_lower M hlowerInput
  have hρ : 0 < ρ := by norm_num only [ρ, θ]
  refine ⟨c, hc, fun B hnear ↦ ?_⟩
  obtain ⟨C₂, _, hupper⟩ :=
    AnalyticNumberTheory.DirichletLFunction.LogFreeDensity.cgl_agp_upper_of_class_one (B := B) (M :=
      M) hδ hδ₁ hQ₁ hC₁ hc hρ hclass
  apply hbound C₂
  filter_upwards [hnear, hupper] with z hz hupperz
  intro X H q hq hd hqX
  exact hupperz hq hd (hz q hq hd hqX)

/-- The coefficient 2.25088 follows from three analytic inputs: the lower
short-energy count, the compact upper-band class-I count, and the upper
residual above `1 - δ`. The latter is needed only for the indicated primorial
divisors and height range. -/
theorem leastPassing_225088_of_class_one {δ Q₁ C₁ : ℝ} (M : ℝ) (hδ : 0 < δ) (hδ₁ : δ ≤ 1 / 5)
    (hQ₁ : 1 ≤ Q₁) (hC₁ : 0 ≤ C₁)
    (hshort :
      AnalyticNumberTheory.DirichletLFunction.LogFreeDensity.CGLSmoothShortEnergyBound
        ((1 / 100000000 : ℝ) / 2))
    (hclass :
      AnalyticNumberTheory.DirichletLFunction.LogFreeDensity.CGLUpperClassOne δ (δ / 80) Q₁ C₁) :
    let θ : ℝ := 433333 / 1000000
    let ρ := (358709 / 1000000) / θ + 1 / 10000000
    ∃ c > (0 : ℝ),
      ∀ B : ℝ,
        (∀ᶠ z : ℕ in Filter.atTop,
            let X := Real.exp (ρ * (z : ℝ))
            let H := ⌈X⌉₊ + 2
            ∀ q : ℕ,
              X ^ c < q →
                q ∣ (NumberTheory.PrimeProducts.primeSetLE z).prod id →
                (q : ℝ) ≤ X ^ θ →
                AnalyticNumberTheory.DirichletLFunction.LogFreeDensity.CGLUpperDensityNearOne δ M B
                  H q) →
          ∃ C > Real.exp (Real.exp 1),
            ∀ (W : Finset ℕ) (hW : ∀ j ∈ W, 0 < j),
              (leastPassingCarmichael W hW : ℝ) ≤
                Real.exp
                  ((structuralHeight C W) ^
                    ((225088 / 100000) * Real.log (Real.log (structuralHeight C W)))) := by
  exact
    leastPassing_225088_of_lower_and_class M hδ hδ₁ hQ₁ hC₁
      (AnalyticNumberTheory.DirichletLFunction.LogFreeDensity.cgl_supply_agp_lower_of_short_energy
        hshort)
      hclass

/-- Bound the least passing Carmichael number with coefficient 2.25088
using the lower short-energy estimate, the upper short-prefix estimate,
and the near-one residual count. Long upper prefixes follow from the
mean square after squaring. -/
theorem leastPassing_225088_of_prefix_counts {δ : ℝ} (M : ℝ) (hδ : 0 < δ) (hδ₁ : δ ≤ 1 / 5)
    (hshort :
      AnalyticNumberTheory.DirichletLFunction.LogFreeDensity.CGLSmoothShortEnergyBound
        ((1 / 100000000 : ℝ) / 2))
    (hprefix :
      AnalyticNumberTheory.DirichletLFunction.LogFreeDensity.CGLUpperShortPrefix δ (δ / 80)) :
    let θ : ℝ := 433333 / 1000000
    let ρ := (358709 / 1000000) / θ + 1 / 10000000
    ∃ c > (0 : ℝ),
      ∀ B : ℝ,
        (∀ᶠ z : ℕ in Filter.atTop,
            let X := Real.exp (ρ * (z : ℝ))
            let H := ⌈X⌉₊ + 2
            ∀ q : ℕ,
              X ^ c < q →
                q ∣ (NumberTheory.PrimeProducts.primeSetLE z).prod id →
                (q : ℝ) ≤ X ^ θ →
                AnalyticNumberTheory.DirichletLFunction.LogFreeDensity.CGLUpperDensityNearOne δ M B
                  H q) →
          ∃ C > Real.exp (Real.exp 1),
            ∀ (W : Finset ℕ) (hW : ∀ j ∈ W, 0 < j),
              (leastPassingCarmichael W hW : ℝ) ≤
                Real.exp
                  ((structuralHeight C W) ^
                    ((225088 / 100000) * Real.log (Real.log (structuralHeight C W)))) := by
  have hε : 0 < δ / 80 := by positivity
  have hε₁ : δ / 80 ≤ 1 / 5 := by linarith only [hδ₁]
  obtain ⟨Q₁, C₁, hQ₁, hC₁, hclass⟩ :=
    AnalyticNumberTheory.DirichletLFunction.LogFreeDensity.cgl_upper_class_one_of_short_prefix hδ.le
      hε hε₁ hprefix
  exact leastPassing_225088_of_class_one M hδ hδ₁ hQ₁ hC₁ hshort hclass

/-- The upper prefix input is needed only where no admissible integer
power of the length reaches the mean-square window. Together with the
lower short-energy estimate and the near-one residual, it yields the
coefficient 2.25088 for all finite sets of positive bases. -/
theorem leastPassing_225088_of_uncovered_prefix {δ : ℝ} (M : ℝ) (hδ : 0 < δ) (hδ₁ : δ ≤ 1 / 5)
    (hshort :
      AnalyticNumberTheory.DirichletLFunction.LogFreeDensity.CGLSmoothShortEnergyBound
        ((1 / 100000000 : ℝ) / 2))
    (hprefix :
      AnalyticNumberTheory.DirichletLFunction.LogFreeDensity.CGLUpperUncoveredPrefix δ (δ / 80)) :
    let θ : ℝ := 433333 / 1000000
    let ρ := (358709 / 1000000) / θ + 1 / 10000000
    ∃ c > (0 : ℝ),
      ∀ B : ℝ,
        (∀ᶠ z : ℕ in Filter.atTop,
            let X := Real.exp (ρ * (z : ℝ))
            let H := ⌈X⌉₊ + 2
            ∀ q : ℕ,
              X ^ c < q →
                q ∣ (NumberTheory.PrimeProducts.primeSetLE z).prod id →
                (q : ℝ) ≤ X ^ θ →
                AnalyticNumberTheory.DirichletLFunction.LogFreeDensity.CGLUpperDensityNearOne δ M B
                  H q) →
          ∃ C > Real.exp (Real.exp 1),
            ∀ (W : Finset ℕ) (hW : ∀ j ∈ W, 0 < j),
              (leastPassingCarmichael W hW : ℝ) ≤
                Real.exp
                  ((structuralHeight C W) ^
                    ((225088 / 100000) * Real.log (Real.log (structuralHeight C W)))) := by
  have hε : 0 < δ / 80 := by positivity
  have hε₁ : δ / 80 ≤ 1 / 5 := by linarith only [hδ₁]
  obtain ⟨Q₁, C₁, hQ₁, hC₁, hclass⟩ :=
    AnalyticNumberTheory.DirichletLFunction.LogFreeDensity.cgl_upper_class_one_of_uncovered hδ.le hε
      hε₁ hprefix
  exact leastPassing_225088_of_class_one M hδ hδ₁ hQ₁ hC₁ hshort hclass

/-- The coefficient 2.25088 follows from the two lower length gaps,
the uncovered upper prefix lengths, and the near-one residual density.
Ordinary hybrid mean square supplies all other detector lengths. -/
theorem leastPassing_225088_of_density_gaps {δ : ℝ} (M : ℝ) (hδ : 0 < δ) (hδ₁ : δ ≤ 1 / 5)
    (hgap :
      AnalyticNumberTheory.DirichletLFunction.LogFreeDensity.CGLLowerGapPrefix
        ((1 / 100000000 : ℝ) / 2))
    (hprefix :
      AnalyticNumberTheory.DirichletLFunction.LogFreeDensity.CGLUpperUncoveredPrefix δ (δ / 80)) :
    let θ : ℝ := 433333 / 1000000
    let ρ := (358709 / 1000000) / θ + 1 / 10000000
    ∃ c > (0 : ℝ),
      ∀ B : ℝ,
        (∀ᶠ z : ℕ in Filter.atTop,
            let X := Real.exp (ρ * (z : ℝ))
            let H := ⌈X⌉₊ + 2
            ∀ q : ℕ,
              X ^ c < q →
                q ∣ (NumberTheory.PrimeProducts.primeSetLE z).prod id →
                (q : ℝ) ≤ X ^ θ →
                AnalyticNumberTheory.DirichletLFunction.LogFreeDensity.CGLUpperDensityNearOne δ M B
                  H q) →
          ∃ C > Real.exp (Real.exp 1),
            ∀ (W : Finset ℕ) (hW : ∀ j ∈ W, 0 < j),
              (leastPassingCarmichael W hW : ℝ) ≤
                Real.exp
                  ((structuralHeight C W) ^
                    ((225088 / 100000) * Real.log (Real.log (structuralHeight C W)))) := by
  have hε : 0 < δ / 80 := by positivity
  have hε₁ : δ / 80 ≤ 1 / 5 := by linarith only [hδ₁]
  obtain ⟨Q₁, C₁, hQ₁, hC₁, hclass⟩ :=
    AnalyticNumberTheory.DirichletLFunction.LogFreeDensity.cgl_upper_class_one_of_uncovered hδ.le hε
      hε₁ hprefix
  exact
    leastPassing_225088_of_lower_and_class M hδ hδ₁ hQ₁ hC₁
      (AnalyticNumberTheory.DirichletLFunction.LogFreeDensity.cgl_supply_agp_lower_of_gaps hgap)
      hclass

/-- Fixed-support polynomial counts on the two residual length domains
supply coefficient 2.25088 with the near-one density input. Signed dyadic
blocks transfer the counts to the varying endpoints of the detector. -/
theorem leastPassing_225088_of_fixed_counts {δ : ℝ} (M : ℝ) (hδ : 0 < δ) (hδ₁ : δ ≤ 1 / 5)
    (hgap :
      AnalyticNumberTheory.DirichletLFunction.LogFreeDensity.CGLLowerGapFixed
        ((1 / 100000000 : ℝ) / 2))
    (hprefix :
      AnalyticNumberTheory.DirichletLFunction.LogFreeDensity.CGLUpperUncoveredFixed δ (δ / 80)) :
    let θ : ℝ := 433333 / 1000000
    let ρ := (358709 / 1000000) / θ + 1 / 10000000
    ∃ c > (0 : ℝ),
      ∀ B : ℝ,
        (∀ᶠ z : ℕ in Filter.atTop,
            let X := Real.exp (ρ * (z : ℝ))
            let H := ⌈X⌉₊ + 2
            ∀ q : ℕ,
              X ^ c < q →
                q ∣ (NumberTheory.PrimeProducts.primeSetLE z).prod id →
                (q : ℝ) ≤ X ^ θ →
                AnalyticNumberTheory.DirichletLFunction.LogFreeDensity.CGLUpperDensityNearOne δ M B
                  H q) →
          ∃ C > Real.exp (Real.exp 1),
            ∀ (W : Finset ℕ) (hW : ∀ j ∈ W, 0 < j),
              (leastPassingCarmichael W hW : ℝ) ≤
                Real.exp
                  ((structuralHeight C W) ^
                    ((225088 / 100000) * Real.log (Real.log (structuralHeight C W)))) := by
  have hgap' :=
    AnalyticNumberTheory.DirichletLFunction.LogFreeDensity.cgl_lower_gap_prefix_of_fixed
      (by norm_num only) (by norm_num only) hgap
  have hprefix' :=
    AnalyticNumberTheory.DirichletLFunction.LogFreeDensity.cgl_upper_uncovered_of_fixed
      (by positivity) (by linarith only [hδ₁]) hprefix
  exact leastPassing_225088_of_density_gaps M hδ hδ₁ hgap' hprefix'

/-- Coefficient 2.25088 only requires fixed-support polynomial counts on
the residual lengths for the actual dyadic detector supports, and the
near-one residual density on the indicated primorial divisors. -/
theorem leastPassing_225088_of_detector_counts {δ : ℝ} (M : ℝ) (hδ : 0 < δ) (hδ₁ : δ ≤ 1 / 5)
    (hgap :
      AnalyticNumberTheory.DirichletLFunction.LogFreeDensity.CGLLowerDetectorFixed
        ((1 / 100000000 : ℝ) / 2))
    (hprefix :
      AnalyticNumberTheory.DirichletLFunction.LogFreeDensity.CGLUpperDetectorFixed δ (δ / 80)) :
    let θ : ℝ := 433333 / 1000000
    let ρ := (358709 / 1000000) / θ + 1 / 10000000
    ∃ c > (0 : ℝ),
      ∀ B : ℝ,
        (∀ᶠ z : ℕ in Filter.atTop,
            let X := Real.exp (ρ * (z : ℝ))
            let H := ⌈X⌉₊ + 2
            ∀ q : ℕ,
              X ^ c < q →
                q ∣ (NumberTheory.PrimeProducts.primeSetLE z).prod id →
                (q : ℝ) ≤ X ^ θ →
                AnalyticNumberTheory.DirichletLFunction.LogFreeDensity.CGLUpperDensityNearOne δ M B
                  H q) →
          ∃ C > Real.exp (Real.exp 1),
            ∀ (W : Finset ℕ) (hW : ∀ j ∈ W, 0 < j),
              (leastPassingCarmichael W hW : ℝ) ≤
                Real.exp
                  ((structuralHeight C W) ^
                    ((225088 / 100000) * Real.log (Real.log (structuralHeight C W)))) := by
  have hε : 0 < δ / 80 := by positivity
  have hε₁ : δ / 80 ≤ 1 / 5 := by linarith only [hδ₁]
  obtain ⟨Q₁, C₁, hQ₁, hC₁, hclass⟩ :=
    AnalyticNumberTheory.DirichletLFunction.LogFreeDensity.cgl_upper_class_one_of_detector_fixed
      hδ.le hε hε₁ hprefix
  exact
    leastPassing_225088_of_lower_and_class M hδ hδ₁ hQ₁ hC₁
      (AnalyticNumberTheory.DirichletLFunction.LogFreeDensity.cgl_supply_agp_lower_of_detector_fixed
        hgap)
      hclass

/-- The coefficient 2.25088 follows from the two fixed detector counts outside
their widened mean-square windows and the near-one density bound for the
indicated primorial divisors. -/
theorem leastPassing_225088_of_relaxed_detector {δ : ℝ} (M : ℝ) (hδ : 0 < δ) (hδ₁ : δ ≤ 1 / 5)
    (hgap :
      AnalyticNumberTheory.DirichletLFunction.LogFreeDensity.CGLLowerRelaxedFixed
        ((1 / 100000000 : ℝ) / 2))
    (hprefix :
      AnalyticNumberTheory.DirichletLFunction.LogFreeDensity.CGLUpperRelaxedFixed δ (δ / 80)) :
    let θ : ℝ := 433333 / 1000000
    let ρ := (358709 / 1000000) / θ + 1 / 10000000
    ∃ c > (0 : ℝ),
      ∀ B : ℝ,
        (∀ᶠ z : ℕ in Filter.atTop,
            let X := Real.exp (ρ * (z : ℝ))
            let H := ⌈X⌉₊ + 2
            ∀ q : ℕ,
              X ^ c < q →
                q ∣ (NumberTheory.PrimeProducts.primeSetLE z).prod id →
                (q : ℝ) ≤ X ^ θ →
                AnalyticNumberTheory.DirichletLFunction.LogFreeDensity.CGLUpperDensityNearOne δ M B
                  H q) →
          ∃ C > Real.exp (Real.exp 1),
            ∀ (W : Finset ℕ) (hW : ∀ j ∈ W, 0 < j),
              (leastPassingCarmichael W hW : ℝ) ≤
                Real.exp
                  ((structuralHeight C W) ^
                    ((225088 / 100000) * Real.log (Real.log (structuralHeight C W)))) := by
  have hε : 0 < δ / 80 := by positivity
  have hε₁ : δ / 80 ≤ 1 / 5 := by linarith only [hδ₁]
  obtain ⟨Q₁, C₁, hQ₁, hC₁, hclass⟩ :=
    AnalyticNumberTheory.DirichletLFunction.LogFreeDensity.cgl_upper_class_one_of_relaxed_fixed
      hδ.le hε hε₁ hprefix
  exact
    leastPassing_225088_of_lower_and_class M hδ hδ₁ hQ₁ hC₁
      (AnalyticNumberTheory.DirichletLFunction.LogFreeDensity.cgl_supply_agp_lower_of_relaxed_fixed
        hgap)
      hclass

open Classical in
/-- A fixed-level log-free estimate of slope `21 / 10` on the entire upper
strip, together with the lower detector estimate, gives coefficient
`2.25088` for every finite set of positive Miller–Rabin bases.
Reindex the nonprincipal character count by primitive conductors and
restrict to the upper-strip occurrences used by the construction. -/
theorem leastPassing_225088_of_level_upper {B : ℝ}
    (hlower :
      AnalyticNumberTheory.DirichletLFunction.LogFreeDensity.CGLLowerRelaxedFixed
        ((1 / 100000000 : ℝ) / 2))
    (hupper :
      ∀ (q J : ℕ) [NeZero q],
        2 ≤ J →
          ∀ σ : ℝ,
            4 / 5 < σ →
              σ < 1 →
              (∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).erase 1,
                  if hχ : χ ≠ 1 then
                    AnalyticNumberTheory.DirichletLFunction.completedZeroCount χ hχ σ J
                  else 0) ≤
                B * ((q : ℝ) * J) ^ ((21 / 10) * (1 - σ))) :
    ∃ C > Real.exp (Real.exp 1),
      ∀ (W : Finset ℕ) (hW : ∀ j ∈ W, 0 < j),
        (leastPassingCarmichael W hW : ℝ) ≤
          Real.exp
            ((structuralHeight C W) ^
              ((225088 / 100000) * Real.log (Real.log (structuralHeight C W)))) := by
  obtain ⟨c, _, hbound⟩ :=
    leastPassing_225088_of_lower 0
      (AnalyticNumberTheory.DirichletLFunction.LogFreeDensity.cgl_supply_agp_lower_of_relaxed_fixed
        hlower)
  apply hbound B
  filter_upwards [] with z
  intro X H q hq _ _
  let : NeZero q := ⟨(Nat.cast_pos.mp ((Real.rpow_pos_of_pos (Real.exp_pos _) c).trans hq)).ne'⟩
  intro J hJ _ σ hlo hhi _
  refine (Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset _ _))).trans ?_
  rw [AnalyticNumberTheory.DirichletLFunction.LogFreeDensity.ledger_card_eq_level_count (le_refl q)
      ((by norm_num only : (0 : ℝ) < 4 / 5).trans hlo) hhi.le]
  exact hupper q J hJ σ hlo hhi

end PseudoPrime.PrimeTest.MillerRabin.AGP
