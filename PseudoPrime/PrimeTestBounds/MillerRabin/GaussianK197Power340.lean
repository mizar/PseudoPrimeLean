/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.QuarterPowerGain663
import all PseudoPrime.PrimeTestBounds.MillerRabin.QuarterPowerTransfer
import all PseudoPrime.PrimeTestBounds.MillerRabin.QuarterPowerGain663

/-! # Disjoint credit bands for the Gaussian comparisons at radius 340 -/

public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- One log interval and one scaled Taylor check suffice at radius 340. -/
private theorem shift340 : PowerShift 340 119666956 887215869 := by
  exact
    check_power_shift (5828945614 / 1000000000) (5828945626 / 1000000000) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- Sum the last band at radius 340 for indices at least 472². -/
private theorem suffix472 : shiftedTotal 119666956 887215869 472 = 4382954432 := by decide +kernel

/-- Sum the next disjoint band and reuse the suffix at radius 340 for indices at least 426². -/
private theorem suffix426 : shiftedTotal 119666956 887215869 426 = 7131463518 := by
  exact shifted_total_step (x := 2748509086) (by decide) (by decide +kernel) suffix472

/-- Sum the next disjoint band and reuse the suffix at radius 340 for indices at least 395². -/
private theorem suffix395 : shiftedTotal 119666956 887215869 395 = 9284657425 := by
  exact shifted_total_step (x := 2153193907) (by decide) (by decide +kernel) suffix426

/-- Sum the next disjoint band and reuse the suffix at radius 340 for indices at least 370². -/
private theorem suffix370 : shiftedTotal 119666956 887215869 370 = 11489652363 := by
  exact shifted_total_step (x := 2204994938) (by decide) (by decide +kernel) suffix395

/-- Sum the next disjoint band and reuse the suffix at radius 340 for indices at least 354². -/
private theorem suffix354 : shiftedTotal 119666956 887215869 354 = 12911444131 := by
  exact shifted_total_step (x := 1421791768) (by decide) (by decide +kernel) suffix370

/-- Sum the next disjoint band and reuse the suffix at radius 340 for indices at least 344². -/
private theorem suffix344 : shiftedTotal 119666956 887215869 344 = 14700275433 := by
  exact shifted_total_step (x := 1788831302) (by decide) (by decide +kernel) suffix354

/-- Sum the next disjoint band and reuse the suffix at radius 340 for indices at least 340². -/
private theorem suffix340 : shiftedTotal 119666956 887215869 340 = 14908773733 := by
  exact shifted_total_step (x := 208498300) (by decide) (by decide +kernel) suffix344

/-- All suffixes start above 337². Restrict the common image by removing
the two smaller squares. -/
private theorem retained340 {b n : ℕ} (hb : 340 ≤ b) (hn : n ∈ fixedPowers656 true)
    (hc : b ^ 2 ≤ n) : n ∈ fixedPowers663.erase (337 ^ 2) := by
  have hh := (Nat.pow_le_pow_left hb 2).trans hc
  exact
    Finset.mem_erase.mpr
      ⟨ne_of_gt (lt_of_lt_of_le (by decide : 337 ^ 2 < 340 ^ 2) hh),
        Finset.mem_erase.mpr ⟨ne_of_gt (lt_of_lt_of_le (by decide : 331 ^ 2 < 340 ^ 2) hh), hn⟩⟩

/-- For a cutoff b at least 340, the integer credit from b squared onwards,
scaled by 10⁻¹¹, bounds the filtered kernel sum from below. The two erased
squares lie below the cutoff, so every credited index passes the filter.
This transfers the five suffix certificates to their Gaussian comparisons. -/
private theorem suffix_gain_lower {b x : ℕ} (hb : 340 ≤ b)
    (ht : shiftedTotal 119666956 887215869 b = x) :
    (x : ℝ) / 100000000000 ≤
      ∑ k ∈ (fixedPowers663.erase (337 ^ 2)).filter (fun n ↦ b ^ 2 ≤ n),
        4 * (quarterKernel656.summand (1 : DirichletCharacter ℂ 1) ((340 : ℝ) ^ 2) k).re := by
  refine shift340.bound true hb ht ?_
  intro n hn hc
  exact Finset.mem_filter.mpr ⟨retained340 hb hn hc, hc⟩

/-- At radius 340, the shifted suffix starting at 472² contributes at least 0.04382.
This supplies the comparison for radii below 472. -/
theorem power_gain_above472_at340 :
    (0.04382 : ℝ) ≤
      ∑ k ∈ (fixedPowers663.erase (337 ^ 2)).filter (fun n ↦ 472 ^ 2 ≤ n),
        4 * (quarterKernel656.summand (1 : DirichletCharacter ℂ 1) ((340 : ℝ) ^ 2) k).re := by
  refine le_trans ?_ (suffix_gain_lower (by decide) suffix472)
  norm_num only [Nat.cast_ofNat]

/-- At radius 340, the shifted suffix starting at 426² contributes at least 0.07131.
This supplies the comparison for radii below 426. -/
theorem power_gain_above426_at340 :
    (0.07131 : ℝ) ≤
      ∑ k ∈ (fixedPowers663.erase (337 ^ 2)).filter (fun n ↦ 426 ^ 2 ≤ n),
        4 * (quarterKernel656.summand (1 : DirichletCharacter ℂ 1) ((340 : ℝ) ^ 2) k).re := by
  refine le_trans ?_ (suffix_gain_lower (by decide) suffix426)
  norm_num only [Nat.cast_ofNat]

/-- At radius 340, the shifted suffix starting at 395² contributes at least 0.09284.
This supplies the comparison for radii below 395. -/
theorem power_gain_above395_at340 :
    (0.09284 : ℝ) ≤
      ∑ k ∈ (fixedPowers663.erase (337 ^ 2)).filter (fun n ↦ 395 ^ 2 ≤ n),
        4 * (quarterKernel656.summand (1 : DirichletCharacter ℂ 1) ((340 : ℝ) ^ 2) k).re := by
  refine le_trans ?_ (suffix_gain_lower (by decide) suffix395)
  norm_num only [Nat.cast_ofNat]

/-- At radius 340, the shifted suffix starting at 370² contributes at least 0.11489.
This supplies the comparison for radii below 370. -/
theorem power_gain_above370_at340 :
    (0.11489 : ℝ) ≤
      ∑ k ∈ (fixedPowers663.erase (337 ^ 2)).filter (fun n ↦ 370 ^ 2 ≤ n),
        4 * (quarterKernel656.summand (1 : DirichletCharacter ℂ 1) ((340 : ℝ) ^ 2) k).re := by
  refine le_trans ?_ (suffix_gain_lower (by decide) suffix370)
  norm_num only [Nat.cast_ofNat]

/-- At radius 340, the shifted suffix starting at 354² contributes at least 0.12911.
This supplies the comparison for radii below 354. -/
theorem power_gain_above354_at340 :
    (0.12911 : ℝ) ≤
      ∑ k ∈ (fixedPowers663.erase (337 ^ 2)).filter (fun n ↦ 354 ^ 2 ≤ n),
        4 * (quarterKernel656.summand (1 : DirichletCharacter ℂ 1) ((340 : ℝ) ^ 2) k).re := by
  refine le_trans ?_ (suffix_gain_lower (by decide) suffix354)
  norm_num only [Nat.cast_ofNat]

/-- At radius 340, the shifted suffix starting at 344² contributes at least 0.147.
The cutoff also removes 7⁶, which equals 343². -/
theorem gaussian_power_gain_340_without343 :
    (0.147 : ℝ) ≤
      ∑ k ∈ (fixedPowers663.erase (337 ^ 2)).erase (7 ^ 6),
        4 * (quarterKernel656.summand (1 : DirichletCharacter ℂ 1) ((340 : ℝ) ^ 2) k).re := by
  refine le_trans ?_ (shift340.bound true (by decide) suffix344 ?_)
  · norm_num only [Nat.cast_ofNat]
  · intro n hn hc
    exact
      Finset.mem_erase.mpr
        ⟨ne_of_gt (lt_of_lt_of_le (by decide : 7 ^ 6 < 344 ^ 2) hc), retained340 (by decide) hn hc⟩

/-- At radius 340, the shifted suffix starting at 340² contributes at least 0.14908.
This is the full retained set after removing the squares of 331 and 337. -/
theorem gaussian_power_gain_340 :
    (0.14908 : ℝ) ≤
      ∑ k ∈ fixedPowers663.erase (337 ^ 2),
        4 * (quarterKernel656.summand (1 : DirichletCharacter ℂ 1) ((340 : ℝ) ^ 2) k).re := by
  refine le_trans ?_ (shift340.bound true (by decide) suffix340 ?_)
  · norm_num only [Nat.cast_ofNat]
  · intro n hn hc
    exact retained340 le_rfl hn hc

end PseudoPrime.PrimeTestBounds.MillerRabin
