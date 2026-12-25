/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalShortInputs
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.ZetaUnit64
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalShortInputs
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.ZetaGrouped64

/-! # An integer certificate for the first 65 Bernoulli numbers -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- A common positive denominator for the Bernoulli table through B64. -/
private def bernScale : ℤ :=
  117288381359406970983270

/-- Numerator of Bₙ at the common scale, with zero outside the table.
The integer recurrence below certifies every entry used in the weights. -/
private def bernEntry (n : ℕ) : ℤ :=
  ([117288381359406970983270, -58644190679703485491635, 19548063559901161830545, 0,
          -3909612711980232366109, 0, 2792580508557308832935, 0, -3909612711980232366109, 0,
          8885483436318709922975, 0, -29687278944816929285509, 0, 136836444919308132813815, 0,
          -831827598778382380483309, 0, 6447480482572814030229455, 0, -62060125931961850334423509,
          0, 726264105946166152143673895, 0, -10154857745376400364660802109, 0,
          167196601078381306956319931135, 0, -3201765335919225172319660547109, 0,
          70558446956583857937898967065175, 0, -1772968208439921418506649377818509, 0,
          50388806092943619857172626414420015, 0, -1608217844763097977263566777424008309, 0,
          57275707257898363866531649321536619655, 0, -2263264556789521123807814394864273740509, 0,
          98720815151383560847395902019358601568095, 0,
          -4731187154922086023514472442331162912871109, 0,
          248073707230031824271815688716185260902449335, 0,
          -14176208608958377565787153081487291535638488109, 0,
          879764519439969048939855863579482941685333727375, 0,
          -59099012755194024999880431893589136769594730911509, 0,
          4284401066943885675566805652970005387196639671146215, 0,
          -334257452221961966008565390215914584966870907637693309, 0,
          27991373618881717075294980054448641465401013587915729855, 0,
          -2509965409553402879582773192133475171882497240453229617509, 0,
          240452625889524333991296968009976560258893352643316661782295, 0,
          -24557848222355115368429335144982705526693616830854229608700109] :
        List ℤ).getD
    n 0

/-- Partial integer binomial sum. Factorial quotients avoid evaluating
the recursive Pascal formula inside the kernel. -/
private def bernSum (n : ℕ) : ℕ → ℤ
  | 0 => 0
  | k + 1 => bernSum n k + (↑(n.factorial / (k.factorial * (n - k).factorial)) : ℤ) * bernEntry k

/-- Kernel check of the triangular system for indices one through 64. -/
private theorem bern_checked :
    (List.range 64).all (fun j => decide (bernSum (j + 2) (j + 2) = 0)) = true := by
  decide +kernel

/-- Interpret the executable partial sum as a rational binomial sum
with one common denominator. -/
private theorem bern_sum_cast {n k : ℕ} (hk : k ≤ n) :
    (bernSum n k : ℚ) / bernScale =
      ∑ i ∈ Finset.range k, (n.choose i : ℚ) * ((bernEntry i : ℚ) / bernScale) := by
  induction k with
  | zero => rw [bernSum, Int.cast_zero, zero_div, Finset.range_zero, Finset.sum_empty]
  | succ k ih =>
    rw [bernSum, Int.cast_add, add_div, ih (Nat.le_of_succ_le hk), ←
      Nat.choose_eq_factorial_div_factorial (Nat.le_of_succ_le hk), Int.cast_mul, Int.cast_natCast,
      Finset.sum_range_succ, mul_div_assoc]

/-- The checked rows have zero binomial sum. -/
private theorem bern_row {n : ℕ} (hn : 0 < n) (hu : n ≤ 64) :
    ∑ i ∈ Finset.range (n + 1), ((n + 1).choose i : ℚ) * ((bernEntry i : ℚ) / bernScale) = 0 := by
  rw [← bern_sum_cast le_rfl]
  cases n with
  | zero => exact (Nat.lt_irrefl _ hn).elim
  | succ j =>
    have he := List.all_eq_true.mp bern_checked j (List.mem_range.mpr hu)
    rw [of_decide_eq_true he, Int.cast_zero, zero_div]

/-- The common-denominator table agrees with mathlib. The row at n+1
has leading coefficient n+1, so preceding rows determine Bₙ uniquely. -/
private theorem bern_entry_eq {n : ℕ} (hu : n ≤ 64) :
    (bernEntry n : ℚ) / bernScale = bernoulli n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hz : n = 0
    · rw [hz, bernoulli_zero]
      decide +kernel
    have hn := Nat.pos_of_ne_zero hz
    have h₁ := bern_row hn hu
    have h₂ := sum_bernoulli (n + 1)
    rw [ite_eq_right (Nat.succ_ne_succ_iff.mpr hz)] at h₂
    rw [Finset.sum_range_succ, Nat.choose_succ_self_right] at h₁ h₂
    have he :=
      Finset.sum_congr (s₁ := Finset.range n) rfl
        (fun i hi =>
          congrArg (fun q : ℚ => ((n + 1).choose i : ℚ) * q)
            (ih i (Finset.mem_range.mp hi) ((Finset.mem_range.mp hi).le.trans hu)))
    rw [he] at h₁
    exact
      mul_left_cancel₀ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n) : ((n + 1 : ℕ) : ℚ) ≠ 0)
        (add_left_cancel (h₁.trans h₂.symm))

/-- Form a rational weight from the checked table without recursively
unfolding Bernoulli numbers in the kernel. -/
private def bernRational (j : ℕ) : ℚ :=
  ((bernEntry (2 * j + 2) : ℚ) / bernScale) / (2 * j + 2).factorial * 4 ^ (2 * j + 1)

/-- Check once that every stored pair is the rounded rational value. -/
private theorem weight_checked :
    (List.range 32).all (fun j => decide (shortWeight j = shortReal (bernRational j))) = true := by
  decide +kernel

/-- The stored weights meet the precision condition on all 32 indices. -/
theorem short_weight_error {j : ℕ} (hj : j < 32) :
    ‖shortDecode (shortWeight j) - (emScaledBern j : ℂ)‖ ≤ 1 / 2 ^ 48 := by
  have h := List.all_eq_true.mp weight_checked j (List.mem_range.mpr hj)
  have he : bernRational j = emScaledBern j := by
    rw [bernRational, bern_entry_eq (show 2 * j + 2 ≤ 64 by linarith only [hj]), emScaledBern,
      emBern]
  rw [of_decide_eq_true h, he]
  exact short_real_error _

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
