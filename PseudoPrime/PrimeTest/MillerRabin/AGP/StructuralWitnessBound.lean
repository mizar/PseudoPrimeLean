/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTest.MillerRabin.AGP.BoundedWitnessConstruction

/-! # Uniform strong Miller–Rabin witness bounds in terms of square classes -/

public section

namespace PseudoPrime.PrimeTest.MillerRabin.AGP

/-- A raw progression family above the structural threshold supplies a witness for W.
Only base factors three modulo four, seed factors, and the singleton candidate are charged
before the square-class pigeonhole bound. -/
theorem witness_of_structural_supply {Y L k : ℕ} {W P : Finset ℕ} (hL : 2 < L)
    (hlam : 3 ≤ ArithmeticFunction.carmichael L) (hkL : k.Coprime L) (hW : ∀ b ∈ W, 0 < b)
    (hp : ∀ p ∈ P, Nat.Prime p ∧ p ≤ Y ∧ p % 4 = 3 ∧ ∃ d, d ∣ L ∧ p = d * k + 1)
    (hsize : AnalyticNumberTheory.AGP.threeModFourBaseFactorCount W + L.primeFactors.card + 1 +
      2 ^ squareClassRank W * (totientProductCap L - 1) < P.card) :
    ∃ n : ℕ, n ≤ Y ^ totientProductCap L ∧ Nat.IsCarmichael n ∧
      ∀ b ∈ W, PrimeTest.StrongMillerRabinPass n (b : ZMod n) := by
  let F := AnalyticNumberTheory.AGP.forbiddenWitnessPrimes L W 0
  let x := k * L + 1
  have hsub : P ∩ insert x F ⊆ insert x (F ∩ P) := by
    intro p h
    obtain ⟨hP, hf⟩ := Finset.mem_inter.mp h
    exact (Finset.mem_insert.mp hf).elim (fun e => Finset.mem_insert.mpr (Or.inl e))
      (fun hF => Finset.mem_insert_of_mem (Finset.mem_inter.mpr ⟨hF, hP⟩))
  have he := AnalyticNumberTheory.AGP.forbidden_three_mod_four_card L W P
    (fun p h => (hp p h).2.2.1)
  have hc := (Finset.card_le_card hsub).trans (Finset.card_insert_le x (F ∩ P))
  have hh := Finset.card_sdiff_add_card_inter P (insert x F)
  change (F ∩ P).card ≤ _ at he
  obtain ⟨n, V, _, _, _, hn, hV, hcar, hpass⟩ :=
    bounded_witness_of_square_rank_count (C := 0) hL hlam hkL hW hp
      (show 2 ^ squareClassRank W * (totientProductCap L - 1) < (P \ insert x F).card by
        linarith only [hh, hc, he, hsize])
  exact ⟨n, hn.trans hV, hcar, hpass⟩

/-- The height parameter for a finite base set charges the square-class rank linearly
and the number of forbidden base factors logarithmically. -/
noncomputable def structuralHeight (C : ℝ) (W : Finset ℕ) : ℝ :=
  C + squareClassRank W + Real.log (AnalyticNumberTheory.AGP.threeModFourBaseFactorCount W + 2)

/-- An eventual raw progression supply independent of W gives a single additive height
constant for all positive base sets, with the same coefficient in the final size bound. -/
theorem uniform_witness_of_structural_supply (A : ℝ)
    (hs : ∀ᶠ H : ℝ in Filter.atTop, ∃ (Y L k : ℕ) (P : Finset ℕ),
      2 < L ∧ 3 ≤ ArithmeticFunction.carmichael L ∧ k.Coprime L ∧
      (∀ p ∈ P, Nat.Prime p ∧ p ≤ Y ∧ p % 4 = 3 ∧ ∃ d, d ∣ L ∧ p = d * k + 1) ∧
      ⌊Real.exp H⌋₊ + L.primeFactors.card + 1 + 2 ^ ⌊H⌋₊ * (totientProductCap L - 1) < P.card ∧
      ((Y ^ totientProductCap L : ℕ) : ℝ) ≤ Real.exp (H ^ (A * Real.log (Real.log H)))) :
    ∃ C > Real.exp (Real.exp 1), ∀ W : Finset ℕ, (∀ b ∈ W, 0 < b) →
      ∃ n : ℕ, (n : ℝ) ≤ Real.exp ((structuralHeight C W) ^
        (A * Real.log (Real.log (structuralHeight C W)))) ∧ Nat.IsCarmichael n ∧
        ∀ b ∈ W, PrimeTest.StrongMillerRabinPass n (b : ZMod n) := by
  obtain ⟨H₀, h₀⟩ := Filter.eventually_atTop.1 hs
  let C := max H₀ (Real.exp (Real.exp 1)) + 1
  have hC : Real.exp (Real.exp 1) < C := lt_of_le_of_lt (le_max_right _ _) (lt_add_one _)
  refine ⟨C, hC, fun W hW => ?_⟩
  let ν := AnalyticNumberTheory.AGP.threeModFourBaseFactorCount W
  let H := structuralHeight C W
  have hν : 0 ≤ Real.log ((ν : ℝ) + 2) := Real.log_nonneg (by
    linarith only [Nat.cast_nonneg (α := ℝ) ν])
  have hC₀ := (Real.exp_pos _).trans hC
  have hr₀ := Nat.cast_nonneg (α := ℝ) (squareClassRank W)
  have hr : (squareClassRank W : ℝ) ≤ H := by
    change _ ≤ C + _ + Real.log ((ν : ℝ) + 2)
    linarith only [hC₀, hν]
  have hl : Real.log ((ν : ℝ) + 2) ≤ H := by
    change _ ≤ C + _ + _
    linarith only [hC₀, hr₀]
  have hstart : H₀ ≤ H := by
    change H₀ ≤ max H₀ _ + 1 + _ + Real.log ((ν : ℝ) + 2)
    linarith only [le_max_left H₀ (Real.exp (Real.exp 1)), hr₀, hν]
  obtain ⟨Y, L, k, P, hL, hlam, hk, hp, hm, hY⟩ := h₀ H hstart
  have he := Real.exp_le_exp.mpr hl
  rw [Real.exp_log (by linarith only [Nat.cast_nonneg (α := ℝ) ν])] at he
  have hv : ν ≤ ⌊Real.exp H⌋₊ := Nat.le_floor (by linarith only [he])
  have ht := Nat.mul_le_mul_right (totientProductCap L - 1)
    (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_floor hr))
  obtain ⟨n, hn, hc, hb⟩ := witness_of_structural_supply hL hlam hk hW hp
    (show ν + _ + 1 + _ < P.card by linarith only [hm, hv, ht])
  exact ⟨n, (Nat.cast_le.mpr hn).trans hY, hc, hb⟩

end PseudoPrime.PrimeTest.MillerRabin.AGP
