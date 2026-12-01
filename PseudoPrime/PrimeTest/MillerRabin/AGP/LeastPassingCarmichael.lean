/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTest.MillerRabin.AGP.InitialBasesUnbounded
public import PseudoPrime.PrimeTest.MillerRabin.AGP.StructuralWitnessBound
public import PseudoPrime.PrimeTest.MillerRabin.AGP.FiniteBaseExamples

/-! # The least Carmichael number passing a finite set of positive bases -/

public section

namespace PseudoPrime.PrimeTest.MillerRabin.AGP

/-- The least Carmichael number passing strong Miller–Rabin at every base in W.
Positivity of the bases ensures existence by the unconditional initial-segment theorem. -/
noncomputable def leastPassingCarmichael (W : Finset ℕ) (_hW : ∀ b ∈ W, 0 < b) : ℕ :=
  sInf {n : ℕ | Nat.IsCarmichael n ∧ ∀ b ∈ W, PrimeTest.StrongMillerRabinPass n (b : ZMod n)}

/-- The minimum is attained and is at most every passing Carmichael number, including
when W is empty. No size comparison between the bases and the witness is needed. -/
theorem isLeast_passingCarmichael (W : Finset ℕ) (hW : ∀ b ∈ W, 0 < b) :
    IsLeast {n : ℕ | Nat.IsCarmichael n ∧ ∀ b ∈ W, PrimeTest.StrongMillerRabinPass n (b : ZMod n)}
      (leastPassingCarmichael W hW) := by
  obtain ⟨n, _, hc, hp⟩ := agp_initial_bases_unbounded (W.sup id) 0
  have hex : ∃ n : ℕ, Nat.IsCarmichael n ∧
      ∀ b ∈ W, PrimeTest.StrongMillerRabinPass n (b : ZMod n) :=
    ⟨n, hc, fun b hb => hp b (hW b hb) (Finset.le_sup (f := id) hb)⟩
  exact ⟨Nat.sInf_mem hex, fun _ hn => Nat.sInf_le hn⟩

/-- A real upper bound for the minimum is equivalent to the existence of a passing
Carmichael witness below that bound. This transfers finite and asymptotic estimates alike. -/
theorem leastPassingCarmichael_le_iff (W : Finset ℕ) (hW : ∀ b ∈ W, 0 < b) (X : ℝ) :
    (leastPassingCarmichael W hW : ℝ) ≤ X ↔ ∃ n : ℕ, (n : ℝ) ≤ X ∧ Nat.IsCarmichael n ∧
      ∀ b ∈ W, PrimeTest.StrongMillerRabinPass n (b : ZMod n) := by
  have h := isLeast_passingCarmichael W hW
  exact ⟨fun hX => ⟨_, hX, h.1⟩, fun ⟨_, hn, hc⟩ => (Nat.cast_le.mpr (h.2 hc)).trans hn⟩

/-- GRH bounds the minimum with coefficient 2.08 and a single constant for all positive W. -/
theorem leastPassingCarmichael_le_GRH (hg : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis) :
    ∃ C > Real.exp (Real.exp 1), ∀ (W : Finset ℕ) (hW : ∀ b ∈ W, 0 < b),
      (leastPassingCarmichael W hW : ℝ) ≤ Real.exp ((structuralHeight C W) ^
        ((52 / 25) * Real.log (Real.log (structuralHeight C W)))) := by
  obtain ⟨C, hC, h⟩ := uniform_structural_witness_GRH hg
  exact ⟨C, hC, fun W hW => (leastPassingCarmichael_le_iff W hW _).mpr (h W hW)⟩

/-- The single modular certificate for bases six, ten, and fifteen bounds their minimum. -/
theorem leastPassingCarmichael_six_ten_fifteen
    (hW : ∀ b ∈ ({6, 10, 15} : Finset ℕ), 0 < b := by decide) :
    leastPassingCarmichael {6, 10, 15} hW ≤ 3215031751 :=
  (isLeast_passingCarmichael _ hW).2 six_ten_fifteen_witness

/-- Rank zero with no forbidden factor three modulo four gives the minimum bound 8911. -/
theorem leastPassingCarmichael_le_8911 {W : Finset ℕ} (hW : ∀ b ∈ W, 0 < b)
    (hr : squareClassRank W = 0) (hν : AnalyticNumberTheory.AGP.threeModFourBaseFactorCount W = 0) :
    leastPassingCarmichael W hW ≤ 8911 :=
  (isLeast_passingCarmichael W hW).2 (rank_zero_witness_8911 hW hr hν)

/-- Every subset of the singleton base one, including the empty set, has minimum at most 561. -/
theorem leastPassingCarmichael_le_561 {W : Finset ℕ} (h : W ⊆ {1}) :
    leastPassingCarmichael W
      (fun b hb => (Finset.mem_singleton.mp (h hb) : b = 1) ▸ Nat.zero_lt_one) ≤ 561 := by
  exact (isLeast_passingCarmichael W _).2 (singleton_subset_witness_561 h)

end PseudoPrime.PrimeTest.MillerRabin.AGP
