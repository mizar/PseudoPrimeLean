/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortSingle
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortMassCover
public import Mathlib.NumberTheory.CarmichaelNumber
import PseudoPrime.PrimeTestBounds.MillerRabin.FiniteIndexStructure

/-! # Small levels and the squarefree Korselt alternative -/

public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- A divisor of square at most b n is within the conductor budget of
the single-character comparison. Take logarithms of the integer bound. -/
theorem SingleMassAbove.small_level {n q b : ℕ} [NeZero q] {X : ℝ}
    (h : SingleMassAbove b (Real.log n) X) (hn : 1 < n) (ho : Odd n) (hqn : q ∣ n)
    (hg : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis) (hb : 0 < b) (hq : q ^ 2 ≤ b * n)
    (H : Subgroup (ZMod q)ˣ) (hH : H ≠ ⊤)
    (hpass :
      ∀ a : ℕ,
        PrimeTest.StrongMillerRabinPass n (a : ZMod n) →
          ∃ u : (ZMod q)ˣ, u ∈ H ∧ (u : ZMod q) = (a : ZMod q)) :
    HasRejectingPrime n X := by
  have hl :=
    Real.log_le_log (pow_pos (Nat.cast_pos.mpr (NeZero.pos q) : (0 : ℝ) < q) 2)
      (show (q : ℝ) ^ 2 ≤ b * (n : ℝ) by exact_mod_cast hq)
  have hnp : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hn)
  rw [Real.log_pow, Real.log_mul (Nat.cast_pos.mpr hb).ne' hnp.ne', Nat.cast_ofNat] at hl
  exact h.local_witness hn ho hqn hg (by linarith only [hl]) H hH hpass

/-- For a Carmichael number every unit is a Fermat liar. Apply the
finite-index classification with the whole unit group and index one.
The small divisor branch uses the single comparison, while the uniform
triple branch is handled separately. -/
theorem fixedShort_carmichael {n b : ℕ} {X : ℝ} (hn : 1 < n) (ho : Odd n) (hc : ¬n.Prime)
    (hC : n.IsCarmichael) (hg : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis) (hb : 0 < b)
    (hs : SingleMassAbove b (Real.log n) X) (ht : UniformKorseltTriple n → HasRejectingPrime n X) :
    HasRejectingPrime n X := by
  let : NeZero n := hC.neZero
  have htop : (⊤ : Subgroup (ZMod n)ˣ) ≤ PrimeTest.fermatSubgroup n := fun u _ ↦
    hC.zmod_unit_pow_sub_one u
  have hi : (⊤ : Subgroup (ZMod n)ˣ).index ≤ 1 := Subgroup.index_top.le
  rcases
    localSubgroup_or_uniformKorseltTriple hn ho hc ⊤ htop (le_refl 1)
      (by
        rw [one_pow]; exact hn.le)
      hi with
    ⟨q, hq, hd, hsize, H, hH, hp⟩ | hu
  · let : NeZero q := ⟨(Nat.lt_of_lt_of_le (by decide : 0 < 2) hq).ne'⟩
    exact hs.small_level hn ho hd hg hb (hsize.trans (Nat.mul_le_mul_right n hb)) H hH hp
  · exact ht hu

end PseudoPrime.PrimeTestBounds.MillerRabin
