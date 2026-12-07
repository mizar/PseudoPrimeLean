/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.CoefficientFinite027
public import PseudoPrime.AnalyticNumberTheory.Arithmetic.MobiusSegment
import all PseudoPrime.PrimeTestBounds.MillerRabin.CoefficientFinite027

/-! # Assembling the one-sided Chebyshev certificate for coefficient 0.27 -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The absolute integer endpoint at grid index `i`, truncated at the
largest cutoff in the 0.27 witness interval. Consecutive endpoints are
65,536 apart until the last cell. These indices identify the increment
checks that extend the Chebyshev anchor. -/
@[expose] public def finite027PsiEdge (i : ℕ) : ℕ := min (16253616128 + i * 65536) 24300000000

private theorem psi_edge_eq_left {i : ℕ} (hi : i < 122779) :
    finite027PsiEdge i = 16253616128 + i * 65536 := by
  rw [finite027PsiEdge, min_eq_left]
  exact (Nat.add_le_add_left (Nat.mul_le_mul_right 65536 (Nat.le_of_lt_succ hi)) _).trans
    (by decide : 16253616128 + 122778 * 65536 ≤ 24300000000)

/-- A starting lower bound and independently checked increments suffice
for the left bounds of the adaptive Chebyshev grid. A middle increment is
needed only in cells that split. The integer crossing checks then give the
one-sided Chebyshev input of the finite 0.27 witness theorem. -/
public theorem finite027_psi_of_prefix_checks {L : ℝ} {q : ℕ} {w : ℕ → ℕ}
    (hL : L ∈ Set.Icc (245354 : ℝ) 300000) (hq : 0 < q)
    (hanchor : (w (finite027PsiEdge 0) : ℝ) / q ≤ Chebyshev.psi (finite027PsiEdge 0))
    (hincrements : ∀ i : Fin 122779,
      let a := finite027PsiEdge i
      let b := finite027PsiEdge (i.val + 1)
      (w b : ℝ) / q ≤ (w a : ℝ) / q + (Chebyshev.psi b - Chebyshev.psi a))
    (hcells : ∀ i : Fin 122779,
      let a := 16253616128 + i.val * 65536
      let m := min (a + 32768) 24300000000
      let b := min (a + 65536) 24300000000
      36 * (b * q - w a) ^ 2 ≤ 49 * b * q ^ 2 ∨
        (36 * (m * q - w a) ^ 2 ≤ 49 * m * q ^ 2 ∧
          (w m : ℝ) / q ≤ (w a : ℝ) / q + (Chebyshev.psi m - Chebyshev.psi a) ∧
          36 * (b * q - w m) ^ 2 ≤ 49 * b * q ^ 2)) :
    let X := 0.27 * L ^ 2
    X - 1.17 * Real.sqrt X ≤ Chebyshev.psi X := by
  have hprefix : ∀ i ≤ 122779,
      (w (finite027PsiEdge i) : ℝ) / q ≤ Chebyshev.psi (finite027PsiEdge i) := by
    intro i
    induction i with
    | zero => exact fun _ ↦ hanchor
    | succ i ih =>
      intro hi
      have hprev := ih (Nat.le_of_succ_le hi)
      have hinc := hincrements ⟨i, hi⟩
      linarith only [hprev, hinc]
  apply finite027_psi_of_adaptive_grid (w := w) hL hq
  intro i a m b
  have hleft : (w a : ℝ) / q ≤ Chebyshev.psi a := by
    simpa only [a, psi_edge_eq_left i.isLt] using hprefix i i.isLt.le
  refine ⟨hleft, ?_⟩
  rcases hcells i with hwhole | ⟨hfirst, hmid, hsecond⟩
  · exact Or.inl hwhole
  · exact Or.inr ⟨hfirst, by linarith only [hleft, hmid], hsecond⟩

/-- The proposed integer comparison for the Möbius sum gives the
fixed-point Chebyshev anchor at the start of the adaptive grid. That
comparison is the remaining finite input for this starting point. -/
public theorem finite027_psi_anchor_of_ticks
    (hcheck : 17871064938953671134165 ≤
      AnalyticNumberTheory.Arithmetic.psiMobiusLowerTicks 16253616128 127489) :
    (17871064938953671134165 : ℝ) / 1099511627776 ≤ Chebyshev.psi (16253616128 : ℕ) := by
  have h := AnalyticNumberTheory.Arithmetic.psi_mobius_ticks_lower (by decide) hcheck
  simpa only [Int.cast_ofNat, Nat.cast_ofNat] using h

/-- Evaluate the factorial contribution to the Chebyshev anchor in
independent Möbius segments with prime bases through 357. A checked
Mertens quotient table and the integer comparison then yield the anchor. -/
public theorem finite027_psi_anchor_of_blocks {count : ℕ} (edge : ℕ → ℕ)
    (hzero : edge 0 = 0) (hmono : Monotone edge) (hend : edge count = 127489)
    (values : ℕ → ℤ)
    (hquot : ∀ i, 0 < i →
      values (16253616128 / i) = AnalyticNumberTheory.Arithmetic.mobiusPrefix (16253616128 / i))
    (hk : values 127489 = AnalyticNumberTheory.Arithmetic.mobiusPrefix 127489)
    (hcheck : 17871064938953671134165 ≤
      (∑ i ∈ Finset.range count,
        AnalyticNumberTheory.Arithmetic.mobiusSegmentSum (edge i + 1) (edge (i + 1) + 1) 357
          (fun d z ↦ AnalyticNumberTheory.Arithmetic.signedLowerTick z
            (AnalyticNumberTheory.Arithmetic.mobiusFactorialTicks (16253616128 / d)))) +
      ∑ m ∈ Finset.Ioc 0 (16253616128 / 127490),
        AnalyticNumberTheory.Arithmetic.signedLowerTick (values (16253616128 / m) - values 127489)
          (AnalyticNumberTheory.Arithmetic.mobiusLogTicks m)) :
    (17871064938953671134165 : ℝ) / 1099511627776 ≤ Chebyshev.psi (16253616128 : ℕ) := by
  apply finite027_psi_anchor_of_ticks
  rw [AnalyticNumberTheory.Arithmetic.psi_mobius_ticks_eq_blocks edge hzero hmono hend
    (by decide : 127489 + 1 ≤ (357 + 1) ^ 2) values hquot hk]
  exact hcheck

/-- The proposed comparison for the Möbius sum certifies the entire
first adaptive cell. Its crossing check is performed here. -/
public theorem finite027_psi_first_cell {x : ℝ} (hx : (406340450883 / 25 : ℝ) ≤ x)
    (hxb : x ≤ 16253681664)
    (hcheck : 17871064938953671134165 ≤
      AnalyticNumberTheory.Arithmetic.psiMobiusLowerTicks 16253616128 127489) :
    x - 1.17 * Real.sqrt x ≤ Chebyshev.psi x := by
  exact finite027_psi_on_wide_cell (a := 16253616128) (b := 16253681664)
    (q := 1099511627776) (w := 17871064938953671134165) hx
    (by norm_num only [Nat.cast_ofNat]; linarith only [hx]) hxb
    (by norm_num only [Nat.cast_ofNat]; linarith only [hx]) (by decide)
    (by simpa only [Nat.cast_ofNat] using finite027_psi_anchor_of_ticks hcheck) (by decide +kernel)

end PseudoPrime.PrimeTestBounds.MillerRabin
