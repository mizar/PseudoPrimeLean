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
@[expose]
public def finite027PsiEdge (i : ℕ) : ℕ :=
  min (16253616128 + i * 65536) 24300000000

private theorem psi_edge_eq_left {i : ℕ} (hi : i < 122779) :
    finite027PsiEdge i = 16253616128 + i * 65536 := by
  rw [finite027PsiEdge, min_eq_left]
  exact
    (Nat.add_le_add_left (Nat.mul_le_mul_right 65536 (Nat.le_of_lt_succ hi)) _).trans
      (by decide : 16253616128 + 122778 * 65536 ≤ 24300000000)

/-- A starting lower bound and independently checked increments suffice
for the left bounds of the adaptive Chebyshev grid. A middle increment is
needed only in cells that split. The integer crossing checks then give the
one-sided Chebyshev input of the finite 0.27 witness theorem. -/
public theorem finite027_psi_of_prefix_checks {L : ℝ} {q : ℕ} {w : ℕ → ℕ}
    (hL : L ∈ Set.Icc (245354 : ℝ) 300000) (hq : 0 < q)
    (hanchor : (w (finite027PsiEdge 0) : ℝ) / q ≤ Chebyshev.psi (finite027PsiEdge 0))
    (hincrements :
      ∀ i : Fin 122779,
        let a := finite027PsiEdge i
        let b := finite027PsiEdge (i.val + 1)
        (w b : ℝ) / q ≤ (w a : ℝ) / q + (Chebyshev.psi b - Chebyshev.psi a))
    (hcells :
      ∀ i : Fin 122779,
        let a := 16253616128 + i.val * 65536
        let m := min (a + 32768) 24300000000
        let b := min (a + 65536) 24300000000
        36 * (b * q - w a) ^ 2 ≤ 49 * b * q ^ 2 ∨
          (36 * (m * q - w a) ^ 2 ≤ 49 * m * q ^ 2 ∧
            (w m : ℝ) / q ≤ (w a : ℝ) / q + (Chebyshev.psi m - Chebyshev.psi a) ∧
            36 * (b * q - w m) ^ 2 ≤ 49 * b * q ^ 2)) :
    let X := 0.27 * L ^ 2
    X - 1.17 * Real.sqrt X ≤ Chebyshev.psi X := by
  have hprefix :
    ∀ i ≤ 122779, (w (finite027PsiEdge i) : ℝ) / q ≤ Chebyshev.psi (finite027PsiEdge i) := by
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
    (hcheck :
      17871064938953671134165 ≤
        AnalyticNumberTheory.Arithmetic.psiMobiusLowerTicks 16253616128 127489) :
    (17871064938953671134165 : ℝ) / 1099511627776 ≤ Chebyshev.psi (16253616128 : ℕ) := by
  have h := AnalyticNumberTheory.Arithmetic.psi_mobius_ticks_lower (by decide) hcheck
  simpa only [Int.cast_ofNat, Nat.cast_ofNat] using h

/-- Evaluate the factorial contribution to the Chebyshev anchor in
independent Möbius segments with prime bases through 357. A checked
Mertens quotient table and the integer comparison then yield the anchor. -/
public theorem finite027_psi_anchor_of_blocks {count : ℕ} (edge : ℕ → ℕ) (hzero : edge 0 = 0)
    (hmono : Monotone edge) (hend : edge count = 127489) (values : ℕ → ℤ)
    (hquot :
      ∀ i,
        0 < i →
          values (16253616128 / i) = AnalyticNumberTheory.Arithmetic.mobiusPrefix (16253616128 / i))
    (hk : values 127489 = AnalyticNumberTheory.Arithmetic.mobiusPrefix 127489)
    (hcheck :
      17871064938953671134165 ≤
        (∑ i ∈ Finset.range count,
            AnalyticNumberTheory.Arithmetic.mobiusSegmentSum (edge i + 1) (edge (i + 1) + 1) 357
              (fun d z ↦
                AnalyticNumberTheory.Arithmetic.signedLowerTick z
                  (AnalyticNumberTheory.Arithmetic.mobiusFactorialTicks (16253616128 / d)))) +
          ∑ m ∈ Finset.Ioc 0 (16253616128 / 127490),
            AnalyticNumberTheory.Arithmetic.signedLowerTick
              (values (16253616128 / m) - values 127489)
              (AnalyticNumberTheory.Arithmetic.mobiusLogTicks m)) :
    (17871064938953671134165 : ℝ) / 1099511627776 ≤ Chebyshev.psi (16253616128 : ℕ) := by
  apply finite027_psi_anchor_of_ticks
  rw [AnalyticNumberTheory.Arithmetic.psi_mobius_ticks_eq_blocks edge hzero hmono hend
      (by decide : 127489 + 1 ≤ (357 + 1) ^ 2) values hquot hk]
  exact hcheck

/-- The Chebyshev anchor follows from factorial segments and two compact
Mertens tables, indexed by small arguments and by large-quotient denominators.
Only Möbius values through 127489 are needed for the recurrence checks. -/
public theorem finite027_psi_anchor_of_rows {count : ℕ} (edge : ℕ → ℕ) (hzero : edge 0 = 0)
    (hmono : Monotone edge) (hend : edge count = 127489) (small large mu : ℕ → ℤ)
    (hmu : ∀ m, 0 < m → m ≤ 127489 → mu m = ArithmeticFunction.moebius m)
    (hsmall : ∀ x ≤ 127489, small x = AnalyticNumberTheory.Arithmetic.mobiusPrefix x)
    (hrows :
      ∀ i,
        2 ≤ i →
          i ≤ 127489 →
          127489 < 16253616128 / i →
          large i =
            AnalyticNumberTheory.Arithmetic.mertensQuotientRow
              (AnalyticNumberTheory.Arithmetic.floorQuotientLookup 16253616128 small large) mu
              (16253616128 / i))
    (hcheck :
      17871064938953671134165 ≤
        (∑ i ∈ Finset.range count,
            AnalyticNumberTheory.Arithmetic.mobiusSegmentSum (edge i + 1) (edge (i + 1) + 1) 357
              (fun d z ↦
                AnalyticNumberTheory.Arithmetic.signedLowerTick z
                  (AnalyticNumberTheory.Arithmetic.mobiusFactorialTicks (16253616128 / d)))) +
          AnalyticNumberTheory.Arithmetic.psiQuotientTicks 16253616128 127489
            (AnalyticNumberTheory.Arithmetic.floorQuotientLookup 16253616128 small large)) :
    (17871064938953671134165 : ℝ) / 1099511627776 ≤ Chebyshev.psi (16253616128 : ℕ) := by
  have hroot : Nat.sqrt 16253616128 = 127489 := by decide +kernel
  have hquot :=
    AnalyticNumberTheory.Arithmetic.mobius_prefix_of_compact_rows (n := 16253616128) small large mu
      (by simpa only [hroot] using hmu) (by simpa only [hroot] using hsmall)
      (by simpa only [hroot] using hrows)
  have hk := hquot 127490 (by decide)
  apply finite027_psi_anchor_of_ticks
  rw [AnalyticNumberTheory.Arithmetic.psi_mobius_ticks_eq_sparse_blocks edge hzero hmono hend
      (by decide : 127489 + 1 ≤ (357 + 1) ^ 2) _ hquot hk]
  exact hcheck

/-- Certify the Chebyshev anchor from a single small-prefix table, split
Mertens rows, and two partitions of the weighted sum. Each numerical
block contributes one scalar integer, and the factorial part reuses
the verified prefix differences. -/
public theorem finite027_psi_anchor_of_parts {nf nq : ℕ} (fedge qedge : ℕ → ℕ) (hf0 : fedge 0 = 0)
    (hq0 : qedge 0 = 1) (hfm : Monotone fedge) (hqm : Monotone qedge) (hfend : fedge nf = 127489)
    (hqend : qedge nq = 127489) (small large : ℕ → ℤ)
    (hsmall : ∀ x ≤ 127489, small x = AnalyticNumberTheory.Arithmetic.mobiusPrefix x)
    (hrows :
      ∀ i,
        2 ≤ i →
          i ≤ 127489 →
          127489 < 16253616128 / i →
          ∃ (count : ℕ) (edge : ℕ → ℕ),
            edge 0 = 0 ∧
              Monotone edge ∧
              edge count = (16253616128 / i).sqrt ∧
              large i =
                1 -
                  ∑ j ∈ Finset.range count,
                    AnalyticNumberTheory.Arithmetic.mertensRowPart 16253616128 127489 i
                      (16253616128 / i).sqrt (edge j) (edge (j + 1)) small large
                      (AnalyticNumberTheory.Arithmetic.mobiusFromPrefix small))
    (hcheck :
      17871064938953671134165 ≤
        (∑ j ∈ Finset.range nf,
            AnalyticNumberTheory.Arithmetic.psiFactorialPart 16253616128 (fedge j) (fedge (j + 1))
              (AnalyticNumberTheory.Arithmetic.mobiusFromPrefix small)) +
          ∑ j ∈ Finset.range nq,
            AnalyticNumberTheory.Arithmetic.psiQuotientPart 16253616128 127489 (qedge j)
              (qedge (j + 1))
              (AnalyticNumberTheory.Arithmetic.floorQuotientLookup 16253616128 small large)) :
    (17871064938953671134165 : ℝ) / 1099511627776 ≤ Chebyshev.psi (16253616128 : ℕ) := by
  have hroot : Nat.sqrt 16253616128 = 127489 := by decide +kernel
  have hcut : 127489 = 16253616128 / (Nat.sqrt 16253616128 + 1) := by rw [hroot]
  have hmu := fun m hm hb ↦
    AnalyticNumberTheory.Arithmetic.mobius_from_prefix_eq small hsmall (m := m) hm hb
  have hquot :=
    AnalyticNumberTheory.Arithmetic.mobius_prefix_of_compact_rows (n := 16253616128) small large
      (AnalyticNumberTheory.Arithmetic.mobiusFromPrefix small) (by simpa only [hroot] using hmu)
      (by simpa only [hroot] using hsmall)
      (by
        intro i hi hb hx
        rw [hroot] at hb hx
        obtain ⟨_, edge, he0, hem, hend, hsum⟩ := hrows i hi hb hx
        rw [AnalyticNumberTheory.Arithmetic.mertens_row_of_blocks ((by decide : 0 < 2).trans_le hi)
            hcut rfl edge he0 hem hend]
        exact hsum)
  have hk := hquot 127490 (by decide)
  apply finite027_psi_anchor_of_ticks
  rw [AnalyticNumberTheory.Arithmetic.psi_mobius_ticks_eq_parts fedge qedge hf0 hq0 hfm hqm hfend
      hqend _ _ hmu hquot hk]
  exact hcheck

/-- Once the anchor is certified, the integer crossing check gives
the one-sided Chebyshev estimate throughout the first adaptive cell. -/
public theorem finite027_psi_first_cell_of_anchor {x : ℝ} (hx : (406340450883 / 25 : ℝ) ≤ x)
    (hxb : x ≤ 16253681664)
    (hanchor : (17871064938953671134165 : ℝ) / 1099511627776 ≤ Chebyshev.psi (16253616128 : ℕ)) :
    x - 1.17 * Real.sqrt x ≤ Chebyshev.psi x := by
  exact
    finite027_psi_on_wide_cell (a := 16253616128) (b := 16253681664) (q := 1099511627776) (w :=
      17871064938953671134165) hx
      (by
        norm_num only [Nat.cast_ofNat]; linarith only [hx])
      hxb
      (by
        norm_num only [Nat.cast_ofNat]; linarith only [hx])
      (by decide) (by simpa only [Nat.cast_ofNat] using hanchor) (by decide +kernel)

/-- The proposed comparison for the Möbius sum certifies the entire
first adaptive cell. Its crossing check is performed here. -/
public theorem finite027_psi_first_cell {x : ℝ} (hx : (406340450883 / 25 : ℝ) ≤ x)
    (hxb : x ≤ 16253681664)
    (hcheck :
      17871064938953671134165 ≤
        AnalyticNumberTheory.Arithmetic.psiMobiusLowerTicks 16253616128 127489) :
    x - 1.17 * Real.sqrt x ≤ Chebyshev.psi x :=
  finite027_psi_first_cell_of_anchor hx hxb (finite027_psi_anchor_of_ticks hcheck)

end PseudoPrime.PrimeTestBounds.MillerRabin
