/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.ChirpWindow
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.ChirpWindow

/-! # Combining the four chirp products before row extraction -/

@[expose] public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- Pair of real and imaginary words for all 4096 frequencies. -/
def ChirpLayer.reducePair (p : ChirpLayer) : ChirpWord × ChirpWord :=
  let b := 2 ^ 198
  (⟨p.ac.data + b * Analysis.meshOnes 4096 - p.bd.data, p.ac.bias + (b : ℕ) - p.bd.bias⟩,
    ⟨p.ad.data + p.bc.data, p.ad.bias + p.bc.bias⟩)

/-- Ensure the global addition and subtraction have the same effect as on each digit. -/
def ChirpLayer.pairSafe (p : ChirpLayer) : Bool :=
  let b := 2 ^ 198
  let r := p.reducePair.1.data
  Analysis.meshFits 4096 b p.ac.data && Analysis.meshFits 4096 b p.bd.data &&
    Analysis.meshFits 4096 b p.ad.data &&
    Analysis.meshFits 4096 b p.bc.data &&
    Analysis.meshFits 4096 (2 * b) r &&
    (r + p.bd.data == p.ac.data + b * Analysis.meshOnes 4096)

/-- For a digit inside the grid, disjoint ranges in the packed sum rule out all carries
from the preceding digits. -/
private theorem pair_digit_add {x y i : ℕ}
    (h : ∀ j ≤ i, Analysis.meshDigit x j + Analysis.meshDigit y j < Analysis.meshRadix 1) :
    Analysis.meshDigit (x + y) i = Analysis.meshDigit x i + Analysis.meshDigit y i := by
  have ht :=
    Analysis.mesh_digit_linear (a := 1) (b := 1) (x := x) (y := y) (j := i)
      (fun j hj => by simpa only [one_mul] using h j hj)
  simpa only [one_mul] using ht

/-- The upper bound checked on a product applies to every digit in the grid. -/
private theorem pair_digit_bound {x i : ℕ} (hx : Analysis.meshFits 4096 (2 ^ 198) x = true)
    (hi : i < 4096) : Analysis.meshDigit x i < 2 ^ 198 := by
  exact Analysis.mesh_fits_lt (by decide) (by decide) hx hi

/-- Addition of two checked products is carry-free throughout the grid. -/
private theorem pair_digit_sum {x y i : ℕ} (hx : Analysis.meshFits 4096 (2 ^ 198) x = true)
    (hy : Analysis.meshFits 4096 (2 ^ 198) y = true) (hi : i < 4096) :
    Analysis.meshDigit (x + y) i = Analysis.meshDigit x i + Analysis.meshDigit y i := by
  apply pair_digit_add
  intro j hj
  exact
    (Nat.add_lt_add (pair_digit_bound hx (hj.trans_lt hi))
          (pair_digit_bound hy (hj.trans_lt hi))).trans
      (by decide)

/-- The exact equality of packed words, with carries excluded on both sides,
recovers the translated difference one digit at a time. -/
private theorem pair_digit_diff {x y z i : ℕ} (hx : Analysis.meshFits 4096 (2 ^ 198) x = true)
    (hy : Analysis.meshFits 4096 (2 ^ 198) y = true)
    (hz : Analysis.meshFits 4096 (2 * 2 ^ 198) z = true)
    (he : z + y = x + 2 ^ 198 * Analysis.meshOnes 4096) (hi : i < 4096) :
    Analysis.meshDigit z i + Analysis.meshDigit y i = Analysis.meshDigit x i + 2 ^ 198 := by
  have hl (j : ℕ) (hj : j ≤ i) :
    Analysis.meshDigit z j + Analysis.meshDigit y j < Analysis.meshRadix 1 := by
    have hu := Analysis.mesh_fits_lt (by decide) (by decide) hz (hj.trans_lt hi)
    exact (Nat.add_lt_add hu (pair_digit_bound hy (hj.trans_lt hi))).trans (by decide)
  have hr (j : ℕ) (hj : j ≤ i) :
    Analysis.meshDigit x j + Analysis.meshDigit (2 ^ 198 * Analysis.meshOnes 4096) j <
      Analysis.meshRadix 1 := by
    rw [Analysis.mesh_digit_const (hj.trans_lt hi) (by decide)]
    exact (Nat.add_lt_add_right (pair_digit_bound hx (hj.trans_lt hi)) _).trans (by decide)
  rw [← pair_digit_add hl, he, pair_digit_add hr, Analysis.mesh_digit_const hi (by decide)]

/-- Read the two combined words at any valid index. The real coordinate includes
the translated subtraction, while the imaginary coordinate uses addition. -/
theorem ChirpLayer.reduce_read (p : ChirpLayer) (h : p.pairSafe = true) {i : ℕ} (hi : i < 4096) :
    p.reducePair.1.read i = p.ac.read i - p.bd.read i ∧
      p.reducePair.2.read i = p.ad.read i + p.bc.read i := by
  simp only [pairSafe, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨ha, hb⟩, hc⟩, hd⟩, hz⟩, he⟩ := h
  have hr := congrArg (fun v : ℕ => (v : ℤ)) (pair_digit_diff ha hb hz he hi)
  simp only [Int.natCast_add] at hr
  simp only [ChirpWord.read_eq, reducePair, pair_digit_sum hc hd hi, Int.natCast_add] at hr ⊢
  exact ⟨by linarith only [hr], by ring⟩

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
