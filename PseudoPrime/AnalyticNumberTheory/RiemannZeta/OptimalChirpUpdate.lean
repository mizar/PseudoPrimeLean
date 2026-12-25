/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalChirpRotation
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.ChirpRotate
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalChirpRotation
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalChirpStarts
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.ChirpError

/-! # Natural rotation and grouping for successive transform blocks -/

@[expose] public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

variable {m : ℕ} {g : Fin m → ℝ} {a h : ℝ} {p : Fin m → ChirpColumn} {q : Fin m → ℤ × ℤ}
  {c d : Fin 4096 → ℤ}

/-- The multiplier is within one binary unit of a unit complex number,
so both its coordinates fit the translation used by natural rotation. -/
theorem ChirpSeeds.multiplier_fits (hs : ChirpSeeds g a h p q c d) (i : Fin m) :
    ColumnFits (q i) := by
  apply column_fits_of_norm
  have ht :=
    norm_le_norm_sub_add (chirpDecode (q i)) (Complex.exp (↑(g i * (4096 * h)) * Complex.I))
  rw [Complex.norm_exp_ofReal_mul_I] at ht
  linarith only [hs.rotation i, ht]

/-- The exact amplitude bound and accumulated error ensure every
intermediate starting pair fits the natural encoding. -/
theorem ChirpSeeds.state_fits (hs : ChirpSeeds g a h p q c d) (hg : ∀ i, 14 ≤ g i) (i : Fin m)
    {k : ℕ} (hk : k ≤ 465) : ColumnFits (rotateColumn (p i) (q i) k).start := by
  apply column_fits_of_norm
  have he := rotate_column_error (hg i) (p i) (hs.rotation i) (hs.initial i) hk
  have hb := block_norm (hg i) a h (p i).freq k
  exact ((norm_le_norm_sub_add _ _).trans (add_le_add he hb)).trans (by norm_num only)

/-- A translated triple after one step, ready for the frequency fold.
The residual is independent of the block number. -/
def stepTriple (v : ChirpColumn) (u : ℤ × ℤ) : ℕ × ℕ × ℕ :=
  let z := columnShift v.start
  let b := columnShift u
  let t := columnRotate z.1 z.2 b.1 b.2
  (t.1, t.2, (v.delta + columnBias).toNat)

/-- With the one-time seed checks, translated updates agree with the
original signed block sequence, including the Taylor input layout. -/
theorem ChirpSeeds.step_eq (hs : ChirpSeeds g a h p q c d) (hg : ∀ i, 14 ≤ g i) (i : Fin m) {k : ℕ}
    (hk : k + 1 ≤ 465) :
    stepTriple (rotateColumn (p i) (q i) k) (q i) = (rotateColumn (p i) (q i) (k + 1)).shifted := by
  have he := hs.state_fits hg i hk
  rw [rotateColumn, Function.iterate_succ_apply'] at he
  have ht := column_rotate_eq (hs.state_fits hg i (Nat.le_of_succ_le hk)) (hs.multiplier_fits i) he
  simp only [stepTriple, ht]
  simp only [rotateColumn, Function.iterate_succ_apply', ChirpColumn.shifted, columnShift]

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
