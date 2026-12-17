/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortAllocation
public import PseudoPrime.Analysis.PrimeLog20
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortPowers
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortMask
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortEnumeration
import all PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal.JointPackedMask
import all PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal.ThetaPackedBasis4096
import Mathlib.Tactic.FinCases

/-! # Certifying the logarithmic cell for every direct prime power -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Compute the scaled split for the direct pair (p,e) from the two
twenty-decimal ticks of log p. All powers of p share these ticks. -/
def directRecord (p e : ℕ) : DirectSplit :=
  let v := Analysis.primeLog20 p
  DirectSplit.ofLog (10 ^ 20) p e v.1 v.2

/-- Both endpoints of the logarithm enclosure must fit in one interval
of width 1/3200 and the interval must end no later than 12.1. -/
def directPosition (p e : ℕ) : Bool :=
  let v := Analysis.primeLog20 p
  let i := 3200 * e * v.1 / 10 ^ 20
  decide (i < 38720 ∧ 3200 * e * v.2 ≤ 10 ^ 20 * (i + 1))

private theorem small_positions : ∀ p ∈ directSmall, directPosition p 1 = true := by
  decide +kernel

private theorem power_positions :
    ∀ x ∈ directPowers, directPosition x.2 x.1 = true := by
  decide +kernel

private def badPosition (i : ℕ) : ℕ :=
  if directPosition (1001 + 2 * i) 1 then 0 else 1

private def positionFailures (j : ℕ) : ℕ :=
  liveSum badPosition 12 (4096 * j) (directMask >>> (4096 * j))

private theorem block_position {j : ℕ} (h : positionFailures j = 0) {k : ℕ} (hk : k < 4096)
    (hm : directMask.testBit (4096 * j + k) = true) :
    directPosition (1001 + 2 * (4096 * j + k)) 1 = true := by
  rw [positionFailures, live_sum_eq] at h
  have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ Nat.zero_le _)).mp h k
    (Finset.mem_range.mpr hk)
  rw [Nat.testBit_shiftRight, hm, ite_eq_left rfl, badPosition] at hz
  split at hz
  · assumption
  · exact (Nat.one_ne_zero hz).elim

private theorem large_positions (h : ∀ j : Fin 22, positionFailures j.val = 0)
    {p : ℕ} (hp : p.Prime) (hl : 1001 ≤ p) (hu : p < 179872) :
    directPosition p 1 = true := by
  obtain ⟨i, hi, heq⟩ := large_slot hp hl hu
  have hm := (direct_mask_iff i).mpr ⟨hi, heq.symm ▸ hp⟩
  have hj : i / 4096 < 22 :=
    (Nat.div_lt_iff_lt_mul (by decide)).mpr (hi.trans (by decide))
  have hb := block_position (j := i / 4096) (h ⟨_, hj⟩) (Nat.mod_lt i (by decide : 0 < 4096))
    (by rw [Nat.div_add_mod]; exact hm)
  rw [Nat.div_add_mod, heq] at hb
  exact hb

private theorem checked_position (h : ∀ j : Fin 22, positionFailures j.val = 0)
    {p e : ℕ} (hp : DirectPair p e) : directPosition p e = true := by
  obtain ⟨hprime, he, hb⟩ := hp
  rcases (show 1 ≤ e from he).eq_or_lt with he | he
  · subst e
    rw [pow_one] at hb
    rcases lt_or_ge p 1001 with hl | hl
    · exact small_positions p ((direct_small_iff p).mpr ⟨hl, hprime⟩)
    · exact large_positions h hprime hl hb
  · exact power_positions (e, p) (mem_direct_powers hprime he hb)

-- Each of the 22 disjoint blocks covers 4096 possible odd positions.
set_option maxHeartbeats 3000000 in
-- Separate reductions bound the live arithmetic at each logarithmic cell check.
private theorem no_position_failures (j : Fin 22) : positionFailures j.val = 0 := by
  fin_cases j <;> decide +kernel

/-- All 16459 records have valid logarithmic positions and enclose both
endpoint contributions. Evaluate the sieve in 4096-slot blocks, then apply
the integer logarithm and square-root error theorems to each live pair. -/
theorem direct_record_valid (p e : ℕ) (hp : DirectPair p e) :
    (directRecord p e).Valid (10 ^ 20) p e := by
  have h := checked_position no_position_failures hp
  unfold directPosition at h
  have ht := of_decide_eq_true h
  have hl := Analysis.prime_log20_bounds hp.1.pos
  have hs : (0 : ℕ) < 10 ^ 20 := by decide
  apply DirectSplit.of_log_valid hs hp.1.pos _ ht.1 ht.2
  simpa only [Nat.cast_pow, Nat.cast_ofNat] using hl

/-- The explicit split comparison at the common scale suffices for the
signed direct prefix. The logarithm, position, square root and rounding
hypotheses have all been discharged for the concrete records. -/
theorem ShortRow.Valid.direct_prefix {a : ShortRow} (ha : a.Valid)
    (hn : 1210 ≤ a.s * a.n) {P X : ℝ}
    (hp : (10 : ℝ) ^ 20 * P ≤
      directPairs (fun p e ↦ (directRecord p e).contribution a 3 X p)) :
    P ≤ signedPairMass a.test X 179872 := by
  apply ha.prefix_of_split (by decide : (0 : ℕ) < 10 ^ 20) direct_record_valid hn
  simpa only [Nat.cast_pow, Nat.cast_ofNat] using hp

end PseudoPrime.PrimeTestBounds.MillerRabin
