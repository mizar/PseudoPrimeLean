/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalShortTurn
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalRotatedTable

/-! # Factor evaluation for integer endpoint sums -/

@[expose] public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- A trial divisor from the primes below forty. Falling back to n is
always safe because the direct phase works at every positive base. -/
def shortDivisor (n : ℕ) : ℕ :=
  if n % 2 == 0 then 2
  else
    if n % 3 == 0 then 3
    else
      if n % 5 == 0 then 5
      else
        if n % 7 == 0 then 7
        else
          if n % 11 == 0 then 11
          else
            if n % 13 == 0 then 13
            else
              if n % 17 == 0 then 17
              else
                if n % 19 == 0 then 19
                else
                  if n % 23 == 0 then 23
                  else
                    if n % 29 == 0 then 29
                    else if n % 31 == 0 then 31 else if n % 37 == 0 then 37 else n

/-- Check the proposed split and ensure the first factor is a direct
seed. The argument does not rely on completeness of the divisor list. -/
def shortSplit (n : ℕ) : Bool :=
  let p := shortDivisor n
  decide (2 ≤ p ∧ p < n ∧ n = p * (n / p) ∧ shortDivisor p = p)

/-- Direct evaluation at a base, with the exact unit at one. -/
def shortStart (m : ℕ) (r : ℕ → ℤ × ℤ) (n : ℕ) : ℤ × ℤ :=
  if n == 1 then (2 ^ 48, 0) else shortSeedValue m n (r n)

/-- Each accepted split removes a factor of at least two. On exhaustion
of the depth bound use the direct evaluation. -/
def shortBuild (m : ℕ) (r : ℕ → ℤ × ℤ) : ℕ → ℕ → ℤ × ℤ
  | 0, n => shortStart m r n
  | j + 1, n =>
    if shortSplit n then
      shortMul (shortStart m r (shortDivisor n)) (shortBuild m r j (n / shortDivisor n))
    else shortStart m r n

/-- The quotient of a checked split belongs to the preceding dyadic range. -/
private theorem short_split_lt {n j : ℕ} (hn : n < 2 ^ (j + 1)) (h : shortSplit n = true) :
    n / shortDivisor n < 2 ^ j := by
  simp only [shortSplit, decide_eq_true_eq] at h
  obtain ⟨hp, _, he, _⟩ := h
  rw [pow_succ'] at hn
  apply (Nat.mul_lt_mul_left (by decide : 0 < 2)).mp
  exact (Nat.mul_le_mul_right _ hp).trans_lt (he ▸ hn)

/-- Below the dyadic threshold, an additional level changes no output. -/
private theorem short_build_stable (m : ℕ) (r : ℕ → ℤ × ℤ) {j n : ℕ} (hn : n < 2 ^ j) :
    shortBuild m r j n = shortBuild m r (j + 1) n := by
  induction j generalizing n with
  | zero =>
    have h : n = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hn)
    subst n
    rw [shortBuild, shortBuild, ite_eq_right (by decide : shortSplit 0 ≠ true)]
  | succ j ih =>
    conv_rhs => rw [shortBuild]
    conv_lhs => rw [shortBuild]
    by_cases h : shortSplit n = true
    · rw [ite_eq_left h, ite_eq_left h, ih (short_split_lt hn h)]
    · rw [ite_eq_right h, ite_eq_right h]

/-- Eleven levels cover every base through 1600. -/
def shortPowers (m : ℕ) (r : ℕ → ℤ × ℤ) (n : ℕ) : ℤ × ℤ :=
  shortBuild m r 11 n

/-- Every unsplit base at least two is evaluated by its center phase. -/
private theorem direct_seed (m : ℕ) (r : ℕ → ℤ × ℤ) {p : ℕ} (hp : 2 ≤ p)
    (hs : shortSplit p ≠ true) : shortPowers m r p = shortSeedValue m p (r p) := by
  have hd : p ≠ 1 := (show 1 < p from hp).ne'
  rw [shortPowers, shortBuild, ite_eq_right hs, shortStart,
    ite_eq_right (by simpa only [beq_iff_eq] using hd)]

/-- The computed powers form a valid rotation table whenever each
direct amplitude is accurate at its own base. -/
theorem short_powers_table (m : ℕ) {N : ℕ} (hu : N ≤ 1600) (r : ℕ → ℤ × ℤ) {δ : ℝ}
    (hr :
      ∀ p,
        0 < p →
          p ≤ 1600 →
          ‖shortDecode (r p) - (p : ℂ) ^ (-(↑(1 / 2 : ℝ) + ↑δ * Complex.I))‖ ≤ 1 / 2 ^ 48) :
    RotatedTable m N δ (shortPowers m r) := by
  refine ⟨?_, ?_⟩
  · rw [shortPowers, shortBuild, ite_eq_right (by decide : shortSplit 1 ≠ true), shortStart,
      ite_eq_left (by decide : (1 : ℕ) == 1)]
  intro n hn hN
  by_cases h : shortSplit n = true
  · have ht := short_split_lt (show n < 2 ^ (10 + 1) from (hN.trans hu).trans_lt (by decide)) h
    have hd := h
    simp only [shortSplit, decide_eq_true_eq] at hd
    obtain ⟨hp, hl, he, hq⟩ := hd
    have hpos := lt_of_lt_of_le (by decide : 0 < 2) hp
    have hs : shortSplit (shortDivisor n) ≠ true := by
      intro ha
      simp only [shortSplit, decide_eq_true_eq] at ha
      exact (Nat.ne_of_lt ha.2.1) hq
    refine
      Or.inr
        ⟨_, _, hp, Nat.div_pos hl.le hpos, he,
          ⟨_, hr _ hpos (hl.le.trans (hN.trans hu)), direct_seed m r hp hs⟩, ?_⟩
    conv_lhs => rw [shortPowers, shortBuild, ite_eq_left h]
    rw [short_build_stable m r ht]
    conv_rhs => rw [shortPowers, shortBuild, ite_eq_right hs]
    rfl
  · exact
      Or.inl ⟨_, hr _ (lt_of_lt_of_le (by decide : 0 < 2) hn) (hN.trans hu), direct_seed m r hn h⟩

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
