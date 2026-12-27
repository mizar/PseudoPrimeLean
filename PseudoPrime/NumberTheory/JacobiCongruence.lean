/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.NumberTheory.Jacobi.Numerator
public import Mathlib.Data.Nat.Squarefree
public import Mathlib.NumberTheory.LSeries.PrimesInAP
public import Mathlib.NumberTheory.FundamentalDiscriminant
public import Mathlib.Tactic

/-! # General bounds and arithmetic certificates -/

@[expose] public section

namespace PseudoPrime.NumberTheory

/-- A proper divisor of an odd squarefree modulus admits a representative that is
`1` modulo the divisor but has Jacobi value `-1` modulo the full modulus. -/
theorem exists_nat_one_modEq_and_jacobiSym_eq_neg_one {d c : ℕ} (hdodd : Odd d)
    (hdsq : Squarefree d) (hc : c ∣ d) (hnot : ¬d ∣ c) :
    ∃ a : ℕ, a ≡ 1 [MOD c] ∧ jacobiSym a d = -1 := by
  have hd0 : d ≠ 0 := by
    intro hd
    subst d
    exact (Nat.not_odd_iff_even.mpr (by simp only [Even.zero])) hdodd
  have hc0 : c ≠ 0 := by
    intro hc0
    subst c
    exact hd0 (Nat.eq_zero_of_zero_dvd hc)
  let r := d / c
  have hprod : r * c = d := by
    dsimp only [r]
    exact Nat.div_mul_cancel hc
  have hcop : r.Coprime c := by
    have h := Nat.coprime_div_gcd_of_squarefree (n := c) hdsq
    simpa only [Nat.gcd_eq_right hc] using h
  have hrgt : 1 < r := by
    by_contra hle
    have hle' : r ≤ 1 := Nat.le_of_not_gt hle
    rcases (Nat.le_one_iff_eq_zero_or_eq_one.mp hle') with hr0 | hr1
    · have hzero : (0 : ℕ) * c = d := by simpa only [hr0] using hprod
      exact hd0 (by simpa only [zero_mul] using hzero.symm)
    · apply hnot
      rw [← hprod, hr1]
      simp only [one_mul]
      exact dvd_refl c
  have hrodd : Odd r := by
    have hoddprod : Odd (r * c) := by simpa only [hprod] using hdodd
    exact (Nat.odd_mul.mp hoddprod).1
  have hrsq : Squarefree r := Squarefree.squarefree_of_dvd (Nat.div_dvd_of_dvd hc) hdsq
  have hrsns : ¬IsSquare r := by
    rintro ⟨x, hx⟩
    have hxne : x ≠ 1 := by
      intro hx1
      subst x
      have : r = 1 := by simpa only [mul_one] using hx
      exact (Nat.ne_of_gt hrgt) this
    have hpow : Squarefree (x ^ 2) := by simpa only [pow_two, ← hx] using hrsq
    have hiff := Nat.squarefree_pow_iff hxne (by decide : 2 ≠ 0)
    have hbad : (2 : ℕ) = 1 := (hiff.mp hpow).2
    norm_num only at hbad
  obtain ⟨b, hb⟩ := exists_nat_jacobiSym_eq_neg_one_of_odd_nonsquare hrodd hrsns
  let k := Nat.chineseRemainder hcop.symm 1 b
  refine ⟨k, k.prop.1, ?_⟩
  rw [← hprod, Nat.mul_comm r c, jacobiSym.mul_right']
  · have hkc : jacobiSym (k : ℤ) c = 1 := by
      have hkint : (k : ℤ) % c = (1 : ℤ) % c := by exact_mod_cast k.prop.1
      rw [jacobiSym.mod_left' hkint, jacobiSym.one_left]
    have hkr : jacobiSym (k : ℤ) r = -1 := by
      have hkrint : (k : ℤ) % r = (b : ℤ) % r := by exact_mod_cast k.prop.2
      rw [jacobiSym.mod_left' hkrint]
      exact hb
    rw [hkc, hkr]
    norm_num only
  · exact hc0
  · exact Nat.ne_zero_of_lt (Nat.zero_lt_of_lt hrgt)

/-- A prime in the same residue class removes the square-factor obstruction: the
representative can additionally be chosen coprime to any positive square factor. -/
theorem exists_odd_modEq_jacobi_neg_one_coprime {d c s : ℕ} (hdodd : Odd d) (hdsq : Squarefree d)
    (hc : c ∣ d) (hnot : ¬d ∣ c) (hs : 0 < s) :
    ∃ a : ℕ, Odd a ∧ a ≡ 1 [MOD c] ∧ jacobiSym a d = -1 ∧ Nat.Coprime a s := by
  obtain ⟨k, hk, hj⟩ := exists_nat_one_modEq_and_jacobiSym_eq_neg_one hdodd hdsq hc hnot
  have hcopd : Nat.Coprime k d := by
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne
    have hz : jacobiSym (k : ℤ) d = 0 := by
      apply (jacobiSym.eq_zero_iff).mpr
      exact ⟨(Odd.pos hdodd).ne', by simpa only [Int.gcd_natCast_natCast, ne_eq] using hne⟩
    rw [hz] at hj
    norm_num only at hj
  obtain ⟨p, hpgt, hp, hpk⟩ :=
    Nat.forall_exists_prime_gt_and_modEq (max s 2) (Odd.pos hdodd).ne' hcopd
  have hpodd : Odd p := hp.odd_of_ne_two (Nat.ne_of_gt (lt_of_le_of_lt (le_max_right s 2) hpgt))
  have hpc : p ≡ 1 [MOD c] := by exact (Nat.ModEq.of_dvd hc hpk).trans hk
  have hpjac : jacobiSym (p : ℤ) d = -1 := by
    have hmod : (p : ℤ) % d = (k : ℤ) % d := by exact_mod_cast hpk
    rw [jacobiSym.mod_left' hmod]
    exact hj
  refine ⟨p, hpodd, hpc, hpjac, ?_⟩
  apply hp.coprime_iff_not_dvd.mpr
  intro hps
  have hple : p ≤ s := Nat.le_of_dvd hs hps
  exact Nat.not_lt_of_ge (Nat.le_trans hple (le_max_left s 2)) hpgt

end PseudoPrime.NumberTheory
