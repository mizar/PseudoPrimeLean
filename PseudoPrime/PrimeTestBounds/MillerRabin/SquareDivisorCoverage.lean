/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.CountCandidateLogCheck
public import PseudoPrime.PrimeTestBounds.MillerRabin.SquareLocalCounting

/-! # Transfer square-coverage certificates to square divisors -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- An odd input divisible by a prime square has a bounded rejecting prime
when a certified prime supply and multichoose count cover the logarithm of that
square. The local kernel is formed using the original input. -/
theorem squareDivisor_candidate {n p B M k : ℕ} (hn : 1 < n) (ho : Odd n) (hp : p.Prime)
    (hp2 : p ≠ 2) (hdiv : p ^ 2 ∣ n) (hB : 1 < B) (hpi : M ≤ B.primeCounting) {u v : ℝ}
    (hsize : (k : ℝ) * Real.log B ≤ u) (hlo : u < Real.log (p ^ 2 : ℕ))
    (hhi : Real.log (p ^ 2 : ℕ) ≤ 2 * v) (hcount : v < Real.log (Nat.choose (M + k) k : ℝ)) :
    ∃ r : ℕ, r.Prime ∧ r ≤ B ∧ ¬PrimeTest.StrongMillerRabinPass n (r : ZMod n) := by
  have hsize' : (k : ℝ) * Real.log B < Real.log (p ^ 2 : ℕ) := hsize.trans_lt hlo
  have hcount' : Real.log (p ^ 2 : ℕ) < 2 * Real.log (Nat.choose (M + k) k : ℝ) := by
    linarith only [hhi, hcount]
  obtain ⟨hs, hc⟩ := square_choose_of_log_bounds hp rfl hB hsize' hcount'
  exact
    exists_prime_primePow_multichoose_count hn ho hp hp2 (by norm_num only : 0 < 2) hdiv B M k hB
      hpi hs hc

/-- Below the seed cap, the prime divisor itself is a bounded rejecting
witness. Its square divides the original input and determines the logarithm. -/
theorem squareDivisor_seed {n p B : ℕ} (hn : 1 < n) (ho : Odd n) (hp : p.Prime) (hdiv : p ^ 2 ∣ n)
    (cap : ℚ) (hcap : (cap : ℝ) < 2 * Real.log (B + 1)) (hlog : Real.log (p ^ 2 : ℕ) ≤ (cap : ℝ)) :
    ∃ r : ℕ, r.Prime ∧ r ≤ B ∧ ¬PrimeTest.StrongMillerRabinPass n (r : ZMod n) := by
  have hpB : p ≤ B := by
    by_contra hpB
    have hpge : (B : ℝ) + 1 ≤ p := by exact_mod_cast (Nat.succ_le_of_lt (lt_of_not_ge hpB))
    have hpos : (0 : ℝ) < (B : ℝ) + 1 :=
      add_pos_of_nonneg_of_pos (Nat.cast_nonneg B) (by norm_num only)
    have hpLog := Real.log_le_log hpos hpge
    have hnLog : Real.log (p ^ 2 : ℕ) = 2 * Real.log p := by
      rw [Nat.cast_pow, Real.log_pow]
      norm_num only [Nat.cast_ofNat]
    linarith only [hcap, hlog, hpLog, hnLog]
  have hpn : p ∣ n := (dvd_pow_self p (by decide : 2 ≠ 0)).trans hdiv
  exact ⟨p, hp, hpB, PrimeTest.strongMillerRabinPass_not_of_prime_dvd hn ho hp hpn⟩

/-- Check a list in order. Each candidate starts no later than the current cap and
fits the quadratic budget at the first possible input. Twice its lower endpoint
becomes the next cap. The final cap must cover the requested upper endpoint. -/
def squareChainCheck (c lo hi : ℚ) : ℚ → List CountRow → Bool
  | cap, [] => decide (hi ≤ cap)
  | cap, d :: ds =>
    decide (d.candidate.upper ≤ cap ∧ (d.candidate.bound : ℚ) ≤ c * max lo cap ^ 2) &&
      squareChainCheck c lo hi (2 * d.candidate.lower) ds

/-- A rational budget checked at a nonnegative lower endpoint holds at larger inputs.
This transfers both the seed and each candidate cutoff to the actual logarithm. -/
private theorem square_budget {B : ℕ} {c x : ℚ} {y : ℝ} (hc : 0 ≤ (c : ℝ)) (hx : 0 ≤ (x : ℝ))
    (hy : (x : ℝ) ≤ y) (hb : (B : ℚ) ≤ c * x ^ 2) : (B : ℝ) ≤ (c : ℝ) * y ^ 2 := by
  have h := (Rat.cast_le (K := ℝ)).mpr hb
  simp only [Rat.cast_natCast, Rat.cast_mul, Rat.cast_pow] at h
  exact h.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx hy 2) hc)

/-- A certified candidate supplies a rejecting prime when the logarithm of
the square divisor exceeds the current cap and lies below twice the lower endpoint.
The input dominates the divisor, so the checked budget applies to its logarithm. -/
private theorem square_step {n p : ℕ} (hn : 1 < n) (ho : Odd n) (hp : p.Prime) (hdiv : p ^ 2 ∣ n)
    {c lo cap : ℚ} (hc : 0 ≤ (c : ℝ)) (hl : 0 ≤ (lo : ℝ)) (hL : (lo : ℝ) ≤ Real.log n)
    (hle : Real.log (p ^ 2 : ℕ) ≤ Real.log n) (d : CountRow) (h : d.Valid)
    (hu : d.candidate.upper ≤ cap) (hb : (d.candidate.bound : ℚ) ≤ c * max lo cap ^ 2)
    (hx : (cap : ℝ) < Real.log (p ^ 2 : ℕ))
    (hy : Real.log (p ^ 2 : ℕ) ≤ ((2 * d.candidate.lower : ℚ) : ℝ)) :
    ∃ r : ℕ,
      r.Prime ∧
        (r : ℝ) ≤ (c : ℝ) * Real.log n ^ 2 ∧ ¬PrimeTest.StrongMillerRabinPass n (r : ZMod n) := by
  have hp2 := ho.ne_two_of_dvd_nat ((dvd_pow_self p (by decide : 2 ≠ 0)).trans hdiv)
  simp only [Rat.cast_mul, Rat.cast_ofNat] at hy
  obtain ⟨r, hr, hrB, hf⟩ :=
    squareDivisor_candidate hn ho hp hp2 hdiv h.2.1 h.2.2 (d.sound h.1).1
      (((Rat.cast_le (K := ℝ)).mpr hu).trans_lt hx) hy (d.sound h.1).2
  have hmax := max_le hL (hx.le.trans hle)
  have hpos := hl.trans (le_max_left _ (cap : ℝ))
  rw [← Rat.cast_max] at hmax hpos
  exact ⟨r, hr, (Nat.cast_le.mpr hrB).trans (square_budget hc hpos hmax hb), hf⟩

/-- For an odd input divisible by a prime square, extend the seed witness through
a certified list. Induct on the list, passing the witness below each cap
to the next candidate. This handles both square and square-divisor applications. -/
theorem squareDivisor_chain {n p : ℕ} (hn : 1 < n) (ho : Odd n) (hp : p.Prime) (hdiv : p ^ 2 ∣ n)
    {c lo hi cap : ℚ} (hc : 0 ≤ (c : ℝ)) (hl : 0 ≤ (lo : ℝ)) (hL : (lo : ℝ) ≤ Real.log n)
    (hU : Real.log n ≤ (hi : ℝ)) (L : List CountRow) (hLcert : ∀ d ∈ L, d.Valid)
    (hcheck : squareChainCheck c lo hi cap L = true)
    (hbase :
      Real.log (p ^ 2 : ℕ) ≤ (cap : ℝ) →
        ∃ r : ℕ,
          r.Prime ∧
            (r : ℝ) ≤ (c : ℝ) * Real.log n ^ 2 ∧ ¬PrimeTest.StrongMillerRabinPass n (r : ZMod n)) :
    ∃ r : ℕ,
      r.Prime ∧
        (r : ℝ) ≤ (c : ℝ) * Real.log n ^ 2 ∧ ¬PrimeTest.StrongMillerRabinPass n (r : ZMod n) := by
  have hle :=
    Real.log_le_log (Nat.cast_pos.mpr (pow_pos hp.pos 2))
      (Nat.cast_le.mpr (Nat.le_of_dvd (Nat.zero_lt_of_lt hn) hdiv))
  induction L generalizing cap with
  | nil =>
    have he : hi ≤ cap := of_decide_eq_true hcheck
    exact hbase (hle.trans (hU.trans ((Rat.cast_le (K := ℝ)).mpr he)))
  | cons d ds ih =>
    rw [List.forall_mem_cons] at hLcert
    rw [squareChainCheck, Bool.and_eq_true] at hcheck
    obtain ⟨hu, hb⟩ := of_decide_eq_true hcheck.1
    apply ih hLcert.2 hcheck.2
    intro hy
    by_cases hx : Real.log (p ^ 2 : ℕ) ≤ (cap : ℝ)
    · exact hbase hx
    · exact square_step hn ho hp hdiv hc hl hL hle d hLcert.1 hu hb (lt_of_not_ge hx) hy

/-- A verified logarithmic seed and certified chain give a rejecting prime for any
odd input with a prime-square divisor and logarithm in the specified interval.
Use the divisor itself at the seed, then propagate the quadratic budget along the list. -/
theorem squareCoverage_sound_divisor {n p B : ℕ} (hn : 1 < n) (ho : Odd n) (hp : p.Prime)
    (hdiv : p ^ 2 ∣ n) {c lo hi cap : ℚ} (hc : 0 ≤ (c : ℝ)) (hl : 0 ≤ (lo : ℝ))
    (hL : (lo : ℝ) ≤ Real.log n) (hU : Real.log n ≤ (hi : ℝ))
    (hseed : (cap : ℝ) < 2 * Real.log (B + 1)) (hb : (B : ℚ) ≤ c * lo ^ 2) (L : List CountRow)
    (hcert : ∀ d ∈ L, d.Valid) (hcheck : squareChainCheck c lo hi cap L = true) :
    ∃ r : ℕ,
      r.Prime ∧
        (r : ℝ) ≤ (c : ℝ) * Real.log n ^ 2 ∧ ¬PrimeTest.StrongMillerRabinPass n (r : ZMod n) := by
  apply squareDivisor_chain hn ho hp hdiv hc hl hL hU L hcert hcheck
  intro hx
  obtain ⟨r, hr, hrB, hf⟩ := squareDivisor_seed hn ho hp hdiv cap hseed hx
  exact ⟨r, hr, (Nat.cast_le.mpr hrB).trans (square_budget hc hl hL hb), hf⟩

end PseudoPrime.PrimeTestBounds.MillerRabin
