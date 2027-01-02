/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import Mathlib.Data.Nat.Prime.Factorial

/-! # Primality checks with a shared factorial for finite certificates -/

@[expose] public section

namespace PseudoPrime.NumberTheory

/-- For a cutoff `s` and candidate `n`, test coprimality with `s!` whenever
`max 1 s < n < (s + 1)^2`. Use the minimum-factor test outside this interval.
The result decides primality for every input. A fixed cutoff lets the kernel
share one factorial over all entries of a finite prime table. -/
def factorialPrimeCheck (s n : ℕ) : Bool :=
  if max 1 s < n ∧ n < (s + 1) ^ 2 then decide (n.gcd s.factorial = 1)
  else @decide n.Prime (Nat.decidablePrime' n)

/-- Within the cutoff interval, coprimality with the factorial implies primality.
A composite number has a least factor at most its square root, contradicting
coprimality. This proves the positive branch of the finite prime test. -/
private theorem prime_of_factorial {s n : ℕ} (h : max 1 s < n ∧ n < (s + 1) ^ 2)
    (hc : n.Coprime s.factorial) : n.Prime := by
  by_contra hp
  have h1 : 1 < n := (le_max_left 1 s).trans_lt h.1
  have hmin := (Nat.coprime_factorial_iff h1.ne').mp hc
  exact
    (not_lt_of_ge (Nat.pow_le_pow_left (Nat.succ_le_of_lt hmin) 2))
      ((Nat.minFac_sq_le_self (Nat.zero_lt_of_lt h1) hp).trans_lt h.2)

/-- For any cutoff and natural candidate, the factorial check succeeds exactly
for primes. Use the least factor bound in the fast branch and the minimum-factor
decision otherwise. This transfers primality to checked certificate entries. -/
theorem factorialPrimeCheck_iff (s n : ℕ) : factorialPrimeCheck s n = true ↔ n.Prime := by
  unfold factorialPrimeCheck
  split
  next h =>
    rw [decide_eq_true_eq, ← Nat.coprime_iff_gcd_eq_one]
    exact
      ⟨prime_of_factorial h, fun hp ↦ hp.coprime_factorial_of_lt ((le_max_right 1 s).trans_lt h.1)⟩
  next =>
    let : Decidable n.Prime := Nat.decidablePrime' n
    rw [decide_eq_true_eq]

/-- At any fixed cutoff, the factorial and minimum-factor prime predicates agree.
Boolean extensionality turns the pointwise characterization into an equality
that can replace the predicate of a list filter before kernel reduction. -/
theorem factorialPrimeCheck_eq (s : ℕ) :
    factorialPrimeCheck s = (fun n ↦ @decide n.Prime (Nat.decidablePrime' n)) := by
  funext n
  apply Bool.eq_iff_iff.mpr
  let : Decidable n.Prime := Nat.decidablePrime' n
  rw [factorialPrimeCheck_iff, decide_eq_true_eq]

end PseudoPrime.NumberTheory
