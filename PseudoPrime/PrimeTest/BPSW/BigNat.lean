/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTest.Basic
public import PseudoPrime.PrimeTest.BigNat.Decision
public import PseudoPrime.PrimeTest.BigNat.OrdinaryPQ

/-!
# Executable BPSW tests for the BigNat arithmetic model

Both tests run the base-two Miller–Rabin loop, reject squares and use the bounded
factor-detecting Selfridge wheel. The ordinary test evaluates the leading-bit PQ procedure.
The strengthened test checks the Q symbol before testing the shared Lucas state.
Each test has the common one-sided primality specification. The strengthened result also
satisfies the pass and prime-acceptance clauses for a successful BigNat return.
-/

@[expose] public section

namespace PseudoPrime.PrimeTest

namespace BigNat

/-- The checked arithmetic evaluator has the guarded form used for a Montgomery comparison.
Split on the Q symbol before invoking the shared strong, companion and Euler scan. -/
theorem checkedLucas_eq (n : ℕ) (p : LucasParams) :
    checkedLucas n p =
      if jacobiSym p.Q n = 0 then false else strengthenedLucasSharedEulerCore n p := by
  by_cases h : jacobiSym p.Q n = 0
  · rw [checkedLucas, ite_eq_left h, decide_eq_false (not_not.mpr h), Bool.false_and]
  rw [checkedLucas, ite_eq_right h, decide_eq_true h, Bool.true_and]

/-- Two checks agree on the Lucas stage at odd n if they agree at every negative discriminant
symbol. Squares and failed selections reject directly. A successful selection supplies the
Jacobi hypothesis needed to replace the check. -/
private theorem stage_congr {n : ℕ} (ho : Odd n) {a b : ℕ → LucasParams → Bool}
    (h : ∀ p, jacobiSym p.D n = -1 → a n p = b n p) :
    lucasStage (fun _ ↦ true) a n = lucasStage (fun _ ↦ true) b n := by
  by_cases hs : IsSquare n
  · simp only [lucasStage, ite_eq_left hs]
  rw [lucasStage, lucasStage, ite_eq_right hs, ite_eq_right hs]
  cases hit : selfridgeScan (fun _ ↦ true) n with
  | none => rfl
  | some i =>
    obtain ⟨_, _, hi, _, _, _, hj⟩ := selected_spec ho hs hit
    rw [evaluate, evaluate, dite_eq_left hi, dite_eq_left hi]
    exact h (params i hi) hj.1.2

/-- Replacing the Lucas evaluator preserves the full test at n if the two agree on odd
inputs with a negative discriminant symbol. The other branches do not call the evaluator.
This allows a modular implementation to establish just its local comparison. -/
theorem run_congr {n : ℕ} {a b : ℕ → LucasParams → Bool}
    (h : Odd n → ∀ p, jacobiSym p.D n = -1 → a n p = b n p) :
    run (fun _ ↦ true) a n = run (fun _ ↦ true) b n := by
  by_cases hg : 2 < n ∧ Odd n
  · simp only [run, stage_congr hg.2 (h hg.2)]
  · simp only [run, ite_eq_right hg]

/-- Evaluate the ordinary strong condition using the leading-bit PQ implementation.
The caller supplies the Method A* parameters after the Selfridge scan. -/
def ordinaryPQ (n : ℕ) (p : LucasParams) : Bool :=
  strongLucasWithPQ n p.P p.Q

/-- On all n the leading-bit PQ test agrees with the ordinary arithmetic model.
At selected parameters both evaluate the same strong predicate. -/
theorem run_pq_eq (n : ℕ) :
    run (fun _ ↦ true) ordinaryPQ n = run (fun _ ↦ true) ordinaryLucas n := by
  apply run_congr
  intro ho p hj
  exact Bool.eq_iff_iff.mpr ((pq_iff ho p hj).trans (ordinary_iff ho p).symm)

/-- Prime inputs pass both arithmetic tests. Translate primality into the no-divisor
premise of the BigNat contract for the common filter specification. -/
theorem run_of_prime {n : ℕ} (hp : n.Prime) :
    run (fun _ ↦ true) checkedLucas n = true ∧ run (fun _ ↦ true) ordinaryPQ n = true := by
  rw [run_pq_eq]
  exact
    prime_acceptance hp.one_lt fun d h1 hlt hd ↦
      (Nat.prime_def_lt'.mp hp).2 d h1 hlt (Nat.dvd_of_mod_eq_zero hd)

/-- The shared outer branches settle all small and even inputs. Combined with prime
acceptance this gives the common primality filter contract for either evaluator. -/
theorem run_spec (check : ℕ → LucasParams → Bool)
    (hp : ∀ {n : ℕ}, n.Prime → run (fun _ ↦ true) check n = true) :
    PrimalityTestSpec (run (fun _ ↦ true) check) := by
  refine ⟨rfl, rfl, rfl, ?_, hp⟩
  intro n ht he
  have hg : ¬(2 < n ∧ Odd n) := fun h ↦ Nat.not_even_iff_odd.mpr h.2 he
  rw [run, ite_eq_right ht, ite_eq_right hg]

end BigNat

/-- Ordinary BPSW on natural numbers with the BigNat wheel and the leading-bit Lucas
procedure. A true result records a probable prime, including the special input two. -/
def bailliePSWBigNat (n : ℕ) : Bool :=
  BigNat.run (fun _ ↦ true) BigNat.ordinaryPQ n

/-- Strengthened BPSW on natural numbers with the BigNat wheel and the checked Lucas
procedure. A true result requires the terminal V and Euler identities on the odd branch. -/
def strengthenedBPSWBigNat (n : ℕ) : Bool :=
  BigNat.run (fun _ ↦ true) BigNat.checkedLucas n

/-- The ordinary executable rejects zero, one and even inputs other than two, and accepts
every prime. Apply the common branch analysis and the leading-bit equivalence. -/
theorem bailliePSWBigNat_spec : PrimalityTestSpec bailliePSWBigNat := by
  exact BigNat.run_spec BigNat.ordinaryPQ fun hp ↦ (BigNat.run_of_prime hp).2

/-- The strengthened executable satisfies the same one-sided contract. The finite-field
and Euler identities provide the checked prime branch. -/
theorem strengthenedBPSWBigNat_spec : PrimalityTestSpec strengthenedBPSWBigNat := by
  exact BigNat.run_spec BigNat.checkedLucas fun hp ↦ (BigNat.run_of_prime hp).1

/-- A success of the leading-bit test at n gives the MR and strong Lucas conditions,
or n is two. Transport the ordinary arithmetic statement along the PQ equality. -/
theorem bailliePSWBigNat_pass {n : ℕ} (h : bailliePSWBigNat n = true) :
    n = 2 ∨
      2 < n ∧
        n % 2 = 1 ∧
        BigNat.MRPass n 2 ∧
        ∃ m,
          5 ≤ m ∧
            m < 3 * n ∧
            ∃ hm : Odd m,
              jacobiSym (selfridgeD m) n = -1 ∧
                IsStrongLucasProbablePrime n (BigNat.params m hm) := by
  rw [bailliePSWBigNat, BigNat.run_pq_eq] at h
  exact BigNat.ordinary_pass h

/-- A strengthened success at n supplies exactly the two arithmetic pass predicates on
the odd branch. The branch at two needs neither computation. -/
theorem strengthenedBPSWBigNat_pass {n : ℕ} (h : strengthenedBPSWBigNat n = true) :
    n = 2 ∨ 2 < n ∧ n % 2 = 1 ∧ BigNat.MRPass n 2 ∧ BigNat.LucasPass n := by
  rw [strengthenedBPSWBigNat] at h
  exact BigNat.pass h

/-- For a fallible implementation that returns the guarded Lucas comparison on the
selected parameters, both BigNat postconditions follow from agreement with the remaining
control flow on successful returns. Errors need no Boolean witness. -/
theorem strengthenedBPSWBigNat_ensures {ε : Type} {n : ℕ} (result : Except ε Bool)
    (check : ℕ → LucasParams → Bool)
    (core :
      Odd n →
        ∀ p : LucasParams,
          jacobiSym p.D n = -1 →
            check n p = if jacobiSym p.Q n = 0 then false else strengthenedLucasSharedEulerCore n p)
    (ctrl : ∀ b, result = .ok b → b = BigNat.run (fun _ ↦ true) check n) :
    (result = .ok true → n = 2 ∨ 2 < n ∧ n % 2 = 1 ∧ BigNat.MRPass n 2 ∧ BigNat.LucasPass n) ∧
      (1 < n → (∀ d : ℕ, 1 < d → d < n → n % d ≠ 0) → ∀ b, result = .ok b → b = true) := by
  apply BigNat.ensures
  intro b hb
  apply (ctrl b hb).trans
  exact BigNat.run_congr fun ho p hj ↦ (core ho p hj).trans (BigNat.checkedLucas_eq n p).symm

end PseudoPrime.PrimeTest
