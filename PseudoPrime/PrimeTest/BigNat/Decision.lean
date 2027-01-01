/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTest.BigNat.Selfridge
public import PseudoPrime.PrimeTest.BigNat.Lucas
public import PseudoPrime.PrimeTest.MillerRabin.Prime

/-!
# Arithmetic contracts for ordinary and strengthened BPSW

The Miller–Rabin loop precedes the square test, Selfridge selection and Lucas check.
For a fallible implementation the return clauses require agreement on successful
returns. Allocation, limb operations and their refinement are outside this model.
-/

@[expose] public section

namespace PseudoPrime.PrimeTest.BigNat

/-- Evaluate the selected magnitude. A factor stop or exhaustion never yields a pass.
The oddness check packages the Method A* identity for use by either Lucas test. -/
def evaluate (check : ℕ → LucasParams → Bool) (n : ℕ) : Option ℕ → Bool
  | none => false
  | some m => if hm : Odd m then check n (params m hm) else false

/-- The odd-input Lucas stage first rejects squares and then evaluates the first wheel stop.
The filter controls only which magnitudes need a symbol evaluation. -/
def lucasStage (keep : ℕ → Bool) (check : ℕ → LucasParams → Bool) (n : ℕ) : Bool :=
  if IsSquare n then false else evaluate check n (selfridgeScan keep n)

/-- On odd n a successful Lucas stage yields a valid bounded magnitude and a passing evaluator.
The least screened stop supplies the index and the check excludes the factor case. -/
theorem stage_pass {n : ℕ} (ho : Odd n) (check : ℕ → LucasParams → Bool)
    (hit : lucasStage (fun _ ↦ true) check n = true) :
    ∃ m,
      5 ≤ m ∧
        m < 3 * n ∧
        ∃ hm : Odd m, jacobiSym (selfridgeD m) n = -1 ∧ check n (params m hm) = true := by
  by_cases hsq : IsSquare n
  · rw [lucasStage, ite_eq_left hsq] at hit
    exact False.elim (Bool.false_ne_true hit)
  rw [lucasStage, ite_eq_right hsq] at hit
  cases hs : selfridgeScan (fun _ ↦ true) n with
  | none =>
    rw [hs, evaluate] at hit
    exact False.elim (Bool.false_ne_true hit)
  | some i =>
    obtain ⟨h5, hl, hi, _, _, _, hj⟩ := selected_spec ho hsq hs
    rw [hs, evaluate, dite_eq_left hi] at hit
    exact ⟨i, h5, hl, hi, hj.1.2, hit⟩

/-- The strengthened Lucas stage satisfies the arithmetic pass condition for any odd input.
The stage supplies the two magnitude bounds required by the pass witness. -/
theorem stage_lucas_pass {n : ℕ} (ho : Odd n)
    (hit : lucasStage (fun _ ↦ true) checkedLucas n = true) : LucasPass n := by
  obtain ⟨m, h5, hl, hm, hj, hc⟩ := stage_pass ho checkedLucas hit
  exact lucas_pass ho h5 hl hm hj hc

/-- Both versions of the Lucas stage accept odd primes.
The shared stronger result yields the ordinary strong flag as its first Lucas condition. -/
theorem stage_prime {n : ℕ} (hp : n.Prime) (ho : Odd n) :
    lucasStage (fun _ ↦ true) checkedLucas n = true ∧
      lucasStage (fun _ ↦ true) ordinaryLucas n = true := by
  have hns := (Nat.prime_iff.mp hp).not_isSquare
  obtain ⟨i, hi⟩ := prime_candidate hp
  obtain ⟨_, _, hm, _, _, _, hs⟩ := selected_spec ho hns hi
  have hj := hs.1.2
  have hc := checked_prime hp ho (params i hm) hj
  have hf := ((checked_iff ho (params i hm) hj).mp hc).2.1
  simp only [lucasStage, ite_eq_right hns, hi, evaluate, dite_eq_left hm]
  exact ⟨hc, (ordinary_iff ho _).mpr hf⟩

/-- Arithmetic control flow for the two probable-prime tests. The case n=2 is separate.
An odd input above two passes the base-two MR loop before any Lucas work. -/
def run (keep : ℕ → Bool) (check : ℕ → LucasParams → Bool) (n : ℕ) : Bool :=
  if n = 2 then true
  else if 2 < n ∧ Odd n then strongMillerRabinWithBaseLoop n 2 && lucasStage keep check n else false

/-- Keeping only primes from five, nine and fifteen preserves the output on every input.
The loop equality is needed only on odd nonsquares, irrespective of the chosen evaluator. -/
theorem run_filtered_eq (check : ℕ → LucasParams → Bool) (n : ℕ) :
    run primeOrExceptional check n = run (fun _ ↦ true) check n := by
  by_cases hg : 2 < n ∧ Odd n
  · by_cases hsq : IsSquare n
    · simp only [run, lucasStage, ite_eq_left hsq]
    simp only [run, lucasStage, selfridge_filtered_eq hg.2 hsq]
  · simp only [run, ite_eq_right hg]

/-- A successful test either took the branch for two or passed both checks at an odd n above two.
This is the shared elimination rule for both pass statements. -/
theorem run_success {n : ℕ} (check : ℕ → LucasParams → Bool)
    (hit : run (fun _ ↦ true) check n = true) :
    n = 2 ∨ 2 < n ∧ Odd n ∧ MRPass n 2 ∧ lucasStage (fun _ ↦ true) check n = true := by
  by_cases ht : n = 2
  · exact Or.inl ht
  rw [run, ite_eq_right ht] at hit
  by_cases hg : 2 < n ∧ Odd n
  · rw [ite_eq_left hg, Bool.and_eq_true] at hit
    exact Or.inr ⟨hg.1, hg.2, mr_pass (Nat.lt_trans (by decide) hg.1) hg.2 hit.1, hit.2⟩
  rw [ite_eq_right hg] at hit
  exact False.elim (Bool.false_ne_true hit)

/-- A successful ordinary evaluation supplies its own strong Lucas predicate and MR evidence.
No terminal companion or Euler identity is asserted for this branch. -/
theorem ordinary_pass {n : ℕ} (hit : run (fun _ ↦ true) ordinaryLucas n = true) :
    n = 2 ∨
      2 < n ∧
        n % 2 = 1 ∧
        MRPass n 2 ∧
        ∃ m,
          5 ≤ m ∧
            m < 3 * n ∧
            ∃ hm : Odd m,
              jacobiSym (selfridgeD m) n = -1 ∧ IsStrongLucasProbablePrime n (params m hm) := by
  rcases run_success ordinaryLucas hit with h | ⟨hn, ho, hm, hs⟩
  · exact Or.inl h
  obtain ⟨i, h5, hl, hi, hj, hc⟩ := stage_pass ho ordinaryLucas hs
  exact Or.inr ⟨hn, Nat.odd_iff.mp ho, hm, i, h5, hl, hi, hj, (ordinary_iff ho _).mp hc⟩

/-- The pass clause of baillie_psw_strengthened on the arithmetic evaluation.
This is a one-way implication and permits composite probable primes. -/
theorem pass {n : ℕ} (hit : run (fun _ ↦ true) checkedLucas n = true) :
    n = 2 ∨ 2 < n ∧ n % 2 = 1 ∧ MRPass n 2 ∧ LucasPass n := by
  rcases run_success checkedLucas hit with h | ⟨hn, ho, hm, hs⟩
  · exact Or.inl h
  exact Or.inr ⟨hn, Nat.odd_iff.mp ho, hm, stage_lucas_pass ho hs⟩

/-- An input with no proper divisor above one passes both arithmetic evaluators.
The prime branch for two is immediate. Other primes pass MR and the bounded Lucas stage. -/
theorem prime_acceptance {n : ℕ} (hn : 1 < n) (hd : ∀ d : ℕ, 1 < d → d < n → n % d ≠ 0) :
    run (fun _ ↦ true) checkedLucas n = true ∧ run (fun _ ↦ true) ordinaryLucas n = true := by
  have hp := Nat.prime_def_lt'.mpr ⟨hn, fun d h1 hlt h ↦ hd d h1 hlt (Nat.mod_eq_zero_of_dvd h)⟩
  by_cases ht : n = 2
  · simp only [run, ite_eq_left ht, and_self]
  have ho := hp.odd_of_ne_two ht
  have hg : 2 < n ∧ Odd n := ⟨Nat.lt_of_le_of_ne hp.two_le (Ne.symm ht), ho⟩
  have hm := strongMillerRabinWithBase_of_prime hp (Nat.coprime_two_left.mpr ho)
  simp only [run, ite_eq_right ht, ite_eq_left hg, strongMillerRabinWithBaseLoop_eq, hm,
    Bool.true_and]
  exact stage_prime hp ho

/-- Both BigNat return clauses follow if each successful result agrees with the arithmetic run.
Errors carry no Boolean obligation. Agreement of the limb implementation with the arithmetic
model is a separate refinement premise, and this theorem makes no allocation guarantee. -/
theorem ensures {ε : Type} {n : ℕ} (result : Except ε Bool)
    (agree : ∀ b, result = .ok b → b = run (fun _ ↦ true) checkedLucas n) :
    (result = .ok true → n = 2 ∨ 2 < n ∧ n % 2 = 1 ∧ MRPass n 2 ∧ LucasPass n) ∧
      (1 < n → (∀ d : ℕ, 1 < d → d < n → n % d ≠ 0) → ∀ b, result = .ok b → b = true) := by
  exact
    ⟨fun h ↦ pass (agree true h).symm, fun hn hd b h ↦ (agree b h).trans (prime_acceptance hn hd).1⟩

end PseudoPrime.PrimeTest.BigNat
