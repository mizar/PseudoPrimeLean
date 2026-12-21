/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum

/-! # Carry-free verification of simultaneous integer inequalities -/

@[expose] public section

namespace PseudoPrime.Analysis

/-- A place shift by n digits in base 2^200. -/
def meshRadix (n : ℕ) : ℕ :=
  1 <<< (200 * n)

/-- The j-th base-2^200 digit of x, starting at zero. -/
def meshDigit (x j : ℕ) : ℕ :=
  x / meshRadix j % meshRadix 1

/-- A mask with a one in each of n consecutive places. -/
def meshOnes (n : ℕ) : ℕ :=
  (meshRadix n - 1) / (meshRadix 1 - 1)

/-- A bit mask to check that each place fits below a power of two W.
Only the forward implication is needed for verification. -/
def meshFits (n W x : ℕ) : Bool :=
  (x &&& ((W - 1) * meshOnes n)) == x

/-- The radix is positive at every length. -/
theorem mesh_radix_pos (n : ℕ) : 0 < meshRadix n := by
  rw [meshRadix, Nat.shiftLeft_eq, one_mul]
  exact pow_pos two_pos _

/-- Concatenating place shifts adds their lengths. -/
theorem mesh_radix_add (m n : ℕ) : meshRadix (m + n) = meshRadix m * meshRadix n := by
  simp only [meshRadix, Nat.shiftLeft_eq, one_mul, mul_add, pow_add]

/-- Moving the extraction point past a prefix amounts to shifting first. -/
theorem mesh_digit_shift (x j k : ℕ) : meshDigit x (k + j) = meshDigit (x / meshRadix k) j := by
  rw [meshDigit, meshDigit, mesh_radix_add, Nat.div_div_eq_div_mul]

/-- Reducing modulo the radix power leaves earlier digits unchanged. -/
theorem mesh_digit_mod {j n : ℕ} (hj : j < n) (x : ℕ) :
    meshDigit (x % meshRadix n) j = meshDigit x j := by
  have hd : meshRadix (j + 1) ∣ meshRadix n := by
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (show j + 1 ≤ n from hj)
    rw [hk, mesh_radix_add (j + 1) k]
    exact dvd_mul_right _ _
  have he (y : ℕ) : meshDigit y j = y % meshRadix (j + 1) / meshRadix j := by
    rw [meshDigit, mesh_radix_add, Nat.mod_mul_right_div_self]
  rw [he, he x, Nat.mod_mod_of_dvd _ hd]

/-- The quotient of a linear form has no incoming carry if every
earlier digit expression is smaller than the base. -/
private theorem mesh_linear_div (a b x y j : ℕ)
    (h : ∀ i < j, a * meshDigit x i + b * meshDigit y i < meshRadix 1) :
    (a * x + b * y) / meshRadix j = a * (x / meshRadix j) + b * (y / meshRadix j) := by
  induction j with
  | zero => rw [show meshRadix 0 = 1 by decide, Nat.div_one, Nat.div_one, Nat.div_one]
  | succ j ih =>
    have he := ih (fun i hi ↦ h i (Nat.lt_succ_of_lt hi))
    have hu := h j (Nat.lt_succ_self _)
    unfold meshDigit at hu
    rw [mesh_radix_add j 1, ← Nat.div_div_eq_div_mul, he, ← Nat.div_div_eq_div_mul, ←
      Nat.div_div_eq_div_mul]
    generalize x / meshRadix j = u at hu ⊢
    generalize y / meshRadix j = v at hu ⊢
    have hx := Nat.mod_add_div u (meshRadix 1)
    have hy := Nat.mod_add_div v (meshRadix 1)
    have eq :
      a * u + b * v =
        (a * (u % meshRadix 1) + b * (v % meshRadix 1)) +
          meshRadix 1 * (a * (u / meshRadix 1) + b * (v / meshRadix 1)) := by
      linarith only [congrArg (fun z ↦ a * z) hx, congrArg (fun z ↦ b * z) hy]
    rw [eq, Nat.add_mul_div_left _ _ (mesh_radix_pos 1), Nat.div_eq_of_lt hu, zero_add]

/-- A carry-free linear combination evaluates independently at
each digit. The bounds are needed only up to the digit being read. -/
theorem mesh_digit_linear {a b x y j : ℕ}
    (h : ∀ i ≤ j, a * meshDigit x i + b * meshDigit y i < meshRadix 1) :
    meshDigit (a * x + b * y) j = a * meshDigit x j + b * meshDigit y j := by
  have he := mesh_linear_div a b x y j (fun i hi ↦ h i hi.le)
  have hn := h j le_rfl
  unfold meshDigit at hn ⊢
  rw [he, Nat.add_mod, Nat.mul_mod a, Nat.mul_mod b]
  simpa only [Nat.mod_mul_mod, Nat.mod_add_mod, Nat.add_mod_mod] using Nat.mod_eq_of_lt hn

/-- The all-ones mask satisfies the finite geometric sum identity. -/
private theorem mesh_ones_eq (n : ℕ) : meshRadix n = (meshRadix 1 - 1) * meshOnes n + 1 := by
  have h : ∃ z, meshRadix n = (meshRadix 1 - 1) * z + 1 := by
    induction n with
    | zero => exact ⟨0, by decide⟩
    | succ n ih =>
      obtain ⟨z, hz⟩ := ih
      refine ⟨meshRadix 1 * z + 1, ?_⟩
      rw [mesh_radix_add n 1, hz]
      have hb : meshRadix 1 = meshRadix 1 - 1 + 1 := (Nat.sub_add_cancel (mesh_radix_pos 1)).symm
      linarith only [hb]
  obtain ⟨z, hz⟩ := h
  have he : meshOnes n = z := by
    rw [meshOnes, hz, Nat.add_sub_cancel,
      Nat.mul_div_cancel_left _ (by decide : 0 < meshRadix 1 - 1)]
  rw [he, hz]

/-- Each place of the replicated mask contains the chosen constant. -/
theorem mesh_digit_const {n j c : ℕ} (hj : j < n) (hc : c < meshRadix 1) :
    meshDigit (c * meshOnes n) j = c := by
  have hs (k : ℕ) : meshOnes (k + 1) = 1 + meshRadix 1 * meshOnes k := by
    apply mul_left_cancel₀ (by decide : meshRadix 1 - 1 ≠ 0)
    have he := mesh_ones_eq (k + 1)
    rw [mesh_radix_add k 1, mesh_ones_eq k] at he
    linarith only [he, Nat.sub_add_cancel (mesh_radix_pos 1)]
  induction j generalizing n with
  | zero =>
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
    rw [meshDigit, show meshRadix 0 = 1 by decide, Nat.div_one, hs, mul_add, mul_one,
      mul_left_comm c, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hc]
  | succ j
    ih =>
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (Nat.zero_lt_of_lt hj))
    rw [Nat.succ_eq_add_one, add_comm j, mesh_digit_shift, hs, mul_add, mul_one, mul_left_comm c,
      Nat.add_mul_div_left _ _ (mesh_radix_pos 1), Nat.div_eq_of_lt hc, zero_add]
    exact ih (Nat.lt_of_succ_lt_succ hj)

/-- A successful parallel mask test bounds every selected digit. -/
theorem mesh_fits_lt {n W x j : ℕ} (hp : 0 < W) (hw : W ≤ meshRadix 1) (h : meshFits n W x = true)
    (hj : j < n) : meshDigit x j < W := by
  have he := eq_of_beq h
  have ha :
    meshDigit (x &&& ((W - 1) * meshOnes n)) j =
      meshDigit x j &&& meshDigit ((W - 1) * meshOnes n) j := by
    simp only [meshDigit, meshRadix, Nat.shiftLeft_eq, one_mul, Nat.and_div_two_pow,
      Nat.and_mod_two_pow]
  rw [he, mesh_digit_const hj (lt_of_lt_of_le (Nat.sub_lt hp one_pos) hw)] at ha
  exact lt_of_le_of_lt (ha.symm ▸ Nat.and_le_right) (Nat.sub_lt hp one_pos)

/-- Sum packed columns without a carry, using a uniform bound times
the number of columns as a capacity check. -/
theorem mesh_digit_sum {ι : Type*} (s : Finset ι) (x : ι → ℕ) {j W : ℕ}
    (hc : s.card * W < meshRadix 1) (h : ∀ t ∈ s, ∀ i ≤ j, meshDigit (x t) i ≤ W) :
    meshDigit (∑ t ∈ s, x t) j = ∑ t ∈ s, meshDigit (x t) j := by
  classical
    induction s using Finset.induction_on generalizing j with
  | empty => simp only [Finset.sum_empty, meshDigit, Nat.zero_div, Nat.zero_mod]
  | @insert t s ht ih =>
    rw [Finset.card_insert_of_notMem ht, add_mul, one_mul] at hc
    have hs := lt_of_le_of_lt (Nat.le_add_right _ _) hc
    have hb := fun u hu i hi ↦ h u (Finset.mem_insert_of_mem hu) i hi
    have he (i : ℕ) (hi : i ≤ j) :
      1 * meshDigit (x t) i + 1 * meshDigit (∑ u ∈ s, x u) i < meshRadix 1 := by
      rw [one_mul, one_mul, ih hs (fun u hu k hk ↦ hb u hu k (hk.trans hi))]
      have hu := Finset.sum_le_sum (s := s) (fun u hu ↦ hb u hu i hi)
      rw [Finset.sum_const, nsmul_eq_mul, Nat.cast_id] at hu
      rw [add_comm]
      exact lt_of_le_of_lt (add_le_add hu (h t (Finset.mem_insert_self _ _) i hi)) hc
    have hd := mesh_digit_linear he
    rw [Finset.sum_insert ht, Finset.sum_insert ht]
    simpa only [one_mul, ih hs hb] using hd

/-- Verify nonnegative differences smaller than W at all n places.
The congruence check permits any higher digits in either input. -/
def meshDiff (n W a b : ℕ) : Bool :=
  let d := (b % meshRadix n + meshRadix n - a % meshRadix n) % meshRadix n
  meshFits n W d && ((a + d) % meshRadix n == b % meshRadix n)

/-- A successful difference test gives two digit inequalities.
Headroom in the first input rules out any hidden carry. -/
theorem mesh_diff_bounds {n W a b j : ℕ} (hp : 0 < W) (hw : W ≤ meshRadix 1)
    (h : meshDiff n W a b = true) (hj : j < n) (ha : ∀ i ≤ j, meshDigit a i + W ≤ meshRadix 1) :
    meshDigit a j ≤ meshDigit b j ∧ meshDigit b j < meshDigit a j + W := by
  let d := (b % meshRadix n + meshRadix n - a % meshRadix n) % meshRadix n
  have hd : meshFits n W d = true := (Bool.and_eq_true_iff.mp h).1
  have he : (a + d) % meshRadix n = b % meshRadix n := eq_of_beq (Bool.and_eq_true_iff.mp h).2
  have hc (i : ℕ) (hi : i ≤ j) : 1 * meshDigit a i + 1 * meshDigit d i < meshRadix 1 := by
    rw [one_mul, one_mul]
    exact lt_of_lt_of_le (Nat.add_lt_add_left (mesh_fits_lt hp hw hd (hi.trans_lt hj)) _) (ha i hi)
  have ht := congrArg (fun x ↦ meshDigit x j) he
  have hu := mesh_digit_linear hc
  simp only [one_mul] at hu
  rw [mesh_digit_mod hj, mesh_digit_mod hj, hu] at ht
  rw [← ht]
  exact ⟨Nat.le_add_right _ _, Nat.add_lt_add_left (mesh_fits_lt hp hw hd hj) _⟩

end PseudoPrime.Analysis
