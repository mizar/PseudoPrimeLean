/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import Mathlib.Data.Nat.GCD.Basic
public import Mathlib.Tactic

/-! # Exact ambient Fermat kernels at a product factor -/

@[expose] public section

namespace PseudoPrime.NumberTheory

/-- For positive p,m, gcd(p-1,pm-1)=gcd(p-1,m-1).
Expand pm-1 as m(p-1)+(m-1) and remove the first multiple.
This identifies the ambient local Fermat kernel from the cofactor. -/
theorem gcd_predecessor_product {p m : ℕ} (hp : 0 < p) (hm : 0 < m) :
    (p - 1).gcd (p * m - 1) = (p - 1).gcd (m - 1) := by
  have hp' := Nat.sub_add_cancel hp
  have hm' := Nat.sub_add_cancel hm
  have hn' := Nat.sub_add_cancel (Nat.succ_le_of_lt (Nat.mul_pos hp hm))
  have he : p * m - 1 = (m - 1) + m * (p - 1) := by nlinarith only [hp', hm', hn']
  rw [he, Nat.gcd_add_mul_right_right]

/-- For p>0 and m>1, the ambient kernel size gcd(p-1,pm-1) is at most
m-1. Use the exact cofactor identity and the positive right argument.
This turns a small cofactor into a small local Fermat kernel. -/
theorem gcd_predecessor_product_le_cofactor {p m : ℕ} (hp : 0 < p) (hm : 1 < m) :
    (p - 1).gcd (p * m - 1) ≤ m - 1 := by
  rw [gcd_predecessor_product hp (Nat.zero_lt_of_lt hm)]
  exact Nat.gcd_le_right _ (Nat.sub_pos_of_lt hm)

end PseudoPrime.NumberTheory
