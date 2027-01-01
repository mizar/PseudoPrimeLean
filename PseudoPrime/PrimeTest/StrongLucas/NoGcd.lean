/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTest.StrongLucas.Shared

/-! # Lucas-V acceptance and gcd-free shared strengthened execution -/

@[expose] public section

namespace PseudoPrime.PrimeTest

/-- Evaluate the shared Strong, terminal-V, and Euler conditions without parameter guards.
For odd moduli with Jacobi-minus-one discriminant, the certified entry below identifies
this core with the total evaluator. The Euler condition still evaluates Jacobi of Q. -/
def strengthenedLucasSharedEulerCore (n : ℕ) (param : LucasParams) : Bool :=
  let x := lucasStrengthenedState n param.D param.P param.Q
  x.strongOk &&
    ((x.v == 2 * (param.Q : ZMod n)) &&
      (x.qk == (param.Q : ZMod n) * (jacobiSym param.Q n : ZMod n)))

end PseudoPrime.PrimeTest
