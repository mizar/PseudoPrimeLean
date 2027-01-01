/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import Mathlib.Data.Nat.MaxPowDiv
public import PseudoPrime.PrimeTest.Lucas.ReferenceProcedure
public import PseudoPrime.PrimeTest.StrongLucas.Loop

/-! # Explicit Strong Lucas execution

The PQ core follows isprime_lucas_strong_pq: split n + 1, initialize the Lucas triple
once, then check successive V values before doubling. Definition-side APIs remain
separate, and callers explicitly choose the executable API. No compiler rewrite is used.
-/

@[expose] public section

namespace PseudoPrime.PrimeTest

/-- Execute the reference Strong Lucas PQ procedure with the fixed index n + 1.
The intended input is odd n at least three with Jacobi(P^2 - 4Q, n) = -1; this raw
core does not check that hypothesis or select parameters. It initializes U, V, and
Q^d once, accepts initial U = 0, and scans V at d * 2^r for r < v_2(n + 1).
The scan returns on acceptance and omits the final unused doubling. -/
def strongLucasWithPQ (n : ℕ) (P Q : ℤ) : Bool :=
  let delta := n + 1
  let (s, d) := Nat.maxPowDvdDiv 2 delta
  let x := lucasUVQLeading n P Q d
  (x.u == 0) || lucasVScan n x.v x.qk s

end PseudoPrime.PrimeTest
