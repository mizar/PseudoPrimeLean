/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.JointChebyshev.Segment

/-! # Comparing the components of joint Chebyshev checkpoints -/

namespace PseudoPrime.AnalyticNumberTheory.JointChebyshev

/-- Compare the endpoint with the checkpoint one natural field at a time.
The cursor, both psi ticks and both higher-power ticks must all agree. -/
@[expose]
public def matchesEdge (t s : Edge) : Bool :=
  s.n == t.n && s.psiLo == t.psiLo && s.psiHi == t.psiHi && s.powerLo == t.powerLo &&
    s.powerHi == t.powerHi

/-- All five field comparisons together give equality of edges. The identity
holds for any decision procedure used by the original walk interface. -/
public theorem matches_edge_eq [DecidableEq Edge] (t : Edge) :
    matchesEdge t = fun s ↦ decide (s = t) := by
  funext s
  apply Bool.eq_iff_iff.mpr
  cases s
  cases t
  simp only [matchesEdge, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Edge.mk.injEq, and_assoc]

end PseudoPrime.AnalyticNumberTheory.JointChebyshev
