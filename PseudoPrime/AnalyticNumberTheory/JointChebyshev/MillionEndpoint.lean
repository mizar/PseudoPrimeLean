/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.JointChebyshev.CheckedCell
public import PseudoPrime.AnalyticNumberTheory.JointChebyshev.AdvanceSound

/-! # Closing the right endpoint of the joint finite estimate -/

@[expose] public section

namespace PseudoPrime.AnalyticNumberTheory.JointChebyshev

/-- The terminal cursor and its four integer bounds before consuming one million. -/
def millionEdge : Edge :=
  ⟨1000000, 999586518104918955, 999593238652839812, 1102422326452684, 1102435268224133⟩

end PseudoPrime.AnalyticNumberTheory.JointChebyshev
