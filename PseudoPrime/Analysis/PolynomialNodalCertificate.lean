/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import Mathlib.LinearAlgebra.Lagrange

/-! # Polynomial certificates from nodal values and one top coefficient -/

public section

namespace PseudoPrime.Analysis

/-- For polynomials of degree at most the number of distinct nodes, match
their coefficient at that degree and their evaluations at every node.
The difference then has smaller degree than the number of roots. -/
theorem polynomial_eq_of_nodes_top {R ι : Type*} [CommRing R] [IsDomain R] (s : Finset ι)
    (x : ι → R) (hx : Set.InjOn x s) {F H : Polynomial R} (hF : F.natDegree ≤ s.card)
    (hH : H.natDegree ≤ s.card) (htop : F.coeff s.card = H.coeff s.card)
    (hval : ∀ i ∈ s, F.eval (x i) = H.eval (x i)) : F = H := by
  refine Polynomial.eq_of_degree_sub_lt_of_eval_index_eq s hx ?_ hval
  rw [Polynomial.degree_lt_iff_coeff_zero]
  intro n hn
  rw [Polynomial.coeff_sub, sub_eq_zero]
  rcases eq_or_lt_of_le hn with rfl | hlt
  · exact htop
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hF.trans_lt hlt),
      Polynomial.coeff_eq_zero_of_natDegree_lt (hH.trans_lt hlt)]

end PseudoPrime.Analysis
