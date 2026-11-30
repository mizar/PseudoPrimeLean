/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.CoefficientBoundOn
public import PseudoPrime.PrimeTestBounds.MillerRabin.CompositeFactorPartition

/-! # Combine five certified factor-class bounds at an arbitrary coefficient -/

public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Combine the five factor-pattern bounds for the same coefficient and interval.
The factor partition chooses one available certificate for each odd composite. -/
theorem BoundOn.all_types {c a b : ℚ} (semi : BoundOn SemiFactors c a b)
    (square : BoundOn SquareFactor c a b) (four : BoundOn FourFactors c a b)
    (three : BoundOn ThreeNonUKT c a b) (uniform : BoundOn UniformKorseltTriple c a b) :
    BoundOn (fun _ ↦ True) c a b := by
  intro n hn ho hc _ hg hlo hhi
  rcases composite_factor_cases hn hc with hs | hs | hf | ht | hu
  · exact semi n hn ho hc hs hg hlo hhi
  · exact square n hn ho hc hs hg hlo hhi
  · exact four n hn ho hc hf hg hlo hhi
  · exact three n hn ho hc ht hg hlo hhi
  · exact uniform n hn ho hc hu hg hlo hhi

/-- The five factor-class bounds at a common coefficient `c` on the closed
logarithmic interval `[a, b]`. Each field certifies its named factor class
under GRH. The separate fields allow interval composition before dispatching
on the factorization of an odd composite. -/
structure FactorBounds (c a b : ℚ) : Prop where
  /-- The bound for squarefree products of two primes. -/
  semi : BoundOn SemiFactors c a b
  /-- The bound for composites divisible by a prime square. -/
  square : BoundOn SquareFactor c a b
  /-- The bound for composites with at least four prime factors counted with multiplicity. -/
  four : BoundOn FourFactors c a b
  /-- The bound for squarefree triples outside the uniform Korselt class. -/
  three : BoundOn ThreeNonUKT c a b
  /-- The bound for uniform Korselt triples. -/
  uniform : BoundOn UniformKorseltTriple c a b

/-- Join two intervals of the same coefficient for each factor class separately.
The right interval must start at or before the left interval ends. -/
theorem FactorBounds.join {c a b d e : ℚ} (left : FactorBounds c a b) (right : FactorBounds c d e)
    (overlap : d ≤ b) : FactorBounds c a e :=
  ⟨left.semi.join right.semi overlap, left.square.join right.square overlap,
    left.four.join right.four overlap, left.three.join right.three overlap,
    left.uniform.join right.uniform overlap⟩

/-- Increase the coefficient from `c` to `d` for every factor class on the same interval. -/
theorem FactorBounds.weaken {c d a b : ℚ} (h : FactorBounds c a b) (hcd : c ≤ d) :
    FactorBounds d a b :=
  ⟨h.semi.weaken hcd, h.square.weaken hcd, h.four.weaken hcd, h.three.weaken hcd,
    h.uniform.weaken hcd⟩

/-- Dispatch on the factorization of an odd composite once all five classes
have a bound on the full target interval at the target coefficient. -/
theorem FactorBounds.all_types {c a b : ℚ} (h : FactorBounds c a b) :
    BoundOn (fun _ ↦ True) c a b :=
  BoundOn.all_types h.semi h.square h.four h.three h.uniform

end PseudoPrime.PrimeTestBounds.MillerRabin
