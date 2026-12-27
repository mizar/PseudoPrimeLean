/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.GRH.Definition

/-! # Equivalence of the two GRH formulations -/

@[expose] public section

namespace PseudoPrime.AnalyticNumberTheory.GRH

/-- OAI excludes negative even integers at modulus one, negative odd integers for odd
characters, and nonpositive even integers otherwise. Keep its image notation to compare
the two GRH statements without importing OAI. -/
noncomputable def oaiTrivialZeros {q : ℕ} (χ : DirichletCharacter ℂ q) : Set ℤ :=
  letI := Classical.propDecidable χ.Odd
  if q = 1 then {-2 * (n + 1) | (n : ℕ)}
  else if χ.Odd then {-2 * n - 1 | (n : ℕ)} else {-2 * n | (n : ℕ)}

/-- The type of `OAI.NumberTheory.GRH.generalized_riemann_hypothesis`. For each primitive
character of positive modulus, every zero outside the prescribed integer set has real
part one half. This formulation lets us compare the statements independently of OAI's proof. -/
def OAIGRH : Prop :=
  ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
    χ.IsPrimitive →
      ∀ s : ℂ, χ.LFunction s = 0 → s ∉ (Int.cast : ℤ → ℂ) '' oaiTrivialZeros χ → s.re = 1 / 2

/-- For every character, OAI and PseudoPrime exclude the same integer zeros. Symmetry of
equality identifies the two descriptions in each branch of the GRH trivial-zero set. -/
private theorem oai_trivialZeros_eq {q : ℕ} (χ : DirichletCharacter ℂ q) :
    oaiTrivialZeros χ = dirichletTrivialZeros χ :=
  let flip (f : ℕ → ℤ) : {z | ∃ n, f n = z} = {z | ∃ n, z = f n} :=
    Set.ext fun _ ↦ exists_congr fun _ ↦ eq_comm
  congrArg₂ (ite (q = 1)) (flip fun n ↦ -2 * ((n : ℤ) + 1))
    (congrArg₂ (@ite (Set ℤ) χ.Odd (Classical.propDecidable _)) (flip fun n ↦ -2 * (n : ℤ) - 1)
      (flip fun n ↦ -2 * (n : ℤ)))

/-- OAI's statement equals GRH, including at modulus one. Replacing the excluded sets
by function extensionality lets us rewrite either formulation into the other. -/
theorem oai_grh_eq_grh : OAIGRH = GeneralizedRiemannHypothesis :=
  congrArg
    (fun Z : (q : ℕ) → DirichletCharacter ℂ q → Set ℤ ↦
      ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
        χ.IsPrimitive → ∀ s : ℂ, χ.LFunction s = 0 → s ∉ (Int.cast : ℤ → ℂ) '' Z q χ → s.re = 1 / 2)
    (show @oaiTrivialZeros = @dirichletTrivialZeros from funext fun _ ↦ funext oai_trivialZeros_eq)

/-- The equality of the two GRH statements gives both directions for use with `mp` and `mpr`. -/
theorem oai_grh_iff_grh : OAIGRH ↔ GeneralizedRiemannHypothesis :=
  iff_of_eq oai_grh_eq_grh

end PseudoPrime.AnalyticNumberTheory.GRH
