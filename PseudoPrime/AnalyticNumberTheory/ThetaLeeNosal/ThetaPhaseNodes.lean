/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal.ThetaPhaseNodes000
public import PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal.ThetaPhaseNodes016
public import PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal.ThetaPhaseNodes032
public import PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal.ThetaPhaseNodes048
public import PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal.ThetaPhaseNodes064
public import PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal.ThetaPhaseNodes080
public import PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal.ThetaPhaseNodes096
public import PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal.ThetaPhaseNodes112
public import PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal.ThetaPhaseNodes128
public import PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal.ThetaPhaseNodes144
public import PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal.ThetaPhaseNodes160
public import PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal.ThetaPhaseNodes176
public import PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal.ThetaPhaseNodes192
public import PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal.ThetaPhaseNodes208
public import PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal.ThetaPhaseNodes224
public import PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal.ThetaPhaseNodes240
public import PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal.ThetaPhaseNodes256
public import PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal.ThetaPhaseNodes272
public import PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal.ThetaPhaseNodes288
public import PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal.ThetaPhaseNodes304
public import PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal.ThetaPhaseCellSlacks
import all PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal.ThetaPhaseCellSlacks
import all PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal.ThetaPhaseGrid

/-! # Indexed endpoint certificates for the entire phase grid -/

namespace PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal

/-- Transfer both phase inequalities along an equality of the two arguments and caps.
Eliminating the equality lets each block use the checked rational endpoints directly. -/
private theorem transportNodes {a b c d a' b' c' d' : ℚ}
    (h : RiemannZeta.sincPhaseUpper a ≤ c ∧ RiemannZeta.sincPhaseUpper b ≤ d)
    (e : (a, b, c, d) = (a', b', c', d')) :
    RiemannZeta.sincPhaseUpper a' ≤ c' ∧ RiemannZeta.sincPhaseUpper b' ≤ d' := by
  cases e
  exact h

/-- The two phase bounds for offset `j` in block `b`. The product equivalence numbers
the cells in grid order, so each block covers sixteen consecutive pairs of endpoints. -/
private def PhaseCellBound (b : Fin 20) (j : Fin 16) : Prop :=
  let i := finProdFinEquiv (b, j)
  RiemannZeta.sincPhaseUpper (phaseTick i.castSucc / 512 - 1 / 2800) ≤ (phaseCaps i).1 ∧
    RiemannZeta.sincPhaseUpper (phaseTick i.succ / 512) ≤ (phaseCaps i).2

/-- Each block theorem groups sixteen endpoint pairs in a balanced conjunction.
Select the block once and use the same four projections for each offset in every block.
Kernel reduction checks both abscissas and both caps against the indexed grid. -/
private theorem phase_block_bounds (b : Fin 20) (j : Fin 16) : PhaseCellBound b j := by
  fin_cases b <;> [have h := phaseNodes000; have h := phaseNodes016; have h := phaseNodes032;
    have h := phaseNodes048; have h := phaseNodes064; have h := phaseNodes080;
    have h := phaseNodes096; have h := phaseNodes112; have h := phaseNodes128;
    have h := phaseNodes144; have h := phaseNodes160; have h := phaseNodes176;
    have h := phaseNodes192; have h := phaseNodes208; have h := phaseNodes224;
    have h := phaseNodes240; have h := phaseNodes256; have h := phaseNodes272;
    have h := phaseNodes288; have h := phaseNodes304]
  all_goals
    unfold PhaseCellBound
    fin_cases j <;> [exact transportNodes h.1.1.1.1 (by decide +kernel);
      exact transportNodes h.1.1.1.2 (by decide +kernel);
      exact transportNodes h.1.1.2.1 (by decide +kernel);
      exact transportNodes h.1.1.2.2 (by decide +kernel);
      exact transportNodes h.1.2.1.1 (by decide +kernel);
      exact transportNodes h.1.2.1.2 (by decide +kernel);
      exact transportNodes h.1.2.2.1 (by decide +kernel);
      exact transportNodes h.1.2.2.2 (by decide +kernel);
      exact transportNodes h.2.1.1.1 (by decide +kernel);
      exact transportNodes h.2.1.1.2 (by decide +kernel);
      exact transportNodes h.2.1.2.1 (by decide +kernel);
      exact transportNodes h.2.1.2.2 (by decide +kernel);
      exact transportNodes h.2.2.1.1 (by decide +kernel);
      exact transportNodes h.2.2.1.2 (by decide +kernel);
      exact transportNodes h.2.2.2.1 (by decide +kernel);
      exact transportNodes h.2.2.2.2 (by decide +kernel)]

/-- Both shifted endpoint bounds hold in every grid cell. Surjectivity of the product
equivalence supplies the block and the offset for the given index. -/
public theorem phaseNodes_bounds (i : Fin 320) :
    RiemannZeta.sincPhaseUpper (phaseTick i.castSucc / 512 - 1 / 2800) ≤ (phaseCaps i).1 ∧
      RiemannZeta.sincPhaseUpper (phaseTick i.succ / 512) ≤ (phaseCaps i).2 := by
  obtain ⟨⟨b, j⟩, rfl⟩ := (finProdFinEquiv (m := 20) (n := 16)).surjective i
  exact phase_block_bounds b j

end PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal
