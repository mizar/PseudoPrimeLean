/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.NumberTheory.Real.Irrational
import Mathlib.RingTheory.Localization.Integral
public import Mathlib.NumberTheory.Transcendental.Lindemann.Basic

/-! # Hermite–Lindemann over the rationals and transcendence of real logarithms -/

namespace PseudoPrime.NumberTheory.Lindemann

/-- The exponential of a nonzero algebraic complex number is transcendental
over the rationals. Apply Hermite–Lindemann over the integers and clear denominators. -/
public theorem hermite_lindemann_complex {α : ℂ} (hα0 : α ≠ 0) (hα : IsAlgebraic ℚ α) :
    Transcendental ℚ (Complex.exp α) := by
  have hαZ := (IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).2 hα
  have hZ := Complex.transcendental_exp hα0 hαZ
  intro h
  exact hZ ((IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).2 h)

/-- The exponential of a nonzero algebraic real number is transcendental
over the rationals. Embed the premise and any putative algebraic value in the complexes. -/
public theorem hermite_lindemann_real {α : ℝ} (hα0 : α ≠ 0) (hα : IsAlgebraic ℚ α) :
    Transcendental ℚ (Real.exp α) := by
  have hαC : IsAlgebraic ℚ (α : ℂ) := by
    simpa only [Complex.coe_algebraMap] using hα.algebraMap (A := ℂ)
  have hαC0 : (α : ℂ) ≠ 0 := by
    intro h
    exact hα0 (congrArg Complex.re h)
  have hC := hermite_lindemann_complex hαC0 hαC
  intro h
  apply hC
  simpa only [Complex.coe_algebraMap, Complex.ofReal_exp] using h.algebraMap (A := ℂ)

/-- A positive algebraic real number other than one has transcendental natural
logarithm. If its nonzero logarithm were algebraic, its exponential would be transcendental. -/
public theorem transcendental_log_of_algebraic {x : ℝ} (hx : IsAlgebraic ℚ x) (hxpos : 0 < x)
    (hx1 : x ≠ 1) : Transcendental ℚ (Real.log x) := by
  intro hlog
  have hlog0 : Real.log x ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one hxpos hx1
  have hexp := hermite_lindemann_real hlog0 hlog
  exact hexp ((Real.exp_log hxpos).symm ▸ hx)

/-- Every natural number at least two has transcendental natural logarithm,
because its real cast is algebraic, positive, and distinct from one. -/
public theorem transcendental_log_nat {n : ℕ} (hn : 2 ≤ n) :
    Transcendental ℚ (Real.log (n : ℝ)) := by
  have hn1 : 1 < (n : ℝ) := Nat.one_lt_cast.mpr (Nat.lt_of_succ_le hn)
  exact
    transcendental_log_of_algebraic (isAlgebraic_natCast n) (lt_trans zero_lt_one hn1)
      (ne_of_gt hn1)

/-- The natural logarithm of any natural number at least two is irrational,
as a consequence of its transcendence over the rationals. -/
public theorem irrational_log_nat {n : ℕ} (hn : 2 ≤ n) : Irrational (Real.log (n : ℝ)) :=
  (transcendental_log_nat hn).irrational

/-- The natural logarithm of a natural number at least two differs from
every rational real cast. This excludes equality at a rational cutoff. -/
public theorem log_nat_ne_rat {n : ℕ} (hn : 2 ≤ n) (q : ℚ) : Real.log (n : ℝ) ≠ (q : ℝ) :=
  (irrational_log_nat hn).ne_rat q

end PseudoPrime.NumberTheory.Lindemann
