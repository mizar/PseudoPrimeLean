/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.InteriorIndexBound
public import PseudoPrime.PrimeTestBounds.MillerRabin.InteriorPsiLower

/-! # The large-index finite-Chebyshev witness -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Above a positive subgroup-index threshold, a positive difference between
the finite Chebyshev lower bound and principal cost forces a witness ≤ r². -/
public theorem exists_reject_of_psi_gap {n J : ℕ} [NeZero n] (hn : 1 < n) (ho : Odd n) (hJ : 1 ≤ J)
    (hi : J ≤ (PrimeTest.fermatSubgroup n).index)
    (hg : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis) {r η : ℝ} (hr : 0 < r)
    (hX : 17 ≤ r ^ 2) (hlog : Real.log (r ^ 2) ≤ 16)
    (hpsi : ∀ t ∈ Set.Icc (17 : ℝ) (r ^ 2), t - η * Real.sqrt t ≤ Chebyshev.psi t)
    (hgap :
      (32 - 2 * Real.log r) * Real.log n +
          (13700 * (r + r⁻¹) + 8800 * (Real.sqrt r + (Real.sqrt r)⁻¹) + 45000) / (J : ℝ) <
        interiorPsiLower η r) :
    ∃ p : ℕ, p.Prime ∧ (p : ℝ) ≤ r ^ 2 ∧ ¬PrimeTest.StrongMillerRabinPass n (p : ZMod n) := by
  by_contra hnone
  have hJpos : (0 : ℝ) < J := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hJ)
  have hup :=
    interior_principal_le hn ho hr (by linarith only [hX]) hlog hJpos (Nat.cast_le.mpr hi) hg hnone
  exact (not_lt_of_ge ((interior_psi_lower_le hr hX hlog hpsi).trans hup)) hgap

end PseudoPrime.PrimeTestBounds.MillerRabin
