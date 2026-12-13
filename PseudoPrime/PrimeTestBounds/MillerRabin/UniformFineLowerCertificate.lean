/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.PrincipalLowerCertificate

/-! # Lower bounds for uniform cells with one endpoint per prime power -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Select the lower certificate at an index, using a zero-weight default. -/
def uniformLowerLookup (X : ℕ) (rows : List (LowerRow 1000000 100000000)) (n : ℕ) :
    LowerRow 1000000 100000000 :=
  (rows.find? (fun r ↦ r.b == n)).getD ⟨X, 0, 0, 0, 0, 0, 0, 0, 0⟩

/-- The rational lower weight from the selected certificate. -/
def uniformLowerWeight (X : ℕ) (rows : List (LowerRow 1000000 100000000)) (n : ℕ) : ℚ :=
  ((uniformLowerLookup X rows n).weight : ℚ) / 100000000

/-- A checked table provides the finite principal lower sum on a selected
set of prime powers. The existing Euler atoms supply lower logarithms. -/
theorem uniform_principal_lower_of_rows {X : ℕ} {S : ℚ} (hX : 1 ≤ X) (t : Finset ℕ)
    (ht : t ⊆ refinedEulerPrefixSet) (hcut : t ⊆ Finset.Ioc 0 X)
    (rows : List (LowerRow 1000000 100000000)) (hcheck : rows.all LowerRow.check = true)
    (hrow :
      ∀ n ∈ t,
        uniformLowerLookup X rows n ∈ rows ∧
          (uniformLowerLookup X rows n).b = n ∧ (uniformLowerLookup X rows n).cut = X)
    (hsum : S ≤ ∑ n ∈ t, refinedPsiLower n (refinedEulerData n) * uniformLowerWeight X rows n) :
    (S : ℝ) ≤
      ∑ n ∈ Finset.Ioc 0 X, (refinedSixPoleKernel.summand (1 : DirichletCharacter ℂ 1) X n).re := by
  have hpos : (0 : ℝ) < X := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hX)
  have hw :=
    target028_principal_rows_lower (X := (X : ℝ)) hpos t (uniformLowerWeight X rows) ht
      (by simpa only [Nat.floor_natCast] using hcut)
      (fun n _ ↦
        div_nonneg (Nat.cast_nonneg (uniformLowerLookup X rows n).weight) (by norm_num only))
      (fun n hn ↦ by
        obtain ⟨hm, hi, hx⟩ := hrow n hn
        have hc := (uniformLowerLookup X rows n).sound (List.all_eq_true.mp hcheck _ hm)
        rw [hx, hi] at hc
        simpa only [uniformLowerWeight, Rat.cast_div, Rat.cast_natCast, Rat.cast_ofNat,
          Nat.cast_ofNat] using hc)
  simpa only [Nat.floor_natCast] using ((Rat.cast_le (K := ℝ)).mpr hsum).trans hw

end PseudoPrime.PrimeTestBounds.MillerRabin
