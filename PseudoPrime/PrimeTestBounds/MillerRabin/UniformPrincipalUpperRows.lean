/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.UniformFineUpperCertificate
public import PseudoPrime.PrimeTestBounds.MillerRabin.UniformEulerExtended
public import PseudoPrime.PrimeTestBounds.MillerRabin.QuarterPrincipalUpperRows

/-! # Full principal bounds from checked fine upper rows -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The selected certificate at an index, with zero weight when no row is present. -/
def uniformUpperLookup (X : ℕ) (rows : List UniformFineUpperRow) (n : ℕ) : UniformFineUpperRow :=
  (rows.find? (fun r ↦ r.index == n)).getD ⟨X, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩

/-- The rational upper weight from the selected certificate. -/
def uniformUpperWeight (X : ℕ) (rows : List UniformFineUpperRow) (n : ℕ) : ℚ :=
  ((uniformUpperLookup X rows n).weight : ℚ) / 100000000

/-- A checked table and the finite rational sum bound the complete principal
series. The supported prime powers select a row at the correct cutoff.
The Euler atoms supply logarithm bounds independently of the weight table. -/
theorem uniform_principal_upper_of_rows {X N : ℕ} {F : ℚ} (hX : 1 ≤ X) (hN : 14 * X ≤ N)
    (hcap : N ≤ 1358) (rows : List UniformFineUpperRow)
    (hcheck : rows.all UniformFineUpperRow.check = true)
    (hrow :
      ∀ n ∈ Finset.Ioc 0 N,
        IsPrimePow n →
          uniformUpperLookup X rows n ∈ rows ∧
            (uniformUpperLookup X rows n).index = n ∧ (uniformUpperLookup X rows n).cut = X)
    (hsum :
      (∑ n ∈ Finset.Ioc 0 N, quarterPsiUpper n (uniformEulerAtom n) * uniformUpperWeight X rows n :
          ℚ) ≤
        F) :
    (∑' n : ℕ, refinedSixPoleKernel.summand (1 : DirichletCharacter ℂ 1) X n).re ≤ (F : ℝ) := by
  have hX' : (0 : ℝ) < X := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hX)
  have hN' : ⌊14 * (X : ℝ)⌋₊ ≤ N := by
    rw [show 14 * (X : ℝ) = ((14 * X : ℕ) : ℝ) by simp only [Nat.cast_mul, Nat.cast_ofNat],
      Nat.floor_natCast]
    exact hN
  have h :=
    quarter_principal_rows_upper hX' N hN' uniformEulerAtom (uniformUpperWeight X rows)
      (fun n hn hp ↦
        uniform_euler_atom_check
          (Finset.mem_Ioc.mpr ⟨(Finset.mem_Ioc.mp hn).1, (Finset.mem_Ioc.mp hn).2.trans hcap⟩) hp)
      (fun n _ ↦
        div_nonneg (Nat.cast_nonneg (uniformUpperLookup X rows n).weight) (by norm_num only))
      (fun n hn hp ↦ by
        obtain ⟨hm, hi, hx⟩ := hrow n hn hp
        have hw := (uniformUpperLookup X rows n).sound (List.all_eq_true.mp hcheck _ hm)
        rw [hx, hi] at hw
        simpa only [uniformUpperWeight, Rat.cast_div, Rat.cast_natCast, Rat.cast_ofNat] using hw)
  exact h.trans ((Rat.cast_le (K := ℝ)).mpr hsum)

end PseudoPrime.PrimeTestBounds.MillerRabin
