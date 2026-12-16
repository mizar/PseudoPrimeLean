/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedSplineMassTailBlock
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedSplineMassHorner
import all PseudoPrime.Analysis.IntegerIntervalComputed
import all PseudoPrime.Analysis.IntegerIntervals
import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedSplinePackedTable

/-! # Scalar lower-endpoint Horner certificates for the refined mass -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The two corners with the lower incoming endpoint determine the
outward-rounded lower product when both factor endpoints are nonnegative. -/
private theorem rounded_product_lower_eq {G : ℤ} {r a : Analysis.IntegerInterval}
    (hr₀ : 0 ≤ r.lower) (hr₁ : 0 ≤ r.upper) (ha : a.lower ≤ a.upper) :
    (Analysis.roundedProduct G r a).lower = min (r.lower * a.lower) (r.upper * a.lower) / G := by
  unfold Analysis.roundedProduct Analysis.roundInterval
  have hl := mul_le_mul_of_nonneg_left ha hr₀
  have hu := mul_le_mul_of_nonneg_left ha hr₁
  rw [min_eq_left hl, min_eq_left hu]

/-- Even for unordered factors, the outward-rounded product is ordered
at positive scale because its lower and upper corners bound one corner. -/
private theorem rounded_product_ordered {G : ℤ} (hG : 0 < G) (r a : Analysis.IntegerInterval) :
    (Analysis.roundedProduct G r a).lower ≤ (Analysis.roundedProduct G r a).upper := by
  obtain ⟨hl, hu⟩ :=
    Analysis.round_corner (G := G) (x := r.lower * a.lower) (l :=
      min (min (r.lower * a.lower) (r.lower * a.upper))
        (min (r.upper * a.lower) (r.upper * a.upper)))
      (u :=
      max (max (r.lower * a.lower) (r.lower * a.upper))
        (max (r.upper * a.lower) (r.upper * a.upper)))
      hG ((min_le_left _ _).trans (min_le_left _ _)) ((le_max_left _ _).trans (le_max_left _ _))
  exact (mul_le_mul_iff_of_pos_right hG).mp (hl.trans hu)

/-- Evaluate the lower Horner tick using a single integer accumulator. -/
private def massLowerBlock (G : ℤ) (r : Analysis.IntegerInterval) (row : ℕ → ℤ) (start len : ℕ)
    (tick : ℤ) : ℤ :=
  (List.range' start len).reverse.foldl (fun a j ↦ row j + min (r.lower * a) (r.upper * a) / G) tick

/-- One Horner step preserves order and computes the lower endpoint from the incoming tick.
Nonnegative ratio endpoints let us discard the two products with the upper endpoint. -/
private theorem mass_lower_step {G : ℤ} (hG : 0 < G) {r a b : Analysis.IntegerInterval}
    (hr₀ : 0 ≤ r.lower) (hr₁ : 0 ≤ r.upper) (ha : a.lower ≤ a.upper) (hb : b.lower ≤ b.upper)
    {tick : ℤ} (ht : b.lower = tick) :
    let step := a.add (Analysis.roundedProduct G r b)
    step.lower ≤ step.upper ∧ step.lower = a.lower + min (r.lower * tick) (r.upper * tick) / G := by
  refine ⟨add_le_add ha (rounded_product_ordered hG _ _), ?_⟩
  simp only [Analysis.IntegerInterval.add, rounded_product_lower_eq hr₀ hr₁ hb, ht]

/-- A nonnegative geometric interval and ordered rows allow the use of
only lower endpoints throughout a Horner block. -/
private theorem mass_lower_block_eq {G : ℤ} (hG : 0 < G) {r : Analysis.IntegerInterval}
    (hr₀ : 0 ≤ r.lower) (hr₁ : 0 ≤ r.upper) (row : ℕ → Analysis.IntegerInterval) (start len : ℕ)
    (hrow : ∀ j, start ≤ j → j < start + len → (row j).lower ≤ (row j).upper)
    (acc : Analysis.IntegerInterval) (hacc : acc.lower ≤ acc.upper) :
    let result := refinedMassBlock G r row start len acc
    result.lower ≤ result.upper ∧
      result.lower = massLowerBlock G r (fun j ↦ (row j).lower) start len acc.lower := by
  induction len generalizing start with
  | zero =>
    simpa only [refinedMassBlock, massLowerBlock, List.range'_zero, List.reverse_nil,
      List.foldl_nil, and_true] using hacc
  | succ n ih =>
    have hs := hrow start le_rfl (Nat.lt_add_of_pos_right (Nat.succ_pos n))
    obtain ⟨horder, hlower⟩ :=
      ih (start + 1)
        (fun j hlo hhi ↦
          hrow j ((Nat.le_add_right start 1).trans hlo)
            (by simpa only [Nat.add_assoc, Nat.add_comm 1 n] using hhi))
    simp only [refinedMassBlock, massLowerBlock, List.range'_succ, List.reverse_cons,
      List.foldl_append, List.foldl_cons, List.foldl_nil]
    exact mass_lower_step hG hr₀ hr₁ hs horder hlower

private theorem scale_ordered {I : Analysis.IntegerInterval} (hI : I.lower ≤ I.upper) (k : ℤ) :
    (I.scale k).lower ≤ (I.scale k).upper := by
  by_cases hk : 0 ≤ k
  · simpa only [Analysis.IntegerInterval.scale, ite_eq_left hk] using
      mul_le_mul_of_nonneg_left hI hk
  · simpa only [Analysis.IntegerInterval.scale, ite_eq_right hk] using
      mul_le_mul_of_nonpos_left hI (le_of_not_ge hk)

private theorem mass_grid_row_ordered (j : ℕ) :
    let row :=
      refinedMassRow refinedMassMomentA refinedMassMomentB refinedMassMomentC refinedMassMomentD j
    row.lower ≤ row.upper := by
  unfold refinedMassRow
  rcases refinedSplineTableControls j with ⟨a, b, c, d⟩
  exact
    add_le_add
      (add_le_add
        (add_le_add (scale_ordered (I := refinedMassMomentA) (by decide_cbv) _)
          (scale_ordered (I := refinedMassMomentB) (by decide_cbv) _))
        (scale_ordered (I := refinedMassMomentC) (by decide_cbv) _))
      (scale_ordered (I := refinedMassMomentD) (by decide_cbv) _)

public section

/-- Use the concrete moment coefficients and ratio to advance the lower
Horner tick across a consecutive block, beginning with the supplied tick. -/
def refinedMassLowerGridBlock (start len : ℕ) (tick : ℤ) : ℤ :=
  massLowerBlock refinedMassScale refinedMassRatio
    (fun j ↦
      (refinedMassRow refinedMassMomentA refinedMassMomentB refinedMassMomentC refinedMassMomentD
          j).lower)
    start len tick

/-- Incorporate the exponential prefactor into the lower mass tick.
Its two endpoint products account for either sign of the incoming tick. -/
def refinedMassLowerTick (tick : ℤ) : ℤ :=
  min (refinedMassExp.lower * tick) (refinedMassExp.upper * tick) / refinedMassScale

/-- Split a scalar Horner evaluation into two adjacent blocks, evaluated in reverse order. -/
theorem refined_mass_lower_grid_append (start m n : ℕ) (tick : ℤ) :
    refinedMassLowerGridBlock start (m + n) tick =
      refinedMassLowerGridBlock start m (refinedMassLowerGridBlock (start + m) n tick) := by
  simp only [refinedMassLowerGridBlock, massLowerBlock,
    ← List.range'_append_1 (s := start) (m := m) (n := n), List.reverse_append, List.foldl_append]

/-- For any ordered seed, the concrete grid stays ordered and its lower endpoint agrees
with the scalar fold. Specialize the block invariant once for both mass identities. -/
private theorem mass_grid_invariant (start len : ℕ) (acc : Analysis.IntegerInterval)
    (hacc : acc.lower ≤ acc.upper) :
    let result := refinedMassGridBlock start len acc
    result.lower ≤ result.upper ∧ result.lower = refinedMassLowerGridBlock start len acc.lower := by
  exact
    mass_lower_block_eq (by decide_cbv) (by decide_cbv) (by decide_cbv) _ start len
      (fun j _ _ ↦ mass_grid_row_ordered j) acc hacc

/-- Compute only the lower endpoint of the concrete mass grid. -/
theorem refined_mass_lower_grid_eq (start len : ℕ) (acc : Analysis.IntegerInterval)
    (hacc : acc.lower ≤ acc.upper) :
    (refinedMassGridBlock start len acc).lower = refinedMassLowerGridBlock start len acc.lower := by
  exact (mass_grid_invariant start len acc hacc).2

/-- The complete lower tick, including the exponential prefactor, needs
only the scalar Horner fold and two nonnegative exponential endpoints. -/
theorem refined_mass_fixed_lower_scalar :
    refinedMassFixedInterval.lower =
      refinedMassLowerTick (refinedMassLowerGridBlock 0 578560 0) := by
  obtain ⟨horder, hlower⟩ := mass_grid_invariant 0 578560 ⟨0, 0⟩ le_rfl
  rw [refinedMassLowerTick, refinedMassFixedInterval,
    rounded_product_lower_eq (by decide_cbv : 0 ≤ refinedMassExp.lower)
      (by decide_cbv : 0 ≤ refinedMassExp.upper) horder,
    hlower]

/-- Start the remaining scalar Horner evaluation at the lower endpoint of
the certified final sixteen cells. No upper endpoint needs to be supplied. -/
theorem refined_mass_fixed_lower_of_prefix :
    refinedMassFixedInterval.lower =
      refinedMassLowerTick
        (refinedMassLowerGridBlock 0 578544
          674134296245088165258395411865804686212051115851926322296991876) := by
  rw [refined_mass_fixed_lower_scalar, show (578560 : ℕ) = 578544 + 16 from rfl,
    refined_mass_lower_grid_append, Nat.zero_add]
  have h := refined_mass_lower_grid_eq 578544 16 ⟨0, 0⟩ (by decide)
  rw [refined_horner_tail_exact] at h
  rw [← h]

end

end PseudoPrime.PrimeTestBounds.MillerRabin
