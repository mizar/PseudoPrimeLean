/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalBoxBudget
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSieveBlocks

/-! # Concrete block input for the high sieve -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- The modulus cap Q=gr²UV for a fixed dyadic block.
Here U=Z/2^i, V=Z/2^k and Z=z/(gr). The gcd index is irrelevant. -/
@[expose]
noncomputable def boxModulus (z : ℕ) (j : SieveIndex) : ℝ :=
  let Z := (z : ℝ) / (j.1 * (j.2.1 : ℝ))
  j.1 * (j.2.1 : ℝ) ^ 2 * (Z / 2 ^ j.2.2.2.1) * (Z / 2 ^ j.2.2.2.2)

/-- All arithmetic indices in a box are positive. Thus the
frequency scale 2πH/Q is defined even for an empty dyadic block. -/
theorem box_modulus_pos {z N : ℕ} (hz : 1 ≤ z) {j : SieveIndex} (hj : j ∈ sieveBox z N) :
    0 < boxModulus z j := by
  simp only [sieveBox, Finset.mem_product] at hj
  obtain ⟨hg, hr, _⟩ := hj
  have ha : (0 : ℝ) < j.1 := Nat.cast_pos.mpr (Finset.mem_Icc.mp hg).1
  have hb : (0 : ℝ) < j.2.1 := Nat.cast_pos.mpr (Finset.mem_Icc.mp hr).1
  have hp := div_pos (Nat.cast_pos.mpr hz : (0 : ℝ) < z) (mul_pos ha hb)
  exact
    mul_pos (mul_pos (mul_pos ha (sq_pos_of_pos hb)) (div_pos hp (pow_pos two_pos _)))
      (div_pos hp (pow_pos two_pos _))

/-- The outstanding Fourier estimate uses the actual box weights.
The box, scales, and coefficients are fixed before the band index is
chosen. The arithmetic coefficient sum is a separate input. -/
@[expose]
def HighBoxBound (x : ℝ) : Prop :=
  let z := highCutoff (Real.log x)
  let B := 0.003 * Real.sqrt x
  ∀ a b,
    HighInterval x a b →
      let H := b - a + 2 * B
      ∀ i : ℕ,
        ‖sieveBand z a b B i‖ ≤
          ∑ j ∈ sieveBox z z,
            boxWeight z x j *
              (4 / Real.pi * bandCost (4 * H / B) (2 ^ i * (2 * Real.pi * H / boxModulus z j)))

/-- The two arithmetic inequalities and the remaining frequency
estimate provide all data for the high sieve. No other bound on
the sum of absolute Selberg weights is assumed. -/
theorem high_blocks_of_box {x : ℝ} (hx : 0 < x) (hl : 280 ≤ Real.log x)
    (ht : SieveTripleBounds (highCutoff (Real.log x))) (hf : HighBoxBound x) :
    HighBlockBound x := by
  intro a b hi
  let z := highCutoff (Real.log x)
  let H := b - a + 2 * (0.003 * Real.sqrt x)
  have hz : 1 ≤ z :=
    Nat.le_floor
      (by
        rw [Nat.cast_one]
        linarith only [hl, Real.add_one_le_exp (2 / 7 * Real.log x - 10)])
  have hh : 0 < H :=
    add_pos_of_nonneg_of_pos (sub_nonneg.mpr (hi.1.trans hi.2.1))
      (mul_pos two_pos (mul_pos (by norm_num only) (Real.sqrt_pos_of_pos hx)))
  refine
    ⟨SieveIndex, sieveBox z z, boxWeight z x, fun j ↦ 2 * Real.pi * H / boxModulus z j, ?_,
      sieve_box_budget hx hz ht z, hf a b hi⟩
  intro j hj
  refine ⟨?_, div_pos (mul_pos (mul_pos two_pos Real.pi_pos) hh) (box_modulus_pos hz hj)⟩
  simp only [sieveBox, Finset.mem_product, Finset.mem_Icc] at hj
  exact central_gcd_nonneg hz hx hj.1.1 hj.2.1.1 hj.2.2.1.1 _ _

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
