/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalBinaryPhase
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalKernelData
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalKernelData
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.ChirpError

/-! # Shared inverse chirp certified on quadratic residues modulo 2048 -/

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- Decoding commutes with any number of positive quarter turns. -/
private theorem turn_pair_cast (p : ℤ × ℤ) (n : ℕ) :
    chirpDecode (turnPair p n) = chirpDecode p * Complex.I ^ n := by
  induction n with
  | zero => rw [turnPair, pow_zero, mul_one]
  | succ n ih =>
    rw [pow_succ, ← mul_assoc, ← ih, turnPair]
    simp only [chirpDecode, chirpValue, Int.cast_neg]
    rw [div_mul_eq_mul_div, add_mul, mul_assoc, Complex.I_mul_I]
    ring

/-- The fourth power of i is one, so the permutation needs only
the two low bits of the quotient. -/
private theorem turn_mod (n : ℕ) : Complex.I ^ (n % 4) = Complex.I ^ n := by
  calc
    _ = Complex.I ^ (n % 4 + 4 * (n / 4)) := by
      rw [pow_add, pow_mul, Complex.I_pow_four, one_pow, mul_one]
    _ = _ := by rw [Nat.mod_add_div]

/-- The squared index determines a reduced angle and an integral
number of quarter turns. The large term cancels in the inverse kernel. -/
private theorem kernel_mod (f : Fin 4096) :
    (meshChirp f.val)⁻¹ * Complex.I ^ (f.val ^ 2 / 2048) =
      Complex.exp (↑(-(Real.pi * (↑(f.val ^ 2 % 2048 : ℕ) / 4096)) : ℝ) * Complex.I) := by
  have he : (↑(f.val ^ 2 % 2048 : ℕ) : ℂ) + 2048 * ↑(f.val ^ 2 / 2048 : ℕ) = (f.val : ℂ) ^ 2 := by
    exact_mod_cast Nat.mod_add_div (f.val ^ 2) 2048
  rw [← Complex.exp_pi_div_two_mul_I, ← Complex.exp_natCast_mul, chirp_angle_eq, ← Complex.exp_neg,
    ← Complex.exp_add, Complex.exp_pi_div_two_mul_I]
  apply congrArg Complex.exp
  simp only [Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_div, Complex.ofReal_natCast,
    Complex.ofReal_ofNat, Complex.ofReal_pow, ← he]
  ring

/-- Normalize a proposed entry by positive quarter turns and test
the remaining angle. There are 343 distinct residues for 4096 inputs. -/
@[expose]
public def kernelResidueCheck (p : ℤ × ℤ) (j : ℕ) : Bool :=
  binaryExpCheck (turnPair p ((j ^ 2 / 2048) % 4)) (-(chirpPi * (↑(j ^ 2 % 2048 : ℕ) / 4096)))

/-- The restored pair approximates the inverse chirp to one unit,
because the removed quarter turns have norm one. -/
public theorem kernel_residue_sound (f : Fin 4096) {p : ℤ × ℤ}
    (hs : kernelResidueCheck p f.val = true) :
    ‖chirpDecode p - (meshChirp f.val)⁻¹‖ ≤ 1 / 2 ^ 80 := by
  have ht : |(↑(f.val ^ 2 % 2048 : ℕ) : ℝ) / 4096| ≤ 4096 := by
    have he : (↑(f.val ^ 2 % 2048 : ℕ) : ℝ) ≤ 2048 := by
      exact_mod_cast (Nat.mod_lt (f.val ^ 2) (by decide : 0 < 2048)).le
    rw [abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) (by norm_num only))]
    linarith only [he]
  have hu : ‖Complex.I ^ (f.val ^ 2 / 2048)‖ = 1 := by rw [norm_pow, Complex.norm_I, one_pow]
  rw [← mul_one ‖_ - _‖, ← hu, ← norm_mul, sub_mul, kernel_mod, ← turn_mod, ← turn_pair_cast,
    norm_pow, Complex.norm_I, one_pow]
  refine binary_exp_sound hs ?_
  rw [Rat.cast_neg, Rat.cast_mul, Rat.cast_div, Rat.cast_natCast, Rat.cast_ofNat, neg_sub_neg,
    abs_sub_comm]
  exact chirp_pi_error ht

/-- The common kernel uses only the quadratic residue and a signed
coordinate permutation. This lets all bands share the reduced angles. -/
@[expose]
public def inverseKernelCheck (c d : Fin 4096 → ℤ) : Bool :=
  (List.finRange 4096).all fun f ↦ kernelResidueCheck (c f, d f) f.val

/-- The reduced kernel checks imply the same one-unit error bound
for each of the original 4096 complex components. -/
public theorem inverse_kernel_sound {c d : Fin 4096 → ℤ} (h : inverseKernelCheck c d = true)
    (i : Fin 4096) : ‖chirpValue (c i) (d i) - (meshChirp i.val)⁻¹‖ ≤ 1 / 2 ^ 80 := by
  unfold inverseKernelCheck at h
  exact kernel_residue_sound i (List.all_eq_true.mp h i (List.mem_finRange i))

/-- Each nonempty slot must pass its rational exponential check. -/
private def slotValid (r : ℕ) : Bool :=
  kernelSlot r == 0 || binaryExpCheck (kernelPair r) (-(chirpPi * ((r : ℚ) / 4096)))

/-- Every original index must use a checked slot, and its coordinates
must return to that slot under the positive quarter turns. -/
private def entryValid (j : ℕ) : Bool :=
  let r := j ^ 2 % 2048
  kernelSlot r != 0 && turnPair (kernelEntry j) ((j ^ 2 / 2048) % 4) == kernelPair r

/-- Split a finite check into small batches of 64 indices. -/
private def batches (n : ℕ) (test : ℕ → Bool) : Bool :=
  (List.range n).all fun a ↦ (List.range 64).all fun b ↦ test (64 * a + b)

/-- Recover a test at any index covered by the batches. -/
private theorem batch_at {n j : ℕ} {test : ℕ → Bool} (h : batches n test = true) (hj : j < 64 * n) :
    test j = true := by
  unfold batches at h
  have ha : j / 64 < n :=
    (Nat.div_lt_iff_lt_mul (by decide : 0 < 64)).mpr
      (by
        rw [Nat.mul_comm]; exact hj)
  have hb := List.all_eq_true.mp h _ (List.mem_range.mpr ha)
  have he := List.all_eq_true.mp hb _ (List.mem_range.mpr (Nat.mod_lt j (by decide : 0 < 64)))
  rwa [Nat.add_comm, Nat.mod_add_div] at he

/-- All 343 occupied residues meet the rational error budget. -/
private theorem slots_valid : batches 32 slotValid = true := by
  decide +kernel

/-- All 4096 uses point to nonempty slots and have the required orientation. -/
private theorem entries_valid : batches 64 entryValid = true := by
  decide +kernel

/-- Both parts of the finite certificate imply the normalized check
for a single inverse chirp value. -/
private theorem kernel_at (f : Fin 4096) : kernelResidueCheck (kernelEntry f.val) f.val = true := by
  have he := batch_at entries_valid (j := f.val) f.isLt
  have hs := batch_at slots_valid (j := f.val ^ 2 % 2048) (Nat.mod_lt _ (by decide))
  simp only [entryValid, Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at he
  simp only [slotValid, Bool.or_eq_true, beq_iff_eq] at hs
  rw [kernelResidueCheck, he.2]
  exact hs.resolve_left he.1

/-- The single common kernel meets the precision test at all 4096
indices. Only the distinct reduced angles require Taylor evaluation. -/
public theorem shared_kernel_check : inverseKernelCheck sharedCos sharedSin = true := by
  unfold inverseKernelCheck
  exact List.all_eq_true.mpr fun i _ ↦ kernel_at i

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
