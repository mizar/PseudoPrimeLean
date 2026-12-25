/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.ChirpDirectInputs
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalNaturalProducts
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalNaturalProducts

/-! # Direct updates and products for the five phase grids -/

@[expose] public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- Replace the two low fields of v with the rounded coordinates, retaining
every bit of the multiplier and residual above the two 88-bit fields. -/
def directAdvance (v : ℕ) : ℕ :=
  let p := chirpReadPair v
  Nat.add p.1 (Nat.shiftLeft (Nat.add p.2 (Nat.shiftLeft (Nat.shiftRight v 176) 88)) 88)

/-- Advance the records of state s while preserving the row and bin layout.
The same rotated coordinates also supply the current power products. -/
def RotationState.directForward (s : RotationState) : RotationState :=
  ⟨s.rows.map (List.map (List.map directAdvance))⟩

/-- Merge the rounded parts u, v and w of a power product. Use alternating
degree masks to interleave real and imaginary coefficients in 100-bit fields. -/
def directPowerMerge (u v w : ℕ) : ℕ :=
  let a := Nat.shiftRight u 80
  let e := powerMask 11 true
  let d := powerMask 11 false
  let re := Nat.add (Nat.land a e) (Nat.land (Nat.shiftRight w 80) d)
  let im := Nat.add (Nat.land (Nat.shiftRight v 80) e) (Nat.land a d)
  Nat.add re (Nat.shiftLeft im 100)

/-- Apply the signed packed powers c to rotated coordinates x and y.
One sign split and the shared product y times the magnitude suffice for both channels. -/
def directPower (x y : ℕ) (c : ℤ) : ℕ :=
  let o := powerOffset.toNat
  match c with
  | .ofNat z =>
    let b := Nat.mul (2 ^ 85) z
    let v := Nat.mul y z
    directPowerMerge (Nat.sub (Nat.add o (Nat.mul x z)) b) (Nat.sub (Nat.add o v) b)
      (Nat.sub (Nat.add o b) v)
  | .negSucc n =>
    let z := Nat.succ n
    let b := Nat.mul (2 ^ 85) z
    let v := Nat.mul y z
    directPowerMerge (Nat.sub (Nat.add o b) (Nat.mul x z)) (Nat.sub (Nat.add o b) v)
      (Nat.sub (Nat.add o v) b)

/-- Multiply one rotated record v by its checked powers c using the primitive
natural operations shared with the snapshot update. -/
def directProduct (v : ℕ) (c : ℤ) : ℕ :=
  let p := chirpReadPair v
  directPower p.1 p.2 c

/-- Accumulate the products of matching entries from both lists directly.
As in zipWith, the shorter list determines where the sum ends. -/
def directProductSum : List ℕ → List ℤ → ℕ
  | v :: l, c :: cs => Nat.add (directProduct v c) (directProductSum l cs)
  | _, _ => 0

/-- Rebase the product sum for the records l and powers cs. The total bias uses
the length of l even when the two input lengths differ. -/
def directBin (l : List ℕ) (cs : List ℤ) : ℕ :=
  let u := directProductSum l cs
  let ones := (2 ^ 2200 - 1) / (2 ^ 100 - 1)
  Nat.sub (Nat.add u (17 * 2 ^ 80 * ones)) (Nat.mul l.length (columnBias * ones))

/-- Apply the direct sum to all matching rows and bins of state s and powers cs.
The result supplies the paired channels of one transform block. -/
def RotationState.directSums (s : RotationState) (cs : List (List (List ℤ))) : StepSums :=
  ⟨List.zipWith (List.zipWith directBin) s.rows cs⟩

/-- Both rotated fields agree with the original update, and the high bits of v
are copied by the same two joins. -/
private theorem direct_advance_eq (v : ℕ) : directAdvance v = advanceRecord v := by
  unfold directAdvance
  rw [chirp_read_pair_eq]
  rfl

/-- Pointwise equality of record updates gives exactly the reference successor
for every state. In particular a run still compares all fields of the last snapshot. -/
theorem RotationState.direct_forward_eq (s : RotationState) : s.directForward = s.forward := by
  rw [RotationState.directForward, funext direct_advance_eq]
  rfl

/-- The two coordinates and the masked product agree for every record and
signed power word. After substituting the rotation equality the arithmetic is definitional. -/
private theorem direct_product_eq (v : ℕ) (c : ℤ) : directProduct v c = naturalProducts v c := by
  unfold directProduct
  rw [chirp_read_pair_eq]
  rfl

/-- Induction on the record list identifies the single-pass sum with the
original zip and fold, including unequal input lengths. -/
private theorem direct_product_sum_eq (l : List ℕ) (cs : List ℤ) :
    directProductSum l cs = (List.zipWith naturalProducts l cs).foldr (fun v w ↦ v + w) 0 := by
  induction l generalizing cs with
  | nil => rfl
  | cons x l ih =>
    cases cs with
    | nil => rfl
    | cons c cs =>
      rw [directProductSum, direct_product_eq, ih]
      rfl

/-- The product sum and the rebasing offset coincide for each bin.
Associativity allows the constant part of the bias to be shared. -/
private theorem direct_bin_eq (l : List ℕ) (cs : List ℤ) : directBin l cs = naturalFold l cs := by
  simp only [directBin, direct_product_sum_eq, naturalFold, ColumnTotal.rebase,
    Nat.mul_assoc l.length columnBias]
  rfl

/-- Extensional equality of the bin operation gives the original sums for
all paired lists, independently of the separate verification of the powers. -/
theorem RotationState.direct_sums_eq (s : RotationState) (cs : List (List (List ℤ))) :
    s.directSums cs = s.naturalSums cs := by
  have he : directBin = naturalFold := funext fun l => funext (direct_bin_eq l)
  rw [RotationState.directSums, he]
  rfl

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
