/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedSampleMassCertificate
public import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedClipMassCertificate
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedSampleGroups
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedSplineMassHorner
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedCoefficientReads
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedSampleMassCertificate
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedClipMassCertificate

/-! # Candidate Horner evaluations for the two parts of the factored mass -/

public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Check the weighted heights using groups of up to 256 shifted sample digits.
The incoming interval accounts for the weighted heights to its right. -/
noncomputable def refinedSamplePackedCheck (start len : ℕ) (acc : Analysis.IntegerInterval) :
    Analysis.IntegerInterval :=
  sampledHorner refinedMassScale refinedMassRatio start len acc

/-- Each basis moment has width one tick. Compute its weighted lower endpoint
once and obtain the upper endpoint by adding the four nonnegative weights. -/
private def clipTicks (a b c d : ℤ) : ℕ × ℕ :=
  let x := a.toNat
  let y := b.toNat
  let z := c.toNat
  let w := d.toNat
  let low :=
    4 *
      (x * refinedMassMomentA.lower.toNat + y * refinedMassMomentB.lower.toNat +
        z * refinedMassMomentC.lower.toNat +
        w * refinedMassMomentD.lower.toNat)
  (low, low + 4 * (x + y + z + w))

/-- Accumulate the tick pairs, retaining outward rounding at each row.
Only the four controls are signed before clipping. -/
private def clipTickFold (a b c : ℤ) (coeffs : List ℤ) (acc : ℕ × ℕ) : ℕ × ℕ :=
  match coeffs with
  | [] => acc
  | d :: ds =>
    let v := clipTicks (a + 4 * b + c) (4 * b + 2 * c) (2 * b + 4 * c) (b + 4 * c + d)
    let t :=
      tickProduct refinedMassScale.toNat refinedMassRatio.lower.toNat refinedMassRatio.upper.toNat
        (clipTickFold b c d ds acc)
    (v.1 + t.1, v.2 + t.2)

/-- Use natural ticks when the incoming interval is ordered and nonnegative.
Arbitrary signed inputs retain the full interval recurrence. -/
private def localClip (a b c : ℤ) (coeffs : List ℤ) (acc : Analysis.IntegerInterval) :
    Analysis.IntegerInterval :=
  if 0 ≤ acc.lower ∧ acc.lower ≤ acc.upper then
    tickInterval (clipTickFold a b c coeffs (acc.lower.toNat, acc.upper.toNat))
  else refinedClipCoeffFold a b c coeffs acc

/-- Fold the decoded coefficients in order. The first window starts with three
zeros while each later window includes the preceding three coefficients. -/
noncomputable def refinedClipPackedCheck (start len : ℕ) (acc : Analysis.IntegerInterval) :
    Analysis.IntegerInterval :=
  if start = 0 then localClip 0 0 0 (coefficientList 0 len) acc
  else
    match coefficientList (start - 3) (len + 3) with
    | a :: b :: c :: tail => localClip a b c tail acc
    | _ => acc

end PseudoPrime.PrimeTestBounds.MillerRabin
