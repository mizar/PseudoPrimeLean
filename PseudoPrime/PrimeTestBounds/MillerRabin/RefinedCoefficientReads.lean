/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedGuardedBlocks
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedBinaryConvolution
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedConvolutionWindow
import all PseudoPrime.PrimeTestBounds.MillerRabin.PackedLaneMask

/-! # Local coefficient lists for clipped mass and negative parents -/

-- Both consumers use the same private candidate digits and check their order.
set_option linter.privateModule false

noncomputable section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Decode a short interval of signed coefficients by removing one guard per digit.
Indices beyond the padded polynomial have zero coefficient and no guard. -/
private def coefficientGroup (start len : ℕ) : List ℤ :=
  let word := coefficientWindow start len
  List.ofFn fun i : Fin len ↦
    if start + i.val < 578560 then (refinedBinaryDigit word i.val : ℤ) - 2 ^ 127 else 0

/-- Concatenate consecutive short reads in increasing order, retaining the last
partial group. The supplied number of splits determines the final length. -/
private def coefficientGroups : ℕ → ℕ → ℕ → List ℤ
  | 0, start, len => coefficientGroup start len
  | n + 1, start, len =>
    coefficientGroup start (min 256 len) ++
      coefficientGroups n (start + min 256 len) (len - min 256 len)

/-- Read the requested coefficients in groups of at most 256 digits. The returned
list feeds the clipping fold or a local array of Bernstein controls. -/
private def coefficientList (start len : ℕ) : List ℤ :=
  coefficientGroups (len / 256) start len

/-- Split a list of consecutive values at a given offset, shifting the origin of
the second list. This keeps the split independent of the concrete coefficients. -/
private theorem coefficient_append (f : ℕ → ℤ) (start m n : ℕ) :
    (List.ofFn fun i : Fin m ↦ f (start + i.val)) ++
        (List.ofFn fun i : Fin n ↦ f (start + m + i.val)) =
      List.ofFn fun i : Fin (m + n) ↦ f (start + i.val) := by
  rw [List.ofFn_add]
  simp only [Fin.val_castLE, Fin.val_natAdd, Nat.add_assoc]

/-- A local read is correct whenever the guarded digits encode the proposed
sequence up to the padded degree and the sequence vanishes thereafter. -/
private theorem coefficient_group_eq (f : ℕ → ℤ)
    (hf :
      ∀ j,
        (if j < 578560 then
            (refinedBinaryDigit (centered + 2 ^ 127 * laneRepunit 578560) j : ℤ) - 2 ^ 127
          else 0) =
          f j)
    (start len : ℕ) :
    coefficientGroup start len = List.ofFn fun i : Fin len ↦ f (start + i.val) := by
  unfold coefficientGroup
  apply congrArg List.ofFn
  funext i
  rw [← coefficient_window_eq, refined_digit_window_get _ _ _ _ i.isLt, hf]

/-- Induction across all groups preserves the order, the length and each signed
value. In particular the left edge is included and the right edge is excluded. -/
private theorem coefficient_groups_eq (f : ℕ → ℤ)
    (h : ∀ a n, coefficientGroup a n = List.ofFn fun i : Fin n ↦ f (a + i.val)) (n start len : ℕ) :
    coefficientGroups n start len = List.ofFn fun i : Fin len ↦ f (start + i.val) := by
  induction n generalizing start len with
  | zero => exact h start len
  | succ n ih =>
    rw [coefficientGroups, h, ih, coefficient_append, Nat.add_sub_of_le (min_le_right _ _)]

end PseudoPrime.PrimeTestBounds.MillerRabin
