/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalStateWords
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalKernelData
public import PseudoPrime.Analysis.ChirpBinaryPack

/-! # Balanced packing of the common transform kernel -/

@[expose] public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- Check a block against the common kernel, using the same packing
operations as the initial block at each grid origin. -/
def recordCheck (decode : ℕ → ℕ × ℕ × ℕ) (rows : List (List (List ℕ))) (n G t : ℕ) : Bool :=
  (sourceFromRecords decode rows n (Analysis.shiftPack (2 * 2 ^ 80) sharedCos)
        (Analysis.shiftPack (2 * 2 ^ 80) sharedSin)).check
    G t

/-- Assemble one of the two common kernel words with twelve levels of shifts.
Only indices below 4096 are read, so the fallback digit is never used. -/
def kernelWord (f : Fin 4096 → ℤ) : ℕ :=
  Analysis.binaryPack (fun j ↦ if h : j < 4096 then (f ⟨j, h⟩ + 2 * 2 ^ 80).toNat else 0) 0 12

/-- The balanced reduction gives the translated finite sum used by the
convolution theorem. Every index in the sum lies in the original domain. -/
theorem kernel_word_eq (f : Fin 4096 → ℤ) : kernelWord f = Analysis.shiftPack (2 * 2 ^ 80) f := by
  rw [kernelWord, Analysis.binary_pack_eq, Analysis.shiftPack]
  apply congrArg (Analysis.meshPack (n := 4096))
  funext i
  rw [Nat.zero_add, dite_eq_left (show i.val < 4096 from i.isLt)]
  rfl

/-- Evaluate one block from the rows and the two balanced kernel words. -/
def binaryRecordCheck (decode : ℕ → ℕ × ℕ × ℕ) (rows : List (List (List ℕ))) (n G t : ℕ) : Bool :=
  (sourceFromRecords decode rows n (kernelWord sharedCos) (kernelWord sharedSin)).check G t

/-- A single replacement of each kernel word recovers the original verifier
for either the initial or rotated rows, without inspecting the data. -/
theorem binary_record_eq (decode : ℕ → ℕ × ℕ × ℕ) (rows : List (List (List ℕ))) (n G t : ℕ) :
    binaryRecordCheck decode rows n G t = recordCheck decode rows n G t := by
  rw [binaryRecordCheck, kernel_word_eq, kernel_word_eq, recordCheck]

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
