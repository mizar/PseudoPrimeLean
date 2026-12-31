/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

import all PseudoPrime.PrimeTestBounds.MillerRabin.PackedBlockProduct
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortPageSum
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortMesh
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortWeights00
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortWeights01
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortWeights02
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortWeights03
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortWeights04
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortWeights05
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortWeights06
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortWeights07
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortWeights08
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortWeights09
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortWeights10
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortWeights11
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortWeights12
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortWeights13
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortWeights14
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortWeights15
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortWeights16
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortWeights17
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortWeights18
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortWeights19
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortWeights20
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortWeights21
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortWeights22
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortWeights23

/-! # Reuse the small direct batches at page-aligned offsets -/

set_option linter.privateModule false

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Split a shifted local batch into at most three potentially nonzero
pages after its initial zero pages. The last quotient is kept in full.
The 21 batches using this path have local widths at most 195711 bits. -/
private def placeBatch (d : ℕ) (v : ℤ) : List ℤ :=
  let z := v * (2 ^ 96 : ℤ) ^ (d % 1024)
  let q := meshPageBase
  List.replicate (d / 1024) 0 ++ [z % q, z / q % q, z / q / q]

/-- Front padding contributes zero, regardless of the radix. -/
private theorem eval_zero_pages (q : ℤ) (n : ℕ) : blockEval q (List.replicate n 0) = 0 := by
  induction n with
  | zero => rw [List.replicate_zero, blockEval]
  | succ n ih => rw [List.replicate_succ, blockEval, ih, mul_zero, zero_add]

/-- The three pages reconstruct the shifted local value, including the
last quotient. Euclidean division allows either sign. -/
private theorem eval_three_pages (q z : ℤ) : blockEval q [z % q, z / q % q, z / q / q] = z := by
  simp only [blockEval, mul_zero, add_zero, Int.emod_add_mul_ediv]

/-- Combining the low shift and the whole-page padding restores exactly
the offset in the original direct-summary certificate. -/
private theorem eval_placed (d : ℕ) (v : ℤ) :
    blockEval meshPageBase (placeBatch d v) = v * (2 ^ 96 : ℤ) ^ d := by
  dsimp only [placeBatch]
  rw [mesh_eval_append, eval_zero_pages, List.length_replicate, zero_add, eval_three_pages,
    mul_comm (meshPageBase ^ (d / 1024)), mul_assoc, mesh_page_pow, ← pow_add, Nat.mod_add_div]

/-- Merge corresponding pages in the original batch order. The final
two empty subtrees have no live slots. No high part is discarded. -/
private def allMeshPages : List ℤ :=
  let p1_0 := blockMerge (firstPages 0) (placeBatch 29205 meshWeights01)
  let p1_1 := blockMerge (placeBatch 31243 meshWeights02) (placeBatch 32478 meshWeights03)
  let p1_2 := blockMerge (placeBatch 33367 meshWeights04) (placeBatch 34062 meshWeights05)
  let p1_3 := blockMerge (placeBatch 34633 meshWeights06) (placeBatch 35118 meshWeights07)
  let p1_4 := blockMerge (placeBatch 35537 meshWeights08) (placeBatch 35909 meshWeights09)
  let p1_5 := blockMerge (placeBatch 36242 meshWeights10) (placeBatch 36543 meshWeights11)
  let p1_6 := blockMerge (placeBatch 36819 meshWeights12) (placeBatch 37072 meshWeights13)
  let p1_7 := blockMerge (placeBatch 37307 meshWeights14) (placeBatch 37526 meshWeights15)
  let p1_8 := blockMerge (placeBatch 37732 meshWeights16) (placeBatch 37924 meshWeights17)
  let p1_9 := blockMerge (placeBatch 38105 meshWeights18) (placeBatch 38277 meshWeights19)
  let p1_10 := blockMerge (placeBatch 38441 meshWeights20) (placeBatch 38596 meshWeights21)
  let p2_0 := blockMerge p1_0 p1_1
  let p2_1 := blockMerge p1_2 p1_3
  let p2_2 := blockMerge p1_4 p1_5
  let p2_3 := blockMerge p1_6 p1_7
  let p2_4 := blockMerge p1_8 p1_9
  let p2_5 := blockMerge p1_10 []
  let p3_0 := blockMerge p2_0 p2_1
  let p3_1 := blockMerge p2_2 p2_3
  let p3_2 := blockMerge p2_4 p2_5
  let p4_0 := blockMerge p3_0 p3_1
  let p4_1 := blockMerge p3_2 []
  let p5_0 := blockMerge p4_0 p4_1
  blockMerge (blockMerge smallPages p5_0) powerPages

/-- Evaluating the merged pages reconstructs the middle component of
the original summary. The addition tree mirrors the odd-slot batches so
the proof leaves all large shifts symbolic. -/
private theorem all_pages_eq : blockEval meshPageBase allMeshPages = meshData.2.1 := by
  simp only [allMeshPages, eval_block_merge, eval_placed, first_pages_eq, blockEval]
  rfl

end PseudoPrime.PrimeTestBounds.MillerRabin
