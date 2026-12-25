/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalKernelWords
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalKernelData
meta import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalKernelWords
meta import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalKernelData
import Mathlib.Tactic.Eval

/-! # Two reusable kernel words with independently checked values -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

-- Keep both candidate words private. Only the equality proofs certify them.
set_option Elab.async false

/-- Candidate real word shared by all 1100 blocks. -/
private def realWord : ℕ :=
  joinPages (eval% wordPages (kernelWord sharedCos))

/-- Candidate imaginary word shared by all 1100 blocks. -/
private def imagWord : ℕ :=
  joinPages (eval% wordPages (kernelWord sharedSin))

/-- Verify the real candidate against the balanced definition in the kernel. -/
private theorem real_word_eq : realWord = kernelWord sharedCos := by
  decide +kernel

/-- Verify the imaginary candidate against the balanced definition in the kernel. -/
private theorem imag_word_eq : imagWord = kernelWord sharedSin := by
  decide +kernel

/-- Evaluate one block with the two already assembled natural numbers.
This avoids reconstructing the common chirp during each reduction. -/
def fixedRecordCheck (decode : ℕ → ℕ × ℕ × ℕ) (rows : List (List (List ℕ))) (n G t : ℕ) : Bool :=
  (sourceFromRecords decode rows n realWord imagWord).check G t

/-- The candidate words give exactly the same output test for any layout,
decoding rule, scale and ceiling. Replace them by their checked definitions. -/
theorem fixed_record_eq (decode : ℕ → ℕ × ℕ × ℕ) (rows : List (List (List ℕ))) (n G t : ℕ) :
    fixedRecordCheck decode rows n G t = binaryRecordCheck decode rows n G t := by
  rw [fixedRecordCheck, real_word_eq, imag_word_eq, binaryRecordCheck]

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
