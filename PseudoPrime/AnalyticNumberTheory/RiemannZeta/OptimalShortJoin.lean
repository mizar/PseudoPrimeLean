/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalShortBatch
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalShortBatch

/-! # Joining independently checked endpoint intervals -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- Split a check at any offset without evaluating the rows again. This permits separate
kernel checks in independent modules and logarithmic-depth assembly of their proofs. -/
theorem short_batch_split (b j k : ℕ) :
    shortBatch b (j + k) = (shortBatch b j && shortBatch (b + j) k) := by
  simp only [shortBatch, List.range_add, List.all_append, List.all_map, Function.comp_def,
    Nat.add_assoc b j]

/-- Two validated consecutive intervals cover their union, with the second starting at
the first unused center. Only the three scalar indices occur in the statement. -/
theorem short_batch_join {b j k : ℕ} (hl : shortBatch b j = true)
    (hr : shortBatch (b + j) k = true) : shortBatch b (j + k) = true := by
  rw [short_batch_split, hl, hr, Bool.and_self]

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
