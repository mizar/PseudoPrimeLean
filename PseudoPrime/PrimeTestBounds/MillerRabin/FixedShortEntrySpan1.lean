/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortEntryScores1
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortEntryAdjust1

/-! # Initial fixed cuts on row 1 -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Join the fixed cuts on row 1 to cover every height
from 782.88833 through 822.28095, including both endpoints. -/
theorem entry_span_1 (hrh : RiemannHypothesis) : MassSpan SignedMassAbove 782.88833 822.28095 := by
  have h := entry_budget_1 hrh
  have p :=
    h.span entry_1_155085 (78288833 / 100000) (19610157 / 25000) 7 (by decide) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have p :=
    p.join
      (h.span entry_1_155704 (19610157 / 25000) (4912841 / 6250) 7 (by decide) (by decide +kernel)
        (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (h.span entry_1_156378 (4912841 / 6250) (2461452 / 3125) 7 (by decide) (by decide +kernel)
        (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (h.span entry_1_157038 (2461452 / 3125) (9864691 / 12500) 7 (by decide) (by decide +kernel)
        (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (h.span entry_1_157658 (9864691 / 12500) (9886117 / 12500) 7 (by decide) (by decide +kernel)
        (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (h.span entry_1_158363 (9886117 / 12500) (4953527 / 6250) 7 (by decide) (by decide +kernel)
        (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (h.span entry_1_159054 (4953527 / 6250) (19852043 / 25000) 7 (by decide) (by decide +kernel)
        (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (h.span entry_1_159681 (19852043 / 25000) (79567997 / 100000) 7 (by decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (h.span entry_1_160343 (79567997 / 100000) (79732963 / 100000) 7 (by decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (h.span entry_1_161028 (79732963 / 100000) (7990583 / 10000) 7 (by decide) (by decide +kernel)
        (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (h.span entry_1_161746 (7990583 / 10000) (40038879 / 50000) 7 (by decide) (by decide +kernel)
        (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (h.span entry_1_162463 (40038879 / 50000) (4011569 / 5000) 7 (by decide) (by decide +kernel)
        (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (h.span entry_1_163105 (4011569 / 5000) (40197867 / 50000) 7 (by decide) (by decide +kernel)
        (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (h.span entry_1_163793 (40197867 / 50000) (80562103 / 100000) 7 (by decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (h.span entry_1_164490 (80562103 / 100000) (40369491 / 50000) 7 (by decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (h.span entry_1_165234 (40369491 / 50000) (80886521 / 100000) 7 (by decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (h.span entry_1_165855 (80886521 / 100000) (40516649 / 50000) 7 (by decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (h.span entry_1_166475 (40516649 / 50000) (3246613 / 4000) 7 (by decide) (by decide +kernel)
        (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (h.span entry_1_167033 (3246613 / 4000) (40651171 / 50000) 7 (by decide) (by decide +kernel)
        (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (h.span entry_1_167613 (40651171 / 50000) (81438819 / 100000) 7 (by decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (h.span entry_1_168192 (81438819 / 100000) (81555283 / 100000) 7 (by decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (h.span entry_1_168687 (81555283 / 100000) (10207527 / 12500) 7 (by decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (h.span entry_1_169134 (10207527 / 12500) (81756507 / 100000) 7 (by decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (h.span entry_1_169544 (81756507 / 100000) (8184701 / 10000) 7 (by decide) (by decide +kernel)
        (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (h.span entry_1_169930 (8184701 / 10000) (81939973 / 100000) 7 (by decide) (by decide +kernel)
        (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (h.span entry_1_170327 (81939973 / 100000) (41019057 / 50000) 7 (by decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (h.span entry_1_170747 (41019057 / 50000) (2566664 / 3125) 7 (by decide) (by decide +kernel)
        (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (h.span entry_1_171154 (2566664 / 3125) (16445619 / 20000) 7 (by decide) (by decide +kernel)
        (by decide +kernel) (by decide +kernel))
  norm_num only at p ⊢
  exact p

end PseudoPrime.PrimeTestBounds.MillerRabin
