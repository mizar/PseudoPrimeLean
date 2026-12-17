/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortEntryScores2
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortEntryAdjust2

/-! # Initial fixed cuts on row 2 -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Join the fixed cuts on row 2 to cover every height
from 822.28095 through 841.56644, including both endpoints. -/
theorem entry_span_2 (hrh : RiemannHypothesis) : MassSpan SignedMassAbove 822.28095 841.56644 := by
  have h := entry_budget_2 hrh
  have p :=
    h.span entry_2_171560 (16445619 / 20000) (41160159 / 50000) 7 (by decide) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have p :=
    p.join
      (h.span entry_2_171956 (41160159 / 50000) (82425649 / 100000) 7 (by decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (h.span entry_2_172409 (82425649 / 100000) (41265329 / 50000) 7 (by decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (h.span entry_2_172860 (41265329 / 50000) (41326399 / 50000) 7 (by decide) (by decide +kernel)
        (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (h.span entry_2_173387 (41326399 / 50000) (41384357 / 50000) 7 (by decide) (by decide +kernel)
        (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (h.span entry_2_173887 (41384357 / 50000) (82884191 / 100000) 7 (by decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (h.span entry_2_174386 (82884191 / 100000) (20751981 / 25000) 7 (by decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (h.span entry_2_174921 (20751981 / 25000) (83134063 / 100000) 7 (by decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (h.span entry_2_175468 (83134063 / 100000) (41619863 / 50000) 7 (by decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (h.span entry_2_175926 (41619863 / 50000) (83342163 / 100000) 7 (by decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (h.span entry_2_176372 (83342163 / 100000) (10433727 / 12500) 7 (by decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (h.span entry_2_176927 (10433727 / 12500) (83619647 / 100000) 7 (by decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (h.span entry_2_177580 (83619647 / 100000) (83751949 / 100000) 7 (by decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (h.span entry_2_178158 (83751949 / 100000) (83875253 / 100000) 7 (by decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (h.span entry_2_178697 (83875253 / 100000) (84014829 / 100000) 7 (by decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (h.span entry_2_179309 (84014829 / 100000) (21039161 / 25000) 7 (by decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel))
  norm_num only at p ⊢
  exact p

end PseudoPrime.PrimeTestBounds.MillerRabin
