/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortEntryScores0
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortEntryAdjust0

/-! # Initial fixed cuts on row 0 -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

-- Keep the consecutive cuts of the first row in a single interval proof.
set_option linter.longDeclaration.maxLines 320 in
/-- Join the fixed cuts on row 0 to cover every height
from 727.75 through 782.88833, including both endpoints. -/
theorem entry_span_0 (hrh : RiemannHypothesis) : MassSpan SignedMassAbove 727.75 782.88833 := by
  have h := entry_budget_0 hrh
  have p :=
    h.span entry_0_133428 (2911 / 4) (36394213 / 50000) 7 (by decide) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have p :=
    p.join
      (h.span entry_0_133479 (36394213 / 50000) (36399293 / 50000) 7 (by decide) (by decide +kernel)
        (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (h.span entry_0_133517 (36399293 / 50000) (36404371 / 50000) 7 (by decide) (by decide +kernel)
        (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (h.span entry_0_133556 (36404371 / 50000) (14563779 / 20000) 7 (by decide) (by decide +kernel)
        (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (h.span entry_0_133594 (14563779 / 20000) (18207261 / 25000) 7 (by decide) (by decide +kernel)
        (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (h.span entry_0_133632 (18207261 / 25000) (2276119 / 3125) 7 (by decide) (by decide +kernel)
        (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (h.span entry_0_133658 (2276119 / 3125) (1456919 / 2000) 7 (by decide) (by decide +kernel)
        (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (h.span entry_0_133696 (1456919 / 2000) (7285609 / 10000) 7 (by decide) (by decide +kernel)
        (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (h.span entry_0_133735 (7285609 / 10000) (72876363 / 100000) 7 (by decide) (by decide +kernel)
        (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (h.span entry_0_133811 (72876363 / 100000) (72889869 / 100000) 7 (by decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (h.span entry_0_133863 (72889869 / 100000) (7290337 / 10000) 7 (by decide) (by decide +kernel)
        (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (h.span entry_0_133914 (7290337 / 10000) (36455059 / 50000) 7 (by decide) (by decide +kernel)
        (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (h.span entry_0_133939 (36455059 / 50000) (7291349 / 10000) 7 (by decide) (by decide +kernel)
        (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (h.span entry_0_133952 (7291349 / 10000) (36458431 / 50000) 7 (by decide) (by decide +kernel)
        (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (h.span entry_0_133965 (36458431 / 50000) (36460117 / 50000) 7 (by decide) (by decide +kernel)
        (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (h.span entry_0_133978 (36460117 / 50000) (14584721 / 20000) 7 (by decide) (by decide +kernel)
        (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (h.span entry_0_133990 (14584721 / 20000) (72930347 / 100000) 7 (by decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (h.span entry_0_134016 (72930347 / 100000) (2279284 / 3125) 7 (by decide) (by decide +kernel)
        (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (h.span entry_0_134041 (2279284 / 3125) (36471913 / 50000) 7 (by decide) (by decide +kernel)
        (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (h.span entry_0_134067 (36471913 / 50000) (72953933 / 100000) 7 (by decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (h.span entry_0_134105 (72953933 / 100000) (18242693 / 25000) 7 (by decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (h.span entry_0_134169 (18242693 / 25000) (72980869 / 100000) 7 (by decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (h.span entry_0_134207 (72980869 / 100000) (72994329 / 100000) 7 (by decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (h.span entry_0_134258 (72994329 / 100000) (36505573 / 50000) 7 (by decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (h.span entry_0_134322 (36505573 / 50000) (18256989 / 25000) 7 (by decide) (by decide +kernel)
        (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (h.span entry_0_134386 (18256989 / 25000) (18264549 / 25000) 7 (by decide) (by decide +kernel)
        (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (h.span entry_0_134501 (18264549 / 25000) (36540849 / 50000) 7 (by decide) (by decide +kernel)
        (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (h.span entry_0_134590 (36540849 / 50000) (7309847 / 10000) 7 (by decide) (by decide +kernel)
        (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (h.span entry_0_134653 (7309847 / 10000) (2284851 / 3125) 7 (by decide) (by decide +kernel)
        (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (h.span entry_0_134717 (2284851 / 3125) (73135333 / 100000) 7 (by decide) (by decide +kernel)
        (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (h.span entry_0_134793 (73135333 / 100000) (73152073 / 100000) 7 (by decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (h.span entry_0_134857 (73152073 / 100000) (73168801 / 100000) 7 (by decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (h.span entry_0_134921 (73168801 / 100000) (14637773 / 20000) 7 (by decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (h.span entry_0_134997 (14637773 / 20000) (36601117 / 50000) 7 (by decide) (by decide +kernel)
        (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (h.span entry_0_135048 (36601117 / 50000) (18305569 / 25000) 7 (by decide) (by decide +kernel)
        (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (h.span entry_0_135124 (18305569 / 25000) (36621153 / 50000) 7 (by decide) (by decide +kernel)
        (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (h.span entry_0_135200 (36621153 / 50000) (36631161 / 50000) 7 (by decide) (by decide +kernel)
        (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (h.span entry_0_135276 (36631161 / 50000) (36641163 / 50000) 7 (by decide) (by decide +kernel)
        (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (h.span entry_0_135352 (36641163 / 50000) (3665449 / 5000) 7 (by decide) (by decide +kernel)
        (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (h.span entry_0_135454 (3665449 / 5000) (7334227 / 10000) 7 (by decide) (by decide +kernel)
        (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (h.span entry_0_135581 (7334227 / 10000) (73378857 / 100000) 7 (by decide) (by decide +kernel)
        (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (h.span entry_0_135720 (73378857 / 100000) (73432013 / 100000) 7 (by decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (h.span entry_0_135923 (73432013 / 100000) (36744201 / 50000) 7 (by decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (h.span entry_0_136138 (36744201 / 50000) (36769031 / 50000) 7 (by decide) (by decide +kernel)
        (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (h.span entry_0_136328 (36769031 / 50000) (18398561 / 25000) 7 (by decide) (by decide +kernel)
        (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (h.span entry_0_136542 (18398561 / 25000) (73683321 / 100000) 7 (by decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (h.span entry_0_136883 (73683321 / 100000) (73778759 / 100000) 7 (by decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (h.span entry_0_137249 (73778759 / 100000) (14775437 / 20000) 7 (by decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (h.span entry_0_137626 (14775437 / 20000) (36990923 / 50000) 7 (by decide) (by decide +kernel)
        (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (h.span entry_0_138028 (36990923 / 50000) (74082887 / 100000) 7 (by decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (h.span entry_0_138417 (74082887 / 100000) (2318643 / 3125) 7 (by decide) (by decide +kernel)
        (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (h.span entry_0_138855 (2318643 / 3125) (18579087 / 25000) 7 (by decide) (by decide +kernel)
        (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (h.span entry_0_139317 (18579087 / 25000) (74429181 / 100000) 7 (by decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (h.span entry_0_139753 (74429181 / 100000) (74557639 / 100000) 7 (by decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (h.span entry_0_140251 (74557639 / 100000) (14937113 / 20000) 7 (by decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (h.span entry_0_140747 (14937113 / 20000) (14966411 / 20000) 7 (by decide) (by decide +kernel)
        (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (h.span entry_0_141316 (14966411 / 20000) (37495277 / 50000) 7 (by decide) (by decide +kernel)
        (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (h.span entry_0_141933 (37495277 / 50000) (75157699 / 100000) 7 (by decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (h.span entry_0_142586 (75157699 / 100000) (3012959 / 4000) 7 (by decide) (by decide +kernel)
        (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (h.span entry_0_143236 (3012959 / 4000) (75467511 / 100000) 7 (by decide) (by decide +kernel)
        (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (h.span entry_0_143799 (75467511 / 100000) (75622687 / 100000) 7 (by decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (h.span entry_0_144408 (75622687 / 100000) (18941181 / 25000) 7 (by decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (h.span entry_0_144968 (18941181 / 25000) (75909131 / 100000) 7 (by decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (h.span entry_0_145537 (75909131 / 100000) (4753301 / 6250) 7 (by decide) (by decide +kernel)
        (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (h.span entry_0_146105 (4753301 / 6250) (9526379 / 12500) 7 (by decide) (by decide +kernel)
        (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (h.span entry_0_146731 (9526379 / 12500) (24435 / 32) 7 (by decide) (by decide +kernel)
        (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (h.span entry_0_147320 (24435 / 32) (76512963 / 100000) 7 (by decide) (by decide +kernel)
        (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (h.span entry_0_147931 (76512963 / 100000) (15333161 / 20000) 7 (by decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (h.span entry_0_148540 (15333161 / 20000) (38404437 / 50000) 7 (by decide) (by decide +kernel)
        (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (h.span entry_0_149111 (38404437 / 50000) (76963087 / 100000) 7 (by decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (h.span entry_0_149728 (76963087 / 100000) (19280623 / 25000) 7 (by decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (h.span entry_0_150367 (19280623 / 25000) (7728399 / 10000) 7 (by decide) (by decide +kernel)
        (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (h.span entry_0_151016 (7728399 / 10000) (77450427 / 100000) 7 (by decide) (by decide +kernel)
        (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (h.span entry_0_151686 (77450427 / 100000) (3105101 / 4000) 7 (by decide) (by decide +kernel)
        (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (h.span entry_0_152401 (3105101 / 4000) (77797891 / 100000) 7 (by decide) (by decide +kernel)
        (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (h.span entry_0_153090 (77797891 / 100000) (77975849 / 100000) 7 (by decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (h.span entry_0_153812 (77975849 / 100000) (39066393 / 50000) 7 (by decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have p :=
    p.join
      (h.span entry_0_154449 (39066393 / 50000) (78288833 / 100000) 7 (by decide)
        (by decide +kernel) (by decide +kernel) (by decide +kernel))
  norm_num only at p ⊢
  exact p

end PseudoPrime.PrimeTestBounds.MillerRabin
