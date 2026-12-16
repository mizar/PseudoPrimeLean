/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal.ThetaSharedEdge
import PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal.ThetaSharedNodes00
import PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal.ThetaSharedNodes01
import PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal.ThetaSharedNodes02
import PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal.ThetaSharedNodes03
import PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal.ThetaSharedNodes04
import PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal.ThetaSharedNodes05
import PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal.ThetaSharedNodes06
import PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal.ThetaSharedNodes07
import PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal.ThetaSharedNodes08
import PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal.ThetaSharedNodes09

/-! # Shared midpoint phase certificates for theta (ThetaSharedCover) -/

namespace PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal

/-- Join adjacent phase estimates from index 17919 through 18294.
Each closed interval includes both endpoints for the midpoint estimate. -/
private theorem strip00 : phaseStrip (17919 / 1024) (18294 / 1024) := by
  exact
    (phaseStrip.join
      (phaseStrip.join
        (phaseStrip.join
          (phaseStrip.join
            (phaseStrip.of_bounds sharedNode17919 sharedNode17943 (by decide +kernel))
            (phaseStrip.of_bounds sharedNode17943 sharedNode17973 (by decide +kernel)))
          (phaseStrip.join
            (phaseStrip.of_bounds sharedNode17973 sharedNode17997 (by decide +kernel))
            (phaseStrip.of_bounds sharedNode17997 sharedNode18016 (by decide +kernel))))
        (phaseStrip.join
          (phaseStrip.join
            (phaseStrip.of_bounds sharedNode18016 sharedNode18035 (by decide +kernel))
            (phaseStrip.of_bounds sharedNode18035 sharedNode18054 (by decide +kernel)))
          (phaseStrip.join
            (phaseStrip.of_bounds sharedNode18054 sharedNode18085 (by decide +kernel))
            (phaseStrip.of_bounds sharedNode18085 sharedNode18111 (by decide +kernel)))))
      (phaseStrip.join
        (phaseStrip.join
          (phaseStrip.join
            (phaseStrip.of_bounds sharedNode18111 sharedNode18135 (by decide +kernel))
            (phaseStrip.of_bounds sharedNode18135 sharedNode18159 (by decide +kernel)))
          (phaseStrip.join
            (phaseStrip.of_bounds sharedNode18159 sharedNode18189 (by decide +kernel))
            (phaseStrip.of_bounds sharedNode18189 sharedNode18219 (by decide +kernel))))
        (phaseStrip.join
          (phaseStrip.join
            (phaseStrip.of_bounds sharedNode18219 sharedNode18239 (by decide +kernel))
            (phaseStrip.of_bounds sharedNode18239 sharedNode18255 (by decide +kernel)))
          (phaseStrip.join
            (phaseStrip.of_bounds sharedNode18255 sharedNode18271 (by decide +kernel))
            (phaseStrip.of_bounds sharedNode18271 sharedNode18294 (by decide +kernel))))))

/-- Join adjacent phase estimates from index 18294 through 18715.
Each closed interval includes both endpoints for the midpoint estimate. -/
private theorem strip01 : phaseStrip (18294 / 1024) (18715 / 1024) := by
  exact
    (phaseStrip.join
      (phaseStrip.join
        (phaseStrip.join
          (phaseStrip.join
            (phaseStrip.of_bounds sharedNode18294 sharedNode18323 (by decide +kernel))
            (phaseStrip.of_bounds sharedNode18323 sharedNode18348 (by decide +kernel)))
          (phaseStrip.join
            (phaseStrip.of_bounds sharedNode18348 sharedNode18371 (by decide +kernel))
            (phaseStrip.of_bounds sharedNode18371 sharedNode18392 (by decide +kernel))))
        (phaseStrip.join
          (phaseStrip.join
            (phaseStrip.of_bounds sharedNode18392 sharedNode18411 (by decide +kernel))
            (phaseStrip.of_bounds sharedNode18411 sharedNode18430 (by decide +kernel)))
          (phaseStrip.join
            (phaseStrip.of_bounds sharedNode18430 sharedNode18452 (by decide +kernel))
            (phaseStrip.of_bounds sharedNode18452 sharedNode18484 (by decide +kernel)))))
      (phaseStrip.join
        (phaseStrip.join
          (phaseStrip.join
            (phaseStrip.of_bounds sharedNode18484 sharedNode18517 (by decide +kernel))
            (phaseStrip.of_bounds sharedNode18517 sharedNode18550 (by decide +kernel)))
          (phaseStrip.join
            (phaseStrip.of_bounds sharedNode18550 sharedNode18583 (by decide +kernel))
            (phaseStrip.of_bounds sharedNode18583 sharedNode18612 (by decide +kernel))))
        (phaseStrip.join
          (phaseStrip.join
            (phaseStrip.of_bounds sharedNode18612 sharedNode18637 (by decide +kernel))
            (phaseStrip.of_bounds sharedNode18637 sharedNode18662 (by decide +kernel)))
          (phaseStrip.join
            (phaseStrip.of_bounds sharedNode18662 sharedNode18692 (by decide +kernel))
            (phaseStrip.of_bounds sharedNode18692 sharedNode18715 (by decide +kernel))))))

/-- Join adjacent phase estimates from index 18715 through 19118.
Each closed interval includes both endpoints for the midpoint estimate. -/
private theorem strip02 : phaseStrip (18715 / 1024) (19118 / 1024) := by
  exact
    (phaseStrip.join
      (phaseStrip.join
        (phaseStrip.join
          (phaseStrip.join
            (phaseStrip.of_bounds sharedNode18715 sharedNode18738 (by decide +kernel))
            (phaseStrip.of_bounds sharedNode18738 sharedNode18762 (by decide +kernel)))
          (phaseStrip.join
            (phaseStrip.of_bounds sharedNode18762 sharedNode18780 (by decide +kernel))
            (phaseStrip.of_bounds sharedNode18780 sharedNode18798 (by decide +kernel))))
        (phaseStrip.join
          (phaseStrip.join
            (phaseStrip.of_bounds sharedNode18798 sharedNode18820 (by decide +kernel))
            (phaseStrip.of_bounds sharedNode18820 sharedNode18847 (by decide +kernel)))
          (phaseStrip.join
            (phaseStrip.of_bounds sharedNode18847 sharedNode18873 (by decide +kernel))
            (phaseStrip.of_bounds sharedNode18873 sharedNode18899 (by decide +kernel)))))
      (phaseStrip.join
        (phaseStrip.join
          (phaseStrip.join
            (phaseStrip.of_bounds sharedNode18899 sharedNode18932 (by decide +kernel))
            (phaseStrip.of_bounds sharedNode18932 sharedNode18966 (by decide +kernel)))
          (phaseStrip.join
            (phaseStrip.of_bounds sharedNode18966 sharedNode19001 (by decide +kernel))
            (phaseStrip.of_bounds sharedNode19001 sharedNode19032 (by decide +kernel))))
        (phaseStrip.join
          (phaseStrip.join
            (phaseStrip.of_bounds sharedNode19032 sharedNode19056 (by decide +kernel))
            (phaseStrip.of_bounds sharedNode19056 sharedNode19074 (by decide +kernel)))
          (phaseStrip.join
            (phaseStrip.of_bounds sharedNode19074 sharedNode19092 (by decide +kernel))
            (phaseStrip.of_bounds sharedNode19092 sharedNode19118 (by decide +kernel))))))

/-- Join adjacent phase estimates from index 19118 through 19595.
Each closed interval includes both endpoints for the midpoint estimate. -/
private theorem strip03 : phaseStrip (19118 / 1024) (19595 / 1024) := by
  exact
    (phaseStrip.join
      (phaseStrip.join
        (phaseStrip.join
          (phaseStrip.join
            (phaseStrip.of_bounds sharedNode19118 sharedNode19152 (by decide +kernel))
            (phaseStrip.of_bounds sharedNode19152 sharedNode19183 (by decide +kernel)))
          (phaseStrip.join
            (phaseStrip.of_bounds sharedNode19183 sharedNode19207 (by decide +kernel))
            (phaseStrip.of_bounds sharedNode19207 sharedNode19231 (by decide +kernel))))
        (phaseStrip.join
          (phaseStrip.join
            (phaseStrip.of_bounds sharedNode19231 sharedNode19263 (by decide +kernel))
            (phaseStrip.of_bounds sharedNode19263 sharedNode19290 (by decide +kernel)))
          (phaseStrip.join
            (phaseStrip.of_bounds sharedNode19290 sharedNode19317 (by decide +kernel))
            (phaseStrip.of_bounds sharedNode19317 sharedNode19344 (by decide +kernel)))))
      (phaseStrip.join
        (phaseStrip.join
          (phaseStrip.join
            (phaseStrip.of_bounds sharedNode19344 sharedNode19370 (by decide +kernel))
            (phaseStrip.of_bounds sharedNode19370 sharedNode19396 (by decide +kernel)))
          (phaseStrip.join
            (phaseStrip.of_bounds sharedNode19396 sharedNode19427 (by decide +kernel))
            (phaseStrip.of_bounds sharedNode19427 sharedNode19464 (by decide +kernel))))
        (phaseStrip.join
          (phaseStrip.join
            (phaseStrip.of_bounds sharedNode19464 sharedNode19501 (by decide +kernel))
            (phaseStrip.of_bounds sharedNode19501 sharedNode19538 (by decide +kernel)))
          (phaseStrip.join
            (phaseStrip.of_bounds sharedNode19538 sharedNode19567 (by decide +kernel))
            (phaseStrip.of_bounds sharedNode19567 sharedNode19595 (by decide +kernel))))))

/-- Join adjacent phase estimates from index 19595 through 20113.
Each closed interval includes both endpoints for the midpoint estimate. -/
private theorem strip04 : phaseStrip (19595 / 1024) (20113 / 1024) := by
  exact
    (phaseStrip.join
      (phaseStrip.join
        (phaseStrip.join
          (phaseStrip.join
            (phaseStrip.of_bounds sharedNode19595 sharedNode19623 (by decide +kernel))
            (phaseStrip.of_bounds sharedNode19623 sharedNode19651 (by decide +kernel)))
          (phaseStrip.join
            (phaseStrip.of_bounds sharedNode19651 sharedNode19677 (by decide +kernel))
            (phaseStrip.of_bounds sharedNode19677 sharedNode19703 (by decide +kernel))))
        (phaseStrip.join
          (phaseStrip.join
            (phaseStrip.of_bounds sharedNode19703 sharedNode19730 (by decide +kernel))
            (phaseStrip.of_bounds sharedNode19730 sharedNode19757 (by decide +kernel)))
          (phaseStrip.join
            (phaseStrip.of_bounds sharedNode19757 sharedNode19793 (by decide +kernel))
            (phaseStrip.of_bounds sharedNode19793 sharedNode19831 (by decide +kernel)))))
      (phaseStrip.join
        (phaseStrip.join
          (phaseStrip.join
            (phaseStrip.of_bounds sharedNode19831 sharedNode19869 (by decide +kernel))
            (phaseStrip.of_bounds sharedNode19869 sharedNode19907 (by decide +kernel)))
          (phaseStrip.join
            (phaseStrip.of_bounds sharedNode19907 sharedNode19942 (by decide +kernel))
            (phaseStrip.of_bounds sharedNode19942 sharedNode19977 (by decide +kernel))))
        (phaseStrip.join
          (phaseStrip.join
            (phaseStrip.of_bounds sharedNode19977 sharedNode20012 (by decide +kernel))
            (phaseStrip.of_bounds sharedNode20012 sharedNode20050 (by decide +kernel)))
          (phaseStrip.join
            (phaseStrip.of_bounds sharedNode20050 sharedNode20081 (by decide +kernel))
            (phaseStrip.of_bounds sharedNode20081 sharedNode20113 (by decide +kernel))))))

/-- Join adjacent phase estimates from index 20113 through 20623.
Each closed interval includes both endpoints for the midpoint estimate. -/
private theorem strip05 : phaseStrip (20113 / 1024) (20623 / 1024) := by
  exact
    (phaseStrip.join
      (phaseStrip.join
        (phaseStrip.join
          (phaseStrip.join
            (phaseStrip.of_bounds sharedNode20113 sharedNode20145 (by decide +kernel))
            (phaseStrip.of_bounds sharedNode20145 sharedNode20175 (by decide +kernel)))
          (phaseStrip.join
            (phaseStrip.of_bounds sharedNode20175 sharedNode20199 (by decide +kernel))
            (phaseStrip.of_bounds sharedNode20199 sharedNode20223 (by decide +kernel))))
        (phaseStrip.join
          (phaseStrip.join
            (phaseStrip.of_bounds sharedNode20223 sharedNode20260 (by decide +kernel))
            (phaseStrip.of_bounds sharedNode20260 sharedNode20298 (by decide +kernel)))
          (phaseStrip.join
            (phaseStrip.of_bounds sharedNode20298 sharedNode20336 (by decide +kernel))
            (phaseStrip.of_bounds sharedNode20336 sharedNode20374 (by decide +kernel)))))
      (phaseStrip.join
        (phaseStrip.join
          (phaseStrip.join
            (phaseStrip.of_bounds sharedNode20374 sharedNode20413 (by decide +kernel))
            (phaseStrip.of_bounds sharedNode20413 sharedNode20453 (by decide +kernel)))
          (phaseStrip.join
            (phaseStrip.of_bounds sharedNode20453 sharedNode20493 (by decide +kernel))
            (phaseStrip.of_bounds sharedNode20493 sharedNode20525 (by decide +kernel))))
        (phaseStrip.join
          (phaseStrip.join
            (phaseStrip.of_bounds sharedNode20525 sharedNode20546 (by decide +kernel))
            (phaseStrip.of_bounds sharedNode20546 sharedNode20567 (by decide +kernel)))
          (phaseStrip.join
            (phaseStrip.of_bounds sharedNode20567 sharedNode20592 (by decide +kernel))
            (phaseStrip.of_bounds sharedNode20592 sharedNode20623 (by decide +kernel))))))

/-- Join adjacent phase estimates from index 20623 through 21189.
Each closed interval includes both endpoints for the midpoint estimate. -/
private theorem strip06 : phaseStrip (20623 / 1024) (21189 / 1024) := by
  exact
    (phaseStrip.join
      (phaseStrip.join
        (phaseStrip.join
          (phaseStrip.join
            (phaseStrip.of_bounds sharedNode20623 sharedNode20657 (by decide +kernel))
            (phaseStrip.of_bounds sharedNode20657 sharedNode20691 (by decide +kernel)))
          (phaseStrip.join
            (phaseStrip.of_bounds sharedNode20691 sharedNode20732 (by decide +kernel))
            (phaseStrip.of_bounds sharedNode20732 sharedNode20773 (by decide +kernel))))
        (phaseStrip.join
          (phaseStrip.join
            (phaseStrip.of_bounds sharedNode20773 sharedNode20814 (by decide +kernel))
            (phaseStrip.of_bounds sharedNode20814 sharedNode20855 (by decide +kernel)))
          (phaseStrip.join
            (phaseStrip.of_bounds sharedNode20855 sharedNode20896 (by decide +kernel))
            (phaseStrip.of_bounds sharedNode20896 sharedNode20928 (by decide +kernel)))))
      (phaseStrip.join
        (phaseStrip.join
          (phaseStrip.join
            (phaseStrip.of_bounds sharedNode20928 sharedNode20952 (by decide +kernel))
            (phaseStrip.of_bounds sharedNode20952 sharedNode20976 (by decide +kernel)))
          (phaseStrip.join
            (phaseStrip.of_bounds sharedNode20976 sharedNode21010 (by decide +kernel))
            (phaseStrip.of_bounds sharedNode21010 sharedNode21052 (by decide +kernel))))
        (phaseStrip.join
          (phaseStrip.join
            (phaseStrip.of_bounds sharedNode21052 sharedNode21087 (by decide +kernel))
            (phaseStrip.of_bounds sharedNode21087 sharedNode21119 (by decide +kernel)))
          (phaseStrip.join
            (phaseStrip.of_bounds sharedNode21119 sharedNode21152 (by decide +kernel))
            (phaseStrip.of_bounds sharedNode21152 sharedNode21189 (by decide +kernel))))))

/-- Join adjacent phase estimates from index 21189 through 21818.
Each closed interval includes both endpoints for the midpoint estimate. -/
private theorem strip07 : phaseStrip (21189 / 1024) (21818 / 1024) := by
  exact
    (phaseStrip.join
      (phaseStrip.join
        (phaseStrip.join
          (phaseStrip.join
            (phaseStrip.of_bounds sharedNode21189 sharedNode21227 (by decide +kernel))
            (phaseStrip.of_bounds sharedNode21227 sharedNode21270 (by decide +kernel)))
          (phaseStrip.join
            (phaseStrip.of_bounds sharedNode21270 sharedNode21313 (by decide +kernel))
            (phaseStrip.of_bounds sharedNode21313 sharedNode21355 (by decide +kernel))))
        (phaseStrip.join
          (phaseStrip.join
            (phaseStrip.of_bounds sharedNode21355 sharedNode21396 (by decide +kernel))
            (phaseStrip.of_bounds sharedNode21396 sharedNode21427 (by decide +kernel)))
          (phaseStrip.join
            (phaseStrip.of_bounds sharedNode21427 sharedNode21459 (by decide +kernel))
            (phaseStrip.of_bounds sharedNode21459 sharedNode21495 (by decide +kernel)))))
      (phaseStrip.join
        (phaseStrip.join
          (phaseStrip.join
            (phaseStrip.of_bounds sharedNode21495 sharedNode21532 (by decide +kernel))
            (phaseStrip.of_bounds sharedNode21532 sharedNode21569 (by decide +kernel)))
          (phaseStrip.join
            (phaseStrip.of_bounds sharedNode21569 sharedNode21606 (by decide +kernel))
            (phaseStrip.of_bounds sharedNode21606 sharedNode21643 (by decide +kernel))))
        (phaseStrip.join
          (phaseStrip.join
            (phaseStrip.of_bounds sharedNode21643 sharedNode21687 (by decide +kernel))
            (phaseStrip.of_bounds sharedNode21687 sharedNode21732 (by decide +kernel)))
          (phaseStrip.join
            (phaseStrip.of_bounds sharedNode21732 sharedNode21775 (by decide +kernel))
            (phaseStrip.of_bounds sharedNode21775 sharedNode21818 (by decide +kernel))))))

/-- Join adjacent phase estimates from index 21818 through 22456.
Each closed interval includes both endpoints for the midpoint estimate. -/
private theorem strip08 : phaseStrip (21818 / 1024) (22456 / 1024) := by
  exact
    (phaseStrip.join
      (phaseStrip.join
        (phaseStrip.join
          (phaseStrip.join
            (phaseStrip.of_bounds sharedNode21818 sharedNode21860 (by decide +kernel))
            (phaseStrip.of_bounds sharedNode21860 sharedNode21892 (by decide +kernel)))
          (phaseStrip.join
            (phaseStrip.of_bounds sharedNode21892 sharedNode21924 (by decide +kernel))
            (phaseStrip.of_bounds sharedNode21924 sharedNode21966 (by decide +kernel))))
        (phaseStrip.join
          (phaseStrip.join
            (phaseStrip.of_bounds sharedNode21966 sharedNode22007 (by decide +kernel))
            (phaseStrip.of_bounds sharedNode22007 sharedNode22048 (by decide +kernel)))
          (phaseStrip.join
            (phaseStrip.of_bounds sharedNode22048 sharedNode22089 (by decide +kernel))
            (phaseStrip.of_bounds sharedNode22089 sharedNode22128 (by decide +kernel)))))
      (phaseStrip.join
        (phaseStrip.join
          (phaseStrip.join
            (phaseStrip.of_bounds sharedNode22128 sharedNode22167 (by decide +kernel))
            (phaseStrip.of_bounds sharedNode22167 sharedNode22211 (by decide +kernel)))
          (phaseStrip.join
            (phaseStrip.of_bounds sharedNode22211 sharedNode22255 (by decide +kernel))
            (phaseStrip.of_bounds sharedNode22255 sharedNode22299 (by decide +kernel))))
        (phaseStrip.join
          (phaseStrip.join
            (phaseStrip.of_bounds sharedNode22299 sharedNode22342 (by decide +kernel))
            (phaseStrip.of_bounds sharedNode22342 sharedNode22382 (by decide +kernel)))
          (phaseStrip.join
            (phaseStrip.of_bounds sharedNode22382 sharedNode22422 (by decide +kernel))
            (phaseStrip.of_bounds sharedNode22422 sharedNode22456 (by decide +kernel))))))

/-- Join adjacent phase estimates from index 22456 through 22528.
Each closed interval includes both endpoints for the midpoint estimate. -/
private theorem strip09 : phaseStrip (22456 / 1024) (22528 / 1024) := by
  exact
    (phaseStrip.join
      (phaseStrip.of_bounds sharedNode22456 sharedNode22490 (by decide +kernel))
      (phaseStrip.of_bounds sharedNode22490 sharedNode22528 (by decide +kernel)))

/-- Join adjacent phase estimates from index 17919 through 22528.
Each closed interval includes both endpoints for the midpoint estimate. -/
public theorem shared_phase_cover : phaseStrip (17919 / 1024) (22528 / 1024) := by
  exact
    (phaseStrip.join
      (phaseStrip.join
        (phaseStrip.join
          strip00
          strip01)
        (phaseStrip.join
          strip02
          (phaseStrip.join
            strip03
            strip04)))
      (phaseStrip.join
        (phaseStrip.join
          strip05
          strip06)
        (phaseStrip.join
          strip07
          (phaseStrip.join
            strip08
            strip09))))

end PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal
