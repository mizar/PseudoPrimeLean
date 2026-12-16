/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal.ThetaTickBand
import PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal.ThetaTiles3007040
import PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal.ThetaTiles3269184
import PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal.ThetaTiles3531328
import PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal.ThetaTiles3793472
import PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal.ThetaTiles4055616
import PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal.ThetaTiles4317760
import PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal.ThetaTiles4579904
import PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal.ThetaTiles4842048
import PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal.ThetaTiles5104192
import PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal.ThetaTiles5366336
import PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal.ThetaTiles5628480
import PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal.ThetaTiles5890624
import PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal.ThetaTiles6152768
import PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal.ThetaTiles6414912
import PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal.ThetaTiles6677056
import PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal.ThetaTiles6939200
import PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal.ThetaTiles7250496
import PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal.ThetaTiles7529024
import PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal.ThetaTiles7807552

/-! # Finite theta band with coefficient 7 -/

namespace PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal

/-- Join the certified tiles on [3007040, 8012352] at matching entrance ticks.
Each half gives the same coefficient on its closed interval. -/
public theorem band7 :
    ThetaTickBand 7 3007040 8012352 3004967848934055844 8008923416212929618 := by
  have hlll := tick_join window3007040 window3269184
  have hllr := tick_join window3531328 window3793472
  have hll := tick_join hlll hllr
  have hlrl := tick_join window4055616 window4317760
  have hlrrr := tick_join window4842048 window5104192
  have hlrr := tick_join window4579904 hlrrr
  have hlr := tick_join hlrl hlrr
  have hl := tick_join hll hlr
  have hrll := tick_join window5366336 window5628480
  have hrlrr := tick_join window6152768 window6414912
  have hrlr := tick_join window5890624 hrlrr
  have hrl := tick_join hrll hrlr
  have hrrl := tick_join window6677056 window6939200
  have hrrrr := tick_join window7529024 window7807552
  have hrrr := tick_join window7250496 hrrrr
  have hrr := tick_join hrrl hrrr
  have hr := tick_join hrl hrr
  have h := tick_join hl hr
  exact h

end PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal
