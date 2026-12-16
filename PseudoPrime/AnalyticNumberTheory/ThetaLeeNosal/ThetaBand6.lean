/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal.ThetaTickBand
import PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal.ThetaTiles1000000
import PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal.ThetaTiles1131072
import PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal.ThetaTiles1262144
import PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal.ThetaTiles1393216
import PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal.ThetaTiles1524288
import PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal.ThetaTiles1655360
import PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal.ThetaTiles1786432
import PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal.ThetaTiles1917504
import PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal.ThetaTiles2048576
import PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal.ThetaTiles2179648
import PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal.ThetaTiles2310720
import PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal.ThetaTiles2441792
import PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal.ThetaTiles2572864
import PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal.ThetaTiles2703936
import PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal.ThetaTiles2863680

/-! # Finite theta band with coefficient 6 -/

namespace PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal

/-- Join the certified tiles on [1000000, 3007040] at matching entrance ticks.
Each half gives the same coefficient on its closed interval. -/
public theorem band6 :
    ThetaTickBand 6 1000000 3007040 998484095778466271 3004967848934055844 := by
  have hllr := tick_join window1131072 window1262144
  have hll := tick_join window1000000 hllr
  have hlrl := tick_join window1393216 window1524288
  have hlrr := tick_join window1655360 window1786432
  have hlr := tick_join hlrl hlrr
  have hl := tick_join hll hlr
  have hrll := tick_join window1917504 window2048576
  have hrlr := tick_join window2179648 window2310720
  have hrl := tick_join hrll hrlr
  have hrrl := tick_join window2441792 window2572864
  have hrrr := tick_join window2703936 window2863680
  have hrr := tick_join hrrl hrrr
  have hr := tick_join hrl hrr
  have h := tick_join hl hr
  exact h

end PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal
