/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal.ThetaTickBand
import PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal.ThetaTiles20005440
import PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal.ThetaTiles21054016
import PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal.ThetaTiles22102592
import PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal.ThetaTiles23151168
import PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal.ThetaTiles24199744
import PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal.ThetaTiles25248320
import PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal.ThetaTiles26296896
import PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal.ThetaTiles27345472
import PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal.ThetaTiles28394048
import PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal.ThetaTiles29442624
import PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal.ThetaTiles30491200
import PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal.ThetaTiles31539776
import PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal.ThetaTiles32588352
import PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal.ThetaTiles33636928
import PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal.ThetaTiles34685504
import PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal.ThetaTiles35734080
import PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal.ThetaTiles36782656
import PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal.ThetaTiles37831232
import PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal.ThetaTiles38879808
import PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal.ThetaTiles39928384
import PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal.ThetaTiles40976960
import PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal.ThetaTiles42025536

/-! # Finite theta band with coefficient 9 -/

namespace PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal

/-- Join the certified tiles on [20005440, 42488128] at matching entrance ticks.
Each half gives the same coefficient on its closed interval. -/
public theorem band9 :
    ThetaTickBand 9 20005440 42488128 20000391637181309823 42480659106736104515 := by
  have hlll := tick_join window20005440 window21054016
  have hllrr := tick_join window23151168 window24199744
  have hllr := tick_join window22102592 hllrr
  have hll := tick_join hlll hllr
  have hlrlr := tick_join window26296896 window27345472
  have hlrl := tick_join window25248320 hlrlr
  have hlrrr := tick_join window29442624 window30491200
  have hlrr := tick_join window28394048 hlrrr
  have hlr := tick_join hlrl hlrr
  have hl := tick_join hll hlr
  have hrll := tick_join window31539776 window32588352
  have hrlrr := tick_join window34685504 window35734080
  have hrlr := tick_join window33636928 hrlrr
  have hrl := tick_join hrll hrlr
  have hrrlr := tick_join window37831232 window38879808
  have hrrl := tick_join window36782656 hrrlr
  have hrrrr := tick_join window40976960 window42025536
  have hrrr := tick_join window39928384 hrrrr
  have hrr := tick_join hrrl hrrr
  have hr := tick_join hrl hrr
  have h := tick_join hl hr
  exact h

end PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal
