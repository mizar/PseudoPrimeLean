/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal.ThetaTickBand
import PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal.ThetaTiles8012352
import PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal.ThetaTiles8536640
import PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal.ThetaTiles9060928
import PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal.ThetaTiles9585216
import PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal.ThetaTiles10109504
import PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal.ThetaTiles10633792
import PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal.ThetaTiles11158080
import PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal.ThetaTiles11682368
import PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal.ThetaTiles12206656
import PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal.ThetaTiles12730944
import PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal.ThetaTiles13255232
import PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal.ThetaTiles13779520
import PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal.ThetaTiles14303808
import PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal.ThetaTiles14828096
import PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal.ThetaTiles15352384
import PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal.ThetaTiles15876672
import PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal.ThetaTiles16400960
import PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal.ThetaTiles16925248
import PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal.ThetaTiles17449536
import PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal.ThetaTiles17973824
import PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal.ThetaTiles18498112
import PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal.ThetaTiles19022400
import PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal.ThetaTiles19546688

/-! # Finite theta band with coefficient 8 -/

namespace PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal

/-- Join the certified tiles on [8012352, 20005440] at matching entrance ticks.
Each half gives the same coefficient on its closed interval. -/
public theorem band8 :
    ThetaTickBand 8 8012352 20005440 8008923416212929618 20000391637181309823 := by
  have hlll := tick_join window8012352 window8536640
  have hllrr := tick_join window9585216 window10109504
  have hllr := tick_join window9060928 hllrr
  have hll := tick_join hlll hllr
  have hlrlr := tick_join window11158080 window11682368
  have hlrl := tick_join window10633792 hlrlr
  have hlrrr := tick_join window12730944 window13255232
  have hlrr := tick_join window12206656 hlrrr
  have hlr := tick_join hlrl hlrr
  have hl := tick_join hll hlr
  have hrllr := tick_join window14303808 window14828096
  have hrll := tick_join window13779520 hrllr
  have hrlrr := tick_join window15876672 window16400960
  have hrlr := tick_join window15352384 hrlrr
  have hrl := tick_join hrll hrlr
  have hrrlr := tick_join window17449536 window17973824
  have hrrl := tick_join window16925248 hrrlr
  have hrrrr := tick_join window19022400 window19546688
  have hrrr := tick_join window18498112 hrrrr
  have hrr := tick_join hrrl hrrr
  have hr := tick_join hrl hrr
  have h := tick_join hl hr
  exact h

end PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal
