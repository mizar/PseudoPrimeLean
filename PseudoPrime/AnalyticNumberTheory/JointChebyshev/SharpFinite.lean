/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.JointChebyshev.JointSharpReplay
import PseudoPrime.AnalyticNumberTheory.JointChebyshev.MiddlePrefix
import PseudoPrime.AnalyticNumberTheory.JointChebyshev.SharpBatch1423
import PseudoPrime.AnalyticNumberTheory.JointChebyshev.SharpBatch2657
import PseudoPrime.AnalyticNumberTheory.JointChebyshev.SharpBatch3100
import PseudoPrime.AnalyticNumberTheory.JointChebyshev.SharpBatch3295
import PseudoPrime.AnalyticNumberTheory.JointChebyshev.HighBatch3500
import PseudoPrime.AnalyticNumberTheory.JointChebyshev.HighBatch6539
import PseudoPrime.AnalyticNumberTheory.JointChebyshev.HighBatch11539
import PseudoPrime.AnalyticNumberTheory.JointChebyshev.HighBatch16539
import PseudoPrime.AnalyticNumberTheory.JointChebyshev.HighBatch21539
import PseudoPrime.AnalyticNumberTheory.JointChebyshev.HighBatch26539
import PseudoPrime.AnalyticNumberTheory.JointChebyshev.HighBatch31539
import PseudoPrime.AnalyticNumberTheory.JointChebyshev.HighBatch36539
import PseudoPrime.AnalyticNumberTheory.JointChebyshev.HighBatch41539
import PseudoPrime.AnalyticNumberTheory.JointChebyshev.HighBatch46539
import PseudoPrime.AnalyticNumberTheory.JointChebyshev.HighBatch51539
import PseudoPrime.AnalyticNumberTheory.JointChebyshev.HighBatch56539
import PseudoPrime.AnalyticNumberTheory.JointChebyshev.HighBatch61539
import PseudoPrime.AnalyticNumberTheory.JointChebyshev.HighBatch66539
import PseudoPrime.AnalyticNumberTheory.JointChebyshev.HighBatch71539
import PseudoPrime.AnalyticNumberTheory.JointChebyshev.HighBatch76539
import PseudoPrime.AnalyticNumberTheory.JointChebyshev.HighBatch81539
import PseudoPrime.AnalyticNumberTheory.JointChebyshev.HighBatch86539
import PseudoPrime.AnalyticNumberTheory.JointChebyshev.HighBatch91539
import PseudoPrime.AnalyticNumberTheory.JointChebyshev.HighBatch96539
import PseudoPrime.AnalyticNumberTheory.JointChebyshev.HighBatch101539
import PseudoPrime.AnalyticNumberTheory.JointChebyshev.HighBatch106539
import PseudoPrime.AnalyticNumberTheory.JointChebyshev.HighBatch111539
import PseudoPrime.AnalyticNumberTheory.JointChebyshev.HighBatch116539
import PseudoPrime.AnalyticNumberTheory.JointChebyshev.HighBatch121539
import PseudoPrime.AnalyticNumberTheory.JointChebyshev.HighBatch126539
import PseudoPrime.AnalyticNumberTheory.JointChebyshev.HighBatch131539
import PseudoPrime.AnalyticNumberTheory.JointChebyshev.HighBatch136539
import PseudoPrime.AnalyticNumberTheory.JointChebyshev.HighBatch141539
import PseudoPrime.AnalyticNumberTheory.JointChebyshev.HighBatch146539
import PseudoPrime.AnalyticNumberTheory.JointChebyshev.HighBatch151539
import PseudoPrime.AnalyticNumberTheory.JointChebyshev.HighBatch156539
import PseudoPrime.AnalyticNumberTheory.JointChebyshev.HighBatch161539
import PseudoPrime.AnalyticNumberTheory.JointChebyshev.HighBatch166539
import PseudoPrime.AnalyticNumberTheory.JointChebyshev.HighBatch171539
import PseudoPrime.AnalyticNumberTheory.JointChebyshev.HighBatch176539
import PseudoPrime.AnalyticNumberTheory.JointChebyshev.HighBatch181539
import PseudoPrime.AnalyticNumberTheory.JointChebyshev.HighBatch186539
import PseudoPrime.AnalyticNumberTheory.JointChebyshev.HighBatch191539
import PseudoPrime.AnalyticNumberTheory.JointChebyshev.HighBatch196539
import PseudoPrime.AnalyticNumberTheory.JointChebyshev.HighBatch201539
import PseudoPrime.AnalyticNumberTheory.JointChebyshev.HighBatch206539
import PseudoPrime.AnalyticNumberTheory.JointChebyshev.HighBatch211539
import PseudoPrime.AnalyticNumberTheory.JointChebyshev.HighBatch216539
import PseudoPrime.AnalyticNumberTheory.JointChebyshev.HighBatch221539
import PseudoPrime.AnalyticNumberTheory.JointChebyshev.HighBatch226539
import PseudoPrime.AnalyticNumberTheory.JointChebyshev.HighBatch231539
import PseudoPrime.AnalyticNumberTheory.JointChebyshev.HighBatch236539
import PseudoPrime.AnalyticNumberTheory.JointChebyshev.HighBatch241539
import PseudoPrime.AnalyticNumberTheory.JointChebyshev.HighBatch246539
import PseudoPrime.AnalyticNumberTheory.JointChebyshev.HighBatch251539
import PseudoPrime.AnalyticNumberTheory.JointChebyshev.HighBatch256539
import PseudoPrime.AnalyticNumberTheory.JointChebyshev.HighBatch261539
import PseudoPrime.AnalyticNumberTheory.JointChebyshev.HighBatch266539
import PseudoPrime.AnalyticNumberTheory.JointChebyshev.HighBatch271539
import PseudoPrime.AnalyticNumberTheory.JointChebyshev.HighBatch276539
import PseudoPrime.AnalyticNumberTheory.JointChebyshev.HighBatch281539
import PseudoPrime.AnalyticNumberTheory.JointChebyshev.HighBatch286539
import PseudoPrime.AnalyticNumberTheory.JointChebyshev.HighBatch291539
import PseudoPrime.AnalyticNumberTheory.JointChebyshev.HighBatch296539
import PseudoPrime.AnalyticNumberTheory.JointChebyshev.HighBatch301539
import PseudoPrime.AnalyticNumberTheory.JointChebyshev.HighBatch306539
import PseudoPrime.AnalyticNumberTheory.JointChebyshev.HighBatch311539
import PseudoPrime.AnalyticNumberTheory.JointChebyshev.HighBatch316539
import PseudoPrime.AnalyticNumberTheory.JointChebyshev.HighBatch321539
import PseudoPrime.AnalyticNumberTheory.JointChebyshev.HighBatch326539
import PseudoPrime.AnalyticNumberTheory.JointChebyshev.HighBatch331539
import PseudoPrime.AnalyticNumberTheory.JointChebyshev.HighBatch336539
import PseudoPrime.AnalyticNumberTheory.JointChebyshev.HighBatch341539
import PseudoPrime.AnalyticNumberTheory.JointChebyshev.HighBatch346539
import PseudoPrime.AnalyticNumberTheory.JointChebyshev.HighBatch351539
import PseudoPrime.AnalyticNumberTheory.JointChebyshev.HighBatch356539
import PseudoPrime.AnalyticNumberTheory.JointChebyshev.HighBatch361539
import PseudoPrime.AnalyticNumberTheory.JointChebyshev.HighBatch366539
import PseudoPrime.AnalyticNumberTheory.JointChebyshev.HighBatch371539
import PseudoPrime.AnalyticNumberTheory.JointChebyshev.HighBatch376539
import PseudoPrime.AnalyticNumberTheory.JointChebyshev.HighBatch381539
import PseudoPrime.AnalyticNumberTheory.JointChebyshev.HighBatch386539
import PseudoPrime.AnalyticNumberTheory.JointChebyshev.HighBatch391539
import PseudoPrime.AnalyticNumberTheory.JointChebyshev.HighBatch396539
import PseudoPrime.AnalyticNumberTheory.JointChebyshev.HighBatch401539
import PseudoPrime.AnalyticNumberTheory.JointChebyshev.HighBatch406539
import PseudoPrime.AnalyticNumberTheory.JointChebyshev.HighBatch411539
import PseudoPrime.AnalyticNumberTheory.JointChebyshev.HighBatch416539
import PseudoPrime.AnalyticNumberTheory.JointChebyshev.HighBatch421539
import PseudoPrime.AnalyticNumberTheory.JointChebyshev.HighBatch426539
import PseudoPrime.AnalyticNumberTheory.JointChebyshev.HighBatch431539
import PseudoPrime.AnalyticNumberTheory.JointChebyshev.HighBatch436539
import PseudoPrime.AnalyticNumberTheory.JointChebyshev.HighBatch441539
import PseudoPrime.AnalyticNumberTheory.JointChebyshev.HighBatch446539
import PseudoPrime.AnalyticNumberTheory.JointChebyshev.HighBatch451539
import PseudoPrime.AnalyticNumberTheory.JointChebyshev.HighBatch456539
import PseudoPrime.AnalyticNumberTheory.JointChebyshev.HighBatch461539
import PseudoPrime.AnalyticNumberTheory.JointChebyshev.HighBatch466539
import PseudoPrime.AnalyticNumberTheory.JointChebyshev.HighBatch471539
import PseudoPrime.AnalyticNumberTheory.JointChebyshev.HighBatch476539
import PseudoPrime.AnalyticNumberTheory.JointChebyshev.HighBatch481539
import PseudoPrime.AnalyticNumberTheory.JointChebyshev.HighBatch486539
import PseudoPrime.AnalyticNumberTheory.JointChebyshev.HighBatch491539
import PseudoPrime.AnalyticNumberTheory.JointChebyshev.HighBatch496539
import PseudoPrime.AnalyticNumberTheory.JointChebyshev.HighBatch501539
import PseudoPrime.AnalyticNumberTheory.JointChebyshev.HighBatch506539
import PseudoPrime.AnalyticNumberTheory.JointChebyshev.HighBatch511539
import PseudoPrime.AnalyticNumberTheory.JointChebyshev.HighBatch516539
import PseudoPrime.AnalyticNumberTheory.JointChebyshev.HighBatch521539
import PseudoPrime.AnalyticNumberTheory.JointChebyshev.HighBatch526539
import PseudoPrime.AnalyticNumberTheory.JointChebyshev.HighBatch531539
import PseudoPrime.AnalyticNumberTheory.JointChebyshev.HighBatch536539
import PseudoPrime.AnalyticNumberTheory.JointChebyshev.HighBatch541539
import PseudoPrime.AnalyticNumberTheory.JointChebyshev.HighBatch546539
import PseudoPrime.AnalyticNumberTheory.JointChebyshev.HighBatch551539
import PseudoPrime.AnalyticNumberTheory.JointChebyshev.HighBatch556539
import PseudoPrime.AnalyticNumberTheory.JointChebyshev.HighBatch561539
import PseudoPrime.AnalyticNumberTheory.JointChebyshev.HighBatch566539
import PseudoPrime.AnalyticNumberTheory.JointChebyshev.HighBatch571539
import PseudoPrime.AnalyticNumberTheory.JointChebyshev.HighBatch576539
import PseudoPrime.AnalyticNumberTheory.JointChebyshev.HighBatch581539
import PseudoPrime.AnalyticNumberTheory.JointChebyshev.HighBatch586539
import PseudoPrime.AnalyticNumberTheory.JointChebyshev.HighBatch591539
import PseudoPrime.AnalyticNumberTheory.JointChebyshev.HighBatch596539
import PseudoPrime.AnalyticNumberTheory.JointChebyshev.HighBatch601539
import PseudoPrime.AnalyticNumberTheory.JointChebyshev.HighBatch606539
import PseudoPrime.AnalyticNumberTheory.JointChebyshev.HighBatch611539
import PseudoPrime.AnalyticNumberTheory.JointChebyshev.HighBatch616539
import PseudoPrime.AnalyticNumberTheory.JointChebyshev.HighBatch621539
import PseudoPrime.AnalyticNumberTheory.JointChebyshev.HighBatch626539
import PseudoPrime.AnalyticNumberTheory.JointChebyshev.HighBatch631539
import PseudoPrime.AnalyticNumberTheory.JointChebyshev.HighBatch636539
import PseudoPrime.AnalyticNumberTheory.JointChebyshev.HighBatch641539
import PseudoPrime.AnalyticNumberTheory.JointChebyshev.HighBatch646539
import PseudoPrime.AnalyticNumberTheory.JointChebyshev.HighBatch651539
import PseudoPrime.AnalyticNumberTheory.JointChebyshev.HighBatch656539
import PseudoPrime.AnalyticNumberTheory.JointChebyshev.HighBatch661539
import PseudoPrime.AnalyticNumberTheory.JointChebyshev.HighBatch666539
import PseudoPrime.AnalyticNumberTheory.JointChebyshev.HighBatch671539
import PseudoPrime.AnalyticNumberTheory.JointChebyshev.HighBatch676539
import PseudoPrime.AnalyticNumberTheory.JointChebyshev.HighBatch681539
import PseudoPrime.AnalyticNumberTheory.JointChebyshev.HighBatch686539
import PseudoPrime.AnalyticNumberTheory.JointChebyshev.HighBatch691539
import PseudoPrime.AnalyticNumberTheory.JointChebyshev.HighBatch696539
import PseudoPrime.AnalyticNumberTheory.JointChebyshev.HighBatch701539
import PseudoPrime.AnalyticNumberTheory.JointChebyshev.HighBatch706539
import PseudoPrime.AnalyticNumberTheory.JointChebyshev.HighBatch711539
import PseudoPrime.AnalyticNumberTheory.JointChebyshev.HighBatch716539
import PseudoPrime.AnalyticNumberTheory.JointChebyshev.HighBatch721539
import PseudoPrime.AnalyticNumberTheory.JointChebyshev.HighBatch726539
import PseudoPrime.AnalyticNumberTheory.JointChebyshev.HighBatch731539
import PseudoPrime.AnalyticNumberTheory.JointChebyshev.HighBatch736539
import PseudoPrime.AnalyticNumberTheory.JointChebyshev.HighBatch741539
import PseudoPrime.AnalyticNumberTheory.JointChebyshev.HighBatch746539
import PseudoPrime.AnalyticNumberTheory.JointChebyshev.HighBatch751539
import PseudoPrime.AnalyticNumberTheory.JointChebyshev.HighBatch756539
import PseudoPrime.AnalyticNumberTheory.JointChebyshev.HighBatch761539
import PseudoPrime.AnalyticNumberTheory.JointChebyshev.HighBatch766539
import PseudoPrime.AnalyticNumberTheory.JointChebyshev.HighBatch771539
import PseudoPrime.AnalyticNumberTheory.JointChebyshev.HighBatch776539
import PseudoPrime.AnalyticNumberTheory.JointChebyshev.HighBatch781539
import PseudoPrime.AnalyticNumberTheory.JointChebyshev.HighBatch786539
import PseudoPrime.AnalyticNumberTheory.JointChebyshev.HighBatch791539
import PseudoPrime.AnalyticNumberTheory.JointChebyshev.HighBatch796539
import PseudoPrime.AnalyticNumberTheory.JointChebyshev.HighBatch801539
import PseudoPrime.AnalyticNumberTheory.JointChebyshev.HighBatch806539
import PseudoPrime.AnalyticNumberTheory.JointChebyshev.HighBatch811539
import PseudoPrime.AnalyticNumberTheory.JointChebyshev.HighBatch816539
import PseudoPrime.AnalyticNumberTheory.JointChebyshev.HighBatch821539
import PseudoPrime.AnalyticNumberTheory.JointChebyshev.HighBatch826539
import PseudoPrime.AnalyticNumberTheory.JointChebyshev.HighBatch831539
import PseudoPrime.AnalyticNumberTheory.JointChebyshev.HighBatch836539
import PseudoPrime.AnalyticNumberTheory.JointChebyshev.HighBatch841539
import PseudoPrime.AnalyticNumberTheory.JointChebyshev.HighBatch846539
import PseudoPrime.AnalyticNumberTheory.JointChebyshev.HighBatch851539
import PseudoPrime.AnalyticNumberTheory.JointChebyshev.HighBatch856539
import PseudoPrime.AnalyticNumberTheory.JointChebyshev.HighBatch861539
import PseudoPrime.AnalyticNumberTheory.JointChebyshev.HighBatch866539
import PseudoPrime.AnalyticNumberTheory.JointChebyshev.HighBatch871539
import PseudoPrime.AnalyticNumberTheory.JointChebyshev.HighBatch876539
import PseudoPrime.AnalyticNumberTheory.JointChebyshev.HighBatch881539
import PseudoPrime.AnalyticNumberTheory.JointChebyshev.HighBatch886539
import PseudoPrime.AnalyticNumberTheory.JointChebyshev.HighBatch891539
import PseudoPrime.AnalyticNumberTheory.JointChebyshev.HighBatch896539
import PseudoPrime.AnalyticNumberTheory.JointChebyshev.HighBatch901539
import PseudoPrime.AnalyticNumberTheory.JointChebyshev.HighBatch906539
import PseudoPrime.AnalyticNumberTheory.JointChebyshev.HighBatch911539
import PseudoPrime.AnalyticNumberTheory.JointChebyshev.HighBatch916539
import PseudoPrime.AnalyticNumberTheory.JointChebyshev.HighBatch921539
import PseudoPrime.AnalyticNumberTheory.JointChebyshev.HighBatch926539
import PseudoPrime.AnalyticNumberTheory.JointChebyshev.HighBatch931539
import PseudoPrime.AnalyticNumberTheory.JointChebyshev.HighBatch936539
import PseudoPrime.AnalyticNumberTheory.JointChebyshev.HighBatch941539
import PseudoPrime.AnalyticNumberTheory.JointChebyshev.HighBatch946539
import PseudoPrime.AnalyticNumberTheory.JointChebyshev.HighBatch951539
import PseudoPrime.AnalyticNumberTheory.JointChebyshev.HighBatch956539
import PseudoPrime.AnalyticNumberTheory.JointChebyshev.HighBatch961539
import PseudoPrime.AnalyticNumberTheory.JointChebyshev.HighBatch966539
import PseudoPrime.AnalyticNumberTheory.JointChebyshev.HighBatch971539
import PseudoPrime.AnalyticNumberTheory.JointChebyshev.HighBatch976539
import PseudoPrime.AnalyticNumberTheory.JointChebyshev.HighBatch981539
import PseudoPrime.AnalyticNumberTheory.JointChebyshev.HighBatch986539
import PseudoPrime.AnalyticNumberTheory.JointChebyshev.HighBatch991539
import PseudoPrime.AnalyticNumberTheory.JointChebyshev.HighBatch996539

/-! # Sharp joint estimates through one million -/

namespace PseudoPrime.AnalyticNumberTheory.JointChebyshev

/-- Compose the psi-only checks on [86539, 96539) before bounding the power defect. -/
private theorem group86539 :
    Segment Valid (sharpEstimate 0)
      ⟨86539, 86566559281221489, 86567344155290023, 348961863957856, 348966058918126⟩
      ⟨96539, 96648815437795990, 96649678592660318, 354688711387439, 354692955040586⟩ := by
  have s21 := segment_comp sharpBatch86539 sharpBatch91539
  exact s21

/-- Compose the psi-only checks on [96539, 106539) before bounding the power defect. -/
private theorem group96539 :
    Segment Valid (sharpEstimate 0)
      ⟨96539, 96648815437795990, 96649678592660318, 354688711387439, 354692955040586⟩
      ⟨106539, 106549429284512030, 106550353297655247, 375783751498545, 375788393804346⟩ := by
  have s23 := segment_comp sharpBatch96539 sharpBatch101539
  exact s23

/-- Compose the psi-only checks on [106539, 121539) before bounding the power defect. -/
private theorem group106539 :
    Segment Valid (sharpEstimate 0)
      ⟨106539, 106549429284512030, 106550353297655247, 375783751498545, 375788393804346⟩
      ⟨121539, 121519610010896173, 121520601328614569, 395201187251517, 395205913841299⟩ := by
  have s25r := segment_comp sharpBatch111539 sharpBatch116539
  have s25 := segment_comp sharpBatch106539 s25r
  exact s25

/-- Compose the psi-only checks on [121539, 136539) before bounding the power defect. -/
private theorem group121539 :
    Segment Valid (sharpEstimate 0)
      ⟨121539, 121519610010896173, 121520601328614569, 395201187251517, 395205913841299⟩
      ⟨136539, 136620934511478539, 136622021341265911, 422348991608372, 422354214641944⟩ := by
  have s28r := segment_comp sharpBatch126539 sharpBatch131539
  have s28 := segment_comp sharpBatch121539 s28r
  exact s28

/-- Compose the psi-only checks on [136539, 156539) before bounding the power defect. -/
private theorem group136539 :
    Segment Valid (sharpEstimate 0)
      ⟨136539, 136620934511478539, 136622021341265911, 422348991608372, 422354214641944⟩
      ⟨156539, 156595255550532633, 156596572739483630, 450090008633458, 450095613867576⟩ := by
  have s31l := segment_comp sharpBatch136539 sharpBatch141539
  have s31r := segment_comp sharpBatch146539 sharpBatch151539
  have s31 := segment_comp s31l s31r
  exact s31

/-- Compose the psi-only checks on [156539, 176539) before bounding the power defect. -/
private theorem group156539 :
    Segment Valid (sharpEstimate 0)
      ⟨156539, 156595255550532633, 156596572739483630, 450090008633458, 450095613867576⟩
      ⟨176539, 176458855475595456, 176460348802168409, 476517386870567, 476523105582838⟩ := by
  have s35l := segment_comp sharpBatch156539 sharpBatch161539
  have s35r := segment_comp sharpBatch166539 sharpBatch171539
  have s35 := segment_comp s35l s35r
  exact s35

/-- Compose the psi-only checks on [176539, 201539) before bounding the power defect. -/
private theorem group176539 :
    Segment Valid (sharpEstimate 0)
      ⟨176539, 176458855475595456, 176460348802168409, 476517386870567, 476523105582838⟩
      ⟨201539, 201467683251723675, 201469340429682681, 507973543428502, 507979627855476⟩ := by
  have s39l := segment_comp sharpBatch176539 sharpBatch181539
  have s39rr := segment_comp sharpBatch191539 sharpBatch196539
  have s39r := segment_comp sharpBatch186539 s39rr
  have s39 := segment_comp s39l s39r
  exact s39

/-- Compose the psi-only checks on [201539, 226539) before bounding the power defect. -/
private theorem group201539 :
    Segment Valid (sharpEstimate 0)
      ⟨201539, 201467683251723675, 201469340429682681, 507973543428502, 507979627855476⟩
      ⟨226539, 226564048406585613, 226565830273712052, 542700239780932, 542706527944601⟩ := by
  have s44l := segment_comp sharpBatch201539 sharpBatch206539
  have s44rr := segment_comp sharpBatch216539 sharpBatch221539
  have s44r := segment_comp sharpBatch211539 s44rr
  have s44 := segment_comp s44l s44r
  exact s44

/-- Compose the psi-only checks on [226539, 256539) before bounding the power defect. -/
private theorem group226539 :
    Segment Valid (sharpEstimate 0)
      ⟨226539, 226564048406585613, 226565830273712052, 542700239780932, 542706527944601⟩
      ⟨256539, 256605331295637934, 256607231429693859, 577800715583523, 577807356830686⟩ := by
  have s49lr := segment_comp sharpBatch231539 sharpBatch236539
  have s49l := segment_comp sharpBatch226539 s49lr
  have s49rr := segment_comp sharpBatch246539 sharpBatch251539
  have s49r := segment_comp sharpBatch241539 s49rr
  have s49 := segment_comp s49l s49r
  exact s49

/-- Compose the psi-only checks on [256539, 306539) before bounding the power defect. -/
private theorem group256539 :
    Segment Valid (sharpEstimate 0)
      ⟨256539, 256605331295637934, 256607231429693859, 577800715583523, 577807356830686⟩
      ⟨306539, 306454995417763145, 306457397240772409, 617179685752607, 617187194586000⟩ := by
  have s55ll := segment_comp sharpBatch256539 sharpBatch261539
  have s55lrr := segment_comp sharpBatch271539 sharpBatch276539
  have s55lr := segment_comp sharpBatch266539 s55lrr
  have s55l := segment_comp s55ll s55lr
  have s55rl := segment_comp sharpBatch281539 sharpBatch286539
  have s55rrr := segment_comp sharpBatch296539 sharpBatch301539
  have s55rr := segment_comp sharpBatch291539 s55rrr
  have s55r := segment_comp s55rl s55rr
  have s55 := segment_comp s55l s55r
  exact s55

/-- Compose the psi-only checks on [306539, 356539) before bounding the power defect. -/
private theorem group306539 :
    Segment Valid (sharpEstimate 0)
      ⟨306539, 306454995417763145, 306457397240772409, 617179685752607, 617187194586000⟩
      ⟨356539, 356781923285159961, 356784746846589057, 661644851080582, 661653167150248⟩ := by
  have s65ll := segment_comp sharpBatch306539 sharpBatch311539
  have s65lrr := segment_comp sharpBatch321539 sharpBatch326539
  have s65lr := segment_comp sharpBatch316539 s65lrr
  have s65l := segment_comp s65ll s65lr
  have s65rl := segment_comp sharpBatch331539 sharpBatch336539
  have s65rrr := segment_comp sharpBatch346539 sharpBatch351539
  have s65rr := segment_comp sharpBatch341539 s65rrr
  have s65r := segment_comp s65rl s65rr
  have s65 := segment_comp s65l s65r
  exact s65

/-- Compose the psi-only checks on [356539, 411539) before bounding the power defect. -/
private theorem group356539 :
    Segment Valid (sharpEstimate 0)
      ⟨356539, 356781923285159961, 356784746846589057, 661644851080582, 661653167150248⟩
      ⟨411539, 411349557745615430, 411352730760635390, 725756425004208, 725765817214306⟩ := by
  have s75ll := segment_comp sharpBatch356539 sharpBatch361539
  have s75lrr := segment_comp sharpBatch371539 sharpBatch376539
  have s75lr := segment_comp sharpBatch366539 s75lrr
  have s75l := segment_comp s75ll s75lr
  have s75rlr := segment_comp sharpBatch386539 sharpBatch391539
  have s75rl := segment_comp sharpBatch381539 s75rlr
  have s75rrr := segment_comp sharpBatch401539 sharpBatch406539
  have s75rr := segment_comp sharpBatch396539 s75rrr
  have s75r := segment_comp s75rl s75rr
  have s75 := segment_comp s75l s75r
  exact s75

/-- Compose the psi-only checks on [411539, 476539) before bounding the power defect. -/
private theorem group411539 :
    Segment Valid (sharpEstimate 0)
      ⟨411539, 411349557745615430, 411352730760635390, 725756425004208, 725765817214306⟩
      ⟨476539, 476622914592591850, 476626382889250586, 777716877009608, 777726748583835⟩ := by
  have s86llr := segment_comp sharpBatch416539 sharpBatch421539
  have s86ll := segment_comp sharpBatch411539 s86llr
  have s86lrr := segment_comp sharpBatch431539 sharpBatch436539
  have s86lr := segment_comp sharpBatch426539 s86lrr
  have s86l := segment_comp s86ll s86lr
  have s86rlr := segment_comp sharpBatch446539 sharpBatch451539
  have s86rl := segment_comp sharpBatch441539 s86rlr
  have s86rrl := segment_comp sharpBatch456539 sharpBatch461539
  have s86rrr := segment_comp sharpBatch466539 sharpBatch471539
  have s86rr := segment_comp s86rrl s86rrr
  have s86r := segment_comp s86rl s86rr
  have s86 := segment_comp s86l s86r
  exact s86

/-- Compose the psi-only checks on [476539, 571539) before bounding the power defect. -/
private theorem group476539 :
    Segment Valid (sharpEstimate 0)
      ⟨476539, 476622914592591850, 476626382889250586, 777716877009608, 777726748583835⟩
      ⟨571539, 571416396792137200, 571420550315734517, 843133909163522, 843144774634924⟩ := by
  have s99lll := segment_comp sharpBatch476539 sharpBatch481539
  have s99llr := segment_comp sharpBatch486539 sharpBatch491539
  have s99ll := segment_comp s99lll s99llr
  have s99lrl := segment_comp sharpBatch496539 sharpBatch501539
  have s99lrrr := segment_comp sharpBatch511539 sharpBatch516539
  have s99lrr := segment_comp sharpBatch506539 s99lrrr
  have s99lr := segment_comp s99lrl s99lrr
  have s99l := segment_comp s99ll s99lr
  have s99rll := segment_comp sharpBatch521539 sharpBatch526539
  have s99rlrr := segment_comp sharpBatch536539 sharpBatch541539
  have s99rlr := segment_comp sharpBatch531539 s99rlrr
  have s99rl := segment_comp s99rll s99rlr
  have s99rrl := segment_comp sharpBatch546539 sharpBatch551539
  have s99rrrr := segment_comp sharpBatch561539 sharpBatch566539
  have s99rrr := segment_comp sharpBatch556539 s99rrrr
  have s99rr := segment_comp s99rrl s99rrr
  have s99r := segment_comp s99rl s99rr
  have s99 := segment_comp s99l s99r
  exact s99

/-- Compose the psi-only checks on [571539, 686539) before bounding the power defect. -/
private theorem group571539 :
    Segment Valid (sharpEstimate 0)
      ⟨571539, 571416396792137200, 571420550315734517, 843133909163522, 843144774634924⟩
      ⟨686539, 686412368585099605, 686417547019080632, 920996545007128, 921008049638333⟩ := by
  have s118lll := segment_comp sharpBatch571539 sharpBatch576539
  have s118llrr := segment_comp sharpBatch586539 sharpBatch591539
  have s118llr := segment_comp sharpBatch581539 s118llrr
  have s118ll := segment_comp s118lll s118llr
  have s118lrlr := segment_comp sharpBatch601539 sharpBatch606539
  have s118lrl := segment_comp sharpBatch596539 s118lrlr
  have s118lrrr := segment_comp sharpBatch616539 sharpBatch621539
  have s118lrr := segment_comp sharpBatch611539 s118lrrr
  have s118lr := segment_comp s118lrl s118lrr
  have s118l := segment_comp s118ll s118lr
  have s118rllr := segment_comp sharpBatch631539 sharpBatch636539
  have s118rll := segment_comp sharpBatch626539 s118rllr
  have s118rlrr := segment_comp sharpBatch646539 sharpBatch651539
  have s118rlr := segment_comp sharpBatch641539 s118rlrr
  have s118rl := segment_comp s118rll s118rlr
  have s118rrlr := segment_comp sharpBatch661539 sharpBatch666539
  have s118rrl := segment_comp sharpBatch656539 s118rrlr
  have s118rrrr := segment_comp sharpBatch676539 sharpBatch681539
  have s118rrr := segment_comp sharpBatch671539 s118rrrr
  have s118rr := segment_comp s118rrl s118rrr
  have s118r := segment_comp s118rl s118rr
  have s118 := segment_comp s118l s118r
  exact s118

/-- Compose the psi-only checks on [686539, 841539) before bounding the power defect. -/
private theorem group686539 :
    Segment Valid (sharpEstimate 0)
      ⟨686539, 686412368585099605, 686417547019080632, 920996545007128, 921008049638333⟩
      ⟨841539, 841613699477514666, 841619776629808475, 1012022610967268, 1012035023523210⟩ := by
  have s141lllr := segment_comp sharpBatch691539 sharpBatch696539
  have s141lll := segment_comp sharpBatch686539 s141lllr
  have s141llrl := segment_comp sharpBatch701539 sharpBatch706539
  have s141llrr := segment_comp sharpBatch711539 sharpBatch716539
  have s141llr := segment_comp s141llrl s141llrr
  have s141ll := segment_comp s141lll s141llr
  have s141lrll := segment_comp sharpBatch721539 sharpBatch726539
  have s141lrlr := segment_comp sharpBatch731539 sharpBatch736539
  have s141lrl := segment_comp s141lrll s141lrlr
  have s141lrrl := segment_comp sharpBatch741539 sharpBatch746539
  have s141lrrr := segment_comp sharpBatch751539 sharpBatch756539
  have s141lrr := segment_comp s141lrrl s141lrrr
  have s141lr := segment_comp s141lrl s141lrr
  have s141l := segment_comp s141ll s141lr
  have s141rlll := segment_comp sharpBatch761539 sharpBatch766539
  have s141rllr := segment_comp sharpBatch771539 sharpBatch776539
  have s141rll := segment_comp s141rlll s141rllr
  have s141rlrl := segment_comp sharpBatch781539 sharpBatch786539
  have s141rlrr := segment_comp sharpBatch791539 sharpBatch796539
  have s141rlr := segment_comp s141rlrl s141rlrr
  have s141rl := segment_comp s141rll s141rlr
  have s141rrll := segment_comp sharpBatch801539 sharpBatch806539
  have s141rrlr := segment_comp sharpBatch811539 sharpBatch816539
  have s141rrl := segment_comp s141rrll s141rrlr
  have s141rrrl := segment_comp sharpBatch821539 sharpBatch826539
  have s141rrrr := segment_comp sharpBatch831539 sharpBatch836539
  have s141rrr := segment_comp s141rrrl s141rrrr
  have s141rr := segment_comp s141rrl s141rrr
  have s141r := segment_comp s141rl s141rr
  have s141 := segment_comp s141l s141r
  exact s141

/-- Compose the psi-only checks on [841539, 1000000) before bounding the power defect. -/
private theorem group841539 :
    Segment Valid (sharpEstimate 0)
      ⟨841539, 841613699477514666, 841619776629808475, 1012022610967268, 1012035023523210⟩
      ⟨1000000, 999586518104918955, 999593238652839812, 1102422326452684, 1102435268224133⟩ := by
  have s172llll := segment_comp sharpBatch841539 sharpBatch846539
  have s172lllr := segment_comp sharpBatch851539 sharpBatch856539
  have s172lll := segment_comp s172llll s172lllr
  have s172llrl := segment_comp sharpBatch861539 sharpBatch866539
  have s172llrr := segment_comp sharpBatch871539 sharpBatch876539
  have s172llr := segment_comp s172llrl s172llrr
  have s172ll := segment_comp s172lll s172llr
  have s172lrll := segment_comp sharpBatch881539 sharpBatch886539
  have s172lrlr := segment_comp sharpBatch891539 sharpBatch896539
  have s172lrl := segment_comp s172lrll s172lrlr
  have s172lrrl := segment_comp sharpBatch901539 sharpBatch906539
  have s172lrrr := segment_comp sharpBatch911539 sharpBatch916539
  have s172lrr := segment_comp s172lrrl s172lrrr
  have s172lr := segment_comp s172lrl s172lrr
  have s172l := segment_comp s172ll s172lr
  have s172rlll := segment_comp sharpBatch921539 sharpBatch926539
  have s172rllr := segment_comp sharpBatch931539 sharpBatch936539
  have s172rll := segment_comp s172rlll s172rllr
  have s172rlrl := segment_comp sharpBatch941539 sharpBatch946539
  have s172rlrr := segment_comp sharpBatch951539 sharpBatch956539
  have s172rlr := segment_comp s172rlrl s172rlrr
  have s172rl := segment_comp s172rll s172rlr
  have s172rrll := segment_comp sharpBatch961539 sharpBatch966539
  have s172rrlr := segment_comp sharpBatch971539 sharpBatch976539
  have s172rrl := segment_comp s172rrll s172rrlr
  have s172rrrl := segment_comp sharpBatch981539 sharpBatch986539
  have s172rrrr := segment_comp sharpBatch991539 sharpBatch996539
  have s172rrr := segment_comp s172rrrl s172rrrr
  have s172rr := segment_comp s172rrl s172rrr
  have s172r := segment_comp s172rl s172rr
  have s172 := segment_comp s172l s172r
  exact s172

/-- Compose the high batches on [3500, 1000000). Bound the power defect once
per group of psi-only segments and retain both sharp estimates. -/
public theorem sharp_high :
    Segment Valid (sharpEstimate 1938)
      ⟨3500, 3483879109733892, 3483920680466223, 74422413522765, 74422413522895⟩
      ⟨1000000, 999586518104918955, 999593238652839812, 1102422326452684, 1102435268224133⟩ := by
  have g12 := sharp_defect sharpBatch41539 (by decide +kernel)
  have g13 := sharp_defect sharpBatch46539 (by decide +kernel)
  have g14 := sharp_defect sharpBatch51539 (by decide +kernel)
  have g15 := sharp_defect sharpBatch56539 (by decide +kernel)
  have g16 := sharp_defect sharpBatch61539 (by decide +kernel)
  have g17 := sharp_defect sharpBatch66539 (by decide +kernel)
  have g18 := sharp_defect sharpBatch71539 (by decide +kernel)
  have g21 := sharp_defect group86539 (by decide +kernel)
  have g23 := sharp_defect group96539 (by decide +kernel)
  have g25 := sharp_defect group106539 (by decide +kernel)
  have g28 := sharp_defect group121539 (by decide +kernel)
  have g31 := sharp_defect group136539 (by decide +kernel)
  have g35 := sharp_defect group156539 (by decide +kernel)
  have g39 := sharp_defect group176539 (by decide +kernel)
  have g44 := sharp_defect group201539 (by decide +kernel)
  have g49 := sharp_defect group226539 (by decide +kernel)
  have g55 := sharp_defect group256539 (by decide +kernel)
  have g65 := sharp_defect group306539 (by decide +kernel)
  have g75 := sharp_defect group356539 (by decide +kernel)
  have g86 := sharp_defect group411539 (by decide +kernel)
  have g99 := sharp_defect group476539 (by decide +kernel)
  have g118 := sharp_defect group571539 (by decide +kernel)
  have g141 := sharp_defect group686539 (by decide +kernel)
  have g172 := sharp_defect group841539 (by decide +kernel)
  have hjoinllll :=
    segment_comp (sharp_weaken (v := 1931) (by decide) (by decide) sharpBatch3500) sharpBatch6539
  have hjoinlllr := segment_comp sharpBatch11539 sharpBatch16539
  have hjoinlll := segment_comp hjoinllll hjoinlllr
  have hjoinllrl := segment_comp sharpBatch21539 sharpBatch26539
  have hjoinllrr := segment_comp sharpBatch31539 sharpBatch36539
  have hjoinllr := segment_comp hjoinllrl hjoinllrr
  have hjoinll := segment_comp hjoinlll hjoinllr
  have hjoinlrll := segment_comp g12 g13
  have hjoinlrlr := segment_comp g14 g15
  have hjoinlrl := segment_comp hjoinlrll hjoinlrlr
  have hjoinlrrl := segment_comp g16 g17
  have hjoinlrrrr := segment_comp sharpBatch76539 sharpBatch81539
  have hjoinlrrr := segment_comp g18 hjoinlrrrr
  have hjoinlrr := segment_comp hjoinlrrl hjoinlrrr
  have hjoinlr := segment_comp hjoinlrl hjoinlrr
  have hjoinl := segment_comp hjoinll hjoinlr
  have hjoinrlll := segment_comp g21 g23
  have hjoinrllr := segment_comp g25 g28
  have hjoinrll := segment_comp hjoinrlll hjoinrllr
  have hjoinrlrl := segment_comp g31 g35
  have hjoinrlrr := segment_comp g39 g44
  have hjoinrlr := segment_comp hjoinrlrl hjoinrlrr
  have hjoinrl := segment_comp hjoinrll hjoinrlr
  have hjoinrrll := segment_comp g49 g55
  have hjoinrrlr := segment_comp g65 g75
  have hjoinrrl := segment_comp hjoinrrll hjoinrrlr
  have hjoinrrrl := segment_comp g86 g99
  have hjoinrrrrr := segment_comp g141 g172
  have hjoinrrrr := segment_comp g118 hjoinrrrrr
  have hjoinrrr := segment_comp hjoinrrrl hjoinrrrr
  have hjoinrr := segment_comp hjoinrrl hjoinrrr
  have hjoinr := segment_comp hjoinrl hjoinrr
  have hjoin := segment_comp hjoinl hjoinr
  exact hjoin

/-- Weaken the three local theta bounds from 2657 to 3500 and compose the
resulting segments at their common threshold. -/
public theorem sharp_before_high :
    Segment Valid (sharpEstimate 1938)
      ⟨2657, 2624016843000490, 2624050214203841, 64765146252886, 64765146253001⟩
      ⟨3500, 3483879109733892, 3483920680466223, 74422413522765, 74422413522895⟩ := by
  have hjoinr :=
    segment_comp (sharp_weaken (v := 1868) (by decide) (by decide) sharpBatch3100)
      (sharp_weaken (v := 1900) (by decide) (by decide) sharpBatch3295)
  have hjoin :=
    segment_comp (sharp_weaken (v := 1789) (by decide) (by decide) sharpBatch2657) hjoinr
  exact hjoin

/-- For every real x from 2657 through one million, both sharp estimates hold.
Use the initial valid prefix and check the final point separately. -/
public theorem sharp_closed_of_2657 {x : ℝ} (hl : 2657 ≤ x) (hr : x ≤ 1000000) :
    sharpEstimate 1938 x := by
  have hs := (sharpBatch1423 middle_prefix.1).1
  have h := segment_comp sharp_before_high sharp_high
  obtain ⟨ht, hh⟩ := h hs
  rcases hr.lt_or_eq with hx | rfl
  · exact hh x hl hx
  · exact sharp_endpoint ht

/-- For real x in [1423, 1000000], the psi error is at most 179/250 times
the square root of x. Join the psi-only entrance to the closed joint estimate. -/
public theorem psi_716_million {x : ℝ} (hl : 1423 ≤ x) (hr : x ≤ 1000000) :
    |Chebyshev.psi x - x| ≤ (179 / 250 : ℝ) * Real.sqrt x := by
  rcases lt_or_ge x 2657 with h | h
  · exact ((sharpBatch1423 middle_prefix.1).2 x hl h).1
  · exact (sharp_closed_of_2657 h hr).1

/-- For real x in [2657, 1000000], the theta error is at most 969/500 times
the square root of x. Specialize the joint bound and reduce its coefficient. -/
public theorem theta_1938_million {x : ℝ} (hl : 2657 ≤ x) (hr : x ≤ 1000000) :
    |Chebyshev.theta x - x| ≤ (969 / 500 : ℝ) * Real.sqrt x := by
  have h := (sharp_closed_of_2657 hl hr).2 (by decide)
  rw [show ((1938 : ℕ) : ℝ) / 1000 = 969 / 500 by norm_num only] at h
  exact h

end PseudoPrime.AnalyticNumberTheory.JointChebyshev
