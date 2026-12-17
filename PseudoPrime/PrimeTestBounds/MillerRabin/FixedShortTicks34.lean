/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortBoundary
import all PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal.WeightedTheta

/-! # Corrected psi boundaries 529 through 544 -/

public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

-- Keep the sixteen consecutive sieve updates and their boundary proofs together.
set_option linter.longDeclaration.maxLines 232 in
/-- Starting with a lower tick at 4240331, the weighted sieve and higher powers
give a lower tick at 4451742 and the corrected bounds at cutoffs 529 through 544.
Each signed root comparison covers the entire interval up to the next integer. -/
theorem fixedShort_ticks_34 (h : PsiTick 4240331 4240134373074206076) :
    PsiTick 4451742 4451733977272645091 ∧
      CorrectedBoundary 4251525 3 ∧
      CorrectedBoundary 4263332 (-12) ∧
      CorrectedBoundary 4275580 (-10) ∧
      CorrectedBoundary 4288219 146 ∧
      CorrectedBoundary 4300901 259 ∧
      CorrectedBoundary 4313688 171 ∧
      CorrectedBoundary 4326978 287 ∧
      CorrectedBoundary 4340315 224 ∧
      CorrectedBoundary 4354045 335 ∧
      CorrectedBoundary 4367769 501 ∧
      CorrectedBoundary 4381335 392 ∧
      CorrectedBoundary 4395285 457 ∧
      CorrectedBoundary 4409218 575 ∧
      CorrectedBoundary 4422984 339 ∧
      CorrectedBoundary 4437289 271 ∧ CorrectedBoundary 4451742 4 := by
  have h :=
    h.step 4244428 4244392086187845639 4257713113639563 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 4248524 4248299053802859902 3906967615014263 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 4251525 4251519425829771847 3220372026911945 0 (.zero (by decide)) (by decide +kernel)
  have h529 : CorrectedBoundary 4251525 3 :=
    h.boundary 2061922646463731 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 4255622 4255747348364341364 4227922534569517 0 (.zero (by decide)) (by decide +kernel)
  have d := AnalyticNumberTheory.JointChebyshev.PowerTick.zero (le_refl 4255622)
  have d := d.addTrial 2063 2 (by decide +kernel)
  have h :=
    h.step 4259718 4259784739766823797 4029759486099625 7631916382808 (d.extend (by decide))
      (by decide +kernel)
  have h :=
    h.step 4263332 4263356781326778087 3572041559954290 0 (.zero (by decide)) (by decide +kernel)
  have h530 : CorrectedBoundary 4263332 (-12) :=
    h.boundary 2064784008074453 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 4267428 4267356478006697229 3999696679919142 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 4271524 4271478571366868340 4122093360171111 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 4275580 4275600919952297743 4122348585429403 0 (.zero (by decide)) (by decide +kernel)
  have h531 : CorrectedBoundary 4275580 (-10) :=
    h.boundary 2067747808607230 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 4279676 4279463958037892690 3863038085594947 0 (.zero (by decide)) (by decide +kernel)
  have d := AnalyticNumberTheory.JointChebyshev.PowerTick.zero (le_refl 4279676)
  have d := d.addTrial 2069 2 (by decide +kernel)
  have h :=
    h.step 4283772 4283563912988136193 4092320129922401 7634820321102 (d.extend (by decide))
      (by decide +kernel)
  have h :=
    h.step 4287868 4287519058548107316 3955145559971123 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 4288219 4287916113301988773 397054753881457 0 (.zero (by decide)) (by decide +kernel)
  have h532 : CorrectedBoundary 4288219 146 :=
    h.boundary 2070801535637831 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 4292316 4291779897663975196 3863784361986423 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 4296412 4295750822918764704 3970925254789508 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 4300508 4300042752357316149 4291929438551445 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 4300901 4300363512261526019 320759904209870 0 (.zero (by decide)) (by decide +kernel)
  have h533 : CorrectedBoundary 4300901 259 :=
    h.boundary 2073861374344968 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 4304998 4304625181070333197 4261668808807178 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 4309094 4308657985096739183 4032804026405986 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 4313190 4312752145885743531 4094160789004348 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 4313688 4313332680823514540 580534937771009 0 (.zero (by decide)) (by decide +kernel)
  have h534 : CorrectedBoundary 4313688 171 :=
    h.boundary 2076941982819934 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 4317784 4317304906436766560 3972225613252020 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 4321880 4321399596226408736 4094689789642176 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 4325976 4325295916255620814 3896320029212078 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 4326978 4326380814732854459 1084898477233645 0 (.zero (by decide)) (by decide +kernel)
  have h535 : CorrectedBoundary 4326978 287 :=
    h.boundary 2080138937667385 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have d := AnalyticNumberTheory.JointChebyshev.PowerTick.zero (le_refl 4326978)
  have d := d.addTrial 2081 2 (by decide +kernel)
  have d := d.addTrial 163 3 (by decide +kernel)
  have h :=
    h.step 4331074 4330504093226622951 4110544143286033 12734350482459 (d.extend (by decide))
      (by decide +kernel)
  have h :=
    h.step 4335170 4334492637574742366 3988544348119415 0 (.zero (by decide)) (by decide +kernel)
  have d := AnalyticNumberTheory.JointChebyshev.PowerTick.zero (le_refl 4335170)
  have d := d.addTrial 2083 2 (by decide +kernel)
  have h :=
    h.step 4339266 4338718314346261776 4218035208720891 7641562798519 (d.extend (by decide))
      (by decide +kernel)
  have h :=
    h.step 4340315 4339849280875315253 1130966529053477 0 (.zero (by decide)) (by decide +kernel)
  have h536 : CorrectedBoundary 4340315 224 :=
    h.boundary 2083342266647513 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 4344412 4343853669853533752 4004388978218499 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 4348508 4347797168588705637 3943498735171885 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 4352604 4351771477513609444 3974308924903807 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 4354045 4353345981862570187 1574504348960743 0 (.zero (by decide)) (by decide +kernel)
  have h537 : CorrectedBoundary 4354045 335 :=
    h.boundary 2086634850662664 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have d := AnalyticNumberTheory.JointChebyshev.PowerTick.zero (le_refl 4354045)
  have d := d.addTrial 2087 2 (by decide +kernel)
  have h :=
    h.step 4358142 4357236543384547742 3882918041339986 7643480637569 (d.extend (by decide))
      (by decide +kernel)
  have h :=
    h.step 4362238 4361272581727589461 4036038343041719 0 (.zero (by decide)) (by decide +kernel)
  have d := AnalyticNumberTheory.JointChebyshev.PowerTick.zero (le_refl 4362238)
  have d := d.addTrial 2089 2 (by decide +kernel)
  have h :=
    h.step 4366334 4365316507343407018 4036281177690974 7644438126583 (d.extend (by decide))
      (by decide +kernel)
  have h :=
    h.step 4367769 4366723148851506727 1406641508099709 0 (.zero (by decide)) (by decide +kernel)
  have h538 : CorrectedBoundary 4367769 501 :=
    h.boundary 2089920811896948 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 4371866 4370836215700906259 4113066849399532 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 4375962 4375240061613632803 4403845912726544 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 4380058 4379231303501607107 3991241887974304 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 4381335 4380515890484718642 1284586983111535 0 (.zero (by decide)) (by decide +kernel)
  have h539 : CorrectedBoundary 4381335 392 :=
    h.boundary 2093163873183368 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 4385432 4384798020563241043 4282130078522401 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 4389528 4388698057998602873 3900037435361830 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 4393624 4392812462436573386 4114404437970513 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 4395285 4394326751657767268 1514289221193882 0 (.zero (by decide)) (by decide +kernel)
  have h540 : CorrectedBoundary 4395285 457 :=
    h.boundary 2096493501063144 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 4399382 4398319136232258298 3992384574491030 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 4403478 4402480039472402571 4160903240144273 0 (.zero (by decide)) (by decide +kernel)
  have d := AnalyticNumberTheory.JointChebyshev.PowerTick.zero (le_refl 4403478)
  have d := d.addTrial 2099 2 (by decide +kernel)
  have h :=
    h.step 4407574 4406495858909860543 4008170226191436 7649211266536 (d.extend (by decide))
      (by decide +kernel)
  have h :=
    h.step 4409218 4408010461831623788 1514602921763245 0 (.zero (by decide)) (by decide +kernel)
  have h541 : CorrectedBoundary 4409218 575 :=
    h.boundary 2099813801269055 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 4413314 4412294370543466794 4283908711843006 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 4417410 4416471432197715612 4177061654248818 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 4421506 4420618142969528511 4146710771812899 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 4422984 4422270774332844660 1652631363316149 0 (.zero (by decide)) (by decide +kernel)
  have h542 : CorrectedBoundary 4422984 339 :=
    h.boundary 2103089156455332 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 4427080 4426509645132662535 4238870799817875 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 4431176 4430748770347345929 4239125214683394 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 4435272 4434712669608295677 3963899260949748 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 4437289 4436717665967063748 2004996358768071 0 (.zero (by decide)) (by decide +kernel)
  have h543 : CorrectedBoundary 4437289 271 :=
    h.boundary 2106487360512756 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 4441386 4441110485792040805 4392819824977057 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 4445482 4445335193134086906 4224707342046101 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 4449578 4449498928680916956 4163735546830050 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 4451742 4451733977272645091 2235048591728135 0 (.zero (by decide)) (by decide +kernel)
  have h544 : CorrectedBoundary 4451742 4 :=
    h.boundary 2109915164171299 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  exact
    ⟨h, h529, h530, h531, h532, h533, h534, h535, h536, h537, h538, h539, h540, h541, h542, h543,
      h544⟩

end PseudoPrime.PrimeTestBounds.MillerRabin
