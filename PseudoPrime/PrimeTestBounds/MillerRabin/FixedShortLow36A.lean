/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortLow36Prefix
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortLowRow36
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortPowers
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortMask

/-! # Direct score updates for row 36 at multiplier 3 -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

private theorem gains :
    directGain lowRow36 1575 1596 = 18946555640221373712950314688765289840578639 ∧
    directGain lowRow36 1596 1612 = 37378051202156707968206120526290391908192750 ∧
    directGain lowRow36 1612 1644 = 46165162957989616715976748082473034576147854 ∧
    directGain lowRow36 1644 1685 = 36041264384850388822452592467325773328212560 ∧
    directGain lowRow36 1685 1717 = 35288144993105231382466074554745187135928320 ∧
    directGain lowRow36 1717 1748 = 43250484316491026562772491274677530857348880 ∧
    directGain lowRow36 1748 1787 = 42287033155829905344454642043499714898817360 ∧
    directGain lowRow36 1787 1826 = 33170814936706129810846609469176703010801064 ∧
    directGain lowRow36 1826 1857 = 16275433413306782247395686744297279692751360 ∧
    directGain lowRow36 1857 1872 = 24037749099194464042223518144451724119578502 ∧
    directGain lowRow36 1872 1894 = 31813670931653212191296571111494500098756910 ∧
    directGain lowRow36 1894 1924 = 23495567215364933241325402925057834228794758 ∧
    directGain lowRow36 1924 1946 = 15447437489031847950172640314593442639248966 ∧
    directGain lowRow36 1946 1961 = 15294520090193730256392303428567068954967980 ∧
    directGain lowRow36 1961 1976 = 7551182701559940869507639779854789960179822 ∧
    directGain lowRow36 1976 1983 = 7526412689060113231894642231436595993297900 := by
  rw [direct_gain_slice _ (by decide : 1000 ≤ 1575) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 1596) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 1612) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 1644) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 1685) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 1717) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 1748) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 1787) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 1826) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 1857) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 1872) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 1894) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 1924) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 1946) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 1961) _]
  rw [direct_gain_slice _ (by decide : 1000 ≤ 1976) _]
  decide +kernel

/-- Score at cutoff 1596 after accounting for bases above 1575. -/
theorem low_36_score_1596 :
    directScore lowRow36 3 1596 = 16193875286256169818154945315991430079026746409 := by
  exact direct_score_update (by decide)
    low_36_score_1575 gains.1 (by decide)

/-- Score at cutoff 1612 after accounting for bases above 1596. -/
theorem low_36_score_1612 :
    directScore lowRow36 3 1612 = 16343387491064796650027769798096591646659517409 := by
  exact direct_score_update (by decide)
    low_36_score_1596 gains.2.1 (by decide)

/-- Score at cutoff 1644 after accounting for bases above 1612. -/
theorem low_36_score_1644 :
    directScore lowRow36 3 1644 = 16528048142896755116891676790426483784964108825 := by
  exact direct_score_update (by decide)
    low_36_score_1612 gains.2.2.1 (by decide)

/-- Score at cutoff 1685 after accounting for bases above 1644. -/
theorem low_36_score_1685 :
    directScore lowRow36 3 1685 = 16672213200436156672181487160295786878276959065 := by
  exact direct_score_update (by decide)
    low_36_score_1644 gains.2.2.2.1 (by decide)

/-- Score at cutoff 1717 after accounting for bases above 1685. -/
theorem low_36_score_1717 :
    directScore lowRow36 3 1717 = 16813365780408577597711351458514767626820672345 := by
  exact direct_score_update (by decide)
    low_36_score_1685 gains.2.2.2.2.1 (by decide)

/-- Score at cutoff 1748 after accounting for bases above 1717. -/
theorem low_36_score_1748 :
    directScore lowRow36 3 1748 = 16986367717674541703962441423613477750250067865 := by
  exact direct_score_update (by decide)
    low_36_score_1717 gains.2.2.2.2.2.1 (by decide)

/-- Score at cutoff 1787 after accounting for bases above 1748. -/
theorem low_36_score_1787 :
    directScore lowRow36 3 1787 = 17155515850297861325340259991787476609845337305 := by
  exact direct_score_update (by decide)
    low_36_score_1748 gains.2.2.2.2.2.2.1 (by decide)

/-- Score at cutoff 1826 after accounting for bases above 1787. -/
theorem low_36_score_1826 :
    directScore lowRow36 3 1826 = 17288199110044685844583646429664183421888541561 := by
  exact direct_score_update (by decide)
    low_36_score_1787 gains.2.2.2.2.2.2.2.1 (by decide)

/-- Score at cutoff 1857 after accounting for bases above 1826. -/
theorem low_36_score_1857 :
    directScore lowRow36 3 1857 = 17353300843697912973573229176641372540659547001 := by
  exact direct_score_update (by decide)
    low_36_score_1826 gains.2.2.2.2.2.2.2.2.1 (by decide)

/-- Score at cutoff 1872 after accounting for bases above 1857. -/
theorem low_36_score_1872 :
    directScore lowRow36 3 1872 = 17449451840094690829742123249219179437137861009 := by
  exact direct_score_update (by decide)
    low_36_score_1857 gains.2.2.2.2.2.2.2.2.2.1 (by decide)

/-- Score at cutoff 1894 after accounting for bases above 1872. -/
theorem low_36_score_1894 :
    directScore lowRow36 3 1894 = 17576706523821303678507309533665157437532888649 := by
  exact direct_score_update (by decide)
    low_36_score_1872 gains.2.2.2.2.2.2.2.2.2.2.1 (by decide)

/-- Score at cutoff 1924 after accounting for bases above 1894. -/
theorem low_36_score_1924 :
    directScore lowRow36 3 1924 = 17670688792682763411472611145365388774448067681 := by
  exact direct_score_update (by decide)
    low_36_score_1894 gains.2.2.2.2.2.2.2.2.2.2.2.1 (by decide)

/-- Score at cutoff 1946 after accounting for bases above 1924. -/
theorem low_36_score_1946 :
    directScore lowRow36 3 1946 = 17732478542638890803273301706623762545005063545 := by
  exact direct_score_update (by decide)
    low_36_score_1924 gains.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide)

/-- Score at cutoff 1961 after accounting for bases above 1946. -/
theorem low_36_score_1961 :
    directScore lowRow36 3 1961 = 17793656622999665724298870920338030820824935465 := by
  exact direct_score_update (by decide)
    low_36_score_1946 gains.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide)

/-- Score at cutoff 1976 after accounting for bases above 1961. -/
theorem low_36_score_1976 :
    directScore lowRow36 3 1976 = 17823861353805905487776901479457449980665654753 := by
  exact direct_score_update (by decide)
    low_36_score_1961 gains.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide)

/-- Score at cutoff 1983 after accounting for bases above 1976. -/
theorem low_36_score_1983 :
    directScore lowRow36 3 1983 = 17853967004562145940704480048383196364638846353 := by
  exact direct_score_update (by decide)
    low_36_score_1976 gains.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 (by decide)

end PseudoPrime.PrimeTestBounds.MillerRabin
