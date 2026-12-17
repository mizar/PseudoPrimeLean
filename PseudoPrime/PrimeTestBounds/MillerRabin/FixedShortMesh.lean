/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortSummary
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortWeights00
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortWeights01
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortWeights02
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortWeights03
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortWeights04
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortWeights05
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortWeights06
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortWeights07
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortWeights08
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortWeights09
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortWeights10
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortWeights11
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortWeights12
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortWeights13
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortWeights14
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortWeights15
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortWeights16
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortWeights17
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortWeights18
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortWeights19
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortWeights20
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortWeights21
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortWeights22
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortWeights23
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortPowers
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortMask
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortEnumeration
import all PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal.JointPackedMask
import all PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal.ThetaPackedBasis4096

/-! # Certified endpoint weights for the direct prime-power sum -/

public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Global direct data in the original enumeration, before batch substitution. -/
def directSummary : ℤ × ℤ × ℤ :=
  directPairs fun p e ↦ (directRecord p e).summary 0

/-- Combine the two adjacent subintervals of the 8192 odd slots at 0. -/
private def oddBatch13At0 : ℤ × ℤ × ℤ :=
  shiftSummary 22133 (25442947217389593838247, meshWeights00, 2013137852) +
    shiftSummary 29205 (14300672928446830713637, meshWeights01, 1290761171)

private theorem odd_batch_13_at_0 : slotSummary 13 0 0 = oddBatch13At0 := by
  exact (slot_summary_add 12 0 0).trans
    (congrArg₂ (· + ·) mesh_weights_00 mesh_weights_01)

/-- Combine the two adjacent subintervals of the 8192 odd slots at 8192. -/
private def oddBatch13At2 : ℤ × ℤ × ℤ :=
  shiftSummary 31243 (11156494071377349505051, meshWeights02, 1071043083) +
    shiftSummary 32478 (9606818412594792920770, meshWeights03, 929870884)

private theorem odd_batch_13_at_2 : slotSummary 13 8192 0 = oddBatch13At2 := by
  exact (slot_summary_add 12 8192 0).trans
    (congrArg₂ (· + ·) mesh_weights_02 mesh_weights_03)

/-- Combine the two adjacent subintervals of the 16384 odd slots at 0. -/
private def oddBatch14At0 : ℤ × ℤ × ℤ :=
  oddBatch13At0 +
    oddBatch13At2

private theorem odd_batch_14_at_0 : slotSummary 14 0 0 = oddBatch14At0 := by
  exact (slot_summary_add 13 0 0).trans
    (congrArg₂ (· + ·) odd_batch_13_at_0 odd_batch_13_at_2)

/-- Combine the two adjacent subintervals of the 8192 odd slots at 16384. -/
private def oddBatch13At4 : ℤ × ℤ × ℤ :=
  shiftSummary 33367 (8372558639127457921103, meshWeights04, 857365418) +
    shiftSummary 34062 (7630121167952400826214, meshWeights05, 781338447)

private theorem odd_batch_13_at_4 : slotSummary 13 16384 0 = oddBatch13At4 := by
  exact (slot_summary_add 12 16384 0).trans
    (congrArg₂ (· + ·) mesh_weights_04 mesh_weights_05)

/-- Combine the two adjacent subintervals of the 8192 odd slots at 24576. -/
private def oddBatch13At6 : ℤ × ℤ × ℤ :=
  shiftSummary 34633 (7077846161163261664337, meshWeights06, 724784479) +
    shiftSummary 35118 (6437293288659742303924, meshWeights07, 664277709)

private theorem odd_batch_13_at_6 : slotSummary 13 24576 0 = oddBatch13At6 := by
  exact (slot_summary_add 12 24576 0).trans
    (congrArg₂ (· + ·) mesh_weights_06 mesh_weights_07)

/-- Combine the two adjacent subintervals of the 16384 odd slots at 16384. -/
private def oddBatch14At4 : ℤ × ℤ × ℤ :=
  oddBatch13At4 +
    oddBatch13At6

private theorem odd_batch_14_at_4 : slotSummary 14 16384 0 = oddBatch14At4 := by
  exact (slot_summary_add 13 16384 0).trans
    (congrArg₂ (· + ·) odd_batch_13_at_4 odd_batch_13_at_6)

/-- Combine the two adjacent subintervals of the 32768 odd slots at 0. -/
private def oddBatch15At0 : ℤ × ℤ × ℤ :=
  oddBatch14At0 +
    oddBatch14At4

private theorem odd_batch_15_at_0 : slotSummary 15 0 0 = oddBatch15At0 := by
  exact (slot_summary_add 14 0 0).trans
    (congrArg₂ (· + ·) odd_batch_14_at_0 odd_batch_14_at_4)

/-- Combine the two adjacent subintervals of the 8192 odd slots at 32768. -/
private def oddBatch13At8 : ℤ × ℤ × ℤ :=
  shiftSummary 35537 (6169289958922742657242, meshWeights08, 671230713) +
    shiftSummary 35909 (5896176742453073224348, meshWeights09, 641515490)

private theorem odd_batch_13_at_8 : slotSummary 13 32768 0 = oddBatch13At8 := by
  exact (slot_summary_add 12 32768 0).trans
    (congrArg₂ (· + ·) mesh_weights_08 mesh_weights_09)

/-- Combine the two adjacent subintervals of the 8192 odd slots at 40960. -/
private def oddBatch13At10 : ℤ × ℤ × ℤ :=
  shiftSummary 36242 (5452478863040960985275, meshWeights10, 593240322) +
    shiftSummary 36543 (5374398729650660649709, meshWeights11, 584745086)

private theorem odd_batch_13_at_10 : slotSummary 13 40960 0 = oddBatch13At10 := by
  exact (slot_summary_add 12 40960 0).trans
    (congrArg₂ (· + ·) mesh_weights_10 mesh_weights_11)

/-- Combine the two adjacent subintervals of the 16384 odd slots at 32768. -/
private def oddBatch14At8 : ℤ × ℤ × ℤ :=
  oddBatch13At8 +
    oddBatch13At10

private theorem odd_batch_14_at_8 : slotSummary 14 32768 0 = oddBatch14At8 := by
  exact (slot_summary_add 13 32768 0).trans
    (congrArg₂ (· + ·) odd_batch_13_at_8 odd_batch_13_at_10)

/-- Combine the two adjacent subintervals of the 8192 odd slots at 49152. -/
private def oddBatch13At12 : ℤ × ℤ × ℤ :=
  shiftSummary 36819 (5042439918770327933354, meshWeights12, 548627346) +
    shiftSummary 37072 (4837291118556744194994, meshWeights13, 526306776)

private theorem odd_batch_13_at_12 : slotSummary 13 49152 0 = oddBatch13At12 := by
  exact (slot_summary_add 12 49152 0).trans
    (congrArg₂ (· + ·) mesh_weights_12 mesh_weights_13)

/-- Combine the two adjacent subintervals of the 8192 odd slots at 57344. -/
private def oddBatch13At14 : ℤ × ℤ × ℤ :=
  shiftSummary 37307 (4804965618647071731101, meshWeights14, 522789729) +
    shiftSummary 37526 (4556571496067582036237, meshWeights15, 499174657)

private theorem odd_batch_13_at_14 : slotSummary 13 57344 0 = oddBatch13At14 := by
  exact (slot_summary_add 12 57344 0).trans
    (congrArg₂ (· + ·) mesh_weights_14 mesh_weights_15)

/-- Combine the two adjacent subintervals of the 16384 odd slots at 49152. -/
private def oddBatch14At12 : ℤ × ℤ × ℤ :=
  oddBatch13At12 +
    oddBatch13At14

private theorem odd_batch_14_at_12 : slotSummary 14 49152 0 = oddBatch14At12 := by
  exact (slot_summary_add 13 49152 0).trans
    (congrArg₂ (· + ·) odd_batch_13_at_12 odd_batch_13_at_14)

/-- Combine the two adjacent subintervals of the 32768 odd slots at 32768. -/
private def oddBatch15At8 : ℤ × ℤ × ℤ :=
  oddBatch14At8 +
    oddBatch14At12

private theorem odd_batch_15_at_8 : slotSummary 15 32768 0 = oddBatch15At8 := by
  exact (slot_summary_add 14 32768 0).trans
    (congrArg₂ (· + ·) odd_batch_14_at_8 odd_batch_14_at_12)

/-- Combine the two adjacent subintervals of the 65536 odd slots at 0. -/
private def oddBatch16At0 : ℤ × ℤ × ℤ :=
  oddBatch15At0 +
    oddBatch15At8

private theorem odd_batch_16_at_0 : slotSummary 16 0 0 = oddBatch16At0 := by
  exact (slot_summary_add 15 0 0).trans
    (congrArg₂ (· + ·) odd_batch_15_at_0 odd_batch_15_at_8)

/-- Combine the two adjacent subintervals of the 8192 odd slots at 65536. -/
private def oddBatch13At16 : ℤ × ℤ × ℤ :=
  shiftSummary 37732 (4466379971720826548992, meshWeights16, 514536206) +
    shiftSummary 37924 (4247016981768398180543, meshWeights17, 489265165)

private theorem odd_batch_13_at_16 : slotSummary 13 65536 0 = oddBatch13At16 := by
  exact (slot_summary_add 12 65536 0).trans
    (congrArg₂ (· + ·) mesh_weights_16 mesh_weights_17)

/-- Combine the two adjacent subintervals of the 8192 odd slots at 73728. -/
private def oddBatch13At18 : ℤ × ℤ × ℤ :=
  shiftSummary 38105 (4255125547644605424708, meshWeights18, 490199338) +
    shiftSummary 38277 (4072560507181091955485, meshWeights19, 469167460)

private theorem odd_batch_13_at_18 : slotSummary 13 73728 0 = oddBatch13At18 := by
  exact (slot_summary_add 12 73728 0).trans
    (congrArg₂ (· + ·) mesh_weights_18 mesh_weights_19)

/-- Combine the two adjacent subintervals of the 16384 odd slots at 65536. -/
private def oddBatch14At16 : ℤ × ℤ × ℤ :=
  oddBatch13At16 +
    oddBatch13At18

private theorem odd_batch_14_at_16 : slotSummary 14 65536 0 = oddBatch14At16 := by
  exact (slot_summary_add 13 65536 0).trans
    (congrArg₂ (· + ·) odd_batch_13_at_16 odd_batch_13_at_18)

/-- Combine the two adjacent subintervals of the 8192 odd slots at 81920. -/
private def oddBatch13At20 : ℤ × ℤ × ℤ :=
  shiftSummary 38441 (3923713693182262458487, meshWeights20, 452020029) +
    shiftSummary 38596 (3283852624848287714300, meshWeights21, 378306727)

private theorem odd_batch_13_at_20 : slotSummary 13 81920 0 = oddBatch13At20 := by
  exact (slot_summary_add 12 81920 0).trans
    (congrArg₂ (· + ·) mesh_weights_20 mesh_weights_21)

private theorem empty_slots_22 : slotSummary 13 90112 0 = 0 := by
  decide +kernel

/-- Combine the two adjacent subintervals of the 16384 odd slots at 81920. -/
private def oddBatch14At20 : ℤ × ℤ × ℤ :=
  oddBatch13At20 +
    0

private theorem odd_batch_14_at_20 : slotSummary 14 81920 0 = oddBatch14At20 := by
  exact (slot_summary_add 13 81920 0).trans
    (congrArg₂ (· + ·) odd_batch_13_at_20 empty_slots_22)

/-- Combine the two adjacent subintervals of the 32768 odd slots at 65536. -/
private def oddBatch15At16 : ℤ × ℤ × ℤ :=
  oddBatch14At16 +
    oddBatch14At20

private theorem odd_batch_15_at_16 : slotSummary 15 65536 0 = oddBatch15At16 := by
  exact (slot_summary_add 14 65536 0).trans
    (congrArg₂ (· + ·) odd_batch_14_at_16 odd_batch_14_at_20)

private theorem empty_slots_24 : slotSummary 15 98304 0 = 0 := by
  decide +kernel

/-- Combine the two adjacent subintervals of the 65536 odd slots at 65536. -/
private def oddBatch16At16 : ℤ × ℤ × ℤ :=
  oddBatch15At16 +
    0

private theorem odd_batch_16_at_16 : slotSummary 16 65536 0 = oddBatch16At16 := by
  exact (slot_summary_add 15 65536 0).trans
    (congrArg₂ (· + ·) odd_batch_15_at_16 empty_slots_24)

/-- Combine the two adjacent subintervals of the 131072 odd slots at 0. -/
private def oddBatch17At0 : ℤ × ℤ × ℤ :=
  oddBatch16At0 +
    oddBatch16At16

private theorem odd_batch_17_at_0 : slotSummary 17 0 0 = oddBatch17At0 := by
  exact (slot_summary_add 16 0 0).trans
    (congrArg₂ (· + ·) odd_batch_16_at_0 odd_batch_16_at_16)

/-- The full direct prefix, including the small primes and all proper powers.
Projection two of the inner pair is the total allowance in logarithm ticks. -/
def meshData : ℤ × ℤ × ℤ :=
  (11314831560667501948426, meshWeights22, 584725689) +
    oddBatch17At0 +
    (1382474659676224372701, meshWeights23, 96485306)

/-- Every live odd prime, small prime and proper power contributes exactly
once. The 24 batch certificates replace all logarithms and square roots. -/
theorem direct_summary_eq : directSummary = meshData := by
  have ho := odd_batch_17_at_0
  rw [slotSummary, Nat.shiftRight_zero] at ho
  rw [directSummary, directPairs, directPrimeSum, mesh_weights_22, ho, mesh_weights_23]
  rfl

/-- The total mass fits within one digit. The third component gives the
rounding allowance common to all rows and both comparison multipliers. -/
theorem mesh_totals :
    meshData.1 = 169104319879509791709185 ∧ meshData.2.2 = 16394915082 := by
  decide +kernel

end PseudoPrime.PrimeTestBounds.MillerRabin
