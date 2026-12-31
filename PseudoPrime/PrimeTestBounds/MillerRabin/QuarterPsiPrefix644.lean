/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import Mathlib.NumberTheory.Chebyshev
import PseudoPrime.AnalyticNumberTheory.JointChebyshev.HighJoin3500To41539
import PseudoPrime.AnalyticNumberTheory.JointChebyshev.HighJoin41539To81539
import PseudoPrime.AnalyticNumberTheory.JointChebyshev.HighBatch81539
import PseudoPrime.AnalyticNumberTheory.JointChebyshev.HighBatch86539
import PseudoPrime.AnalyticNumberTheory.JointChebyshev.HighBatch91539
import PseudoPrime.AnalyticNumberTheory.JointChebyshev.Band3500
import all PseudoPrime.AnalyticNumberTheory.JointChebyshev.SignedWalkChunks

/-! # Shared signed Chebyshev bounds through logarithm 644 -/

public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The certified state at the beginning of the local signed walk.
Its Mangoldt sums include all indices strictly below 96539. -/
private def signedStart644 : AnalyticNumberTheory.JointChebyshev.Edge :=
  ⟨96539, 96648815437795990, 96649678592660318, 354688711387439, 354692955040586⟩

/-- The four lower bounds in fixed-point ticks. When a unit interval
meets two radius rows, its required bound is the larger of the two. -/
private def signedTicks644 (n : ℕ) : ℤ :=
  if n < 99856 then -1000000000000000
  else
    if n < 102400 then -36080000000000
    else
      if n ≤ 103524 then -20780000000000
      else if n < 103556 then -32670000000000 else -21580000000000

/-- Extend the shared walk with a uniform signed deficit for section 132. -/
private def signedTicks656 (n : ℕ) : ℤ :=
  if n ≤ 103684 then signedTicks644 n else -70400000000000

/-- Stored cursor after the first 1 chunks of the signed walk. -/
private def signed644Cursor1 : AnalyticNumberTheory.JointChebyshev.Edge :=
  ⟨96795, 96895618042069675, 96896481674294756, 360428500299017, 360433009057783⟩

/-- Stored cursor after the first 2 chunks of the signed walk. -/
private def signed644Cursor2 : AnalyticNumberTheory.JointChebyshev.Edge :=
  ⟨97051, 97159696037087201, 97160560225779230, 360428500299017, 360433009057783⟩

/-- Stored cursor after the first 3 chunks of the signed walk. -/
private def signed644Cursor3 : AnalyticNumberTheory.JointChebyshev.Edge :=
  ⟨97307, 97377898964622323, 97378764041863017, 360428500299017, 360433009057783⟩

/-- Stored cursor after the first 4 chunks of the signed walk. -/
private def signed644Cursor4 : AnalyticNumberTheory.JointChebyshev.Edge :=
  ⟨97563, 97630614946310994, 97631481720958423, 360428500299017, 360433009057783⟩

/-- Stored cursor after the first 5 chunks of the signed walk. -/
private def signed644Cursor5 : AnalyticNumberTheory.JointChebyshev.Edge :=
  ⟨97819, 97837424403471931, 97838293144540111, 360428500299017, 360433009057783⟩

/-- Stored cursor after the first 6 chunks of the signed walk. -/
private def signed644Cursor6 : AnalyticNumberTheory.JointChebyshev.Edge :=
  ⟨98075, 98118979082100018, 98119851470379936, 366174703478599, 366179217373799⟩

/-- Stored cursor after the first 7 chunks of the signed walk. -/
private def signed644Cursor7 : AnalyticNumberTheory.JointChebyshev.Edge :=
  ⟨98331, 98337384441974897, 98338259892595527, 366174703478599, 366179217373799⟩

/-- Stored cursor after the first 8 chunks of the signed walk. -/
private def signed644Cursor8 : AnalyticNumberTheory.JointChebyshev.Edge :=
  ⟨98587, 98601824959791850, 98602700444829557, 366174703478599, 366179217373799⟩

/-- Stored cursor after the first 9 chunks of the signed walk. -/
private def signed644Cursor9 : AnalyticNumberTheory.JointChebyshev.Edge :=
  ⟨98843, 98831824696868701, 98832700361209750, 366174703478599, 366179217373799⟩

/-- Stored cursor after the first 10 chunks of the signed walk. -/
private def signed644Cursor10 : AnalyticNumberTheory.JointChebyshev.Edge :=
  ⟨99099, 99142391030475631, 99143267300528412, 366174703478599, 366179217373799⟩

/-- Stored cursor after the first 11 chunks of the signed walk. -/
private def signed644Cursor11 : AnalyticNumberTheory.JointChebyshev.Edge :=
  ⟨99355, 99395500767340700, 99396377977182691, 366174703478599, 366179217373799⟩

/-- Stored cursor after the first 12 chunks of the signed walk. -/
private def signed644Cursor12 : AnalyticNumberTheory.JointChebyshev.Edge :=
  ⟨99611, 99648671052943411, 99649549851753637, 366174703478599, 366179217373799⟩

/-- Stored cursor after the first 13 chunks of the signed walk. -/
private def signed644Cursor13 : AnalyticNumberTheory.JointChebyshev.Edge :=
  ⟨99867, 99924919072443953, 99925800443141636, 366174703478599, 366179217373799⟩

/-- Stored cursor after the first 14 chunks of the signed walk. -/
private def signed644Cursor14 : AnalyticNumberTheory.JointChebyshev.Edge :=
  ⟨100123, 100143661149354177, 100144545292698587, 366174703478599, 366179217373799⟩

/-- Stored cursor after the first 15 chunks of the signed walk. -/
private def signed644Cursor15 : AnalyticNumberTheory.JointChebyshev.Edge :=
  ⟨100379, 100385485456651344, 100386373074211583, 366174703478599, 366179217373799⟩

/-- Stored cursor after the first 16 chunks of the signed walk. -/
private def signed644Cursor16 : AnalyticNumberTheory.JointChebyshev.Edge :=
  ⟨100635, 100667673685814559, 100668561463305537, 371933603896840, 371938246202635⟩

/-- Stored cursor after the first 17 chunks of the signed walk. -/
private def signed644Cursor17 : AnalyticNumberTheory.JointChebyshev.Edge :=
  ⟨100891, 100875042087045425, 100875930014714515, 371933603896840, 371938246202635⟩

/-- Stored cursor after the first 18 chunks of the signed walk. -/
private def signed644Cursor18 : AnalyticNumberTheory.JointChebyshev.Edge :=
  ⟨101147, 101140073478427185, 101140961926846511, 371933603896840, 371938246202635⟩

/-- Stored cursor after the first 19 chunks of the signed walk. -/
private def signed644Cursor19 : AnalyticNumberTheory.JointChebyshev.Edge :=
  ⟨101403, 101428212269809122, 101429101773350621, 371933603896840, 371938246202635⟩

/-- Stored cursor after the first 20 chunks of the signed walk. -/
private def signed644Cursor20 : AnalyticNumberTheory.JointChebyshev.Edge :=
  ⟨101659, 101704886861994562, 101705778024559617, 371933603896840, 371938246202635⟩

/-- Stored cursor after the first 21 chunks of the signed walk. -/
private def signed644Cursor21 : AnalyticNumberTheory.JointChebyshev.Edge :=
  ⟨101915, 101958559764198702, 101959453165376090, 371933603896840, 371938246202635⟩

/-- Stored cursor after the first 22 chunks of the signed walk. -/
private def signed644Cursor22 : AnalyticNumberTheory.JointChebyshev.Edge :=
  ⟨102171, 102269952656761221, 102270849862068640, 371933603896840, 371938246202635⟩

/-- Stored cursor after the first 23 chunks of the signed walk. -/
private def signed644Cursor23 : AnalyticNumberTheory.JointChebyshev.Edge :=
  ⟨102427, 102535268683274901, 102536169725055320, 371933603896840, 371938246202635⟩

/-- Stored cursor after the first 24 chunks of the signed walk. -/
private def signed644Cursor24 : AnalyticNumberTheory.JointChebyshev.Edge :=
  ⟨102683, 102835262487459534, 102836163569180384, 371933603896840, 371938246202635⟩

/-- Stored cursor after the first 25 chunks of the signed walk. -/
private def signed644Cursor25 : AnalyticNumberTheory.JointChebyshev.Edge :=
  ⟨102939, 103031457869680155, 103032359109990522, 371933603896840, 371938246202635⟩

/-- Stored cursor after the first 26 chunks of the signed walk. -/
private def signed644Cursor26 : AnalyticNumberTheory.JointChebyshev.Edge :=
  ⟨103195, 103250778487307086, 103251680141815088, 371933603896840, 371938246202635⟩

/-- Stored cursor after the first 27 chunks of the signed walk. -/
private def signed644Cursor27 : AnalyticNumberTheory.JointChebyshev.Edge :=
  ⟨103451, 103447056474810298, 103447958846687726, 371933603896840, 371938246202635⟩

/-- Stored cursor after the first 28 chunks of the signed walk. -/
private def signed644Cursor28 : AnalyticNumberTheory.JointChebyshev.Edge :=
  ⟨103707, 103724212370181639, 103725116359954612, 371933603896840, 371938246202635⟩

/-- Stored cursor after the first 29 chunks of the signed walk. -/
private def signed644Cursor29 : AnalyticNumberTheory.JointChebyshev.Edge :=
  ⟨103963, 103901322244445370, 103902227729227033, 375783751498545, 375788393804346⟩

/-- Stored cursor after the first 30 chunks of the signed walk. -/
private def signed644Cursor30 : AnalyticNumberTheory.JointChebyshev.Edge :=
  ⟨104219, 104224800572336640, 104225709779210275, 375783751498545, 375788393804346⟩

/-- Stored cursor after the first 31 chunks of the signed walk. -/
private def signed644Cursor31 : AnalyticNumberTheory.JointChebyshev.Edge :=
  ⟨104475, 104467464455607615, 104468376831446170, 375783751498545, 375788393804346⟩

/-- Stored cursor after the first 32 chunks of the signed walk. -/
private def signed644Cursor32 : AnalyticNumberTheory.JointChebyshev.Edge :=
  ⟨104731, 104767974731366892, 104768887149656064, 375783751498545, 375788393804346⟩

/-- Stored cursor after the first 33 chunks of the signed walk. -/
private def signed644Cursor33 : AnalyticNumberTheory.JointChebyshev.Edge :=
  ⟨104987, 105022301934179073, 105023214524102429, 375783751498545, 375788393804346⟩

/-- Stored cursor after the first 34 chunks of the signed walk. -/
private def signed644Cursor34 : AnalyticNumberTheory.JointChebyshev.Edge :=
  ⟨105243, 105230432758939980, 105231345723320800, 375783751498545, 375788393804346⟩

/-- Stored cursor after the first 35 chunks of the signed walk. -/
private def signed644Cursor35 : AnalyticNumberTheory.JointChebyshev.Edge :=
  ⟨105499, 105496430560808267, 105497344403369506, 375783751498545, 375788393804346⟩

/-- Stored cursor after the first 36 chunks of the signed walk. -/
private def signed644Cursor36 : AnalyticNumberTheory.JointChebyshev.Edge :=
  ⟨105755, 105774050799975215, 105774966135344080, 375783751498545, 375788393804346⟩

/-- Stored cursor after the first 37 chunks of the signed walk. -/
private def signed644Cursor37 : AnalyticNumberTheory.JointChebyshev.Edge :=
  ⟨106011, 105993884584828305, 105994801747548368, 375783751498545, 375788393804346⟩

/-- Stored cursor after the first 38 chunks of the signed walk. -/
private def signed644Cursor38 : AnalyticNumberTheory.JointChebyshev.Edge :=
  ⟨106267, 106225335288841165, 106226255088455489, 375783751498545, 375788393804346⟩

/-- Stored cursor after the first 39 chunks of the signed walk. -/
private def signed644Cursor39 : AnalyticNumberTheory.JointChebyshev.Edge :=
  ⟨106523, 106526276845588869, 106527200858603935, 375783751498545, 375788393804346⟩

/-- Stored cursor after the first 40 chunks of the signed walk. -/
private def signed644Cursor40 : AnalyticNumberTheory.JointChebyshev.Edge :=
  ⟨106779, 106815712055371810, 106816636103731510, 375783751498545, 375788393804346⟩

/-- Stored cursor after the first 41 chunks of the signed walk. -/
private def signed644Cursor41 : AnalyticNumberTheory.JointChebyshev.Edge :=
  ⟨107035, 107082043856994745, 107082968075973639, 375783751498545, 375788393804346⟩

/-- Stored cursor after the first 42 chunks of the signed walk. -/
private def signed644Cursor42 : AnalyticNumberTheory.JointChebyshev.Edge :=
  ⟨107291, 107336849367518476, 107337774018368600, 375783751498545, 375788393804346⟩

/-- Stored cursor after the first 43 chunks of the signed walk. -/
private def signed644Cursor43 : AnalyticNumberTheory.JointChebyshev.Edge :=
  ⟨107547, 107499030727898741, 107499955894161676, 375783751498545, 375788393804346⟩

/-- Check the signed floors in chunk 1 and its supplied next cursor, if any. -/
private theorem signed644_chunk_0 :
    AnalyticNumberTheory.JointChebyshev.signedWalkEnd
        (AnalyticNumberTheory.JointChebyshev.gcdStep 96539 107585) signedTicks656
        (fun s ↦ decide (s = signed644Cursor1)) 256 signedStart644 =
      true := by
  apply AnalyticNumberTheory.JointChebyshev.signed_walk_checkpoint
  decide +kernel

/-- Check the signed floors in chunk 2 and its supplied next cursor, if any. -/
private theorem signed644_chunk_1 :
    AnalyticNumberTheory.JointChebyshev.signedWalkEnd
        (AnalyticNumberTheory.JointChebyshev.gcdStep 96539 107585) signedTicks656
        (fun s ↦ decide (s = signed644Cursor2)) 256 signed644Cursor1 =
      true := by
  apply AnalyticNumberTheory.JointChebyshev.signed_walk_checkpoint
  decide +kernel

/-- Check the signed floors in chunk 3 and its supplied next cursor, if any. -/
private theorem signed644_chunk_2 :
    AnalyticNumberTheory.JointChebyshev.signedWalkEnd
        (AnalyticNumberTheory.JointChebyshev.gcdStep 96539 107585) signedTicks656
        (fun s ↦ decide (s = signed644Cursor3)) 256 signed644Cursor2 =
      true := by
  apply AnalyticNumberTheory.JointChebyshev.signed_walk_checkpoint
  decide +kernel

/-- Check the signed floors in chunk 4 and its supplied next cursor, if any. -/
private theorem signed644_chunk_3 :
    AnalyticNumberTheory.JointChebyshev.signedWalkEnd
        (AnalyticNumberTheory.JointChebyshev.gcdStep 96539 107585) signedTicks656
        (fun s ↦ decide (s = signed644Cursor4)) 256 signed644Cursor3 =
      true := by
  apply AnalyticNumberTheory.JointChebyshev.signed_walk_checkpoint
  decide +kernel

/-- Check the signed floors in chunk 5 and its supplied next cursor, if any. -/
private theorem signed644_chunk_4 :
    AnalyticNumberTheory.JointChebyshev.signedWalkEnd
        (AnalyticNumberTheory.JointChebyshev.gcdStep 96539 107585) signedTicks656
        (fun s ↦ decide (s = signed644Cursor5)) 256 signed644Cursor4 =
      true := by
  apply AnalyticNumberTheory.JointChebyshev.signed_walk_checkpoint
  decide +kernel

/-- Check the signed floors in chunk 6 and its supplied next cursor, if any. -/
private theorem signed644_chunk_5 :
    AnalyticNumberTheory.JointChebyshev.signedWalkEnd
        (AnalyticNumberTheory.JointChebyshev.gcdStep 96539 107585) signedTicks656
        (fun s ↦ decide (s = signed644Cursor6)) 256 signed644Cursor5 =
      true := by
  apply AnalyticNumberTheory.JointChebyshev.signed_walk_checkpoint
  decide +kernel

/-- Check the signed floors in chunk 7 and its supplied next cursor, if any. -/
private theorem signed644_chunk_6 :
    AnalyticNumberTheory.JointChebyshev.signedWalkEnd
        (AnalyticNumberTheory.JointChebyshev.gcdStep 96539 107585) signedTicks656
        (fun s ↦ decide (s = signed644Cursor7)) 256 signed644Cursor6 =
      true := by
  apply AnalyticNumberTheory.JointChebyshev.signed_walk_checkpoint
  decide +kernel

/-- Check the signed floors in chunk 8 and its supplied next cursor, if any. -/
private theorem signed644_chunk_7 :
    AnalyticNumberTheory.JointChebyshev.signedWalkEnd
        (AnalyticNumberTheory.JointChebyshev.gcdStep 96539 107585) signedTicks656
        (fun s ↦ decide (s = signed644Cursor8)) 256 signed644Cursor7 =
      true := by
  apply AnalyticNumberTheory.JointChebyshev.signed_walk_checkpoint
  decide +kernel

/-- Check the signed floors in chunk 9 and its supplied next cursor, if any. -/
private theorem signed644_chunk_8 :
    AnalyticNumberTheory.JointChebyshev.signedWalkEnd
        (AnalyticNumberTheory.JointChebyshev.gcdStep 96539 107585) signedTicks656
        (fun s ↦ decide (s = signed644Cursor9)) 256 signed644Cursor8 =
      true := by
  apply AnalyticNumberTheory.JointChebyshev.signed_walk_checkpoint
  decide +kernel

/-- Check the signed floors in chunk 10 and its supplied next cursor, if any. -/
private theorem signed644_chunk_9 :
    AnalyticNumberTheory.JointChebyshev.signedWalkEnd
        (AnalyticNumberTheory.JointChebyshev.gcdStep 96539 107585) signedTicks656
        (fun s ↦ decide (s = signed644Cursor10)) 256 signed644Cursor9 =
      true := by
  apply AnalyticNumberTheory.JointChebyshev.signed_walk_checkpoint
  decide +kernel

/-- Check the signed floors in chunk 11 and its supplied next cursor, if any. -/
private theorem signed644_chunk_10 :
    AnalyticNumberTheory.JointChebyshev.signedWalkEnd
        (AnalyticNumberTheory.JointChebyshev.gcdStep 96539 107585) signedTicks656
        (fun s ↦ decide (s = signed644Cursor11)) 256 signed644Cursor10 =
      true := by
  apply AnalyticNumberTheory.JointChebyshev.signed_walk_checkpoint
  decide +kernel

/-- Check the signed floors in chunk 12 and its supplied next cursor, if any. -/
private theorem signed644_chunk_11 :
    AnalyticNumberTheory.JointChebyshev.signedWalkEnd
        (AnalyticNumberTheory.JointChebyshev.gcdStep 96539 107585) signedTicks656
        (fun s ↦ decide (s = signed644Cursor12)) 256 signed644Cursor11 =
      true := by
  apply AnalyticNumberTheory.JointChebyshev.signed_walk_checkpoint
  decide +kernel

/-- Check the signed floors in chunk 13 and its supplied next cursor, if any. -/
private theorem signed644_chunk_12 :
    AnalyticNumberTheory.JointChebyshev.signedWalkEnd
        (AnalyticNumberTheory.JointChebyshev.gcdStep 96539 107585) signedTicks656
        (fun s ↦ decide (s = signed644Cursor13)) 256 signed644Cursor12 =
      true := by
  apply AnalyticNumberTheory.JointChebyshev.signed_walk_checkpoint
  decide +kernel

/-- Check the signed floors in chunk 14 and its supplied next cursor, if any. -/
private theorem signed644_chunk_13 :
    AnalyticNumberTheory.JointChebyshev.signedWalkEnd
        (AnalyticNumberTheory.JointChebyshev.gcdStep 96539 107585) signedTicks656
        (fun s ↦ decide (s = signed644Cursor14)) 256 signed644Cursor13 =
      true := by
  apply AnalyticNumberTheory.JointChebyshev.signed_walk_checkpoint
  decide +kernel

/-- Check the signed floors in chunk 15 and its supplied next cursor, if any. -/
private theorem signed644_chunk_14 :
    AnalyticNumberTheory.JointChebyshev.signedWalkEnd
        (AnalyticNumberTheory.JointChebyshev.gcdStep 96539 107585) signedTicks656
        (fun s ↦ decide (s = signed644Cursor15)) 256 signed644Cursor14 =
      true := by
  apply AnalyticNumberTheory.JointChebyshev.signed_walk_checkpoint
  decide +kernel

/-- Check the signed floors in chunk 16 and its supplied next cursor, if any. -/
private theorem signed644_chunk_15 :
    AnalyticNumberTheory.JointChebyshev.signedWalkEnd
        (AnalyticNumberTheory.JointChebyshev.gcdStep 96539 107585) signedTicks656
        (fun s ↦ decide (s = signed644Cursor16)) 256 signed644Cursor15 =
      true := by
  apply AnalyticNumberTheory.JointChebyshev.signed_walk_checkpoint
  decide +kernel

/-- Check the signed floors in chunk 17 and its supplied next cursor, if any. -/
private theorem signed644_chunk_16 :
    AnalyticNumberTheory.JointChebyshev.signedWalkEnd
        (AnalyticNumberTheory.JointChebyshev.gcdStep 96539 107585) signedTicks656
        (fun s ↦ decide (s = signed644Cursor17)) 256 signed644Cursor16 =
      true := by
  apply AnalyticNumberTheory.JointChebyshev.signed_walk_checkpoint
  decide +kernel

/-- Check the signed floors in chunk 18 and its supplied next cursor, if any. -/
private theorem signed644_chunk_17 :
    AnalyticNumberTheory.JointChebyshev.signedWalkEnd
        (AnalyticNumberTheory.JointChebyshev.gcdStep 96539 107585) signedTicks656
        (fun s ↦ decide (s = signed644Cursor18)) 256 signed644Cursor17 =
      true := by
  apply AnalyticNumberTheory.JointChebyshev.signed_walk_checkpoint
  decide +kernel

/-- Check the signed floors in chunk 19 and its supplied next cursor, if any. -/
private theorem signed644_chunk_18 :
    AnalyticNumberTheory.JointChebyshev.signedWalkEnd
        (AnalyticNumberTheory.JointChebyshev.gcdStep 96539 107585) signedTicks656
        (fun s ↦ decide (s = signed644Cursor19)) 256 signed644Cursor18 =
      true := by
  apply AnalyticNumberTheory.JointChebyshev.signed_walk_checkpoint
  decide +kernel

/-- Check the signed floors in chunk 20 and its supplied next cursor, if any. -/
private theorem signed644_chunk_19 :
    AnalyticNumberTheory.JointChebyshev.signedWalkEnd
        (AnalyticNumberTheory.JointChebyshev.gcdStep 96539 107585) signedTicks656
        (fun s ↦ decide (s = signed644Cursor20)) 256 signed644Cursor19 =
      true := by
  apply AnalyticNumberTheory.JointChebyshev.signed_walk_checkpoint
  decide +kernel

/-- Check the signed floors in chunk 21 and its supplied next cursor, if any. -/
private theorem signed644_chunk_20 :
    AnalyticNumberTheory.JointChebyshev.signedWalkEnd
        (AnalyticNumberTheory.JointChebyshev.gcdStep 96539 107585) signedTicks656
        (fun s ↦ decide (s = signed644Cursor21)) 256 signed644Cursor20 =
      true := by
  apply AnalyticNumberTheory.JointChebyshev.signed_walk_checkpoint
  decide +kernel

/-- Check the signed floors in chunk 22 and its supplied next cursor, if any. -/
private theorem signed644_chunk_21 :
    AnalyticNumberTheory.JointChebyshev.signedWalkEnd
        (AnalyticNumberTheory.JointChebyshev.gcdStep 96539 107585) signedTicks656
        (fun s ↦ decide (s = signed644Cursor22)) 256 signed644Cursor21 =
      true := by
  apply AnalyticNumberTheory.JointChebyshev.signed_walk_checkpoint
  decide +kernel

/-- Check the signed floors in chunk 23 and its supplied next cursor, if any. -/
private theorem signed644_chunk_22 :
    AnalyticNumberTheory.JointChebyshev.signedWalkEnd
        (AnalyticNumberTheory.JointChebyshev.gcdStep 96539 107585) signedTicks656
        (fun s ↦ decide (s = signed644Cursor23)) 256 signed644Cursor22 =
      true := by
  apply AnalyticNumberTheory.JointChebyshev.signed_walk_checkpoint
  decide +kernel

/-- Check the signed floors in chunk 24 and its supplied next cursor, if any. -/
private theorem signed644_chunk_23 :
    AnalyticNumberTheory.JointChebyshev.signedWalkEnd
        (AnalyticNumberTheory.JointChebyshev.gcdStep 96539 107585) signedTicks656
        (fun s ↦ decide (s = signed644Cursor24)) 256 signed644Cursor23 =
      true := by
  apply AnalyticNumberTheory.JointChebyshev.signed_walk_checkpoint
  decide +kernel

/-- Check the signed floors in chunk 25 and its supplied next cursor, if any. -/
private theorem signed644_chunk_24 :
    AnalyticNumberTheory.JointChebyshev.signedWalkEnd
        (AnalyticNumberTheory.JointChebyshev.gcdStep 96539 107585) signedTicks656
        (fun s ↦ decide (s = signed644Cursor25)) 256 signed644Cursor24 =
      true := by
  apply AnalyticNumberTheory.JointChebyshev.signed_walk_checkpoint
  decide +kernel

/-- Check the signed floors in chunk 26 and its supplied next cursor, if any. -/
private theorem signed644_chunk_25 :
    AnalyticNumberTheory.JointChebyshev.signedWalkEnd
        (AnalyticNumberTheory.JointChebyshev.gcdStep 96539 107585) signedTicks656
        (fun s ↦ decide (s = signed644Cursor26)) 256 signed644Cursor25 =
      true := by
  apply AnalyticNumberTheory.JointChebyshev.signed_walk_checkpoint
  decide +kernel

/-- Check the signed floors in chunk 27 and its supplied next cursor, if any. -/
private theorem signed644_chunk_26 :
    AnalyticNumberTheory.JointChebyshev.signedWalkEnd
        (AnalyticNumberTheory.JointChebyshev.gcdStep 96539 107585) signedTicks656
        (fun s ↦ decide (s = signed644Cursor27)) 256 signed644Cursor26 =
      true := by
  apply AnalyticNumberTheory.JointChebyshev.signed_walk_checkpoint
  decide +kernel

/-- Check the signed floors in chunk 28 and its supplied next cursor, if any. -/
private theorem signed644_chunk_27 :
    AnalyticNumberTheory.JointChebyshev.signedWalkEnd
        (AnalyticNumberTheory.JointChebyshev.gcdStep 96539 107585) signedTicks656
        (fun s ↦ decide (s = signed644Cursor28)) 256 signed644Cursor27 =
      true := by
  apply AnalyticNumberTheory.JointChebyshev.signed_walk_checkpoint
  decide +kernel

/-- Check the signed floors in chunk 29 and its supplied next cursor, if any. -/
private theorem signed644_chunk_28 :
    AnalyticNumberTheory.JointChebyshev.signedWalkEnd
        (AnalyticNumberTheory.JointChebyshev.gcdStep 96539 107585) signedTicks656
        (fun s ↦ decide (s = signed644Cursor29)) 256 signed644Cursor28 =
      true := by
  apply AnalyticNumberTheory.JointChebyshev.signed_walk_checkpoint
  decide +kernel

/-- Check the signed floors in chunk 30 and its supplied next cursor, if any. -/
private theorem signed644_chunk_29 :
    AnalyticNumberTheory.JointChebyshev.signedWalkEnd
        (AnalyticNumberTheory.JointChebyshev.gcdStep 96539 107585) signedTicks656
        (fun s ↦ decide (s = signed644Cursor30)) 256 signed644Cursor29 =
      true := by
  apply AnalyticNumberTheory.JointChebyshev.signed_walk_checkpoint
  decide +kernel

/-- Check the signed floors in chunk 31 and its supplied next cursor, if any. -/
private theorem signed644_chunk_30 :
    AnalyticNumberTheory.JointChebyshev.signedWalkEnd
        (AnalyticNumberTheory.JointChebyshev.gcdStep 96539 107585) signedTicks656
        (fun s ↦ decide (s = signed644Cursor31)) 256 signed644Cursor30 =
      true := by
  apply AnalyticNumberTheory.JointChebyshev.signed_walk_checkpoint
  decide +kernel

/-- Check the signed floors in chunk 32 and its supplied next cursor, if any. -/
private theorem signed644_chunk_31 :
    AnalyticNumberTheory.JointChebyshev.signedWalkEnd
        (AnalyticNumberTheory.JointChebyshev.gcdStep 96539 107585) signedTicks656
        (fun s ↦ decide (s = signed644Cursor32)) 256 signed644Cursor31 =
      true := by
  apply AnalyticNumberTheory.JointChebyshev.signed_walk_checkpoint
  decide +kernel

/-- Check the signed floors in chunk 33 and its supplied next cursor, if any. -/
private theorem signed644_chunk_32 :
    AnalyticNumberTheory.JointChebyshev.signedWalkEnd
        (AnalyticNumberTheory.JointChebyshev.gcdStep 96539 107585) signedTicks656
        (fun s ↦ decide (s = signed644Cursor33)) 256 signed644Cursor32 =
      true := by
  apply AnalyticNumberTheory.JointChebyshev.signed_walk_checkpoint
  decide +kernel

/-- Check the signed floors in chunk 34 and its supplied next cursor, if any. -/
private theorem signed644_chunk_33 :
    AnalyticNumberTheory.JointChebyshev.signedWalkEnd
        (AnalyticNumberTheory.JointChebyshev.gcdStep 96539 107585) signedTicks656
        (fun s ↦ decide (s = signed644Cursor34)) 256 signed644Cursor33 =
      true := by
  apply AnalyticNumberTheory.JointChebyshev.signed_walk_checkpoint
  decide +kernel

/-- Check the signed floors in chunk 35 and its supplied next cursor, if any. -/
private theorem signed644_chunk_34 :
    AnalyticNumberTheory.JointChebyshev.signedWalkEnd
        (AnalyticNumberTheory.JointChebyshev.gcdStep 96539 107585) signedTicks656
        (fun s ↦ decide (s = signed644Cursor35)) 256 signed644Cursor34 =
      true := by
  apply AnalyticNumberTheory.JointChebyshev.signed_walk_checkpoint
  decide +kernel

/-- Check the signed floors in chunk 36 and its supplied next cursor, if any. -/
private theorem signed644_chunk_35 :
    AnalyticNumberTheory.JointChebyshev.signedWalkEnd
        (AnalyticNumberTheory.JointChebyshev.gcdStep 96539 107585) signedTicks656
        (fun s ↦ decide (s = signed644Cursor36)) 256 signed644Cursor35 =
      true := by
  apply AnalyticNumberTheory.JointChebyshev.signed_walk_checkpoint
  decide +kernel

/-- Check the signed floors in chunk 37 and its supplied next cursor, if any. -/
private theorem signed644_chunk_36 :
    AnalyticNumberTheory.JointChebyshev.signedWalkEnd
        (AnalyticNumberTheory.JointChebyshev.gcdStep 96539 107585) signedTicks656
        (fun s ↦ decide (s = signed644Cursor37)) 256 signed644Cursor36 =
      true := by
  apply AnalyticNumberTheory.JointChebyshev.signed_walk_checkpoint
  decide +kernel

/-- Check the signed floors in chunk 38 and its supplied next cursor, if any. -/
private theorem signed644_chunk_37 :
    AnalyticNumberTheory.JointChebyshev.signedWalkEnd
        (AnalyticNumberTheory.JointChebyshev.gcdStep 96539 107585) signedTicks656
        (fun s ↦ decide (s = signed644Cursor38)) 256 signed644Cursor37 =
      true := by
  apply AnalyticNumberTheory.JointChebyshev.signed_walk_checkpoint
  decide +kernel

/-- Check the signed floors in chunk 39 and its supplied next cursor, if any. -/
private theorem signed644_chunk_38 :
    AnalyticNumberTheory.JointChebyshev.signedWalkEnd
        (AnalyticNumberTheory.JointChebyshev.gcdStep 96539 107585) signedTicks656
        (fun s ↦ decide (s = signed644Cursor39)) 256 signed644Cursor38 =
      true := by
  apply AnalyticNumberTheory.JointChebyshev.signed_walk_checkpoint
  decide +kernel

/-- Check the signed floors in chunk 40 and its supplied next cursor, if any. -/
private theorem signed644_chunk_39 :
    AnalyticNumberTheory.JointChebyshev.signedWalkEnd
        (AnalyticNumberTheory.JointChebyshev.gcdStep 96539 107585) signedTicks656
        (fun s ↦ decide (s = signed644Cursor40)) 256 signed644Cursor39 =
      true := by
  apply AnalyticNumberTheory.JointChebyshev.signed_walk_checkpoint
  decide +kernel

/-- Check the signed floors in chunk 41 and its supplied next cursor, if any. -/
private theorem signed644_chunk_40 :
    AnalyticNumberTheory.JointChebyshev.signedWalkEnd
        (AnalyticNumberTheory.JointChebyshev.gcdStep 96539 107585) signedTicks656
        (fun s ↦ decide (s = signed644Cursor41)) 256 signed644Cursor40 =
      true := by
  apply AnalyticNumberTheory.JointChebyshev.signed_walk_checkpoint
  decide +kernel

/-- Check the signed floors in chunk 42 and its supplied next cursor, if any. -/
private theorem signed644_chunk_41 :
    AnalyticNumberTheory.JointChebyshev.signedWalkEnd
        (AnalyticNumberTheory.JointChebyshev.gcdStep 96539 107585) signedTicks656
        (fun s ↦ decide (s = signed644Cursor42)) 256 signed644Cursor41 =
      true := by
  apply AnalyticNumberTheory.JointChebyshev.signed_walk_checkpoint
  decide +kernel

/-- Check the signed floors in chunk 43 and its supplied next cursor, if any. -/
private theorem signed644_chunk_42 :
    AnalyticNumberTheory.JointChebyshev.signedWalkEnd
        (AnalyticNumberTheory.JointChebyshev.gcdStep 96539 107585) signedTicks656
        (fun s ↦ decide (s = signed644Cursor43)) 256 signed644Cursor42 =
      true := by
  apply AnalyticNumberTheory.JointChebyshev.signed_walk_checkpoint
  decide +kernel

/-- Check the signed floors in chunk 44 and its supplied next cursor, if any. -/
private theorem signed644_chunk_43 :
    AnalyticNumberTheory.JointChebyshev.signedWalk
        (AnalyticNumberTheory.JointChebyshev.gcdStep 96539 107585) signedTicks656 38
        signed644Cursor43 =
      true := by
  decide +kernel

/-- Join the checked signed chunks from checkpoint 42. -/
private theorem signed644_from_42 :
    AnalyticNumberTheory.JointChebyshev.signedWalk
        (AnalyticNumberTheory.JointChebyshev.gcdStep 96539 107585) signedTicks656 294
        signed644Cursor42 =
      true := by
  exact
    AnalyticNumberTheory.JointChebyshev.signed_walk_join_end
      (AnalyticNumberTheory.JointChebyshev.gcdStep 96539 107585) signedTicks656 (s :=
      signed644Cursor42) (t := signed644Cursor43) (m := 256) (n := 38) signed644_chunk_42
      signed644_chunk_43

/-- Join the checked signed chunks from checkpoint 41. -/
private theorem signed644_from_41 :
    AnalyticNumberTheory.JointChebyshev.signedWalk
        (AnalyticNumberTheory.JointChebyshev.gcdStep 96539 107585) signedTicks656 550
        signed644Cursor41 =
      true := by
  exact
    AnalyticNumberTheory.JointChebyshev.signed_walk_join_end
      (AnalyticNumberTheory.JointChebyshev.gcdStep 96539 107585) signedTicks656 (s :=
      signed644Cursor41) (t := signed644Cursor42) (m := 256) (n := 294) signed644_chunk_41
      signed644_from_42

/-- Join the checked signed chunks from checkpoint 40. -/
private theorem signed644_from_40 :
    AnalyticNumberTheory.JointChebyshev.signedWalk
        (AnalyticNumberTheory.JointChebyshev.gcdStep 96539 107585) signedTicks656 806
        signed644Cursor40 =
      true := by
  exact
    AnalyticNumberTheory.JointChebyshev.signed_walk_join_end
      (AnalyticNumberTheory.JointChebyshev.gcdStep 96539 107585) signedTicks656 (s :=
      signed644Cursor40) (t := signed644Cursor41) (m := 256) (n := 550) signed644_chunk_40
      signed644_from_41

/-- Join the checked signed chunks from checkpoint 39. -/
private theorem signed644_from_39 :
    AnalyticNumberTheory.JointChebyshev.signedWalk
        (AnalyticNumberTheory.JointChebyshev.gcdStep 96539 107585) signedTicks656 1062
        signed644Cursor39 =
      true := by
  exact
    AnalyticNumberTheory.JointChebyshev.signed_walk_join_end
      (AnalyticNumberTheory.JointChebyshev.gcdStep 96539 107585) signedTicks656 (s :=
      signed644Cursor39) (t := signed644Cursor40) (m := 256) (n := 806) signed644_chunk_39
      signed644_from_40

/-- Join the checked signed chunks from checkpoint 38. -/
private theorem signed644_from_38 :
    AnalyticNumberTheory.JointChebyshev.signedWalk
        (AnalyticNumberTheory.JointChebyshev.gcdStep 96539 107585) signedTicks656 1318
        signed644Cursor38 =
      true := by
  exact
    AnalyticNumberTheory.JointChebyshev.signed_walk_join_end
      (AnalyticNumberTheory.JointChebyshev.gcdStep 96539 107585) signedTicks656 (s :=
      signed644Cursor38) (t := signed644Cursor39) (m := 256) (n := 1062) signed644_chunk_38
      signed644_from_39

/-- Join the checked signed chunks from checkpoint 37. -/
private theorem signed644_from_37 :
    AnalyticNumberTheory.JointChebyshev.signedWalk
        (AnalyticNumberTheory.JointChebyshev.gcdStep 96539 107585) signedTicks656 1574
        signed644Cursor37 =
      true := by
  exact
    AnalyticNumberTheory.JointChebyshev.signed_walk_join_end
      (AnalyticNumberTheory.JointChebyshev.gcdStep 96539 107585) signedTicks656 (s :=
      signed644Cursor37) (t := signed644Cursor38) (m := 256) (n := 1318) signed644_chunk_37
      signed644_from_38

/-- Join the checked signed chunks from checkpoint 36. -/
private theorem signed644_from_36 :
    AnalyticNumberTheory.JointChebyshev.signedWalk
        (AnalyticNumberTheory.JointChebyshev.gcdStep 96539 107585) signedTicks656 1830
        signed644Cursor36 =
      true := by
  exact
    AnalyticNumberTheory.JointChebyshev.signed_walk_join_end
      (AnalyticNumberTheory.JointChebyshev.gcdStep 96539 107585) signedTicks656 (s :=
      signed644Cursor36) (t := signed644Cursor37) (m := 256) (n := 1574) signed644_chunk_36
      signed644_from_37

/-- Join the checked signed chunks from checkpoint 35. -/
private theorem signed644_from_35 :
    AnalyticNumberTheory.JointChebyshev.signedWalk
        (AnalyticNumberTheory.JointChebyshev.gcdStep 96539 107585) signedTicks656 2086
        signed644Cursor35 =
      true := by
  exact
    AnalyticNumberTheory.JointChebyshev.signed_walk_join_end
      (AnalyticNumberTheory.JointChebyshev.gcdStep 96539 107585) signedTicks656 (s :=
      signed644Cursor35) (t := signed644Cursor36) (m := 256) (n := 1830) signed644_chunk_35
      signed644_from_36

/-- Join the checked signed chunks from checkpoint 34. -/
private theorem signed644_from_34 :
    AnalyticNumberTheory.JointChebyshev.signedWalk
        (AnalyticNumberTheory.JointChebyshev.gcdStep 96539 107585) signedTicks656 2342
        signed644Cursor34 =
      true := by
  exact
    AnalyticNumberTheory.JointChebyshev.signed_walk_join_end
      (AnalyticNumberTheory.JointChebyshev.gcdStep 96539 107585) signedTicks656 (s :=
      signed644Cursor34) (t := signed644Cursor35) (m := 256) (n := 2086) signed644_chunk_34
      signed644_from_35

/-- Join the checked signed chunks from checkpoint 33. -/
private theorem signed644_from_33 :
    AnalyticNumberTheory.JointChebyshev.signedWalk
        (AnalyticNumberTheory.JointChebyshev.gcdStep 96539 107585) signedTicks656 2598
        signed644Cursor33 =
      true := by
  exact
    AnalyticNumberTheory.JointChebyshev.signed_walk_join_end
      (AnalyticNumberTheory.JointChebyshev.gcdStep 96539 107585) signedTicks656 (s :=
      signed644Cursor33) (t := signed644Cursor34) (m := 256) (n := 2342) signed644_chunk_33
      signed644_from_34

/-- Join the checked signed chunks from checkpoint 32. -/
private theorem signed644_from_32 :
    AnalyticNumberTheory.JointChebyshev.signedWalk
        (AnalyticNumberTheory.JointChebyshev.gcdStep 96539 107585) signedTicks656 2854
        signed644Cursor32 =
      true := by
  exact
    AnalyticNumberTheory.JointChebyshev.signed_walk_join_end
      (AnalyticNumberTheory.JointChebyshev.gcdStep 96539 107585) signedTicks656 (s :=
      signed644Cursor32) (t := signed644Cursor33) (m := 256) (n := 2598) signed644_chunk_32
      signed644_from_33

/-- Join the checked signed chunks from checkpoint 31. -/
private theorem signed644_from_31 :
    AnalyticNumberTheory.JointChebyshev.signedWalk
        (AnalyticNumberTheory.JointChebyshev.gcdStep 96539 107585) signedTicks656 3110
        signed644Cursor31 =
      true := by
  exact
    AnalyticNumberTheory.JointChebyshev.signed_walk_join_end
      (AnalyticNumberTheory.JointChebyshev.gcdStep 96539 107585) signedTicks656 (s :=
      signed644Cursor31) (t := signed644Cursor32) (m := 256) (n := 2854) signed644_chunk_31
      signed644_from_32

/-- Join the checked signed chunks from checkpoint 30. -/
private theorem signed644_from_30 :
    AnalyticNumberTheory.JointChebyshev.signedWalk
        (AnalyticNumberTheory.JointChebyshev.gcdStep 96539 107585) signedTicks656 3366
        signed644Cursor30 =
      true := by
  exact
    AnalyticNumberTheory.JointChebyshev.signed_walk_join_end
      (AnalyticNumberTheory.JointChebyshev.gcdStep 96539 107585) signedTicks656 (s :=
      signed644Cursor30) (t := signed644Cursor31) (m := 256) (n := 3110) signed644_chunk_30
      signed644_from_31

/-- Join the checked signed chunks from checkpoint 29. -/
private theorem signed644_from_29 :
    AnalyticNumberTheory.JointChebyshev.signedWalk
        (AnalyticNumberTheory.JointChebyshev.gcdStep 96539 107585) signedTicks656 3622
        signed644Cursor29 =
      true := by
  exact
    AnalyticNumberTheory.JointChebyshev.signed_walk_join_end
      (AnalyticNumberTheory.JointChebyshev.gcdStep 96539 107585) signedTicks656 (s :=
      signed644Cursor29) (t := signed644Cursor30) (m := 256) (n := 3366) signed644_chunk_29
      signed644_from_30

/-- Join the checked signed chunks from checkpoint 28. -/
private theorem signed644_from_28 :
    AnalyticNumberTheory.JointChebyshev.signedWalk
        (AnalyticNumberTheory.JointChebyshev.gcdStep 96539 107585) signedTicks656 3878
        signed644Cursor28 =
      true := by
  exact
    AnalyticNumberTheory.JointChebyshev.signed_walk_join_end
      (AnalyticNumberTheory.JointChebyshev.gcdStep 96539 107585) signedTicks656 (s :=
      signed644Cursor28) (t := signed644Cursor29) (m := 256) (n := 3622) signed644_chunk_28
      signed644_from_29

/-- Join the checked signed chunks from checkpoint 27. -/
private theorem signed644_from_27 :
    AnalyticNumberTheory.JointChebyshev.signedWalk
        (AnalyticNumberTheory.JointChebyshev.gcdStep 96539 107585) signedTicks656 4134
        signed644Cursor27 =
      true := by
  exact
    AnalyticNumberTheory.JointChebyshev.signed_walk_join_end
      (AnalyticNumberTheory.JointChebyshev.gcdStep 96539 107585) signedTicks656 (s :=
      signed644Cursor27) (t := signed644Cursor28) (m := 256) (n := 3878) signed644_chunk_27
      signed644_from_28

/-- Join the checked signed chunks from checkpoint 26. -/
private theorem signed644_from_26 :
    AnalyticNumberTheory.JointChebyshev.signedWalk
        (AnalyticNumberTheory.JointChebyshev.gcdStep 96539 107585) signedTicks656 4390
        signed644Cursor26 =
      true := by
  exact
    AnalyticNumberTheory.JointChebyshev.signed_walk_join_end
      (AnalyticNumberTheory.JointChebyshev.gcdStep 96539 107585) signedTicks656 (s :=
      signed644Cursor26) (t := signed644Cursor27) (m := 256) (n := 4134) signed644_chunk_26
      signed644_from_27

/-- Join the checked signed chunks from checkpoint 25. -/
private theorem signed644_from_25 :
    AnalyticNumberTheory.JointChebyshev.signedWalk
        (AnalyticNumberTheory.JointChebyshev.gcdStep 96539 107585) signedTicks656 4646
        signed644Cursor25 =
      true := by
  exact
    AnalyticNumberTheory.JointChebyshev.signed_walk_join_end
      (AnalyticNumberTheory.JointChebyshev.gcdStep 96539 107585) signedTicks656 (s :=
      signed644Cursor25) (t := signed644Cursor26) (m := 256) (n := 4390) signed644_chunk_25
      signed644_from_26

/-- Join the checked signed chunks from checkpoint 24. -/
private theorem signed644_from_24 :
    AnalyticNumberTheory.JointChebyshev.signedWalk
        (AnalyticNumberTheory.JointChebyshev.gcdStep 96539 107585) signedTicks656 4902
        signed644Cursor24 =
      true := by
  exact
    AnalyticNumberTheory.JointChebyshev.signed_walk_join_end
      (AnalyticNumberTheory.JointChebyshev.gcdStep 96539 107585) signedTicks656 (s :=
      signed644Cursor24) (t := signed644Cursor25) (m := 256) (n := 4646) signed644_chunk_24
      signed644_from_25

/-- Join the checked signed chunks from checkpoint 23. -/
private theorem signed644_from_23 :
    AnalyticNumberTheory.JointChebyshev.signedWalk
        (AnalyticNumberTheory.JointChebyshev.gcdStep 96539 107585) signedTicks656 5158
        signed644Cursor23 =
      true := by
  exact
    AnalyticNumberTheory.JointChebyshev.signed_walk_join_end
      (AnalyticNumberTheory.JointChebyshev.gcdStep 96539 107585) signedTicks656 (s :=
      signed644Cursor23) (t := signed644Cursor24) (m := 256) (n := 4902) signed644_chunk_23
      signed644_from_24

/-- Join the checked signed chunks from checkpoint 22. -/
private theorem signed644_from_22 :
    AnalyticNumberTheory.JointChebyshev.signedWalk
        (AnalyticNumberTheory.JointChebyshev.gcdStep 96539 107585) signedTicks656 5414
        signed644Cursor22 =
      true := by
  exact
    AnalyticNumberTheory.JointChebyshev.signed_walk_join_end
      (AnalyticNumberTheory.JointChebyshev.gcdStep 96539 107585) signedTicks656 (s :=
      signed644Cursor22) (t := signed644Cursor23) (m := 256) (n := 5158) signed644_chunk_22
      signed644_from_23

/-- Join the checked signed chunks from checkpoint 21. -/
private theorem signed644_from_21 :
    AnalyticNumberTheory.JointChebyshev.signedWalk
        (AnalyticNumberTheory.JointChebyshev.gcdStep 96539 107585) signedTicks656 5670
        signed644Cursor21 =
      true := by
  exact
    AnalyticNumberTheory.JointChebyshev.signed_walk_join_end
      (AnalyticNumberTheory.JointChebyshev.gcdStep 96539 107585) signedTicks656 (s :=
      signed644Cursor21) (t := signed644Cursor22) (m := 256) (n := 5414) signed644_chunk_21
      signed644_from_22

/-- Join the checked signed chunks from checkpoint 20. -/
private theorem signed644_from_20 :
    AnalyticNumberTheory.JointChebyshev.signedWalk
        (AnalyticNumberTheory.JointChebyshev.gcdStep 96539 107585) signedTicks656 5926
        signed644Cursor20 =
      true := by
  exact
    AnalyticNumberTheory.JointChebyshev.signed_walk_join_end
      (AnalyticNumberTheory.JointChebyshev.gcdStep 96539 107585) signedTicks656 (s :=
      signed644Cursor20) (t := signed644Cursor21) (m := 256) (n := 5670) signed644_chunk_20
      signed644_from_21

/-- Join the checked signed chunks from checkpoint 19. -/
private theorem signed644_from_19 :
    AnalyticNumberTheory.JointChebyshev.signedWalk
        (AnalyticNumberTheory.JointChebyshev.gcdStep 96539 107585) signedTicks656 6182
        signed644Cursor19 =
      true := by
  exact
    AnalyticNumberTheory.JointChebyshev.signed_walk_join_end
      (AnalyticNumberTheory.JointChebyshev.gcdStep 96539 107585) signedTicks656 (s :=
      signed644Cursor19) (t := signed644Cursor20) (m := 256) (n := 5926) signed644_chunk_19
      signed644_from_20

/-- Join the checked signed chunks from checkpoint 18. -/
private theorem signed644_from_18 :
    AnalyticNumberTheory.JointChebyshev.signedWalk
        (AnalyticNumberTheory.JointChebyshev.gcdStep 96539 107585) signedTicks656 6438
        signed644Cursor18 =
      true := by
  exact
    AnalyticNumberTheory.JointChebyshev.signed_walk_join_end
      (AnalyticNumberTheory.JointChebyshev.gcdStep 96539 107585) signedTicks656 (s :=
      signed644Cursor18) (t := signed644Cursor19) (m := 256) (n := 6182) signed644_chunk_18
      signed644_from_19

/-- Join the checked signed chunks from checkpoint 17. -/
private theorem signed644_from_17 :
    AnalyticNumberTheory.JointChebyshev.signedWalk
        (AnalyticNumberTheory.JointChebyshev.gcdStep 96539 107585) signedTicks656 6694
        signed644Cursor17 =
      true := by
  exact
    AnalyticNumberTheory.JointChebyshev.signed_walk_join_end
      (AnalyticNumberTheory.JointChebyshev.gcdStep 96539 107585) signedTicks656 (s :=
      signed644Cursor17) (t := signed644Cursor18) (m := 256) (n := 6438) signed644_chunk_17
      signed644_from_18

/-- Join the checked signed chunks from checkpoint 16. -/
private theorem signed644_from_16 :
    AnalyticNumberTheory.JointChebyshev.signedWalk
        (AnalyticNumberTheory.JointChebyshev.gcdStep 96539 107585) signedTicks656 6950
        signed644Cursor16 =
      true := by
  exact
    AnalyticNumberTheory.JointChebyshev.signed_walk_join_end
      (AnalyticNumberTheory.JointChebyshev.gcdStep 96539 107585) signedTicks656 (s :=
      signed644Cursor16) (t := signed644Cursor17) (m := 256) (n := 6694) signed644_chunk_16
      signed644_from_17

/-- Join the checked signed chunks from checkpoint 15. -/
private theorem signed644_from_15 :
    AnalyticNumberTheory.JointChebyshev.signedWalk
        (AnalyticNumberTheory.JointChebyshev.gcdStep 96539 107585) signedTicks656 7206
        signed644Cursor15 =
      true := by
  exact
    AnalyticNumberTheory.JointChebyshev.signed_walk_join_end
      (AnalyticNumberTheory.JointChebyshev.gcdStep 96539 107585) signedTicks656 (s :=
      signed644Cursor15) (t := signed644Cursor16) (m := 256) (n := 6950) signed644_chunk_15
      signed644_from_16

/-- Join the checked signed chunks from checkpoint 14. -/
private theorem signed644_from_14 :
    AnalyticNumberTheory.JointChebyshev.signedWalk
        (AnalyticNumberTheory.JointChebyshev.gcdStep 96539 107585) signedTicks656 7462
        signed644Cursor14 =
      true := by
  exact
    AnalyticNumberTheory.JointChebyshev.signed_walk_join_end
      (AnalyticNumberTheory.JointChebyshev.gcdStep 96539 107585) signedTicks656 (s :=
      signed644Cursor14) (t := signed644Cursor15) (m := 256) (n := 7206) signed644_chunk_14
      signed644_from_15

/-- Join the checked signed chunks from checkpoint 13. -/
private theorem signed644_from_13 :
    AnalyticNumberTheory.JointChebyshev.signedWalk
        (AnalyticNumberTheory.JointChebyshev.gcdStep 96539 107585) signedTicks656 7718
        signed644Cursor13 =
      true := by
  exact
    AnalyticNumberTheory.JointChebyshev.signed_walk_join_end
      (AnalyticNumberTheory.JointChebyshev.gcdStep 96539 107585) signedTicks656 (s :=
      signed644Cursor13) (t := signed644Cursor14) (m := 256) (n := 7462) signed644_chunk_13
      signed644_from_14

/-- Join the checked signed chunks from checkpoint 12. -/
private theorem signed644_from_12 :
    AnalyticNumberTheory.JointChebyshev.signedWalk
        (AnalyticNumberTheory.JointChebyshev.gcdStep 96539 107585) signedTicks656 7974
        signed644Cursor12 =
      true := by
  exact
    AnalyticNumberTheory.JointChebyshev.signed_walk_join_end
      (AnalyticNumberTheory.JointChebyshev.gcdStep 96539 107585) signedTicks656 (s :=
      signed644Cursor12) (t := signed644Cursor13) (m := 256) (n := 7718) signed644_chunk_12
      signed644_from_13

/-- Join the checked signed chunks from checkpoint 11. -/
private theorem signed644_from_11 :
    AnalyticNumberTheory.JointChebyshev.signedWalk
        (AnalyticNumberTheory.JointChebyshev.gcdStep 96539 107585) signedTicks656 8230
        signed644Cursor11 =
      true := by
  exact
    AnalyticNumberTheory.JointChebyshev.signed_walk_join_end
      (AnalyticNumberTheory.JointChebyshev.gcdStep 96539 107585) signedTicks656 (s :=
      signed644Cursor11) (t := signed644Cursor12) (m := 256) (n := 7974) signed644_chunk_11
      signed644_from_12

/-- Join the checked signed chunks from checkpoint 10. -/
private theorem signed644_from_10 :
    AnalyticNumberTheory.JointChebyshev.signedWalk
        (AnalyticNumberTheory.JointChebyshev.gcdStep 96539 107585) signedTicks656 8486
        signed644Cursor10 =
      true := by
  exact
    AnalyticNumberTheory.JointChebyshev.signed_walk_join_end
      (AnalyticNumberTheory.JointChebyshev.gcdStep 96539 107585) signedTicks656 (s :=
      signed644Cursor10) (t := signed644Cursor11) (m := 256) (n := 8230) signed644_chunk_10
      signed644_from_11

/-- Join the checked signed chunks from checkpoint 9. -/
private theorem signed644_from_9 :
    AnalyticNumberTheory.JointChebyshev.signedWalk
        (AnalyticNumberTheory.JointChebyshev.gcdStep 96539 107585) signedTicks656 8742
        signed644Cursor9 =
      true := by
  exact
    AnalyticNumberTheory.JointChebyshev.signed_walk_join_end
      (AnalyticNumberTheory.JointChebyshev.gcdStep 96539 107585) signedTicks656 (s :=
      signed644Cursor9) (t := signed644Cursor10) (m := 256) (n := 8486) signed644_chunk_9
      signed644_from_10

/-- Join the checked signed chunks from checkpoint 8. -/
private theorem signed644_from_8 :
    AnalyticNumberTheory.JointChebyshev.signedWalk
        (AnalyticNumberTheory.JointChebyshev.gcdStep 96539 107585) signedTicks656 8998
        signed644Cursor8 =
      true := by
  exact
    AnalyticNumberTheory.JointChebyshev.signed_walk_join_end
      (AnalyticNumberTheory.JointChebyshev.gcdStep 96539 107585) signedTicks656 (s :=
      signed644Cursor8) (t := signed644Cursor9) (m := 256) (n := 8742) signed644_chunk_8
      signed644_from_9

/-- Join the checked signed chunks from checkpoint 7. -/
private theorem signed644_from_7 :
    AnalyticNumberTheory.JointChebyshev.signedWalk
        (AnalyticNumberTheory.JointChebyshev.gcdStep 96539 107585) signedTicks656 9254
        signed644Cursor7 =
      true := by
  exact
    AnalyticNumberTheory.JointChebyshev.signed_walk_join_end
      (AnalyticNumberTheory.JointChebyshev.gcdStep 96539 107585) signedTicks656 (s :=
      signed644Cursor7) (t := signed644Cursor8) (m := 256) (n := 8998) signed644_chunk_7
      signed644_from_8

/-- Join the checked signed chunks from checkpoint 6. -/
private theorem signed644_from_6 :
    AnalyticNumberTheory.JointChebyshev.signedWalk
        (AnalyticNumberTheory.JointChebyshev.gcdStep 96539 107585) signedTicks656 9510
        signed644Cursor6 =
      true := by
  exact
    AnalyticNumberTheory.JointChebyshev.signed_walk_join_end
      (AnalyticNumberTheory.JointChebyshev.gcdStep 96539 107585) signedTicks656 (s :=
      signed644Cursor6) (t := signed644Cursor7) (m := 256) (n := 9254) signed644_chunk_6
      signed644_from_7

/-- Join the checked signed chunks from checkpoint 5. -/
private theorem signed644_from_5 :
    AnalyticNumberTheory.JointChebyshev.signedWalk
        (AnalyticNumberTheory.JointChebyshev.gcdStep 96539 107585) signedTicks656 9766
        signed644Cursor5 =
      true := by
  exact
    AnalyticNumberTheory.JointChebyshev.signed_walk_join_end
      (AnalyticNumberTheory.JointChebyshev.gcdStep 96539 107585) signedTicks656 (s :=
      signed644Cursor5) (t := signed644Cursor6) (m := 256) (n := 9510) signed644_chunk_5
      signed644_from_6

/-- Join the checked signed chunks from checkpoint 4. -/
private theorem signed644_from_4 :
    AnalyticNumberTheory.JointChebyshev.signedWalk
        (AnalyticNumberTheory.JointChebyshev.gcdStep 96539 107585) signedTicks656 10022
        signed644Cursor4 =
      true := by
  exact
    AnalyticNumberTheory.JointChebyshev.signed_walk_join_end
      (AnalyticNumberTheory.JointChebyshev.gcdStep 96539 107585) signedTicks656 (s :=
      signed644Cursor4) (t := signed644Cursor5) (m := 256) (n := 9766) signed644_chunk_4
      signed644_from_5

/-- Join the checked signed chunks from checkpoint 3. -/
private theorem signed644_from_3 :
    AnalyticNumberTheory.JointChebyshev.signedWalk
        (AnalyticNumberTheory.JointChebyshev.gcdStep 96539 107585) signedTicks656 10278
        signed644Cursor3 =
      true := by
  exact
    AnalyticNumberTheory.JointChebyshev.signed_walk_join_end
      (AnalyticNumberTheory.JointChebyshev.gcdStep 96539 107585) signedTicks656 (s :=
      signed644Cursor3) (t := signed644Cursor4) (m := 256) (n := 10022) signed644_chunk_3
      signed644_from_4

/-- Join the checked signed chunks from checkpoint 2. -/
private theorem signed644_from_2 :
    AnalyticNumberTheory.JointChebyshev.signedWalk
        (AnalyticNumberTheory.JointChebyshev.gcdStep 96539 107585) signedTicks656 10534
        signed644Cursor2 =
      true := by
  exact
    AnalyticNumberTheory.JointChebyshev.signed_walk_join_end
      (AnalyticNumberTheory.JointChebyshev.gcdStep 96539 107585) signedTicks656 (s :=
      signed644Cursor2) (t := signed644Cursor3) (m := 256) (n := 10278) signed644_chunk_2
      signed644_from_3

/-- Join the checked signed chunks from checkpoint 1. -/
private theorem signed644_from_1 :
    AnalyticNumberTheory.JointChebyshev.signedWalk
        (AnalyticNumberTheory.JointChebyshev.gcdStep 96539 107585) signedTicks656 10790
        signed644Cursor1 =
      true := by
  exact
    AnalyticNumberTheory.JointChebyshev.signed_walk_join_end
      (AnalyticNumberTheory.JointChebyshev.gcdStep 96539 107585) signedTicks656 (s :=
      signed644Cursor1) (t := signed644Cursor2) (m := 256) (n := 10534) signed644_chunk_1
      signed644_from_2

/-- Check the section 132 deficit with the previously certified initial state. -/
private theorem signed656_check :
    AnalyticNumberTheory.JointChebyshev.signedWalk
        (AnalyticNumberTheory.JointChebyshev.gcdStep 96539 107585) signedTicks656 11046
        signedStart644 =
      true := by
  exact
    AnalyticNumberTheory.JointChebyshev.signed_walk_join_end
      (AnalyticNumberTheory.JointChebyshev.gcdStep 96539 107585) signedTicks656 (s :=
      signedStart644) (t := signed644Cursor1) (m := 256) (n := 10790) signed644_chunk_0
      signed644_from_1

/-- The existing joint estimates supply the initial certified scalar state. -/
private theorem signed644_start_valid :
    AnalyticNumberTheory.JointChebyshev.Valid signedStart644 := by
  have h₁ :=
    (AnalyticNumberTheory.JointChebyshev.joined3500To41539
        AnalyticNumberTheory.JointChebyshev.prefix3500.1).1
  have h₂ := (AnalyticNumberTheory.JointChebyshev.joined41539To81539 h₁).1
  have h₃ := (AnalyticNumberTheory.JointChebyshev.batch81539 h₂).1
  have h₄ := (AnalyticNumberTheory.JointChebyshev.batch86539 h₃).1
  exact (AnalyticNumberTheory.JointChebyshev.batch91539 h₄).1

/-- At a real argument in the squared-radius range, the ceiling selects
the certified unit interval and hence the lower bound in ticks. -/
private theorem signed644_of_ceil {x : ℝ} (hl : 99856 ≤ x) (hu : x ≤ 103684) :
    (signedTicks644 ⌈x⌉₊ : ℝ) / AnalyticNumberTheory.JointChebyshev.scale ≤
      Chebyshev.psi x - x := by
  have hn : (96539 : ℕ) ≤ ⌈x⌉₊ :=
    Nat.cast_le.mp ((show (96539 : ℝ) ≤ 99856 by norm_num only).trans (hl.trans (Nat.le_ceil x)))
  have hm : ⌈x⌉₊ ≤ 103684 := Nat.ceil_le.mpr hu
  have hx : ((⌈x⌉₊ - 1 : ℕ) : ℝ) ≤ x :=
    (Nat.cast_le.mpr (Nat.sub_le_of_le_add (Nat.ceil_le_floor_add_one x))).trans
      (Nat.floor_le (by linarith only [hl]))
  have h :=
    AnalyticNumberTheory.JointChebyshev.signed_walk_sound signedTicks656 11046 signedStart644
      signed644_start_valid (by decide) (by decide) (by decide) signed656_check _ hn
      (hm.trans_lt (by decide : 103684 < 107585)) x hx (Nat.le_ceil x)
  simpa only [signedTicks656, ite_eq_left hm] using h

private theorem signed_of_ceil {x : ℝ} (hl : 99856 ≤ x) (hu : x ≤ 103684) {D : ℝ}
    (hD : D ≤ (signedTicks644 ⌈x⌉₊ : ℝ) / AnalyticNumberTheory.JointChebyshev.scale) :
    D ≤ Chebyshev.psi x - x := by exact hD.trans (signed644_of_ceil hl hu)

/-- One signed Chebyshev walk covers the four section 122 radius rows.
Bounds are for real arguments, including the fractional shared endpoints. -/
theorem quarter_psi_signed_rows_644 :
    (∀ r ∈ Set.Icc 316 320, -36.080 ≤ Chebyshev.psi (r ^ 2) - r ^ 2) ∧
      (∀ r ∈ Set.Icc 320 (1287 / 4), -20.780 ≤ Chebyshev.psi (r ^ 2) - r ^ 2) ∧
      (∀ r ∈ Set.Icc (1287 / 4) (1609 / 5), -32.670 ≤ Chebyshev.psi (r ^ 2) - r ^ 2) ∧
      (∀ r ∈ Set.Icc (1609 / 5) 322, -21.580 ≤ Chebyshev.psi (r ^ 2) - r ^ 2) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro r hr
    have ha := pow_le_pow_left₀ (by norm_num only : (0 : ℝ) ≤ 316) hr.1 2
    have hu := pow_le_pow_left₀ ((by norm_num only : (0 : ℝ) ≤ 316).trans hr.1) hr.2 2
    have hx : 99856 ≤ r ^ 2 := by linarith only [ha]
    have hy : r ^ 2 ≤ 102400 := by linarith only [hu]
    apply signed_of_ceil (by linarith only [hx]) (by linarith only [hy])
    let n := ⌈r ^ 2⌉₊
    change _ ≤ (signedTicks644 n : ℝ) / AnalyticNumberTheory.JointChebyshev.scale
    have hn : 99856 ≤ n := Nat.cast_le.mp (hx.trans (Nat.le_ceil _))
    have hm : n ≤ 102400 := Nat.ceil_le.mpr hy
    by_cases h : n < 102400
    · simp only [signedTicks644, ite_eq_right (not_lt_of_ge hn), ite_eq_left h]
      norm_num only [AnalyticNumberTheory.JointChebyshev.scale]
    have h' := hm.trans (by decide : 102400 ≤ 103524)
    simp only [signedTicks644, ite_eq_right (not_lt_of_ge hn), ite_eq_right h, ite_eq_left h']
    norm_num only [AnalyticNumberTheory.JointChebyshev.scale]
  · intro r hr
    have ha := pow_le_pow_left₀ (by norm_num only : (0 : ℝ) ≤ 320) hr.1 2
    have hu := pow_le_pow_left₀ ((by norm_num only : (0 : ℝ) ≤ 320).trans hr.1) hr.2 2
    have hx : 102400 ≤ r ^ 2 := by linarith only [ha]
    have hy : r ^ 2 ≤ 103524 := by linarith only [hu]
    apply signed_of_ceil (by linarith only [hx]) (by linarith only [hy])
    let n := ⌈r ^ 2⌉₊
    change _ ≤ (signedTicks644 n : ℝ) / AnalyticNumberTheory.JointChebyshev.scale
    have hn : 102400 ≤ n := Nat.cast_le.mp (hx.trans (Nat.le_ceil _))
    have hm : n ≤ 103524 := Nat.ceil_le.mpr hy
    have H : 99856 ≤ n := (by decide : 99856 ≤ 102400).trans hn
    simp only [signedTicks644, ite_eq_right (not_lt_of_ge H), ite_eq_right (not_lt_of_ge hn),
      ite_eq_left hm]
    norm_num only [AnalyticNumberTheory.JointChebyshev.scale]
  · intro r hr
    have ha := pow_le_pow_left₀ (by norm_num only : (0 : ℝ) ≤ 1287 / 4) hr.1 2
    have hu := pow_le_pow_left₀ ((by norm_num only : (0 : ℝ) ≤ 1287 / 4).trans hr.1) hr.2 2
    have hx : 103523.0625 ≤ r ^ 2 := by linarith only [ha]
    have hy : r ^ 2 ≤ 103556 := by linarith only [hu]
    apply signed_of_ceil (by linarith only [hx]) (by linarith only [hy])
    let n := ⌈r ^ 2⌉₊
    change _ ≤ (signedTicks644 n : ℝ) / AnalyticNumberTheory.JointChebyshev.scale
    have hn : 103524 ≤ n := by
      apply Nat.succ_le_of_lt
      exact Nat.cast_lt.mp (show (103523 : ℝ) < n by linarith only [hx, Nat.le_ceil (r ^ 2)])
    have H : ¬n < 99856 := not_lt_of_ge ((by decide : 99856 ≤ 103524).trans hn)
    have J : ¬n < 102400 := not_lt_of_ge ((by decide : 102400 ≤ 103524).trans hn)
    by_cases h : n ≤ 103524
    · simp only [signedTicks644, ite_eq_right H, ite_eq_right J, ite_eq_left h]
      norm_num only [AnalyticNumberTheory.JointChebyshev.scale]
    by_cases hh : n < 103556
    · simp only [signedTicks644, ite_eq_right H, ite_eq_right J, ite_eq_right h, ite_eq_left hh]
      norm_num only [AnalyticNumberTheory.JointChebyshev.scale]
    simp only [signedTicks644, ite_eq_right H, ite_eq_right J, ite_eq_right h, ite_eq_right hh]
    norm_num only [AnalyticNumberTheory.JointChebyshev.scale]
  · intro r hr
    have ha := pow_le_pow_left₀ (by norm_num only : (0 : ℝ) ≤ 1609 / 5) hr.1 2
    have hu := pow_le_pow_left₀ ((by norm_num only : (0 : ℝ) ≤ 1609 / 5).trans hr.1) hr.2 2
    have hx : 103555.24 ≤ r ^ 2 := by linarith only [ha]
    have hy : r ^ 2 ≤ 103684 := by linarith only [hu]
    apply signed_of_ceil (by linarith only [hx]) (by linarith only [hy])
    let n := ⌈r ^ 2⌉₊
    change _ ≤ (signedTicks644 n : ℝ) / AnalyticNumberTheory.JointChebyshev.scale
    have hn : 103556 ≤ n := by
      apply Nat.succ_le_of_lt
      exact Nat.cast_lt.mp (show (103555 : ℝ) < n by linarith only [hx, Nat.le_ceil (r ^ 2)])
    have H : ¬n < 99856 := not_lt_of_ge ((by decide : 99856 ≤ 103556).trans hn)
    have J : ¬n < 102400 := not_lt_of_ge ((by decide : 102400 ≤ 103556).trans hn)
    have K : ¬n ≤ 103524 := not_le_of_gt ((by decide : 103524 < 103556).trans_le hn)
    simp only [signedTicks644, ite_eq_right H, ite_eq_right J, ite_eq_right K,
      ite_eq_right (not_lt_of_ge hn)]
    norm_num only [AnalyticNumberTheory.JointChebyshev.scale]

/-- For real arguments from 103684 to 107584, the signed Chebyshev
deficit is bounded below by -70.4. -/
theorem quarter_psi_signed_656 {x : ℝ} (hl : 103684 ≤ x) (hu : x ≤ 107584) :
    -70.4 ≤ Chebyshev.psi x - x := by
  have hn : (103684 : ℕ) ≤ ⌈x⌉₊ := Nat.cast_le.mp (hl.trans (Nat.le_ceil x))
  have hm : ⌈x⌉₊ ≤ 107584 := Nat.ceil_le.mpr hu
  have hx : ((⌈x⌉₊ - 1 : ℕ) : ℝ) ≤ x :=
    (Nat.cast_le.mpr (Nat.sub_le_of_le_add (Nat.ceil_le_floor_add_one x))).trans
      (Nat.floor_le (by linarith only [hl]))
  have h :=
    AnalyticNumberTheory.JointChebyshev.signed_walk_sound signedTicks656 11046 signedStart644
      signed644_start_valid (by decide) (by decide) (by decide) signed656_check _
      ((by decide : 96539 ≤ 103684).trans hn) (hm.trans_lt (by decide : 107584 < 107585)) x hx
      (Nat.le_ceil x)
  by_cases he : ⌈x⌉₊ ≤ 103684
  · have hEq := le_antisymm he hn
    have ht : signedTicks656 103684 = -21580000000000 := by decide
    rw [hEq, ht] at h
    norm_num only [AnalyticNumberTheory.JointChebyshev.scale, Int.cast_neg, Int.cast_ofNat,
      Nat.cast_ofNat, Nat.reducePow] at h
    linarith only [h]
  · norm_num only [signedTicks656, ite_eq_right he, AnalyticNumberTheory.JointChebyshev.scale,
      Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, Nat.reducePow] at h
    linarith only [h]

end PseudoPrime.PrimeTestBounds.MillerRabin
