/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

import PseudoPrime.PrimeTest.APRCL.CertificateTests.APRCLCertificates
import PseudoPrime.PrimeTest.APRCL.GenerationTests.APRCLGeneration
import PseudoPrime.PrimeTest.APRCL.JsonTests.APRCLJson
import PseudoPrime.PrimeTest.APRCL.KnownDivisorTests.APRCLKnownDivisor
import PseudoPrime.PrimeTest.APRCL.RawInputTests.APRCLRawInputs
import PseudoPrime.PrimeTest.BLS.CertificateTests.BLSCertificates
import PseudoPrime.PrimeTest.MethodDecisionTests.MethodDecisions
import PseudoPrime.PrimeTest.Execution.Tests.PrimalityExecution
import PseudoPrime.PrimeTest.SmallInput.Tests.SmallInput
import PseudoPrime.PrimeTest.SmallInput.JsonTests.SmallInputJson
meta import PseudoPrime.PrimeTest.APRCL.CertificateTests.APRCLCertificates
meta import PseudoPrime.PrimeTest.APRCL.GenerationTests.APRCLGeneration
meta import PseudoPrime.PrimeTest.APRCL.JsonTests.APRCLJson
meta import PseudoPrime.PrimeTest.APRCL.KnownDivisorTests.APRCLKnownDivisor
meta import PseudoPrime.PrimeTest.APRCL.RawInputTests.APRCLRawInputs
meta import PseudoPrime.PrimeTest.BLS.CertificateTests.BLSCertificates
meta import PseudoPrime.PrimeTest.MethodDecisionTests.MethodDecisions
meta import PseudoPrime.PrimeTest.Execution.Tests.PrimalityExecution
meta import PseudoPrime.PrimeTest.SmallInput.Tests.SmallInput
meta import PseudoPrime.PrimeTest.SmallInput.JsonTests.SmallInputJson

/-! # Prime test regressions

Run all suites with `lake env lean --run PseudoPrime/Tests/PrimeTest.lean`.
Append one or more suite names, for example `SmallInput APRCLJson`, to select a subset.
The interpreter loads the test implementations through the meta imports.
-/

public section

/-- Run all primality regressions or the named suites in declaration order.
Reject unknown names before executing any suite. Fail on the first test error. -/
def main (args : List String) : IO Unit := do
  let suites : List (String × IO Unit) :=
    [("APRCLCertificates", PseudoPrime.PrimeTest.APRCL.CertificateTests.run),
      ("APRCLGeneration", PseudoPrime.PrimeTest.APRCL.GenerationTests.run),
      ("APRCLJson", PseudoPrime.PrimeTest.APRCL.JsonTests.run),
      ("APRCLKnownDivisor", PseudoPrime.PrimeTest.APRCL.KnownDivisorTests.run),
      ("APRCLRawInputs", PseudoPrime.PrimeTest.APRCL.RawInputTests.run),
      ("BLSCertificates", PseudoPrime.PrimeTest.BLS.CertificateTests.runInputCertificateRegression),
      ("MethodDecisions", PseudoPrime.PrimeTest.MethodDecisionTests.runTests),
      ("PrimalityExecution", PseudoPrime.PrimeTest.Execution.Tests.runTests),
      ("SmallInput", PseudoPrime.PrimeTest.SmallInput.Tests.run),
      ("SmallInputJson", PseudoPrime.PrimeTest.SmallInput.JsonTests.run)]
  for name in args do
    unless suites.any (fun suite ↦ suite.1 == name) do
      throw (IO.userError s!"Unknown prime test suite: {name}")
  for (name, run) in suites do
    if args.isEmpty || args.contains name then
      run
      IO.println s!"Passed {name}"
