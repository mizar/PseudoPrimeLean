# Comparator challenges

Run the challenges from the project root with Lean 4.35's built-in comparator on Linux
with `bwrap` available. Each criterion and its solution repeat the same declarations in
separate modules. The comparator checks them in separate environments; the solution does not
import the criterion. The criterion's `sorry` declarations are comparison placeholders.

The allowed axioms are `propext`, `Quot.sound`, and `Classical.choice`.
The witness and Lee–Nosal statements require no RH or GRH argument. Only the solution
modules import OAI. They use `OAI.NumberTheory.GRH.generalized_riemann_hypothesis` with
`oai_grh_iff_grh` for the witnesses and
`OAI.NumberTheory.ExtendedRiemannHypothesis.riemannHypothesis` for the Lee–Nosal bounds.

## GRH formulations

The [criterion](GRH/GRHCriterion.lean) states four equivalences using the definitions in
[Statements.lean](https://github.com/leanprover-community/riemann-hypothesis/blob/main/src/Statements.lean).
The zeta zero statement is equivalent to ordinary RH. Right-half-plane nonvanishing, open-strip
zeros on the critical line for all characters, and the corresponding primitive-character statement
are each equivalent to GRH for primitive characters. Both modules include the modulus-one
equivalence and the deduction of RH from GRH. The [solution](GRH/GRHSolution.lean) proves the
four comparison targets using the library's GRH equivalences.

```sh
lake comparator --config=ComparatorChallenges/GRH/GRHCriterion.json
```

## Witness and Chebyshev challenges

Compare the four prime-base Miller–Rabin criteria with

```sh
lake comparator --config=ComparatorChallenges/PrimeMillerRabinWitness/PrimeMillerRabinWitnessCriterion.json
```

The [slides](PrimeMillerRabinWitness/PrimeMillerRabinWitnessCriterion.md) show the base-nine
and 0.27006127589021 criteria. Import `ComparatorChallenges` to use all completed solutions.

Compare both odd-prime quadratic witness bounds with

```sh
lake comparator --config=ComparatorChallenges/PrimeQuadraticWitness/PrimeQuadraticWitnessCriterion.json
```

For every odd nonsquare, the solution applies `exists_ne_one_witness_of_odd` and
`exists_neg_one_witness_of_odd` to obtain odd primes with Jacobi symbol different from one
and equal to negative one, respectively. The
[quadratic witness slides](PrimeQuadraticWitness/PrimeQuadraticWitnessCriterion.md) give both bounds.

The extended LLS S1 subgroup bound and S2 nonprincipal-character bound are compared with:

```sh
lake comparator --config=ComparatorChallenges/LLSWitness/LLSWitnessCriterion.json
```

The S1 statement fixes the original correction term and starts at modulus three. The S2 statement
starts at modulus five, allows character value zero, and does not require the witness to be coprime
to the modulus. The [LLS slides](LLSWitness/LLSWitnessCriterion.md) display both statements.

The Chebyshev ψ and θ challenges are split by the status of their solutions. Compare the
completed ψ and θ bounds and lower-endpoint counterexamples with

```sh
lake comparator --config=ComparatorChallenges/Chebyshev/ChebyshevCriterion.json
```

The completed statements `psi_lee_nosal` and `theta_lee_nosal` hold for real `x ≥ 101` and
`x ≥ 2657`, respectively. The solution supplies RH to the library theorems
`psi_lee_nosal_of_RH` and `theta_lee_nosal_of_RH`.

For the next six bounds write `L = log x`, `F(L) = L * (L - log L) / (8π)` and
`B_b(L) = L * (L - 4 log L + b) / (8π)`. Each row bounds the absolute error
divided by `√x` for every real number in the indicated range.

The global solutions supply RH to `psi_sinc_of_RH` and `theta_sinc_of_RH`.

| Theorem | Function | Range | Upper bound |
| --- | --- | --- | --- |
| `psi_sinc` | ψ | x ≥ 101 | min(F(L) − 0.0299, B_8.1(L)) |
| `theta_sinc` | θ | x ≥ 2657 | min(F(L) − 0.035, B_9.25(L)) |

Four further bounds hold unconditionally through one million, including the endpoint.

| Theorem | Function | Interval | Upper bound |
| --- | --- | --- | --- |
| `psi_error_le_716_million` | ψ | [1423, 1000000] | 179/250 |
| `theta_error_le_1938_million` | θ | [2657, 1000000] | 969/500 |
| `psi_lee_nosal_margin_million` | ψ | [101, 1000000] | F(L) − 299/10000 |
| `theta_lee_nosal_margin_million` | θ | [2657, 1000000] | F(L) − 35/1000 |

Compare the open challenges separately with

```sh
lake comparator --config=ComparatorChallenges/Chebyshev/ChebyshevOpenCriterion.json
```

The open challenge states the unconditional ψ error bound `4 / 5` on
`[1423, 36076580711678]` and a strict counterexample at `36076580711678.75`.
Their solution proofs remain `sorry`. The bound on `[1423, 1000000]` is stated separately
and proved using the existing finite certificate.
It also states the unconditional ψ error bound `81 / 100` on `[17, 36076729684088]`
and a strict counterexample at `36076729684088.75`; these proofs remain `sorry`.
The strict counterexamples at `1422.99` and `16.99` are in the completed files. Their proofs
use kernel-checked integer comparisons for least common multiples and rational analytic bounds.
The open challenges also include Büthe's unconditional bound
`|ψ(x) - x| / √x ≤ 47 / 50` for `11 ≤ x ≤ 10^19`.
