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

The solutions derive `psi_lee_nosal` for real `x ≥ 101` from
[`psi_sinc`](Chebyshev/ChebyshevSolution.lean#L35) using
[`psi_lee_nosal_of_sinc`](../PseudoPrime/AnalyticNumberTheory/RiemannZeta/PsiSincOptimal.lean#L114).
For real `x ≥ 2657`, `theta_lee_nosal` follows from
[`theta_sinc`](Chebyshev/ChebyshevSolution.lean#L55) using
[`theta_lee_nosal_of_sinc`](../PseudoPrime/AnalyticNumberTheory/ThetaLeeNosal/Bound.lean#L93).
Both proofs keep the first term of the minimum and drop its nonnegative saving.

For the next six bounds, let $L=\log x$ and $E_f(x)=\vert f(x)-x\vert/\sqrt{x}$. Write

$$
F(L)=\frac{L(L-\log L)}{8\pi},\qquad
B_b(L)=\frac{L(L-4\log L+b)}{8\pi}.
$$

The [global solutions](Chebyshev/ChebyshevSolution.lean) supply RH to
[`psi_sinc_optimal_of_RH`](../PseudoPrime/AnalyticNumberTheory/RiemannZeta/OptimalBound.lean#L35)
and `theta_sinc_of_RH`. The bounds hold for every real $x$ in the stated range.

| Theorem | Function | Range | Upper bound for $E_f(x)$ |
| --- | --- | --- | --- |
| [`psi_sinc`](Chebyshev/ChebyshevCriterion.lean#L25) | $\psi$ | $x \ge 101$ | $\min(F(L)-\delta_*,B_{b_*}(L))$ |
| [`theta_sinc`](Chebyshev/ChebyshevCriterion.lean#L44) | $\theta$ | $x \ge 2657$ | $\min(F(L)-0.035,B_{9.25}(L))$ |

The largest constant that can be subtracted from $F(L)$ for $\psi$ on $x \ge 101$ is

$$
\delta_* = F(\log 223)-\frac{223-\psi(222)}{\sqrt{223}},
\qquad 0.029968392493 < \delta_* < 0.029968392495.
$$

As $x$ approaches 223 from the left, $\psi(x)=\psi(222)$ and $F(L)-E_\psi(x)$ tends to
$\delta_*$. The same limit forces the least admissible constant in the second term,

$$
b_* = 3\log\log 223-\frac{8\pi\delta_*}{\log 223},
\qquad 4.923884300069438785 < b_* < 4.923884300069438786.
$$

The statement uses the exact expression. The
[necessity proof](../PseudoPrime/AnalyticNumberTheory/RiemannZeta/PsiSincOptimal.lean#L61)
does not require RH. Under RH, the
[least-constant theorem](../PseudoPrime/AnalyticNumberTheory/RiemannZeta/OptimalBound.lean#L44)
shows that the bound holds at this value. Compared with 6.598, the second term decreases
by $(6.598-b_*)L/(8\pi)$, while the first term stays unchanged.
The [proof](../doc/Chebyshev.md) uses triangular averages, a short-interval sieve
and five phase grids with up to 5500 conjugate pairs of zeros.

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
