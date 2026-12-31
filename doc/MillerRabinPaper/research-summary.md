# Research summary

## From a subgroup theorem to a primality test

This project began with the author and AI working together to formalize results from [Lamzouri, Li and Soundararajan (LLS)](https://arxiv.org/abs/1309.3595v3) in Lean. The [formalization](../LLSPaperStatements.md) of Theorem 1.1 led to a question about deterministic Miller–Rabin testing. For an odd composite $n$, how far must we search the primes to find a base that rejects $n$?

In September 2026 the project used OpenAI Codex to formalize a proper subgroup of the units modulo $n$ containing every passing residue class. A prime outside it must reject $n$. Write $L = \ln n$. For $n \ge 3000$, a prime factor below $L^2$ already rejects $n$. If no such factor exists, the second part of LLS Theorem 1.1 gives a rejecting prime at most $L^2$ under the generalized Riemann hypothesis (GRH). A finite check covers the smaller odd composites.

This reduced the cutoff from Bach's $2L^2$ to $L^2$. The research then turned to lowering $C$ in $\max(2,C L^2)$ under GRH. The global quadratic bound reaches $C = 0.27006127589021$. Gaussian and logarithmic corrections lower it on different ranges.

## Why three characters matter

Replacing the modulus by a divisor at most $\sqrt n$ can reduce the coefficient to $1/4$, provided that a proper subgroup still contains all the passing classes.

For a uniform Korselt triple $n=pqr$ with $p < q < r$, the passing bases project onto the units at each prime. At modulus $pq$ they lie in the kernel of a nonprincipal quadratic character. Thus $pq$ is the smallest divisor at which a proper subgroup contains all passing bases. Since $r-1$ divides $pq-1$, we have $pq > r$ and hence $pq > \sqrt n$. Even the smallest pair gives $(\ln(pq))^2 > L^2/4$. When the three prime logarithms are close, the coefficient is near $4/9$.

The project used three quadratic characters, one per pair. Their conductors multiply to $n^2$. All three take the value $1$ on a passing prime and its powers. At any other prime power their values multiply to $1$ if the prime is coprime to $n$. If the prime divides $n$, two values vanish. Either way their average is at least $-1/3$. This reduces the possible loss from untested primes. In October and November Codex formalized a joint comparison of the three weighted prime-power sums, reaching a coefficient of $0.28$ for $L \ge 8$.

In November the author focused the search for possible counterexamples to the quarter-square bound on these triples. In December a staircase kernel and a fixed cutoff extended the Lean proof of the quarter-square bound from $L \le 663$ to $L \le 679.09025$. A separate numerical study reaches $724.590777383930$ subject to earlier estimates and exclusions on the locations of conjugate zero pairs. The proof leaves open the case of uniform triples beyond the formal range.

## Why the zero count matters

The logarithmic correction uses 136 ordinary intervals for one character and 790 for total weight three, with 105 in common. In two exceptional regions, the ordinary test covers 18 of 23 intervals for uniform triples. On the remaining five, discarding the zero sum in the explicit formula loses too much. Codex excluded a central zero and used the parity of the remaining count in a symmetric band. In one case two estimates put that count in $[46.1,47]$, which contains no even integer. This parity argument made it possible to complete the logarithmically corrected criterion on December 17.

## Discharging the GRH assumption

The analytic proofs assume GRH. In November 2026 [Levent Alpöge of Anthropic, working with Claude](https://alpo.ge/remark.pdf), released Lean proofs of RH and GRH for Dirichlet $L$-functions. A [shorter formalization](https://github.com/lsernau/grh-lean) followed. In December [OpenAI released Lean proofs](https://github.com/openai/math/blob/main/lean/docs/384.md) of the extended Riemann hypothesis for Dedekind zeta functions and GRH for primitive Dirichlet characters.

On December 15 the project used [OpenAI's theorem](https://github.com/openai/math/blob/main/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/FormalConjectures.lean) to discharge GRH in the four primality criteria then available. Their cutoffs stayed the same. The [conversion in the public solution](shared/generated/grh.lean.txt) identifies OpenAI's exclusion of trivial zeros with the library's zero condition. The base-nine criterion and the four main theorems pass the resulting proof to the library. The bit-length criterion uses Main Theorem 1.3.

## An integer cutoff and its checks

For an odd integer $n$ with $2^{k-1} < n < 2^k$, the inequality $0.27006127589021(\ln 2)^2 < 0.13$ gives the cutoff $V_k = \max(2,\lfloor 0.13k^2 \rfloor)$. At 128 bits a full run tests 1836 prime bases by Bach, 993 by LLS, 320 by this integer rule and 223 by the logarithmic correction.

The [Lean proof of Proposition 9.1](shared/generated/prime_millerRabin_criterion_of_lt_two_pow.lean.txt) derives the integer-only rule from Main Theorem 1.3. The upper bit-length bound converts the real cutoff to an integer. The lower bound implies $0.13k^2 < n$ even before rounding down, so $V_k < n$ for every such odd input. Codex wrote a short implementation using binary exponentiation and compared it with a sieve on all 499999 odd inputs from 3 through 999999. A second implementation using Python's modular power function agreed on the first rejecting prime for every composite in that range. These checks test the code. The argument for all input lengths is in Section 9.5.1.

To avoid sieving, the author proposed enumerating bases by their residues modulo 30. Codex showed why any set of bases from 2 through $V_k$ containing every required prime gives the same decision. Enumerating the eight reduced residue classes after the small primes avoids a sieve and increases the full count at 128 bits from 320 to 570. An independent sieve agreed with this test on all nonnegative integers below $2^{20}$, including the first bit length for which the list contains 49.

Codex derived the [classical passing-base count](https://arxiv.org/pdf/1308.0880#page=4) and explained why passing bases generate the entire equal-sign subgroup for uniform triples. At $29341$ the bases $2$ and $6$ pass, yet their quotient $3$ rejects. The review compared the formula with direct testing of 1,655,108 input-base pairs for all odd composites below 3000 and checked the group orders at $8911$, $29341$ and $410041$. These are finite checks of the paper arguments.

Requiring a unique minimizing formula failed at 932 bits. The finite and Gaussian bounds actually agree from 932 through 949 bits. The comparison allows ties and verifies a unique integer cutoff by enclosing the minimum between rational endpoints. Codex checked every bit length from 2 to 43693. Beyond that point only the quadratic expression is needed.

## Further bounds and independent computations

Applying the Chebyshev estimate for $\psi$ at a jump of the weight lowers the global coefficient to $0.27006127588995$ on paper. This estimate fell short of $0.27$ through $L = 300000$. Büthe's finite-range estimate supplied the missing inequality. The project used Codex (GPT-6) to derive Corollaries 9.1 and 9.2 on paper and write the rational checks.

Adding the two corollaries to the four main criteria first lowers the common integer cutoff at 25891 bits. That change saves no prime bases. Codex counted the primes in the difference interval and found the first saving at 25893 bits, where a full run saves two tests. Section 9.7 gives the nine integer increases needed to cover earlier bounds when the quadratic coefficient drops. Using the global corollary skips two steps and lowers the third increase from 63 to 32. The final increase of 7198367 agrees with the threshold in the formalization.

Codex used Python 3.14.6 and rational interval arithmetic to recompute 1082 integer sums from 39 staircases, check the coverage of 1002 middle intervals and compare the 111 coefficient rows. The first calculation assumes the tail and gamma corrections. Bounds within intervals with a moving cutoff are also inputs. For the five exceptional intervals a separate calculation starts from 1600 heights per staircase and two root brackets. It encloses the gamma terms and evaluates both signed kernels at 16459 prime powers. All ten sums exceed the bounds used in the proof.

The distribution of least witnesses below $2^{64}$ uses the [archived tables of Feitsma and Galway](https://web.archive.org/web/20261029105552/https://www.cecm.sfu.ca/Pseudoprimes/index-2-to-64.html) and [Izykowski's page](https://miller-rabin.appspot.com/). The `readme.txt` in the ZIP linked by Izykowski explains that the list contains only the strong pseudoprimes from Feitsma and Galway's table of base-2 Fermat pseudoprimes below $2^{64}$. Codex checked the ZIP against the digest on Izykowski's page, reclassified all 31,894,014 listed inputs and matched the saved witness sequence byte for byte. The count rejected at base 2 follows by subtraction from the population computed with the published prime count. The list's completeness remains an external input. The 40 examples with least witness 19 illustrate a distinction in Figure 2. The running maximum jumps from 17 to 23.

The [verification record](verification.json) identifies the Lean 4.37.1 sources used for the six statement comparisons. The axiom audit of December 18, 2026 covers the base-nine criterion and the four main theorems. This account draws on the author's description of the project and dated work logs. No verbatim prompt history was retained. The logs do not identify the model versions used in the early stages.
