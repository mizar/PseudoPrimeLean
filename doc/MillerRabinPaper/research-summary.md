# Research summary

For an odd composite $n$, how far must we search the primes to find a base at which the strong Miller–Rabin test fails? Write $L=\ln n$. The project lowered the global cutoff from Bach's $2L^2$ to $\max(2,0.27006127589021L^2)$ and found two corrections that improve it on different ranges.

## Why three characters matter

In September 2026 OpenAI Codex formalized a reduction to the least prime outside a proper subgroup containing the passing bases. Under the generalized Riemann hypothesis (GRH), this gives a cutoff of $L^2$ after separate checks for small inputs. Passing to a divisor of $n$ often reduces the coefficient to $1/4$.

For a uniform Korselt triple $n=pqr$ with $p < q < r$, the passing bases project onto the units at each prime. At modulus $pq$ they lie in the kernel of a nonprincipal quadratic character. Thus $pq$ is the smallest divisor at which a proper subgroup contains all passing bases. Since $r-1$ divides $pq-1$, we have $pq > r$ and hence $pq > \sqrt n$. Even the smallest pair gives $(\ln(pq))^2 > L^2/4$. When the three prime logarithms are close, the coefficient is near $4/9$.

The project used three quadratic characters, one per pair. Their conductors multiply to $n^2$. All three take the value $1$ on a passing prime and its powers. At any other prime power their values multiply to $1$ if the prime is coprime to $n$. If the prime divides $n$, two values vanish. Either way their average is at least $-1/3$. This reduces the possible loss from untested primes. In October and November Codex formalized a joint comparison of the three weighted prime-power sums, reaching a coefficient of $0.28$ for $L \ge 8$.

On November 16 the researcher prioritized ruling out counterexamples among these triples. The project has yet to establish $1/4$ for every $L\ge 8$. In December a staircase kernel and a final fixed cutoff extended the formal bound from $663$ to $679.09025$. A separate numerical study reaches $724.590777383930$ subject to earlier estimates and exclusions on the locations of conjugate zero pairs.

## Why the zero count matters

The logarithmic correction uses 136 ordinary intervals for one character and 790 for total weight three, with 105 in common. In two exceptional regions, the ordinary test covers 18 of 23 intervals for uniform triples. On the remaining five, discarding the zero sum in the explicit formula loses too much. Codex excluded a central zero and used the parity of the remaining count in a symmetric band. In one case two estimates put that count in $[46.1,47]$, which contains no even integer. The December 17 log records the completed criterion. The public Lean solutions obtain GRH from an external theorem.

## Review and verification

The researcher asked for a bilingual review, a comparison with Bach and an explanation of Miller's original deterministic intent. Codex (GPT-6) compared prime bases at eleven input lengths. The researcher suggested $\max(2,0.13 k^2)$ as a rule of thumb for a $k$-bit input. Codex verified that rounding the bit-length coefficient up to $0.13$ gives a rigorous cutoff. At 128 bits, full runs take 1836 prime bases by Bach, 993 by Lamzouri, Li and Soundararajan, 320 by the simple rule and 223 by the logarithmic correction.

Proposition 9.1 derives the integer-only rule from Main Theorem 1.3. Codex wrote a short implementation using binary exponentiation and compared it with a sieve on all 499999 odd inputs from 3 through 999999. A second implementation using Python's modular power function agreed on the first rejecting prime for every composite in that range. These checks test the code. The argument for all input lengths is in Section 9.5.1.

The researcher proposed enumerating bases by their residues modulo 30. Codex showed why any set of bases from 2 through $V_k$ containing every required prime gives the same decision. Enumerating the eight reduced residue classes after the small primes avoids a sieve and increases the full count at 128 bits from 320 to 570. An independent sieve agreed with this test on all nonnegative integers below $2^{20}$, including the first bit length for which the list contains 49.

In the bilingual review, Codex derived the [classical passing-base count](https://arxiv.org/pdf/1308.0880#page=4) and explained why passing bases generate the entire equal-sign subgroup for uniform triples. At $29341$ the bases $2$ and $6$ pass, yet their quotient $3$ rejects. The review compared the formula with direct testing of 1,655,108 input-base pairs for all odd composites below 3000 and checked the group orders at $8911$, $29341$ and $410041$. These are finite checks of the paper arguments.

Requiring a unique minimizing formula failed at 932 bits. The finite and Gaussian bounds actually agree from 932 through 949 bits. The revised comparison allows ties and verifies a unique integer cutoff by enclosing the minimum between rational endpoints. Codex checked every bit length from 2 to 43693. Beyond that point only the quadratic expression is needed.

The researcher also identified sharper Chebyshev estimates. Applying the estimate for $\psi$ at a jump of the weight lowers the global coefficient to $0.27006127588995$ on paper. It fell short of $0.27$ through $L=300000$. Büthe's finite-range estimate supplied the missing inequality. Both corollaries still await Lean formalization.

Adding the two corollaries to the four main criteria first lowers the common integer cutoff at 25891 bits. That change saves no prime bases. Codex counted the primes in the difference interval and found the first saving at 25893 bits, where a full run saves two tests. In Section 9.7 the review also determined the nine integer increases needed to cover earlier bounds when the quadratic coefficient drops. Using the global corollary skips two steps and lowers the third increase from 63 to 32. The final increase of 7198367 agrees with the threshold in the formalization.

Codex used Python 3.14.6 and rational interval arithmetic to recompute 1082 integer sums from 39 staircases, check the coverage of 1002 middle intervals and compare the 111 coefficient rows. The first calculation assumes the tail and gamma corrections. Bounds within intervals with a moving cutoff are also inputs. For the five exceptional intervals a separate calculation starts from 1600 heights per staircase and two root brackets. It encloses the gamma terms and evaluates both signed kernels at 16459 prime powers. All ten sums exceed the bounds used in the proof.

The researcher identified a distribution from an earlier explanation of Miller's test and pointed to the [archived tables of Feitsma and Galway](https://web.archive.org/web/20261029105552/https://www.cecm.sfu.ca/Pseudoprimes/index-2-to-64.html) and [Izykowski's page](https://miller-rabin.appspot.com/). The `readme.txt` in the ZIP linked by Izykowski explains that the list contains only the strong pseudoprimes from Feitsma and Galway's table of base-2 Fermat pseudoprimes below $2^{64}$. Codex checked the ZIP against the digest on Izykowski's page, reclassified all 31,894,014 listed inputs and matched the saved witness sequence byte for byte. The count rejected at base 2 follows by subtraction from the population computed with the published prime count. The list's completeness remains an external input. The 40 examples with least witness 19 illustrate a distinction in Figure 2. The running maximum jumps from 17 to 23.

The review used sources committed by December 27, 2026, specifying Lean 4.37.1. The build and axiom reports come from earlier work. This revision did not run Lean. This account draws on a dated project log and the researcher's requests for the current revision. No separate prompt history was kept. Earlier model versions are undocumented.
