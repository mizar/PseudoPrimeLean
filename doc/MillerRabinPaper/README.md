# (ln n)² bound for deterministic Miller–Rabin primality testing

[English paper](MR_Paper_EN.pdf) · [日本語版](MR_Paper_JA.pdf) · [Research summary](research-summary.md) · [再現手順](REPRODUCIBILITY.md)

For odd $n > 1$, put $L=\ln n$. Under Dirichlet GRH, testing the primes through $\max(2,0.27006127589021 L^2)$ suffices to decide primality. The Gaussian and logarithmic corrections can reduce this cutoff. For $L \le 679.09025$, $\max(2,L^2/4)$ also suffices. In the [Lean solution](../../ComparatorChallenges/PrimeMillerRabinWitness/PrimeMillerRabinWitnessSolution.lean) the proof obtains GRH from an external theorem. The public statements have no GRH hypothesis.

## Choose a cutoff by bit length

Let $k$ be a natural number and $n$ an odd integer with $2^{k-1} < n < 2^k$. Proposition 9.1 gives an integer-only rule. Test every prime through $V_k = \max(2, \lfloor 13 k^2/100 \rfloor)$ in order. The first rejection gives the least prime witness. If all tests pass, $n$ is prime. At 128 bits the cutoff is 2129, so a full run tests 320 primes.

Run this [reference implementation](shared/bit_criterion.py) from the repository root with Python 3.9 or later.

```sh
python -B doc/MillerRabinPaper/shared/bit_criterion.py 2039 2047
```

```text
2039: prime, cutoff=15, bases=6, products=102
2047: composite, witness=3, cutoff=15, bases=2, products=36
```

Both inputs have 11 bits. The program counts modular multiplications, including squarings, in left-to-right binary exponentiation and the subsequent squaring chain. It excludes sieving and gcd computations. Section 9.5.1 derives the bound of $2k-4$ products per base.

Section 9.5.1 also gives the smallest common cutoff obtained by evaluating the four main criteria at $k\ln 2$. To compare both cutoffs without running a primality test, use the following command. Both programs use only the standard library.

```sh
python -B doc/MillerRabinPaper/check-arithmetic.py --bits 128 979 980
```

| Bits | Simple cutoff $V_k$ | Selected bound | Cutoff $U_k$ |
| ---: | ---: | :---: | ---: |
| 128 | 2129 | $B_*$ | 1410 |
| 979 | 124597 | $B_{1/4}$ | 115121 |
| 980 | 124852 | $F$ | 115647 |

[Table 14](shared/bit-counts.tex) counts prime bases for eleven bit lengths. At 128 bits the four counts are 1836 for Bach, 993 for Lamzouri–Li–Soundararajan, 320 for the simple rule and 223 for the logarithmic correction. These counts assume no early rejection.

### Count the extra bases when skipping the sieve

Section 9.5.3 uses the same $V_k$. Try the primes below 30 and then all integers above 30 coprime to 30, stopping at $V_k$ in both cases. This covers every required prime. A prime input passes at every additional base since $V_k < n$. At 128 bits, the last candidate is $2129=30\times70+29$. A full run takes $10+8\times70=570$ tests, 250 more than the prime-only rule.

~~~sh
python -B doc/MillerRabinPaper/check-arithmetic.py --wheel
~~~

This checks the integer calculation of $V_k$ at the unsigned 32-bit and 64-bit limits for $k$. It also checks the residue classes, the final partial block and the reuse of the high bits of $n$ as the odd part of $n-1$. The test agrees with an independent sieve on all 1,048,576 inputs from 0 through $2^{20}-1$. The first composite base, 49, enters at 20 bits.

## Verify the five formal criteria

Use a checkout of [PseudoPrimeLean](../../README.md) with Git, PowerShell 7, Lean and Lake. Run all commands below from the repository root. The reviewed sources specify [Lean 4.37.1](../../lean-toolchain). The [Lake manifest](../../lake-manifest.json) pins Mathlib and the external OAI dependency. The verification record checks committed sources. Lake builds files in the working tree, so use the same sources and configuration without local changes for this check.

```powershell
python -B doc/MillerRabinPaper/check-verification.py
pwsh -File ./doc/MillerRabinPaper/verify-lean.ps1
```

The PowerShell command builds the [solution](../../ComparatorChallenges/PrimeMillerRabinWitness/PrimeMillerRabinWitnessSolution.lean) incrementally and checks the axioms of the [five statements](../../ComparatorChallenges/PrimeMillerRabinWitness/PrimeMillerRabinWitnessCriterion.lean). Expect `Verified 5 criteria` and logs under `.tmp/mr-paper-lean-audit/`. The first four rows on page 1 give the bounds above. The fifth gives $2(\log_9 n)^2$. The proofs use GRH, supplied in Lean by an [external theorem](https://github.com/openai/math/blob/main/lean/docs/384.md) through the [conversion in the solution](shared/generated/grh.lean.txt).

The five formal criteria do not include **Proposition 9.1**, derived here from Main Theorem 1.3. **Corollaries 9.1 and 9.2 remain paper proofs.** They give the global coefficient $0.27006127588995$ and the coefficient $0.27$ through $L=300000$, respectively. The finite study in Appendix A has its own hypotheses.

## Reproduce the numerical comparisons

Use Python 3.9 or later with the standard library. Keep assertions enabled. The interval checks read committed Lean data through Git and require no Lean build.

```sh
python -B doc/MillerRabinPaper/check-arithmetic.py
python -B doc/MillerRabinPaper/check-fixed-ranges.py
python -B doc/MillerRabinPaper/check-fixed-short.py
```

1. Check the scalar inequalities, corollary calculations and prime counts. Compare both bit-length rules with a sieve on every odd input from 3 through 999999. Check the first rejecting base against the [Appendix C program](shared/sequence_checks.py) using Python's modular power function. Verify the number of tests and the product bound. Compare its 13 threshold entries and ten uniform triples with the tables and the source data for Figure 2. The published minimality results are inputs.
2. Test all odd composites below 3000. Recompute 955 low and 127 middle integer sums from the heights. Check the interval comparisons, coverage of 1002 middle intervals and the lower bound on the normalized Chebyshev error on $[e^{12.1},10^6]$. The tail and gamma corrections and the estimates inside moving intervals are inputs.
3. In the five intervals requiring parity, enclose the gamma terms and evaluate the two signed sums at all 16459 prime powers. Compare the resulting ten lower bounds with Table 13.

For an exhaustive check of all 43692 bit lengths before the final quadratic range, run `python -B doc/MillerRabinPaper/check-arithmetic.py --all-floors`. The script verifies that the lower and upper rational bounds have the same floor and that $U_k \le V_k$. For $k \ge 43694$ it refines the interval for $\ln 2$ on demand.

### Compare the main criteria with the two corollaries

Section 9.5.2 evaluates the two paper corollaries alongside the four main criteria. The resulting cutoff $W_k$ uses the coefficient $0.27$ for $25891 \le k \le 432808$. The comparison excludes the additional estimates in Appendix A.

~~~sh
python -B doc/MillerRabinPaper/check-arithmetic.py --corollaries
python -B doc/MillerRabinPaper/check-arithmetic.py --corollaries 25890 25891 25893 432808 432809
~~~

The first command counts primes in $(W_k,U_k]$ for [nine bit lengths](shared/bit-corollaries.tex). The integer cutoff first drops at 25891 bits. The first reduction in tests comes at 25893 bits, when the interval contains 86971999 and 86972021. At 432808 bits a full run saves 230734 prime bases. The command also checks each of the next 2710 bit lengths, where only the global corollary applies. The second command prints both cutoffs and their difference for any requested bit lengths.

### Reproduce the cumulative bound

~~~sh
python -B doc/MillerRabinPaper/check-arithmetic.py --tail-steps
~~~

For each of the [nine coefficient changes](shared/cumulative-steps.tex) in Section 9.7, this computes the least integer increase in $\ln N$ from the threshold that makes the new quadratic cover the preceding bound. It checks both that increase and the integer immediately below it. The last increase is 7198367. Minimality concerns this comparison of upper bounds only.

Starting with Corollary 9.1 lets us skip the first two rows and changes the third increase from 63 to 32. The later rows stay the same. The default verification command also compares the nine rows with the committed witness statements and the cumulative bound in Lean.

### Check the passing bases for a fixed input

Run the following command to check the count in Section 4 separately.

~~~sh
python -B doc/MillerRabinPaper/check-arithmetic.py --passing-counts
~~~

For every odd composite $9 \le n < 3000$, the script compares [Monier's formula](https://doi.org/10.1016/0304-3975(80)90007-9) with a direct MR test at each integer base $1 \le a < n$. This covers 1,070 inputs and 1,655,108 pairs. The script also checks all units for three uniform Korselt triples.

| Input | Units | Passing classes | Order of the subgroup they generate |
|---:|---:|---:|---:|
| 8911 | 7128 | 1782 | 1782 |
| 29341 | 25920 | 4050 | 6480 |
| 410041 | 391680 | 56610 | 97920 |

For each triple, all units with three negative Legendre signs pass. Multiplication by one such unit maps the all-positive classes bijectively onto the all-negative classes. This verifies the subgroup description on the three inputs. Sections 4 and 6 give the general arguments on paper.

## Reproduce the least-witness distribution

[Table 17](shared/witness-counts.tex) counts odd composites from 9 through $2^{64}$ by the first prime base at which they fail. The fourth column counts those still passing. The [verification program](check-witness-counts.py) checks all twelve rows, two examples from Figure 2 and a fresh sieve below one million.

```sh
python -B doc/MillerRabinPaper/check-witness-counts.py
```

[Feitsma and Galway's tables at Simon Fraser University](https://web.archive.org/web/20261029105552/https://www.cecm.sfu.ca/Pseudoprimes/index-2-to-64.html) cover all base-2 Fermat pseudoprimes below $2^{64}$. In the annotated file, an `S` in column 2 marks a strong pseudoprime. The entry for 341 is blank in that column and the entry for 2047 has an `S`.

To reproduce Table 17, download `2-SPRP-2-to-64.zip` from the “Links” section of [Wojciech Izykowski's page](https://miller-rabin.appspot.com/). Save the ZIP in the current directory. Its `readme.txt` identifies the list as the subset of Feitsma and Galway's table consisting of strong pseudoprimes to base 2. The page gives the file size (203,889,146 bytes) and SHA-256 digest. The script checks that digest before reading the ZIP.

```sh
python -B doc/MillerRabinPaper/check-witness-counts.py --archive 2-SPRP-2-to-64.zip
```

This rechecks every one of the 31,894,014 listed composites at base 2 and finds its first rejecting prime. It checks the ordered witness sequence, the cumulative records and the overlap with the smaller sieve. For the count rejected at base 2, subtract the list size from $2^{63}-\pi(2^{64})$. The calculation assumes the published list is complete and uses the [prime count in Baillie, Fiori and Wagstaff, Section 2.1](https://homes.cerias.purdue.edu/~ssw/bfw.pdf#page=2). For example, 40 inputs have least witness 19 even though the cumulative maximum skips 19.

## Check the edition

```sh
python -B doc/MillerRabinPaper/check-verification.py
```

[The verification record](verification.json) lists file hashes and the scope of each check. This revision used the committed Lean sources dated 2026-12-27. The build, axiom and external kernel reports are from earlier runs. The [reproduction guide](REPRODUCIBILITY.md) covers the two TeX builds, all four figures, PDF checks and dependencies of the extended numerical study. The [research summary](research-summary.md) describes the role of OpenAI Codex, unsuccessful approaches and the available evidence.

[Project license](../../LICENSE) · [OpenAI math license](https://github.com/openai/math/blob/main/LICENSE)
