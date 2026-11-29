---
marp: true
theme: default
size: 16:9
math: mathjax
paginate: true
title: "Equivalent formulations of GRH"
header: "Equivalent Formulations of GRH and How They Imply RH"
style: |
  section { background: #fff; color: #172638; font-family: Arial, sans-serif; font-size: 24px; padding: 48px 64px; }
  h1 { color: #176875; font-size: 39px; }
  h2 { color: #176875; font-size: 28px; }
  header { left: 64px; top: 24px; color: #435969; font-size: 16px; }
  section p, section li { line-height: 1.3; }
  section mjx-container[display="true"] { margin: .55em 0 !important; }
  a { color: #176875; }
  code { font-size: .8em; }
  .proof-note { margin-top: 1.2em; font-size: 17px; color: #435969; }
---

# Equivalent formulations of GRH

GRH is the **generalized Riemann hypothesis** for Dirichlet $L$-functions.

The Lean formalization proves that all four statements are equivalent.

| Slide | Formulation | Domain |
| ---: | --- | --- |
| 2 | Nontrivial zeros of primitive characters | The whole complex plane |
| 3 | Open-strip zeros of primitive characters | $0 < \mathrm{Re}(s) < 1$ |
| 4 | Open-strip zeros of all characters | $0 < \mathrm{Re}(s) < 1$ |
| 5 | Nonvanishing right of the critical line | $\mathrm{Re}(s) > 1/2$, with one exception |

Slide 6 shows how each formulation implies the Riemann hypothesis (RH) by taking modulus $N=1$.

Throughout, $N$ is a positive integer and $\chi$ is a complex Dirichlet character modulo $N$. We write $L(s,\chi)$ for Mathlib's `DirichletCharacter.LFunction χ s`.

---

# Nontrivial zeros of primitive characters

The library's `GeneralizedRiemannHypothesis` says that for every primitive $\chi$ and every $s\in\mathbb C$,

$$
L(s,\chi)=0,\quad s\notin T_\chi
\quad\Longrightarrow\quad \mathrm{Re}(s)=\frac12.
$$

The excluded set $T_\chi$ is determined by the modulus and parity.

$$
T_\chi=
\begin{cases}
\lbrace-2,-4,-6,\ldots\rbrace & N=1,\\
\lbrace0,-2,-4,\ldots\rbrace & N>1,\ \chi(-1)=1,\\
\lbrace-1,-3,-5,\ldots\rbrace & N>1,\ \chi(-1)=-1.
\end{cases}
$$

<div class="proof-note">

Lean definitions `GeneralizedRiemannHypothesis` and `dirichletTrivialZeros` in [Definition.lean](../../PseudoPrime/AnalyticNumberTheory/GRH/Definition.lean).

</div>

---

# Open-strip zeros of primitive characters

`PrimitiveDirichletLZerosOnLine` says that for every primitive $\chi$ and every $s\in\mathbb C$,

$$
0<\mathrm{Re}(s)<1,\quad L(s,\chi)=0
\quad\Longrightarrow\quad \mathrm{Re}(s)=\frac12.
$$

- **From the primitive strip statement to GRH.** For primitive nonprincipal characters, the classification of zeros on $\mathrm{Re}(s)\le0$ and nonvanishing on $\mathrm{Re}(s)\ge1$ put every remaining zero in the open strip. The principal primitive case follows from the modulus-one RH argument.
- **From GRH to the primitive strip statement.** The excluded trivial zeros have nonpositive real part.

<div class="proof-note">

Lean equivalence `primitive_zeros_on_line_iff_grh` in [EquivalentForms.lean](../../PseudoPrime/AnalyticNumberTheory/GRH/EquivalentForms.lean).

</div>

---

# Open-strip zeros of all characters

`DirichletLZerosOnLine` says that for every $\chi$ and every $s\in\mathbb C$,

$$
0 < \mathrm{Re}(s) < 1,\quad L(s,\chi)=0
\quad\Longrightarrow\quad \mathrm{Re}(s)=\frac12.
$$

- **From GRH to all characters.** The finite Euler factors are nonzero in the open strip. For a nonprincipal character, transfer the zero to its inducing primitive character. For a principal character, the zero comes from $\zeta$, the $L$-function at modulus one.
- **From the all-character statement to GRH.** Restrict to primitive characters and apply the preceding equivalence.

<div class="proof-note">

Lean equivalence `zeros_on_line_iff_grh` in [EquivalentForms.lean](../../PseudoPrime/AnalyticNumberTheory/GRH/EquivalentForms.lean).

</div>

---

# Nonvanishing right of the critical line

`DirichletLNonvanishingRightOfHalf` says that for every $\chi$ and every $s\in\mathbb C$,

$$
\mathrm{Re}(s)>\frac12,\quad (\chi\ne 1\ \lor\ s\ne 1)
\quad\Longrightarrow\quad L(s,\chi)\ne0.
$$

Here $\chi=1$ denotes the principal character. The sole exception is $(\chi,s)=(1,1)$.

- **Right-side nonvanishing implies the primitive strip statement.** The functional equation sends a primitive zero left of the critical line to a zero at $1-s$ for the inverse character. At modulus one the proof uses the Riemann $\xi$-function.
- **GRH implies right-side nonvanishing.** In the open strip, use the all-character zero statement. On and beyond $\mathrm{Re}(s)=1$, use unconditional nonvanishing with the stated exception.

<div class="proof-note">

Lean equivalence `nonvanishing_right_iff_grh` in [EquivalentForms.lean](../../PseudoPrime/AnalyticNumberTheory/GRH/EquivalentForms.lean).

</div>

---

# Modulus one and RH

For the unique character modulo $1$, the Dirichlet $L$-function equals the Riemann zeta function.

$$
L(s,1)=\zeta(s).
$$

At modulus one, the excluded trivial zeros are the negative even integers. Mathlib's `RiemannHypothesis` also explicitly excludes $s=1$, where its assigned value of $\zeta$ is nonzero. The two modulus-one statements therefore agree.

$$
\text{Any of the four GRH formulations}\quad\Longrightarrow\quad
\text{Dirichlet RH at modulus }1
\quad\Longleftrightarrow\quad
\text{RH}.
$$

For the primitive open-strip formulation, the proof can also derive RH directly from the modulus-one case, using the zero classification at the strip boundaries.

<div class="proof-note">

Lean proofs `dirichletRiemannHypothesis_one_iff` and `GeneralizedRiemannHypothesis.riemann` in [GRHSolution.lean](GRHSolution.lean), and `PrimitiveDirichletLZerosOnLine.zeta` in [EquivalentForms.lean](../../PseudoPrime/AnalyticNumberTheory/GRH/EquivalentForms.lean).

</div>
