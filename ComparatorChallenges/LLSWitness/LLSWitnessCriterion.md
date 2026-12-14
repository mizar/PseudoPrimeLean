---
marp: true
theme: default
size: 16:9
math: mathjax
paginate: false
title: "LLS prime witnesses"
description: "Extended LLS subgroup and nonprincipal-character bounds."
style: |
  section {
    width: 1280px;
    height: 720px;
    box-sizing: border-box;
    display: block;
    padding: 0;
    background: #ffffff;
    color: #172638;
    font-family: Arial, "Noto Sans", sans-serif;
    font-size: 20px;
    line-height: 1.25;
  }
  section::after { display: none; }
  section p { margin: 0; }
  section h1, section h2 { margin: 0; padding: 0; border: 0; }
  section h1 { font-size: 31px; font-weight: 700; letter-spacing: -0.6px; color: #172638; }
  section h2 { font-size: 17px; font-weight: 700; color: #176875; }
  section mjx-container[display="true"] { margin: 0 !important; }
  .topline { position: absolute; left: 0; top: 0; width: 1280px; height: 6px; background: #176875; }
  .heading { position: absolute; left: 38px; right: 38px; top: 24px; }
  .eyebrow { font-size: 11px; font-weight: 700; letter-spacing: 1.8px; color: #597080; margin-bottom: 7px; }
  .subtitle { margin-top: 7px; font-size: 15px; color: #597080; }
  .short {
    position: absolute; left: 38px; top: 120px; width: 1204px; height: 120px;
    box-sizing: border-box; padding: 12px 20px 12px; background: #f2f7f8;
  }
  .short-label { display: flex; align-items: baseline; gap: 20px; margin-bottom: 3px; }
  .short-label p { font-size: 16px; }
  .short-math { font-size: 23px; }
  .theorem { position: absolute; left: 38px; right: 38px; top: 256px; }
  .full-math { margin-top: 12px; font-size: 18px; }
  .bound-note { margin-top: 10px; font-size: 14px; line-height: 1.3; color: #435969; }
  .foot {
    position: absolute; left: 38px; right: 38px; bottom: 22px;
    padding-top: 10px; border-top: 1px solid #dbe4e8;
    display: flex; justify-content: space-between; gap: 24px;
    font-size: 13px; color: #597080;
  }
  .foot code { font-size: 12px; background: none; padding: 0; color: #597080; }
  .proof-note { margin-top: 10px; font-size: 15px; line-height: 1.4; color: #435969; }
---

<div class="topline"></div>
<div class="heading">
<div class="eyebrow">PSEUDOPRIME · LLS PRIME WITNESSES</div>

# S1: a prime outside a proper subgroup

<div class="subtitle">Comparator solution using the library proof</div>
</div>

<div class="short">
<div class="short-label">

## Abbreviated form

Let $q \ge 3$ and $H < (\mathbb Z/q\mathbb Z)^\times$.

</div>
<div class="short-math">

$$
\boxed{\exists p\in\mathbb P,\quad p\nmid q,\quad [p]_q\notin H,\quad p \le (\ln q+B(q))^2.}
$$

</div>
</div>

<div class="theorem">

## Full witness bound

<div class="full-math">

$$
\boxed{
\begin{gathered}
\forall q\in\mathbb Z_{\ge 3},\quad
\forall H < (\mathbb Z/q\mathbb Z)^\times,\\[3pt]
\exists p\in\mathbb P,\quad p\nmid q,\quad [p]_q\notin H,\quad p \le (\ln q+B(q))^2.\\[8pt]
A(q)=\max\left(0,2\ln\ln q-\frac85-
\sum_{\substack{r\mid q\\r\in\mathbb P}}\frac{\ln r}{r-1}\right),\\[5pt]
B(q)=\max\left(0,2\ln\ln q+3+
\frac{2\omega(q)(\ln\ln q)^2}{\ln q}-2A(q)\right).
\end{gathered}
}
$$

</div>

<div class="bound-note">

$\mathbb P$ denotes the primes, and $\ln$ the natural logarithm. $H < (\mathbb Z/q\mathbb Z)^\times$ means that $H$ is a proper subgroup.

</div>

<div class="proof-note">

`ComparatorChallenges.LLSWitness.lls_subgroup_witness_bound`

The proof uses `llsTheorem11S1_from_three_of_grh` in [`Part1FromThree.lean`](../../PseudoPrime/LLS/Part1FromThree.lean).
OAI’s `generalized_riemann_hypothesis` supplies GRH.

</div>

</div>

<div class="foot">

$\omega(q)$ counts distinct prime factors; $[p]_q$ is the unit residue of $p$ because $p\nmid q$.

</div>

---

<div class="topline"></div>
<div class="heading">
<div class="eyebrow">PSEUDOPRIME · LLS PRIME WITNESSES</div>

# S2: a nonprincipal-character witness

<div class="subtitle">Comparator solution using the library proof</div>
</div>

<div class="short">
<div class="short-label">

## Abbreviated form

Let $q \ge 5$ and $\chi \ne 1$.

</div>
<div class="short-math">

$$
\boxed{\exists p\in\mathbb P,\quad p \le (\ln q)^2,\quad \chi(p)\ne1.}
$$

</div>
</div>

<div class="theorem">

## Full witness bound

<div class="full-math">

$$
\boxed{
\begin{gathered}
\forall q\in\mathbb Z_{\ge 5},\\[5pt]
\forall\chi\in\mathrm{DirChar}_{\mathbb C}(q),\quad
\chi\ne1 \Longrightarrow\\[8pt]
\exists p\in\mathbb P,\quad p \le (\ln q)^2,\quad \chi(p)\ne1.
\end{gathered}
}
$$

</div>

<div class="bound-note">

$\mathbb P$ denotes the primes, and $\ln$ the natural logarithm.
$\mathrm{DirChar}_{\mathbb C}(q)$ is the set of complex Dirichlet characters modulo $q$;
$\chi \ne 1$ means that $\chi$ is nonprincipal. The character need not be primitive.

</div>

<div class="proof-note">

`ComparatorChallenges.LLSWitness.lls_character_witness_bound`

The proof uses `exists_prime_not_one_le_log_sq_from_five` in [`CharacterPart2FromFive.lean`](../../PseudoPrime/LLS/CharacterPart2FromFive.lean).
OAI’s `generalized_riemann_hypothesis` supplies GRH.

</div>

</div>

<div class="foot">

$\chi(p)=0$ is allowed; the conclusion does not require $p\nmid q$.

</div>
