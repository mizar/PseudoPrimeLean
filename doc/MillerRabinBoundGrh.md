# Miller–Rabinの拒否素数上界

奇合成数を棄却する最小の素数底について、点ごとの上界と累積上界を示す。小入力は有限分類で扱う。GRHの下では、対数が560以下の範囲に16段階の係数を使い、663までは四分の一上界、それ以降はGaussian補正付き上界を使う。

## 対象と記号

$n > 1$ を奇合成数、 $L = \ln n$ とし、 $q_{\mathrm{MR}}(n)$ を $n$ がMiller–Rabinテストに不合格となる最小の素数底とする。 $Q_{\mathrm{MR}}(N)$ は $9 \le n \le N$ の奇合成数に対する $q_{\mathrm{MR}}(n)$ の最大値である。対象がない場合は0とする。

本ページの解析的な上界は一般化Riemann予想（GRH）を仮定する。GRH自体を証明するものではない。底2・3の有限分類はGRHを仮定しない。最小拒否素数の存在とMiller–Rabin合格条件の定義は [Decomposition.lean](../PseudoPrime/PrimeTest/MillerRabin/Decomposition.lean) と関連する上界定理にある。

## 点ごとの包絡線

Gaussian補正付きの判定定理はGRHの下で $L > 663$ の奇合成数に次の上界を与える。 [GaussianWitnessCutoff.lean](../PseudoPrime/PrimeTestBounds/MillerRabin/GaussianWitnessCutoff.lean)

$$
G(L)=\frac{9090}{33659}L^2-\frac{53}{4}L\exp\left(-\left(\frac{L}{11000}\right)^2\right).
$$

$L \ge 663$ では $(9090/33659-1/4)L > 53/4$ であり、指数因子は1以下なので、 $G(L) > L^2/4 > 2$ となる。この範囲では定理の最大値を取る式が $G(L)$ に一致する。

GRHの下で、表の各組 $(c,U)$ について $8 \le L \le U$ なら $q_{\mathrm{MR}}(n) \le cL^2$ が成り立つ。Leanの各定理は奇合成数の全5型を扱い、拒否素数底の上界とその最小性を示す。

| 上端 $U$ | 係数 $c$ | Leanの定理 |
|---:|---:|---|
| 24.5 | 0.16 | [`least_rejecting_prime_le_245`](../PseudoPrime/PrimeTestBounds/MillerRabin/CoefficientPrefix245.lean) |
| 27.4 | 0.17 | [`least_rejecting_prime_le_274`](../PseudoPrime/PrimeTestBounds/MillerRabin/CoefficientPrefix274.lean) |
| 30.6 | 0.18 | [`least_rejecting_prime_le_306`](../PseudoPrime/PrimeTestBounds/MillerRabin/CoefficientPrefix346.lean) |
| 34.6 | 0.20 | [`least_rejecting_prime_le_346`](../PseudoPrime/PrimeTestBounds/MillerRabin/CoefficientPrefix346.lean) |
| 46.6 | 0.21 | [`least_rejecting_prime_le_466`](../PseudoPrime/PrimeTestBounds/MillerRabin/CoefficientPrefix466.lean) |
| 70 | 0.215 | [`least_rejecting_prime_le_70`](../PseudoPrime/PrimeTestBounds/MillerRabin/CoefficientPrefix70.lean) |
| 99 | 0.22 | [`least_rejecting_prime_le_99`](../PseudoPrime/PrimeTestBounds/MillerRabin/CoefficientPrefix99.lean) |
| 138 | 0.225 | [`least_rejecting_prime_le_138`](../PseudoPrime/PrimeTestBounds/MillerRabin/CoefficientPrefix138.lean) |
| 197 | 0.23 | [`least_rejecting_prime_le_197`](../PseudoPrime/PrimeTestBounds/MillerRabin/CoefficientPrefix197.lean) |
| 283 | 0.235 | [`least_rejecting_prime_le_283`](../PseudoPrime/PrimeTestBounds/MillerRabin/CoefficientPrefix283.lean) |
| 342.4 | 0.24 | [`least_rejecting_prime_le_3424`](../PseudoPrime/PrimeTestBounds/MillerRabin/CoefficientPrefix3424.lean) |
| 423.4 | 0.245 | [`least_rejecting_prime_le_4234`](../PseudoPrime/PrimeTestBounds/MillerRabin/CoefficientPrefix4234.lean) |
| 522 | 0.249 | [`least_rejecting_prime_le_522`](../PseudoPrime/PrimeTestBounds/MillerRabin/CoefficientPrefix522.lean) |
| 546.5 | 0.2495 | [`least_rejecting_prime_le_5465`](../PseudoPrime/PrimeTestBounds/MillerRabin/CoefficientPrefix5465.lean) |
| 558.7 | 0.2499 | [`least_rejecting_prime_le_5587`](../PseudoPrime/PrimeTestBounds/MillerRabin/CoefficientPrefix5587.lean) |
| 560 | 0.24995 | [`least_rejecting_prime_le_560`](../PseudoPrime/PrimeTestBounds/MillerRabin/CoefficientPrefix560.lean) |

図では $3000 \le n$ かつ $L \le 560$ のとき、表で $L \le U$ を満たす最小の係数を $c(L)$ とする。 $L = U$ のときはその上端に対応する係数を使う。

$$
U_{\mathrm{new}}(n)=
\begin{cases}
2 & 9 \le n < 2047,\\
3 & 2047 \le n < 3000,\\
c(L)L^2 & 3000 \le n,\quad L \le 560,\\
L^2/4 & 560 < L \le 663,\\
G(L) & L > 663.
\end{cases}
$$

## 上界を与える定理と証明方法

| 範囲・役割 | 主な定理 | 証明方法 |
|---|---|---|
| $9 \le n < 3000$ | `exists_least_smallPointwise` | 小入力を有限分類し、底2または3の不合格を検証する。 [SmallPointwiseBounds.lean](../PseudoPrime/PrimeTestBounds/MillerRabin/SmallPointwiseBounds.lean) |
| $3000 \le n$ 、 $L \le 560$ | 上表の16定理 | 相異なる2素数の積、平方因子を持つ数、重複込みで素因子が4個以上の数、非一様な平方自由3素数積、一様Korselt三素数積の上界を合わせる。 [CoefficientFactorDispatch.lean](../PseudoPrime/PrimeTestBounds/MillerRabin/CoefficientFactorDispatch.lean) |
| $560 < L \le 679.082$ | `prime_millerRabin_025_L679082_criterion` | UKT型の区間証明と非UKT型の全域上界を組み合わせる。 [QuarterStair679.lean](../PseudoPrime/PrimeTestBounds/MillerRabin/QuarterStair679.lean) |
| $L > 663$ | `prime_millerRabin_027007_gaussian_criterion` | 一様Korselt三素数積のGaussian評価と、それ以外の場合の四分の一上界を合わせる。 [Gaussian027007.lean](../PseudoPrime/PrimeTestBounds/MillerRabin/Gaussian027007.lean) |

一様Korselt三素数積（UKT型）では、対数663までの区間証明を、663から679.082までの階段核による証明につなぐ。非UKT型には対数の上限を仮定しない四分の一上界を適用する。旧定理 `prime_millerRabin_025_L663_criterion` は679.082版の適用範囲を663までに絞って導く。 [679.082版](../PseudoPrime/PrimeTestBounds/MillerRabin/QuarterStair679.lean)・[663版](../PseudoPrime/PrimeTestBounds/MillerRabin/QuarterCriterionTo663.lean)

## 累積上界

係数は切替点で増え、各係数の区間内では $L^2$ に比例して上界が増える。有限分類から係数0.16に切り替わる点でも上界は増える。Gaussian補正を含む項の導関数は $L > 663$ で $2(9090/33659)L-53/4$ 以上なので、この範囲でも上界は増える。したがって累積最大値にも同じ上界を使える。

$$
Q_{\mathrm{MR}}(N)\le H(\ln N),\qquad H(L)=U_{\mathrm{new}}(e^L).
$$

## 比較グラフ

![Miller–Rabinの最小素数証人と上界式の比較](figures/mr_upper_bound_comparison.svg)

橙線は $U_{\mathrm{new}}(n)$ を示す。横軸は $\ln(\ln n)$ に線形な尺度で、縦軸は対数軸である。主図は $9 \le n \le 10^{320}$ を表示する。挿入図は $\ln 3000 \le L \le 663$ に絞り、横軸を $L$ の対数軸、縦軸を $U_{\mathrm{new}}(n)/L^2$ として係数の切替を示す。

黒の点線は係数 $9090/33659$ の二次上界、紫の一点鎖線は $L \le 663$ の四分の一上界を示す。挿入図では両方を $L^2$ で割って表示する。

青緑の点は [OEIS A006945](https://oeis.org/A006945) の記録となる奇合成数と、その最小拒否素数を示す。階段線は掲載した記録を結んだもので、未探索範囲への外挿ではない。[PNG版](figures/mr_upper_bound_comparison.png)

### 正規化した累積上界

![MRの正規化した累積上界](figures/mr_cumulative_high_comparison.svg)

橙線は $\ln 3000 \le L \le 10^{15}$ における $H(L)/L^2$ を示す。横軸は $L=\ln N$ の対数軸である。黒の点線と紫の一点鎖線は、主図と同じ上界を $L^2$ で割った値である。 [PNG版](figures/mr_cumulative_high_comparison.png)

図は数値描画であり、Leanによる自然数入力の証明と区別する。生成方法は [図の一覧](figures/README.md) にある。

## 公理依存の確認

次の宣言について、`#print axioms` で推移的な依存を確認できる。

```lean
module

import PseudoPrime.PrimeTestBounds.MillerRabin.SmallPointwiseBounds
import PseudoPrime.PrimeTestBounds
import ComparatorChallenges.PrimeMillerRabinWitness.PrimeMillerRabinWitnessSolution

#print axioms PseudoPrime.PrimeTestBounds.MillerRabin.exists_least_smallPointwise
#print axioms PseudoPrime.PrimeTestBounds.MillerRabin.least_rejecting_prime_le_245
#print axioms PseudoPrime.PrimeTestBounds.MillerRabin.least_rejecting_prime_le_560
#print axioms ComparatorChallenges.PrimeMillerRabinWitness.prime_millerRabin_027007_gaussian_criterion
#print axioms ComparatorChallenges.PrimeMillerRabinWitness.prime_millerRabin_025_L679082_criterion
```

[構成全体へ](README.md) · [PrimeTest](PrimeTest.md) · [LLS](LLS.md)
