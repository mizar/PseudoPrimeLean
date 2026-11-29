# Miller–Rabinの拒否素数上界

GRHの下で奇合成数を棄却する最小の素数底について、点ごとの上界と累積上界を示す。小入力の有限分類、 $L \le 663$ の四分の一上界、Gaussian補正付き上界を組み合わせる。

## 対象と記号

$n > 1$ を奇合成数、 $L = \ln n$ とし、 $q_{\mathrm{MR}}(n)$ を $n$ がMiller–Rabinテストに不合格となる最小の素数底とする。 $Q_{\mathrm{MR}}(N)$ は $9 \le n \le N$ の奇合成数に対する $q_{\mathrm{MR}}(n)$ の最大値である。対象がない場合は0とする。

本ページの解析的な上界は一般化Riemann予想（GRH）を仮定する。GRH自体を証明するものではない。底2・3の有限分類はGRHを仮定しない。最小拒否素数の存在とMiller–Rabin合格条件の定義は [Decomposition.lean](../PseudoPrime/PrimeTest/MillerRabin/Decomposition.lean) と関連する上界定理にある。

## 点ごとの包絡線

Gaussian補正付きの判定定理はGRHの下で $L > 663$ の奇合成数に次の上界を与える。 [GaussianWitnessCutoff.lean](../PseudoPrime/PrimeTestBounds/MillerRabin/GaussianWitnessCutoff.lean)

$$
G(L)=\frac{9090}{33659}L^2-\frac{53}{4}L\exp\left(-\left(\frac{L}{11000}\right)^2\right).
$$

$L \ge 663$ では $(9090/33659-1/4)L > 53/4$ であり、指数因子は1以下なので、 $G(L) > L^2/4 > 2$ となる。この範囲では定理の最大値を取る式が $G(L)$ に一致する。

図の上界 $U_{\mathrm{new}}(n)$ は、小入力では有限分類を使い、 $3000 \le n$ では対数が663以下かどうかで四分の一上界とGaussian補正付き上界を切り替える。

$$
U_{\mathrm{new}}(n)=
\begin{cases}
2 & 9 \le n < 2047,\\
3 & 2047 \le n < 3000,\\
L^2/4 & 3000 \le n,\quad L \le 663,\\
G(L) & L > 663.
\end{cases}
$$

## 上界を与える定理と証明方法

| 範囲・役割 | 主な定理 | 証明方法 |
|---|---|---|
| $9 \le n < 3000$ | `exists_least_smallPointwise` | 小入力を有限分類し、底2または3の不合格を検証する。 [SmallPointwiseBounds.lean](../PseudoPrime/PrimeTestBounds/MillerRabin/SmallPointwiseBounds.lean) |
| $3000 \le n$ 、 $L \le 663$ | `prime_millerRabin_025_L663_criterion` | 一様Korselt三素数積の区間評価と、それ以外の場合の四分の一上界を合わせる。 [QuarterCriterionTo663.lean](../PseudoPrime/PrimeTestBounds/MillerRabin/QuarterCriterionTo663.lean) |
| $L > 663$ | `prime_millerRabin_027007_gaussian_criterion` | 一様Korselt三素数積のGaussian評価と、それ以外の場合の四分の一上界を合わせる。 [Gaussian027007.lean](../PseudoPrime/PrimeTestBounds/MillerRabin/Gaussian027007.lean) |

## 累積上界

点ごとの上界 $U_{\mathrm{new}}$ は非減少で、切替点でも値が下がらない。Gaussian補正を含む項の導関数は $L > 663$ で $2(9090/33659)L-53/4$ 以上なので、この枝も非減少である。累積最大値には同じ上界を使える。

$$
Q_{\mathrm{MR}}(N)\le H(\ln N),\qquad H(L)=U_{\mathrm{new}}(e^L).
$$

## 比較グラフ

![Miller–Rabinの最小素数証人と上界式の比較](figures/mr_upper_bound_comparison.svg)

橙線は $U_{\mathrm{new}}(n)$ を示す。横軸は $\ln(\ln n)$ に線形な尺度で、縦軸は対数軸である。主図は $9 \le n \le 10^{320}$ を表示する。挿入図では $3000 \le n \le e^{10^{14}}$ の上界を $(\ln n)^2$ で割って表示する。

黒の点線は係数 $9090/33659$ の二次上界、紫の一点鎖線は $L \le 663$ の四分の一上界を示す。挿入図では両方を $L^2$ で割って表示する。

青緑の点は [OEIS A006945](https://oeis.org/A006945) の記録となる奇合成数と、その最小拒否素数を示す。階段線は掲載した記録を結んだもので、未探索範囲への外挿ではない。[PNG版](figures/mr_upper_bound_comparison.png)

### 累積上界の高域

![MR累積上界の高域](figures/mr_cumulative_high_comparison.svg)

橙線は $L=\ln N$ に対する $H(L)/L^2$ を示す。黒の点線と紫の一点鎖線は、主図と同じ上界を $L^2$ で割った値である。 [PNG版](figures/mr_cumulative_high_comparison.png)

図は数値描画であり、Leanによる自然数入力の証明と区別する。生成方法は [図の一覧](figures/README.md) にある。

## 公理依存の確認

次の宣言について、`#print axioms` で推移的な依存を確認できる。

```lean
import PseudoPrime.PrimeTestBounds.MillerRabin.SmallPointwiseBounds
import ComparatorChallenges.PrimeMillerRabinWitness.PrimeMillerRabinWitnessSolution

#print axioms PseudoPrime.PrimeTestBounds.MillerRabin.exists_least_smallPointwise
#print axioms ComparatorChallenges.PrimeMillerRabinWitness.prime_millerRabin_027007_gaussian_criterion
#print axioms ComparatorChallenges.PrimeMillerRabinWitness.prime_millerRabin_025_L663_criterion
```

[構成全体へ](README.md) · [PrimeTest](PrimeTest.md) · [LLS](LLS.md)
