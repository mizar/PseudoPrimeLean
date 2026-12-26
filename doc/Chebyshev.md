# チェビシェフ関数の誤差評価と公開証明

[ChebyshevSolution.lean](../ComparatorChallenges/Chebyshev/ChebyshevSolution.lean) には、チェビシェフ関数の誤差を評価する13件の証明がある。上限を設けない4定理ではOAIライブラリのリーマン予想（RH）の定理を使う。100万までの7定理と下端直前の反例2件は、RHを使わずに証明している。

たとえば $1423 \le x \le 10^6$ では $|\psi(x)-x| \le 0.716\sqrt{x}$ が成り立つ。一方、 $x = 1422.99$ では誤差が $0.8\sqrt{x}$ を超える。端点のわずかな違いが結論を変えるため、以下では実数区間の開閉も示す。

## 記号と定理の読み方

$x$ は実数、 $p$ は素数、 $k$ は正の整数とする。対数は自然対数で、Leanでは `Real.log` を使う。

$$
\theta(x)=\sum_{p\le x}\log p,\qquad
\psi(x)=\sum_{p^k\le x}\log p,\qquad
E_f(x)=\frac{|f(x)-x|}{\sqrt{x}}.
$$

$\theta$ は各素数を1回だけ数える。たとえば $x = 8$ のとき、 $\psi$ は $2,4,8$ のそれぞれに $\log 2$ を加える。したがって $\psi-\theta$ には指数が2以上の素数冪の寄与が残る。

以下では $L=\log x$ と置き、2種類の上界を次のように書く。

$$
F(L)=\frac{L(L-\log L)}{8\pi},\qquad
B_b(L)=\frac{L(L-4\log L+b)}{8\pi}.
$$

表の定理名は `ComparatorChallenges.Chebyshev` 名前空間に属する。定理名から公開解答へ、右端のリンクから証明に使ったライブラリの定理へ移動できる。

## 上限を設けない4定理

| 公開定理 | 実数の範囲 | 結論 | 証明で使う定理 |
|---|---|---|---|
| [`psi_sinc`](../ComparatorChallenges/Chebyshev/ChebyshevSolution.lean#L35) | $x \ge 101$ | $E_\psi(x) \le \min(F(L)-\delta_*,B_{b_*}(L))$ | [`psi_sinc_optimal_of_RH`](../PseudoPrime/AnalyticNumberTheory/RiemannZeta/OptimalBound.lean#L35) |
| [`theta_sinc`](../ComparatorChallenges/Chebyshev/ChebyshevSolution.lean#L55) | $x \ge 2657$ | $E_\theta(x) \le \min(F(L)-35/1000,B_{37/4}(L))$ | [`theta_sinc_of_RH`](../PseudoPrime/AnalyticNumberTheory/ThetaLeeNosal/Bound.lean#L63) |
| [`psi_lee_nosal`](../ComparatorChallenges/Chebyshev/ChebyshevSolution.lean#L66) | $x \ge 101$ | $E_\psi(x) \le F(L)$ | [`psi_lee_nosal_of_sinc`](../PseudoPrime/AnalyticNumberTheory/RiemannZeta/PsiSincOptimal.lean#L114) |
| [`theta_lee_nosal`](../ComparatorChallenges/Chebyshev/ChebyshevSolution.lean#L75) | $x \ge 2657$ | $E_\theta(x) \le F(L)$ | [`theta_lee_nosal_of_sinc`](../PseudoPrime/AnalyticNumberTheory/ThetaLeeNosal/Bound.lean#L83) |

### RHをどこで使うか

`psi_sinc` と `theta_sinc` の証明ではライブラリの定理の引数 `hRH : RiemannHypothesis` に [OAIの `riemannHypothesis`](https://github.com/mizar/openai-math/blob/abc_erh/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/Main.lean#L28) を渡す。OAI側では数体のデデキントゼータ関数に関する `dedekindZeta_criticalLine` を有理数体に適用している。利用者が公開定理に渡す証明は $x$ の下限だけでよい。実際に使うOAIのリビジョンは [lake-manifest.json](../lake-manifest.json) の `OAI` の項で確認できる。

ここで $\delta_*=F(\log 223)-(223-\psi(222))/\sqrt{223}$ と置く。[定数の評価](../PseudoPrime/AnalyticNumberTheory/RiemannZeta/PsiOptimalMargin.lean#L83)から $0.029968392493 < \delta_* < 0.029968392495$ である。 $222 \le x < 223$ では $\psi(x)=\psi(222)$ なので、左から223に近づけると $F(L)-E_\psi(x)$ は $\delta_*$ に収束する。したがって、全域で差し引ける定数は[これが最大](../PseudoPrime/AnalyticNumberTheory/RiemannZeta/PsiOptimalMargin.lean#L167)である。

`psi_lee_nosal` は `psi_sinc` から、`theta_lee_nosal` は `theta_sinc` から導く。どちらも最小値の第1項を使う。 $F(L)$ から差し引いた $\delta_*$ と $35/1000$ がともに正なので、次の評価を得る。

$$
E_\psi(x) \le F(L)-\delta_* \le F(L) \quad (x \ge 101),
\qquad
E_\theta(x) \le F(L)-35/1000 \le F(L) \quad (x \ge 2657).
$$

補題 `psi_lee_nosal_of_sinc` と `theta_lee_nosal_of_sinc` にはそれぞれのsinc評価の結論だけを渡す。RHはsinc評価の証明で使う。

第2項の加法定数も同じ左極限で決まる。 $B_b(\log 223)$ がこの極限以上になる条件を $b$ について解くと、次の下限を得る。

$$
b \ge b_* = 3\log\log223-\frac{8\pi\delta_*}{\log223}
=4.923884300069438785\ldots
$$

[下限の証明](../PseudoPrime/AnalyticNumberTheory/RiemannZeta/PsiSincOptimal.lean#L61)にはRHを使わない。以下の評価で $b=b_*$ が全域で使えることを示すと、[最小性](../PseudoPrime/AnalyticNumberTheory/RiemannZeta/OptimalBound.lean#L44)が従う。小数第7位で切り捨てた4.9238843では、223の直前で不等式が破れる。公開命題では $\delta_*$ と $b_*$ をどちらも厳密な式で指定した。

### ψの証明で100万を境に何が変わるか

有限区間 $101 \le x \le 10^6$ では、[223の直前](../PseudoPrime/AnalyticNumberTheory/RiemannZeta/PsiOptimalMargin.lean#L157)を別に扱って $E_\psi(x) \le F(L)-\delta_*$ を示す。第2項の[223までの証明](../PseudoPrime/AnalyticNumberTheory/RiemannZeta/PsiSincOptimal.lean#L90)では $F(L)-\delta_* \le B_{b_*}(L)$ を使う。[223から100万まで](../PseudoPrime/AnalyticNumberTheory/RiemannZeta/PsiSincOptimalMillion.lean)は $4.9238 < b_*$ を使い、300を境に有限区間の評価を切り替える。

$x \ge 10^6$ では [`sincWidth`](../PseudoPrime/AnalyticNumberTheory/RiemannZeta/SincPsiScale.lean) から幅 $h$ を決める。

$$
h=x\frac{3L}{4\pi e^{L/2}}=\frac{3\sqrt{x}\log x}{4\pi}.
$$

$\psi$ は単調非減少なので、左側の区間の平均は $\psi(x)$ 以下、右側の区間の平均は $\psi(x)$ 以上になる。

$$
\frac{1}{h}\int_{x-h}^{x}\psi(t) dt
\le \psi(x) \le
\frac{1}{h}\int_x^{x+h}\psi(t) dt.
$$

主項 $t$ の平均はそれぞれ $x-h/2$ と $x+h/2$ である。[`psi_sinc_windows`](../PseudoPrime/AnalyticNumberTheory/RiemannZeta/SincWindow.lean#L197) は両区間に積分形の明示公式を適用し、[`psi_sinc_central`](../PseudoPrime/AnalyticNumberTheory/RiemannZeta/SincPsiError.lean#L134) は左右の誤差を同じ式で抑える。これが絶対誤差の評価に $h/2$ が現れる理由である。

#### 区間平均にsincが現れる理由

左右いずれかの区間を $[a,b]$ とし、 $0 < a < b$ とする。RHのもとで非自明な零点を $\rho=1/2+i\gamma$ と書き、 $t=|\gamma|$ と置く。明示公式でこの零点に対応する項は、符号と重複度を除くと $u^\rho/\rho$ である。[区間平均](../PseudoPrime/AnalyticNumberTheory/RiemannZeta/SincHeadIntegral.lean#L51)を取ると、両端での複素冪の差が現れる。

$$
A_\rho(a,b)
=\frac{1}{b-a}\int_a^b\frac{u^\rho}{\rho} du
=\frac{b^{\rho+1}-a^{\rho+1}}{(b-a)\rho(\rho+1)}.
$$

$\eta=\log(b/a)$、 $\beta=\eta/2$、 $r=e^{-3\eta/2}$ と置く。 $a=b e^{-\eta}$ なので、分子から $b^{\rho+1}$ をくくると次の式を得る。

$$
\lvert A_\rho(a,b)\rvert
=\sqrt b \frac{|1-r e^{-i\gamma\eta}|}
{(1-e^{-\eta})|\rho||\rho+1|}.
$$

ここで $1-r e^{-i\gamma\eta}=(1-r)+r(1-e^{-i\gamma\eta})$ と分ける。後半の絶対値は単位円の弦の長さに $r$ を掛けた値なので、[三角不等式](../PseudoPrime/Analysis/SincDamping.lean#L40)から

$$
\lvert 1-r e^{-i\gamma\eta}\rvert
\le (1-r)+2r|\sin(\beta t)|
$$

となる。さらに $|\rho||\rho+1| \ge t^2$ と、[次の2つの不等式](../PseudoPrime/Analysis/SincDamping.lean#L20)を使う。

$$
\frac{1-r}{1-e^{-\eta}}\le\frac32,
\qquad
\frac{\eta r}{1-e^{-\eta}}\le 1.
$$

したがって、 $\mathrm{sinc}(z)=\sin(z)/z$ と書くと、 $t > 0$ で

$$
\frac{|A_\rho(a,b)|}{\sqrt b}
\le \frac{3}{2t^2}+\frac{|\mathrm{sinc}(\beta t)|}{t}.
$$

平均を取る前は $|b^\rho/\rho|/\sqrt b \le 1/t$ である。平均を取ると、振動する項は $|\sin(\beta t)| \le 1$ から $1/(\beta t^2)$ 以下になる。区間を固定すれば、高い零点ほど区間内で振動が打ち消し合い、両項をともに $t$ の逆二乗で抑えられる。一方、幅を広げると主項のずれ $h/2$ が増える。

#### 零点の和を2つの積分で評価する

高さ100以下の零点は[実部をまとめて評価](../PseudoPrime/AnalyticNumberTheory/RiemannZeta/SincHeadIntegral.lean#L65)する。高さ100を超える零点には、上で得た $|\mathrm{sinc}(z)|$ の上界として、次の[重み](../PseudoPrime/Analysis/SineMajorant.lean#L79)を使う。切り替え点を $q=2/5$ と置く。

$$
\begin{aligned}
P(z)&=\frac23-\frac7{18}\cos(2z)-\frac1{18}\cos(4z),\\
M(z)&=P(z)+q-P(q),\\
W(z)&=\begin{cases}
1 & (0 < z \le q),\\
M(z)/z & (z > q).
\end{cases}
\end{aligned}
$$

[余弦多項式 $P$](../PseudoPrime/Analysis/SineMajorant.lean#L24) は $|\sin z|$ 以上で、補正項 $q-P(q)$ を加えると $W$ は $q$ で連続になる。[零点の和](../PseudoPrime/AnalyticNumberTheory/RiemannZeta/IntegratedSincTail.lean#L48)では各項に零点の重複度を掛ける。 $T=q/\beta \ge 100$ とすると、 $100 < t \le T$ では $W(\beta t)/t=1/t$ であり、 $t > T$ では $M(\beta t)/(\beta t^2)$ になる。

後者の和を[零点の個数を使って評価](../PseudoPrime/AnalyticNumberTheory/ThetaLeeNosal/ThetaMomentIntegral.lean#L317)するとき、正負両方の零点を数える密度の主項は $\log(t/(2\pi))/\pi$ である。 $z=\beta t$、 $c=-\log(2\pi\beta)$ と置くと、この主項の積分は次のように分かれる。

$$
\int_T^\infty \frac{M(\beta t)}{\beta t^2}
\frac{\log(t/(2\pi))}{\pi} dt
=\frac{I_1+c I_0}{\pi}.
$$

ここで $I_0$ と $I_1$ は区間の幅に依存しない。

$$
I_0=\int_q^\infty\frac{M(z)}{z^2} dz,
\quad
I_1=\int_q^\infty\frac{M(z)\log z}{z^2} dz.
$$

$[q,16]$ では[48区間のシンプソン則](../PseudoPrime/AnalyticNumberTheory/ThetaLeeNosal/ThetaMomentIntegral.lean#L42)で積分の上界を証明する。 [16より先](../PseudoPrime/Analysis/SincMomentTail.lean#L186)では定数項の積分と2つの余弦項の誤差を別々に評価する。これらを合わせた[積分評価](../PseudoPrime/AnalyticNumberTheory/ThetaLeeNosal/ThetaMomentIntegral.lean#L209)は

$$
\log q+I_0\le 0.748,
\qquad
\frac{(\log q)^2}{2}+I_1\le 0.73
$$

である。左辺に $\log q$ が入るのは、 $T$ 以下の逆数和の主項と合わせるためである。実際、 $\log(T/(2\pi))=c+\log q$ を代入して展開すると、 $c \ge 0$ で

$$
\frac{\log^2(T/(2\pi))}{2\pi}+\frac{I_1+c I_0}{\pi}
\le\frac{c^2+1.496c+1.46}{2\pi}.
$$

これが [`sincQuadratic`](../PseudoPrime/AnalyticNumberTheory/RiemannZeta/SincWindow.lean#L22) の係数の由来である。高さ100までの寄与を差し引き、零点の個数の誤差と $3/(2t^2)$ の和も含めると、[`sincTailCoeff`](../PseudoPrime/AnalyticNumberTheory/RiemannZeta/SincWindow.lean#L49) を得る。

#### 左右の平均から得られる上界

[高さ100以下の零点の評価](../PseudoPrime/AnalyticNumberTheory/RiemannZeta/SincHeadIntegral.lean#L141)では、 $L \le 15.7$ で係数を $0.9448$ に抑える。 $15.7 < L \le 66$ では、平均区間で動く対数の範囲 $[15.69,66.01]$ を[331区間](../PseudoPrime/AnalyticNumberTheory/RiemannZeta/SincPairCells.lean)に分ける。各区間で29個の零点から重複のない対を選び、位相のずれによる相殺を使って $1.1846$ から $0.255$ を引く。

こうして得た係数 $0.9296$ を使うと、[零点和と残差を合わせた評価](../PseudoPrime/AnalyticNumberTheory/RiemannZeta/SincPsiAllowance.lean#L153)に $0.257$ の余裕ができる。 $L > 66$ では係数 $1.1846$ のままで足りる。

$x \ge 10^6$ での第1項の証明では $F(L)$ との差を[対数高さ15まで](../PseudoPrime/AnalyticNumberTheory/RiemannZeta/SincPsiBound.lean#L33)で0.076以上、[15以上](../PseudoPrime/AnalyticNumberTheory/RiemannZeta/SincPsiBound.lean#L42)で0.101以上と評価した。どちらも $\delta_*$ より大きい。[100万までの評価との結合](../PseudoPrime/AnalyticNumberTheory/RiemannZeta/PsiOptimalMargin.lean#L212)により、 $x \ge 101$ で $E_\psi(x) \le F(L)-\delta_*$ が従う。

### 対数高さ43までの三角形の重み

第1項には上のsincの評価を使う。第2項では $x \ge 10^6$ かつ $L \le 43$ のとき、左右の片側平均で原点に近い値ほど重く数える。区間を $0 \le v \le 1$ に縮めると、重みは $2(1-v)$ で、平均位置は $1/3$ になる。各零点の寄与に掛かる因子の絶対値を $K(y)$ と書く。 $y > 0$ では

$$
K(y)=\left\vert\int_0^1 2(1-v)e^{iyv}dv\right\vert
=\frac{2}{y^2}\sqrt{(y-\sin y)^2+(1-\cos y)^2},
$$

$$
\frac{d}{dy}K(y)^2
=-\frac{16}{y^5}\left(y\cos\frac y2-2\sin\frac y2\right)^2
$$

となる。したがって $K$ は単調非増加である。 $K(0)=1$、 $\lim_{y\to\infty} K(y)=0$ なので、 $-K'(y)$ を密度として零点の逆数和を平均できる。[対数モーメントの評価](../PseudoPrime/AnalyticNumberTheory/RiemannZeta/TrianglePsi.lean#L22)で使う積分は

$$
C_j=\int_0^\infty
\bigl(K(y)-\mathbf{1}_{(0,1)}(y)\bigr)(\log y)^j\frac{dy}{y}
\qquad (j=0,1)
$$

である。原点付近では $0 \le 1-K(y) \le y^2/36$、無限遠では $K(y)=O(1/y)$ なので、ともに絶対収束する。 $y=1$ で分けて部分積分すると、密度 $-K'$ に関する $\log y$ の平均は $C_0 \le 1.711829$、二乗の平均は $2C_1 \le 4.0448$ となる。

[三角形の重みによる評価](../PseudoPrime/AnalyticNumberTheory/RiemannZeta/PsiSincOptimalTriangle.lean)では対数高さ22での接線で主項の差を抑える。 $L \le 22$ では480組の共役零点から[低域の4096点](../PseudoPrime/AnalyticNumberTheory/RiemannZeta/OptimalLowBlock.lean)を評価し、16と18で区切って平均の幅と減衰を見積もる。 $22 \le L \le 43$ では3500組に増やす。後述の最初の格子を21から始めるのは、平均のために対数高さを少し動かしても範囲に収めるためである。

### 対数高さ43以上での平均と短区間の篩

$[0,1]$ を48等分し、[48個の整数](../PseudoPrime/AnalyticNumberTheory/RiemannZeta/OptimalDensity.lean)を総和100000で割った確率で区間を選ぶ。区間の選択と区間内の一様抽出を独立に2回行い、得られた値を $X_1,X_2$ とし、 $r=X_1+X_2-0.624783$ と置く。$\sigma(\psi(x)-x)=|\psi(x)-x|$ となる符号を選び、 $W=L/(2\pi K)$ とし、 $y=x\exp(\sigma Wr/\sqrt x)$ での誤差を平均する。

$r \ge 0$ では $\psi$ の単調性を使える。 $r < 0$ では[短区間の篩](../PseudoPrime/AnalyticNumberTheory/RiemannZeta/OptimalWindow.lean)で $|\psi(x)-\psi(y)| \le |x-y|/\eta+E\sqrt x$ と抑える。そこで $M=\mathbb E r$、 $S=\mathbb E\max(-r,0)$、 $P=\Pr(r < 0)$ と置くと、平均から元の点に戻す費用は $W(M+S/\eta)+PE$ と指数関数の近似誤差の和になる。

| 対数高さ | $K$ | $\eta$ | $E$ |
|---|---:|---:|---:|
| 43～280 | 0.40 | $1/4+0.5/L$ | $232/L$ |
| 280以上 | 0.38 | $2/7-9.5/L$ | 0.40 |

[対数モーメント](../PseudoPrime/AnalyticNumberTheory/RiemannZeta/OptimalLogIntegral.lean)は $Z_j=\mathbb E[(-\log|X_1-X_2|)^j]$ である。 $c=Z_1-\gamma$、 $v_0=Z_2-Z_1^2-\pi^2/12$ と置く。ここで $\gamma$ はオイラー定数である。零点の寄与のうち、位相の相殺で差し引ける量を $\Delta$ とすると、[平均の評価](../PseudoPrime/AnalyticNumberTheory/RiemannZeta/OptimalAverages.lean)は次の形になる。

$$
E_\psi(x) \le
\frac{(L/2-\log L+c+\log K)^2+v_0+L(M+S/\eta)/K}{2\pi}
+PE+0.01-\Delta.
$$

0.01のうち、零点和と積分の誤差に0.00999、窓の移動に0.00001を割り当てる。 [有限和の評価](../PseudoPrime/AnalyticNumberTheory/RiemannZeta/PsiOptimalDensity.lean)から $c \le 1.17105421$、 $v_0 \le 0.407$ が得られる。

### 共役零点の位相を格子で抑える

相異なる正の虚部 $\gamma_j$ を選び、共役と合わせた和

$$
P_n(z)=2\Re\sum_{j=1}^{n}\frac{e^{i\gamma_j z}}{1/2+i\gamma_j}
$$

の絶対値を抑える。各組は重複度のうち1回分だけを使う。零点の単純性や、指定した高さまでの零点をすべて数えたことは仮定しない。

[全5500組の零点の存在証明](../PseudoPrime/AnalyticNumberTheory/RiemannZeta/OptimalShortIntervals.lean)では各中心から左右に $10^{-6}$ 離れた端点でゼータ関数を評価する。[各端点の計算](../PseudoPrime/AnalyticNumberTheory/RiemannZeta/OptimalShortWords.lean)では打切り項数を $N$ として第 $\lfloor N/2\rfloor$ 項までのべきを保存し、最後の項にEuler–Maclaurin公式の補正を施す。両端の近似値の内積に誤差を加えても負になることを整数で確かめる。[端点の判定から零点を得る証明](../PseudoPrime/AnalyticNumberTheory/RiemannZeta/OptimalShortRow.lean)では、両端で実数値の $\xi$ 関数の符号が異なることを使う。

| $z$ の範囲 | 組数 | 1単位の分割数 | 4096点のブロック数 | 標本上限 | 補間後の上限 | $\Delta$ |
|---|---:|---:|---:|---:|---:|---:|
| 21～200 | 3500 | 2562 | 112 | 0.899 | 1.25 | 5.35 |
| 200～700 | 5500 | 3809 | 465 | 0.950 | 1.26 | 6.15 |
| 700～1200 | 3500 | 2842 | 347 | 1.003 | 1.25 | 5.35 |
| 1200～1600 | 1335 | 1146 | 112 | 0.905 | 1.29 | 3.75 |
| 1600～2120 | 480 | 504 | 64 | 0.938 | 1.17 | 2.50 |

[5区間の格子](../PseudoPrime/AnalyticNumberTheory/RiemannZeta/OptimalChirpGrids.lean)は合計1100ブロック、4,505,600点からなる。区間ごとに初期振幅を検証し、[ブロックごとの回転](../PseudoPrime/AnalyticNumberTheory/RiemannZeta/OptimalMixedBand.lean)で次の振幅を求める。[巡回畳み込み](../PseudoPrime/AnalyticNumberTheory/RiemannZeta/OptimalChirpBlock.lean)で4096点ずつ計算し、丸めとテイラー展開の誤差を含めて表の標本上限を確かめる。

1単位の分割数を $s$、二階微分の絶対値の上界を $D_2$ とすると、[線形補間の誤差](../PseudoPrime/AnalyticNumberTheory/RiemannZeta/OptimalPhaseMesh.lean)は $D_2/(8s^2)$ 以下である。区間の右端を $b$ とすると、零点と中心のずれによる誤差は $10^{-6}(b+1)\cdot 7.428$ 以下になる。[補間後の上限](../PseudoPrime/AnalyticNumberTheory/RiemannZeta/OptimalChirpBand.lean)は標本上限にこの二つの誤差を加えて求めた。

例えば第2区間では[重みの和](../PseudoPrime/AnalyticNumberTheory/RiemannZeta/OptimalSecondMass.lean)が7.426以上ある。位相和の上限1.26と[平均のための移動分](../PseudoPrime/AnalyticNumberTheory/RiemannZeta/OptimalBandSaving.lean)0.001を引いても6.15以上残る。 $L \ge 2120$ では $\Delta=0$ で足りる。最後に[各区間での比較](../PseudoPrime/AnalyticNumberTheory/RiemannZeta/OptimalSpectral.lean)を合わせ、全域で $E_\psi(x) \le B_{b_*}(L)$ を得る。

### θの証明で誤差の符号を分ける理由

$\theta(x)-x$ を上から抑えるときは、 $\psi$ から素数冪の寄与を引ける。 $x \ge 2657$ では [平方の寄与の評価](../PseudoPrime/AnalyticNumberTheory/ThetaLeeNosal/Bound.lean) により

$$
\psi(x)-\theta(x)\ge\psi(\sqrt{x})\ge\frac{13}{20}\sqrt{x}.
$$

そこで $\psi$ の上界と合わせて $(\theta(x)-x)/\sqrt{x} \le F(L)-27/40$ を得る。もう一方の上界には $\theta(x) \le \psi(x)$ と $81/10 \le 37/4$ を使う。

逆向きでは $x-\theta(x)=(x-\psi(x))+(\psi(x)-\theta(x))$ となり、素数冪の寄与が加わる。[`theta_lower_sinc_of_RH`](../PseudoPrime/AnalyticNumberTheory/ThetaLeeNosal/Lower.lean) では次の3つの範囲をつなぐ。

| 範囲 | $(x-\theta(x))/\sqrt{x}$ の評価 |
|---|---|
| $2657 \le x \le 42488128$ | [有限篩による下界](../PseudoPrime/AnalyticNumberTheory/ThetaLeeNosal/ThetaFinitePrefix.lean#L51) で $F(L)-0.035$ 以下と示す。 |
| $x \ge 42488128$ かつ $L \le 22$ | [`middleTheta_le`](../PseudoPrime/AnalyticNumberTheory/ThetaLeeNosal/ThetaMiddleSinc.lean#L184) で、符号を保った $\psi$ の評価に素数冪の上界を加える。 |
| $L \ge 22$ | [`theta_lower_sinc_high`](../PseudoPrime/AnalyticNumberTheory/Arithmetic/ChebyshevThetaHighRH.lean#L144) で両方の上界を示す。 $22 \le L \le 22.25$ では零点を追加した評価を使う。 |

中間の評価は $17.5 \le L \le 22$ で使える。 $17.5 \le \log 42488128 \le 18$ を有理数の区間計算で確認しているため、有限篩の終点から切れ目なくつながる。 $L \le 22$ では $F(L)-0.035$ が2つの上界の小さい方になる。最後に、正負の誤差の最大値を取って絶対値の評価に戻す。

## RHを使わない100万までの7定理

表の範囲はすべて両端を含む実数区間である。同じ $\psi$ に対する定数が複数あるのは、評価を使い始められる位置が異なるためである。

| 公開定理 | 実数の範囲 | 結論 | 証明で使う定理 |
|---|---|---|---|
| [`psi_error_le_ninety_four_percent_million`](../ComparatorChallenges/Chebyshev/ChebyshevSolution.lean#L130) | $11 \le x \le 10^6$ | $E_\psi(x) \le 47/50$ | [`psi94_million`](../PseudoPrime/AnalyticNumberTheory/Arithmetic/ChebyshevSqrt94Million.lean#L22) |
| [`psi_error_le_eighty_one_percent_million`](../ComparatorChallenges/Chebyshev/ChebyshevSolution.lean#L124) | $17 \le x \le 10^6$ | $E_\psi(x) \le 81/100$ | [`psi81_million`](../PseudoPrime/AnalyticNumberTheory/Arithmetic/ChebyshevSqrt81Million.lean#L70) |
| [`psi_error_le_four_fifths_million`](../ComparatorChallenges/Chebyshev/ChebyshevSolution.lean#L118) | $1423 \le x \le 10^6$ | $E_\psi(x) \le 4/5$ | [`psi_error_le_four_fifths_million`](../PseudoPrime/AnalyticNumberTheory/Arithmetic/ChebyshevSqrt1423toMillion.lean#L29) |
| [`psi_error_le_716_million`](../ComparatorChallenges/Chebyshev/ChebyshevSolution.lean#L83) | $1423 \le x \le 10^6$ | $E_\psi(x) \le 179/250$ | [`psi_716_million`](../PseudoPrime/AnalyticNumberTheory/JointChebyshev/SharpFinite.lean#L597) |
| [`theta_error_le_1938_million`](../ComparatorChallenges/Chebyshev/ChebyshevSolution.lean#L93) | $2657 \le x \le 10^6$ | $E_\theta(x) \le 969/500$ | [`theta_1938_million`](../PseudoPrime/AnalyticNumberTheory/JointChebyshev/SharpFinite.lean#L605) |
| [`psi_lee_nosal_margin_million`](../ComparatorChallenges/Chebyshev/ChebyshevSolution.lean#L103) | $101 \le x \le 10^6$ | $E_\psi(x) \le F(L)-299/10000$ | [`psi_normalized_margin_million`](../PseudoPrime/AnalyticNumberTheory/Arithmetic/ChebyshevPsiPiecewiseMillion.lean#L22) |
| [`theta_lee_nosal_margin_million`](../ComparatorChallenges/Chebyshev/ChebyshevSolution.lean#L111) | $2657 \le x \le 10^6$ | $E_\theta(x) \le F(L)-35/1000$ | [`theta_margin_million`](../PseudoPrime/AnalyticNumberTheory/JointChebyshev/SharpTheta.lean#L36) |

### 整数の間まで証明する仕組み

$\psi$ と $\theta$ は整数の間で一定だが、誤差には $x$ と $\sqrt{x}$ が入る。たとえば $1422$ と $1422.99$ では $\psi$ の値が同じでも、正規化した誤差は異なる。そこで [`JointChebyshev` の区間証明](../PseudoPrime/AnalyticNumberTheory/JointChebyshev/Segment.lean#L30) では各区間の左端から右端の直前まで、すべての実数について評価を証明する。

1. **整数の直前までの和を記録する。** [`Edge`](../PseudoPrime/AnalyticNumberTheory/JointChebyshev/Segment.lean#L20) は次に処理する整数 $n$ と、 $n-1$ までの $\psi$ および $\psi-\theta$ を一定の倍率で整数に換算した上下界を持つ。[`Valid`](../PseudoPrime/AnalyticNumberTheory/JointChebyshev/AdvanceSound.lean#L19) は、この記録が実際の和を挟むことを表す。
2. **素数冪の位置で和を更新する。** 素数 $p$ なら $\psi$ と $\theta$ に同じ $\log p$ を加える。 $p^k$ で $k \ge 2$ なら $\psi$ だけに加える。[`sharp_cells_sound`](../PseudoPrime/AnalyticNumberTheory/JointChebyshev/JointSharpReplay.lean#L83) は、飛ばす範囲に素数冪がないことと、更新点の分類が正しいことを前提に、検査結果から実数区間の評価を導く。
3. **端点でつなぐ。** `Segment Valid bound a b` は、始点の記録が正しければ、終点の記録も正しく、 $a.n \le x < b.n$ の全域で `bound x` が成り立つという命題である。`segment_comp` で隣り合う区間をつなぎ、共有端点は右側の区間で扱う。
4. **最後の一点を含める。** $10^6=2^6\cdot 5^6$ は単一の素数の冪ではない。[`sharp_endpoint`](../PseudoPrime/AnalyticNumberTheory/JointChebyshev/JointSharpReplay.lean#L197) は999999までの和をそのまま使い、100万での不等式を別に確認する。[`sharp_closed_of_2657`](../PseudoPrime/AnalyticNumberTheory/JointChebyshev/SharpFinite.lean) が半開区間の証明とこの一点を合わせる。

### 同じ計算から複数の上界を得る

$\psi$ の評価は $1423 \le x < 2657$ の専用区間と、 $2657 \le x \le 10^6$ の両関数を扱う区間をつなぐ。得られた係数 $179/250$ は $4/5$ と $81/100$ の両方より小さい。`psi81_million` はさらに $[17,101)$ と $[101,1423)$ の評価を接続する。`psi94_million` では $[11,17)$ を別に証明し、17以上で $81/100 \le 47/50$ を使う。

対数を含む上界では区間によって必要な精度が変わる。 $\psi$ では [`psi_margin_low`](../PseudoPrime/AnalyticNumberTheory/JointChebyshev/PsiEnvelopeLow.lean#L174) が $[221,223)$ に専用の多項式評価を使う。1423以上では [定数上界との比較](../PseudoPrime/AnalyticNumberTheory/Arithmetic/ChebyshevPsiSqrtLeeNosal1423.lean#L21) で同じ余裕を確保する。 $\theta$ では2657、3100、3295、3500、6539を各区間の左端とし、そこでの対数の下界と区間ごとの誤差上界を比較する。

## 下端を下げると何が起こるか

| 公開定理 | 評価点 | 結論 | ライブラリの証明 |
|---|---|---|---|
| [`psi_error_lower_counterexample`](../ComparatorChallenges/Chebyshev/ChebyshevSolution.lean#L136) | $x=142299/100$ | $E_\psi(x) > 4/5$ | [1422までの最小公倍数](../PseudoPrime/AnalyticNumberTheory/Arithmetic/ChebyshevCounterexamples.lean#L34) |
| [`psi_error_81_lower_counterexample`](../ComparatorChallenges/Chebyshev/ChebyshevSolution.lean#L142) | $x=1699/100$ | $E_\psi(x) > 81/100$ | [16までの最小公倍数](../PseudoPrime/AnalyticNumberTheory/Arithmetic/ChebyshevCounterexamples.lean#L52) |

$n=\lfloor x\rfloor$、 $M_n=\mathrm{lcm}(1,\ldots,n)$ とすると $\psi(x)=\log M_n$ である。Leanのカーネルで次の整数不等式を検査する。

$$
M_{1422}^{16}\le 2^{32148},\qquad M_{16}^{16}\le 2^{312}.
$$

両辺の対数を取ると、対応する指数 $k$ に対して $\psi(x) \le k\log 2/16$ となる。さらに $\sqrt{1422.99} < 37.73$ と $\sqrt{16.99} < 4.13$ を使い、各係数 $c$ について $x-\psi(x) > c\sqrt{x}$ を導く。

したがって、上端を100万に固定して実数区間全体での成立を求めると、下端に選べる最小の整数は $4/5$ で1423、 $81/100$ で17である。最小の実数を決めるには、反例と各整数の間も調べる必要がある。

## 公開定理とComparatorの検査範囲

[課題文](../ComparatorChallenges/Chebyshev/ChebyshevCriterion.lean) と [解答](../ComparatorChallenges/Chebyshev/ChebyshevSolution.lean) には、同じ名前の定理が13件ずつある。[集約モジュール](../ComparatorChallenges.lean) からも解答を読み込める。Leanで証明を使うときは、解答側をインポートする。

```lean
import ComparatorChallenges.Chebyshev.ChebyshevSolution

example {x : ℝ} (hx : 1423 ≤ x) (hu : x ≤ 1000000) :
    |Chebyshev.psi x - x| / Real.sqrt x ≤ (179 / 250 : ℝ) :=
  ComparatorChallenges.Chebyshev.psi_error_le_716_million hx hu

#print axioms ComparatorChallenges.Chebyshev.psi_sinc
#print axioms ComparatorChallenges.Chebyshev.psi_lee_nosal
#print axioms ComparatorChallenges.Chebyshev.theta_sinc
#print axioms ComparatorChallenges.Chebyshev.theta_lee_nosal
```

RHを仮定した証明でLee–Nosal評価が必要なら、ψには [`Arithmetic.psi_lee_nosal_of_RH`](../PseudoPrime/AnalyticNumberTheory/Arithmetic/ChebyshevPsiLeeNosal.lean#L29)、θには [`ThetaLeeNosal.theta_lee_nosal_of_RH`](../PseudoPrime/AnalyticNumberTheory/ThetaLeeNosal/Bound.lean#L93) を使える。ψの証明には [`RiemannZeta.psi_sinc_of_RH`](../PseudoPrime/AnalyticNumberTheory/RiemannZeta/SincPsiBound.lean#L53) の第1項 $E_\psi(x) \le F(L)-299/10000$ で十分なので、最適定数の検証に使う格子を読み込まずに済む。

解答のビルドと、課題文・解答の比較は別の検査である。`PseudoPrime` 直下で次のコマンドを実行する。

```sh
lake build ComparatorChallenges/Chebyshev/ChebyshevSolution.lean
lake comparator --config=ComparatorChallenges/Chebyshev/ChebyshevCriterion.json
```

[比較設定](../ComparatorChallenges/Chebyshev/ChebyshevCriterion.json) の `theorem_names` には11件が並ぶ。100万までの `psi_error_le_eighty_one_percent_million` と `psi_error_le_ninety_four_percent_million` の2件も証明済みだが、この設定での比較対象には含まれない。

2026年12月21日、係数を6.649に更新した `psi_sinc` を含む11件をWSLのUbuntuで比較し、Leanの標準カーネルがすべての解答を受理した。このときの `psi_sinc` に対して `#print axioms` も実行し、依存する公理が `propext`、`Classical.choice`、`Quot.sound` の3つに限られることを確認した。

## 別に残る5課題

[未完の課題文](../ComparatorChallenges/Chebyshev/ChebyshevOpenCriterion.lean) と [対応する解答](../ComparatorChallenges/Chebyshev/ChebyshevOpenSolution.lean) は [別の比較設定](../ComparatorChallenges/Chebyshev/ChebyshevOpenCriterion.json) で管理している。以下の5件はこの解答ファイルに `sorry` が残っている。表の数値はLeanの課題文に従った。

| 課題 | 証明を求めている主張 |
|---|---|
| `psi_error_le_four_fifths` | $1423 \le x \le 36076580711678$ で $E_\psi(x) \le 4/5$ |
| `psi_error_upper_counterexample` | $x=36076580711678.99$ で $E_\psi(x) > 4/5$ |
| `psi_error_le_eighty_one_percent` | $17 \le x \le 36076729684088$ で $E_\psi(x) \le 81/100$ |
| `psi_error_81_upper_counterexample` | $x=36076729684088.99$ で $E_\psi(x) > 81/100$ |
| `psi_buthe_bound` | $11 \le x \le 10^{19}$ で $E_\psi(x) \le 47/50$ |

最後の課題は[Bütheの評価](https://arxiv.org/abs/1511.02032)に対応する。100万までの証明ではいずれの定数についても100万を超える区間の主張は得られない。
