# Miller–Rabin論文の再現手順

## 最初に確認すること

[日本語版PDF](MR_Paper_JA.pdf) と [英語版PDF](MR_Paper_EN.pdf) の冒頭の表では、Leanで形式化した六つの判定と、紙上で導いた二つの系を分けています。英語の概要と検証手順は [README](README.md) にまとめました。以下のコマンドは `lakefile.toml` があるPseudoPrimeリポジトリのルートで実行します。

[検証記録](verification.json) には原稿と照合したLeanソースのSHA-256を記載しています。原稿、図表、計算結果はLeanをビルドせずに確認できます。表の最後の3項目はビルドやカーネル検査の手順です。

| 確認する内容 | コマンドまたは手順 | 検査の範囲 |
| --- | --- | --- |
| 11ビットの判定例 | `python -B doc/MillerRabinPaper/shared/bit_criterion.py 2039 2047` | 命題9.1による判定、最初の棄却底、検査回数と乗算回数 |
| ビット長から検査上限を求める | `python -B doc/MillerRabinPaper/check-arithmetic.py --bits 128 979 980` | 簡便な上限と、四つの主定理から選んだ上限 |
| 紙上の二つの系で省ける素数底 | `python -B doc/MillerRabinPaper/check-arithmetic.py --corollaries` | 上限と素数の個数を9例で比較し、係数0.27の適用端を過ぎた2710通りを調べる |
| 篩を使わずに底を選ぶ | `python -B doc/MillerRabinPaper/check-arithmetic.py --wheel` | 上限の整数計算、法30での列挙、20ビットまでの全入力の判定 |
| 累積最大値の上界 | `python -B doc/MillerRabinPaper/check-arithmetic.py --tail-steps` | 高域の九つの係数について、新しい二次式で前の区間の上界を覆える最小の整数増分を求める |
| 論文中の数値比較 | `python -B doc/MillerRabinPaper/check-arithmetic.py` | Bach・LLSとの検査回数の比較、付録Cの数列の例、対数補正の五区間、定理9の端点比較、111行の対数評価、一様型の有理比較 |
| 通過底の個数 | `python -B doc/MillerRabinPaper/check-arithmetic.py --passing-counts` | 3000未満の全奇合成数でMonierの公式を照合し、一様型の3例で通過底とその生成する部分群を数える |
| 最小証人の分布 | `python -B doc/MillerRabinPaper/check-witness-counts.py` | 表17の件数と100万未満の全奇合成数。公開一覧を調べるには[全件の検算](#64ビットまでの最小証人の分布を再計算する)を参照 |
| 対数補正の区間と係数 | `python -B doc/MillerRabinPaper/check-fixed-ranges.py` | 低域の比較と例外域、九つの二次上界、中域の1002区間の接続、高域の上限 |
| 階段関数の高さからの検算 | `python -B doc/MillerRabinPaper/check-fixed-short.py` | 二つの核の零点と差商、ガンマ項、五区間での素数冪和を両符号について再計算 |
| 原稿の共通入力 | `python doc/MillerRabinPaper/maintain.py --check-generated` | 係数表、Leanの抜粋、出題と解答の定理文 |
| 図と生成スクリプトの一致 | `python -B doc/MillerRabinPaper/maintain.py --check-figures` | 全4図のPDFとSVGを再描画して配布物と照合 |
| 組版した日英のPDF | `python doc/MillerRabinPaper/check-pdfs.py` | 表題、文献、図中の文字、通過底の個数、第8節の数表6点、命題9.1の条件、Lean宣言と計算例、二つの系による検査回数の差、篩を使わない場合の計算例、累積上界の9行、最小証人の分布、定理9の表と掲載コード、係数表111行の数値とリンク先、一様型の比較表9行 |
| 配布物と保存記録 | `python doc/MillerRabinPaper/check-verification.py --paper-only` | 配布物のハッシュと保存した公理検査の出力 |
| コミット済みのLeanソース | `python doc/MillerRabinPaper/check-verification.py` | PDFで参照したすべてのLeanファイル、依存設定と出題設定を照合 |
| Miller–Rabinの六つの判定 | `pwsh -File ./doc/MillerRabinPaper/verify-lean.ps1` | 解答の増分ビルドと各定理の公理依存 |
| Chebyshev関数の二つの評価 | `pwsh -File ./doc/MillerRabinPaper/verify-lean.ps1 -Chebyshev` | `psi_sinc` と `theta_sinc` の解答の増分ビルドと公理依存 |
| 六定理の独立検査 | [Linuxで定理文と証明を照合する](#linuxで定理文と証明を照合する) | 隔離環境でのビルド、定理文の照合、各カーネルによる検査 |

## 論文中の数値を検算する

[検算スクリプト](check-arithmetic.py) はPython 3.9以降の標準ライブラリだけを使います。最適化オプション `-O` は付けずに実行してください。17項目の検査がすべて `OK` になれば、解析的な評価を前提にした数値比較を再現できています。対数の級数の剰余を等比級数で抑え、円周率にはマチンの公式と逆正接の交代級数を使います。整数と有理数で計算するため、浮動小数点数の丸めには依存しません。

- [Chebyshevの解答](../../ComparatorChallenges/Chebyshev/ChebyshevSolution.lean) にある `psi_sinc` は実数 $x \ge 101$、`theta_sinc` は実数 $x \ge 2657$ が対象です。 $\psi$ の二つの最適定数は $223$ の左極限から決まります。 $\theta$ の評価では $35/1000$ と $37/4$ を使います。
- Gaussian補正、対数補正、二次上限の最小値が切り替わる4か所では、両端で差の符号を調べます。指数関数は64次まで展開し、残りを等比級数で抑えてから逆数を取ります。判定に使う整数上限は $L=700,1000$ で床関数の値も確かめます。
- 全域の二次係数は、公開済みのMiller–Rabin判定では $0.27006127589021$ です。[RHを仮定した最適評価](../../PseudoPrime/AnalyticNumberTheory/RiemannZeta/OptimalBound.lean) と符号付き素数冪和の上下界を紙上で組み合わせると、係数を $0.27006127588995$ に下げられます。
- 係数 $0.27$ を $\ln n \le 300000$ に適用する系では、[Bütheの定理2の式(1.5)](https://arxiv.org/pdf/1511.02032v2#page=2) から必要な片側評価を得ます。[有限認証の記録](#係数027の公開結果と認証費用) には、同じ片側評価を別途Leanで調べた範囲と費用を記載しています。

二つの系を導く最後の推論は論文で示しています。`verify-lean.ps1` で公理依存を調べられるのは、Miller–Rabinの六つの判定とChebyshev関数の二つの評価です。

### 命題9.1の判定例を再現する

自然数 $k$ と $2^{k-1} < n < 2^k$ を満たす奇数 $n$ を取ります。[命題9.1のLean宣言](shared/generated/prime_millerRabin_criterion_of_lt_two_pow.lean.txt) は `prime_millerRabin_criterion_of_lt_two_pow` です。下端の条件から $1 < n$ が、上端の条件から $\ln n < k\ln 2$ が従います。

主定理1.3の係数を $d$ とします。Leanの証明で使うのは $\ln 2 < 0.6931471808$ と $100d(0.6931471808)^2 < 13$ です。後者は $d$ と $0.6931471808$ を小数第4位まで切り上げても成り立ちます。

$$
d(0.6931471808)^2 < 0.2701\cdot(0.6932)^2 = 0.129790137424 < 0.13.
$$

命題9.1の整数上限は $V_k=\max(2,\lfloor 0.13k^2\rfloor)$ です。素数 $p$ が $p \le d(\ln n)^2$ を満たすとき、 $100p \le 13k^2$ なので $p \le \lfloor 0.13k^2\rfloor$ です。Leanでは $\lfloor 0.13k^2\rfloor=\lfloor 13k^2/100\rfloor$ を自然数の除算で求めます。

帰納法で得られる $k^2+2 \le 2\cdot 2^k$ と下端の条件 $2^{k-1} < n$ から、 $13k^2 < 52\cdot 2^{k-1} < 100n$ が従います。したがって、切り捨てる前から $0.13k^2 < n$ です。奇数 $n > 1$ は $2 < n$ も満たすので、 $V_k < n$ です。これで、素数入力がすべての検査を通過することが定理1.1から分かります。

[判定例のプログラム](shared/bit_criterion.py) は先頭のゼロを除いた二進表示の桁数 $k$ から、整数の上限 $V_k$ を `max(2, (13*k*k)//100)` で求めます。入力は1より大きい奇数に限ります。

実際のビット長より小さい $k$ を選ぶと、必要な底を見落とすことがあります。例えば $2047=23\cdot89$ に $k=4$ を使うと、 $V_4=2$ です。底2では $2^{11}\equiv1\pmod{2047}$ なので、 $2^{1023}=(2^{11})^{93}\equiv1\pmod{2047}$ となり、2047は通過します。逆に、素数3を先頭のゼロも数えて5ビットとすると、 $V_5=3$ となり、底3で棄却されます。

```sh
python -B doc/MillerRabinPaper/shared/bit_criterion.py 2039 2047
```

```text
2039: prime, cutoff=15, bases=6, products=102
2047: composite, witness=3, cutoff=15, bases=2, products=36
```

どちらも11ビットで、上限は15です。2039は13までの六つの素数底で通過します。2047は二つ目の底3で棄却されます。乗算回数には法 $n$ での二乗を含め、素数の列挙と最大公約数の計算は含めません。第9.5.1節で、一つの底につき乗算は高々 $2k-4$ 回で済むことを示しています。

### ビット長だけから素数底の上限を求める

2〜4ビットでは底2だけで十分です。128ビットなら $V_{128}=2129$ となり、2129以下の素数は320個です。

```sh
python -B doc/MillerRabinPaper/check-arithmetic.py --bits 128 979 980
```

このコマンドは $V_k$ と、[四つの主定理から選んだ式](shared/bit-selection.tex) で求める上限 $U_k$ を出力します。128ビットでは $U_{128}=1410$、979ビットでは $U_{979}=115121$、980ビットでは $U_{980}=115647$ です。980ビットの入力全体にはGaussian補正を使います。個別の入力で $\ln n \le 679.09025$ を確認できれば、四分の一上限も使えます。

```sh
python -B doc/MillerRabinPaper/check-arithmetic.py --all-floors
```

検査の対象は2ビットから43693ビットまでの43692通りです。各ビット長で上限を有理区間に収め、両端の床が一致することを確かめます。そのビット長で最小の奇数 $n=2^{k-1}+1$ について、 $13k^2 < 100n$ と $U_k \le V_k < n$ も検査します。932ビットから949ビットでは四分の一上限とGaussian補正が同じ値です。43694ビット以上を `--bits` に指定すると、二次式の床が確定するまで $\ln 2$ の級数の項数を倍増します。

### 紙上の二つの系を使うと何個の素数底を省けるか

四つの主定理で求めた上限 $U_k$ と、系9.1・9.2も加えた上限 $W_k$ を比べます。どちらも同じビット長の入力に共通の上限です。この比較で系9.2の係数 $0.27$ を使うのは $k\ln 2 \le 300000$ のときです。係数表111行の有限比較は使いません。

~~~sh
python -B doc/MillerRabinPaper/check-arithmetic.py --corollaries
python -B doc/MillerRabinPaper/check-arithmetic.py --corollaries 25890 25891 25893 432808 432809
~~~

引数を省くと、[第9.5.2節の9例](shared/bit-corollaries.tex) で $U_k$ と $W_k$ を計算し、区間 $(W_k,U_k]$ の素数を篩で数えます。ビット長を指定すると、各上限とその差を表示します。上限が初めて下がる25891ビットと、その次の25892ビットでは、除いた区間に素数がありません。25893ビットで初めて86971999と86972021を省けます。

432808ビットでは $U_k-W_k=5514817$ で、最後まで判定するときの検査回数が230734回減ります。

432809ビットからは主定理1.3の二次係数 $d$ と系9.1の $d_s$ を比較します。435518ビットまでの2710通りでは、二つの実数の上限の差は $0.024$ 未満です。床が初めて異なるのは432817ビットです。このとき $U_k$ は偶数で、検査回数は変わりません。差が1のときに上端 $U_k$ を試し割りすると、初めて素数になるのは435518ビットの24610784381です。

### 篩を使わずに底を選ぶ

命題9.1で必要なのは、上限 $V_k$ 以下の素数をすべて底に含めることです。第9.5.3節では、この範囲の合成数を底に加えても判定が変わらないことを示します。

上限を求めるときは $k^2$ を100で割ってから、商と余りにそれぞれ13を掛けます。 $k < 2^{64}$ なら途中の値も符号なし128ビットに収まります。

~~~sh
python -B doc/MillerRabinPaper/check-arithmetic.py --wheel
~~~

候補は30未満の素数と、31以上で30と互いに素な整数です。上限に等しい候補も調べます。128ビットでは $V_k=2129=30\times70+29$ です。30未満の素数は10個で、続く70組には候補が8個ずつあります。すべて通過したときの検査回数は $10+70\times8=570$ 回です。素数だけを試す表14の320回と比べて250回増えます。

検算の対象は $0 \le n < 2^{20}$ の1,048,576個の整数です。 $0,1$ と偶数を先に処理し、残る入力では $n-1=2^s m$ の奇数部分 $m$ を $n$ の上位ビットから読み取ります。判定結果は全件でエラトステネスの篩と一致しました。

19ビットでは $V_k=46$、20ビットでは $V_k=52$ です。合成数の底49が初めて加わる境目もこの範囲に含まれます。

### 高域の係数を累積最大値に適用する

[第9.7節の九つの組](shared/cumulative-steps.tex) は、[高域の証人上界](../../PseudoPrime/PrimeTestBounds/MillerRabin/RefinedExplicitTail.lean) と [最後の上界](../../PseudoPrime/PrimeTestBounds/MillerRabin/RefinedFixedTail.lean) に基づきます。[累積上界の定義](../../PseudoPrime/PrimeTestBounds/MillerRabin/RefinedQuadraticHistory.lean) では、下端 $T_i$ の小さい順に [直前の上界を残す操作](../../PseudoPrime/PrimeTestBounds/MillerRabin/QuadraticHistoryStep.lean) を繰り返します。

~~~sh
python -B doc/MillerRabinPaper/check-arithmetic.py --tail-steps
~~~

前の係数を $a_{i-1}$、次の係数を $a_i$ とし、 $a_{i-1}T_i^2/a_i=x/y$ を正整数の比で表します。求めるのは $ym^2 \ge x$ を満たす最小の正整数 $m$ です。 $ym^2 < x$ は $ym^2 \le x-1$ と同値なので、整数平方根を使うと

$$
m=1+\lfloor\sqrt{\lfloor(x-1)/y\rfloor}\rfloor
$$

と計算できます。表の最終列は $h_i=m-T_i$ です。

最終行では $h_9=7198367$ で、一つ小さい増分では前の上界を覆えません。ここでの最小性は二次式同士の比較に限ります。

紙上の系9.1を使うと、最初の係数 $d_s$ が第1行と第2行の係数を下回るので、この2行を省けます。第3行では $a_3(T_3+31)^2 < d_s T_3^2 \le a_3(T_3+32)^2$ となります。増分は63から32に減り、第4行以降は変わりません。

### Bachの定理2と同じ条件で検査回数を比べる

[Millerの改良法](https://www.cs.cmu.edu/~glmiller/Publications/Papers/Mi76.pdf) は小さい素数を順に調べて素数性を決定的に判定します。論文では各底での強い検査をMiller–Rabinテストと呼び、[Rabinの確率版](https://doi.org/10.1016/0022-314X%2880%2990084-0) と底の選び方を区別しています。

[ビット長別の表](shared/bit-counts.tex) では同じ $k$ ビットの入力に一つの上限を使います。 $L_k=k\ln 2$ とおくと、[Bachの定理2](https://doi.org/10.1090/S0025-5718-1990-1023756-8) の上限は $2L_k^2$、[LLSの定理1.1](https://arxiv.org/pdf/1309.3595v3#page=2) の上限は $L_k^2$ です。本稿の列には三つの全域上限の最小値を使い、 $L_k \le 679.09025$ の場合は四分の一上限も候補に加えます。

`check_bit_counts` は表14の11行で各上限を上下から挟み、両端の床が一致することを確かめます。次にエラトステネスの篩で4030331までの素数を数えます。128ビットの場合、Bachが $\pi(15743)=1836$ 個、LLSが $\pi(7871)=993$ 個、簡便な上限が $\pi(2129)=320$ 個、対数補正が $\pi(1410)=223$ 個です。途中で棄却せずに上限まで試したときの個数です。実行時間は測定していません。

検算スクリプトの `check_small_odd_inputs` は3から999999までの奇数499999個を調べます。判定の照合にはエラトステネスの篩を、最初に棄却する素数底の照合には組み込みの `pow` による[付録Cの検査](shared/sequence_checks.py)を使います。検査回数と乗算回数も上限内でした。素数78497個は $V_k$ 以下の全素数底で通過し、合成数421502個は $U_k$ 以下で棄却されました。全域の上限は第9.5節で主定理から導いています。

[Mennilloの定理6.5](https://doi.org/10.5281/zenodo.25104590) は二つの仮定の下で、2からBachの上限までの整数底を入力未満に限って調べる判定をLeanで証明しています。本稿第10節で示すように、真部分群の外にある最小の正整数は素数です。そこで表14ではBach欄でも素数底だけを数えます。

### 入力を固定して通過底を数える

第4節で使うのは、素因数分解から通過底の個数を求める [Monierの公式](https://doi.org/10.1016/0304-3975(80)90007-9) です。最初の冪が1になる解と、反復平方の同じ段階で各素数冪を法として $-1$ になる解を数えます。次のコマンドでMRテストの結果と照合できます。

~~~sh
python -B doc/MillerRabinPaper/check-arithmetic.py --passing-counts
~~~

対象は $9 \le n < 3000$ の奇合成数1070個です。各入力で $1 \le a < n$ の底をすべて試し、合計1,655,108組を検査します。9の通過底は1と8で、全8個の底のうち4分の1、単元6個のうち3分の1を占めます。

第6節では一様Korselt三素数積を扱います。三つのLegendre記号がすべて $-1$ の単元は必ず通過します。その一つを $b$ としたとき、 $a$ を $ab$ に送る写像は、三つとも $+1$ の単元の集合から三つとも $-1$ の単元の集合への全単射です。この対応を確認し、通過底の個数と、それらが生成する部分群の位数を次の3例で比べました。

| 入力 | 単元の個数 | 通過底の個数 | 通過底が生成する部分群の位数 |
| ---: | ---: | ---: | ---: |
| 8911 | 7128 | 1782 | 1782 |
| 29341 | 25920 | 4050 | 6480 |
| 410041 | 391680 | 56610 | 97920 |

29341では、通過する底2と6を含む部分群に、棄却する底3も商として入ります。通過底の個数と部分群の位数に差が生じる一例です。個数の公式と部分群の等式は本文で証明しました。

### 有限計算の記録と表を照合する

[付録Cのコード](shared/sequence_checks.py) は次のコマンドでも実行できます。

```sh
python -B doc/MillerRabinPaper/shared/sequence_checks.py
```

検査の対象はA014233の13項とA382791の先頭10項です。各項で因数の積と素数性、最初に棄却する素数底を確かめ、三素数積ではKorselt条件と2進付値も調べます。`check_sequence_examples` はこのコードの実行結果を日英の表および[図2のデータ](figures/oeis_mr_records.csv) と照合します。

82ビットの範囲内にある $M_{13}=3317044064679887385961981$ は最初の13個の素数底をすべて通過し、底43で棄却されます。これより小さい82ビットの奇数に13個の素数底で足りることは、[SorensonとWebsterの定理1.1](https://arxiv.org/pdf/1509.00864v1#page=2) によります。

### 64ビットまでの最小証人の分布を再計算する

[表17](shared/witness-counts.tex) は $9 \le n \le 2^{64}$ の奇合成数を対象とします。第3列はその素数底で初めて棄却される個数、第4列はその底まで通過した個数です。次のコマンドで表の各行の計算と図2の例を照合し、100万未満の奇合成数をすべて検査します。

```sh
python -B doc/MillerRabinPaper/check-witness-counts.py
```

[FeitsmaとGalwayの表（2026年10月29日保存版）](https://web.archive.org/web/20261029105552/https://www.cecm.sfu.ca/Pseudoprimes/index-2-to-64.html)は $2^{64}$ 未満の底2のFermat擬素数を収録しています。注釈版の第2列では `S` が強擬素数の印です。例えば341の欄は空白で、2047の欄には `S` があります。

表17を検算するには、[Wojciech Izykowskiのページ](https://miller-rabin.appspot.com/)の「Links」節から `2-SPRP-2-to-64.zip` を取得してください。同梱の `readme.txt` によると、この一覧はFeitsmaとGalwayの表から底2の強擬素数だけを抜き出したものです。

同じ「Links」節にZIPの大きさ（203,889,146バイト）とSHA-256が載っています。次のコマンドでZIPの保存先を指定すると、スクリプトがSHA-256を公表値と照合してから `2-SPRP-2-to-64.txt` を読みます。

```sh
python -B doc/MillerRabinPaper/check-witness-counts.py --archive 2-SPRP-2-to-64.zip
```

公開一覧にある31894014個の整数が範囲内の奇数で、重複なく昇順に並び、底2を通過することを確認します。次に、3から37までの素数を小さい順に試して最初に棄却する底を求めます。どの底も入力より小さいため、棄却はその整数が合成数であることの証明にもなります。

各証人を1バイトで表し、入力順に連結した列のSHA-256を保存値と照合します。100万未満の46個については、篩で列挙した奇合成数のうち底2を通過するものと過不足なく一致するかも調べます。

底2で棄却される個数は奇合成数の総数 $2^{63}-\pi(2^{64})$ から31894014を引いて求めます。素数個数の出典は [Baillie、Fiori、Wagstaffの第2.1節](https://homes.cerias.purdue.edu/~ssw/bfw.pdf#page=2) です。一覧の完全性は配布元に依拠します。全件を再計算したのは公開一覧に載っている整数です。この集計はLeanによる形式証明の対象に含めていません。

### 対数補正の区間をつなぐ

[第8節の検算](check-fixed-ranges.py) にはPython 3.9以降とGitを使います。最初に3000未満の奇合成数1070個を試し割りで列挙します。底2を通過するのは2047だけで、底3がこれを棄却します。次に、区間ごとの計算を日英共通の三つの表と照合します。

1. 小さい素数の積を重みに従って数え、 $2^{13} \le M < 2^{949}$ を覆う87区間で個数の下界を確かめます。
2. [低域の最小差](shared/fixed-low-minima.tex) を求めるため、左端で底の上限を、右端で対数導手の和の上界を調べます。二つの例外域を除くと、重みの総和 $r$ が1の場合は136区間、3の場合は790区間で、最初の105区間は共通です。例外域で一様型に使う23区間のうち18区間では通常の比較が成り立ちます。残る五区間では下界が右端の閾値に届きません。
3. [九つの二次上界](shared/fixed-transition-rows.tex) の各左端で係数の差を $10^8$ 倍した床を求めます。[中域の表](shared/fixed-middle-spans.tex) の対象は1002区間です。各区間の接続を調べ、切断位置を動かす306区間では両端で上限を確かめます。最後に高域の一次式二つと定数係数二つを比較します。

表の最終列は $10^{11}(S_{j,r}(m)-D^+)$ の最小値を挟む区間です。 $r=1$ では $\ln 3$ を上から丸めた $D^+$ を使います。表の下端は5119で、丸める前の $D$ で差を求めると、その床は5126になります。

一方、 $r=3$ では $D^+=D=2h$ で、第82行の $m=31547$ が最小差を与えます。[区間の両端](../../PseudoPrime/PrimeTestBounds/MillerRabin/FixedShortLow82TripleSpan.lean)、[整数和](../../PseudoPrime/PrimeTestBounds/MillerRabin/FixedShortLow82TripleSteps.lean)、[補正と分母](../../PseudoPrime/PrimeTestBounds/MillerRabin/FixedShortLow82TripleInitial.lean) から、 $\lfloor10^{11}(x+d)/w\rfloor=72980252001175$ と $10^{11}\cdot2h=72980252000000$ を得ます。差が1175なので、区間全体で $S_{82,3}(31547) > 2h$ が成り立ちます。

階段関数の高さを復元する処理は [五区間の検算](check-fixed-short.py) と共通です。各底 $p$ について、[24項の対数級数](../../PseudoPrime/Analysis/PrimeLog20.lean) と整数平方根から[補間の重み](../../PseudoPrime/PrimeTestBounds/MillerRabin/FixedShortAllocation.lean) を再現し、別に求めた小数40桁の区間を用いて誤差の上界を確かめます。高さの列とそれをずらした列の内積から自己相関を求め、39組の階段関数について[整数和](../../PseudoPrime/PrimeTestBounds/MillerRabin/FixedShortScore.lean) を計算し直します。

底が同じなら、どの冪にも同じ判定条件を使えます。そこで $\min(rz,-z)=rz-(r+1)\max(z,0)$ を使い、いったん全部の項を $rz$ で集計してから、 $p > m$ に対応する $\max(z,0)$ の寄与を $r+1$ 倍して引きます。低域955件と中域127件の整数和はすべてコミット済みの値と一致しました。

中域の一部で使う $E(t)$ の下界 $-0.716$ は素数冪の間での単調性から検算できます。 $179871 < q < 10^6$ の素数冪62275個で $\psi(q-)$ を下から抑え、右端 $10^6$ も含めて第8.4節の整数不等式を確かめます。

この検算の入力には、尾部とガンマ項の補正、切断位置を動かす区間の補間誤差が含まれます。零点数の偶奇を使う五区間では次の手順で符号別の素数冪和も計算し直します。

### 対数補正で使う五区間を検算する

まず、`maintain.py --check-generated` で、[主核の区間](shared/fixed-band-spectrum.tex)、[原点での値とガンマ項の区間](shared/fixed-band-limits.tex)、[五区間の端点と素数冪和の下界](shared/fixed-band-rows.tex) をコミット済みのLeanソースと照合します。次に、`check-arithmetic.py` で二つの不等式を検算します。

- `check_fixed_spectrum` は二つの核について $t^2$ の区間 $[0,1]$ をそれぞれ六つに分け、差商の評価から零点を数える不等式を確かめます。係数は本文と同じく小数第3位で外向きに丸めています。
- `check_fixed_bands` は五区間それぞれで二つの符号を検査します。係数が負なら区間の下端を使います。最も余裕が小さい $m=811$ の負号の場合でも、計算値 $-46.1000043631348$ は目標の $-46.1$ を下回ります。

比較式に代入する $M_s$ は、Leanの証明で使う素数冪和の下界です。表の末尾二列には [別のスクリプト](check-fixed-short.py) で和 $D_s(m)$ を直接計算し、小数第6位まで残して切り下げた値を載せました。例えば $m=811$ の負号側では、証明に使う下界が $155.3086$、切り下げた値が $155.692314$ です。

直接計算にはPython 3.9以降とGitを使います。最適化オプション `-O` は付けず、冒頭の表のコマンドを実行してください。

1. コミット済みの `FixedShortLowRow25.lean` と `FixedShortLowRow34.lean` から、高さを各1600個読み出します。各行で、指定した区間の両端で正弦級数の符号が異なることを確認し、自己相関と差商を計算します。
2. 微分方程式を終点から逆向きに解き、各区画で19次までのテイラー多項式を求めます。計算に使う区間には剰余と丸め誤差を含めます。
3. 主核のガンマ項は $N=1550$ 項まで足します。残りの評価に使う不等式は $r_i=2i+1/2$ に対する $\sum_{i\ge N}r_i^{-2}\le 1/(4N-1)$ です。凸関数 $(2x+1/2)^{-2}$ の各区間 $[i-1/2,i+1/2]$ での積分が中央の値以上になることから従います。補正項は定数項と最初の12項を足し、残りの絶対値が $0.002$ 以下になることを確かめます。
4. $p^e \le 179871$ を満たす16459個の素数冪を列挙します。各点 $e\ln p$ で核を評価し、素数 $p$ と $m$ の大小に応じて重みを選びます。五区間の両符号で、和の上下端を $10^6$ 倍した床が一致し、切り下げた値も $M_s$ を上回ることを確認します。
5. 残りの素数冪から生じる損失を検算します。 $\exp(16) < 9000000$ で、900万以下の素数冪は100万個以下です。 $p^e \le \exp(16)$ なら $\ln p \le 16$ なので、 $\psi(\exp(16)) \le 16000000$ です。本文の核の絶対値と分母の評価を使うと、損失は $0.01$ 未満になります。

比較式に加える誤差は、素数冪和の損失と三指標分のガンマ項の剰余を合わせた $0.01+3\cdot 0.002=0.016$ です。この直接計算ではLeanの補間用の重み表を使いません。Leanの証明自体を検査する手順は「[Linuxで定理文と証明を照合する](#linuxで定理文と証明を照合する)」にまとめました。

### 係数 $1/5$ の三つの区間を検算する

定理9では $18 \le L \le 99$ を三つの区間に分けます。付録Aの「三つの有理区間」には[検算用のPythonコード](shared/one_fifth.py)をそのまま掲載しています。この計算だけを再現するには、次のコマンドを実行してください。

```powershell
python -B doc/MillerRabinPaper/shared/one_fifth.py
```

出力の各行には区間 $[a,u]$ と、[表](shared/one-fifth-table.tex)の右二列に対応する差が並びます。 $\alpha=559/1250$ とすると、 $\alpha L-b$ の最小値は左端の $\alpha a-b$ です。 $\alpha L-(L/2-d)$ の最小値は右端の $d-(33/625)u$ です。例えば最後の区間では、右端の差は $39/12500$ になります。

`check-arithmetic.py` は表の入力から両端の差を計算し、掲載コードの出力と照合します。補正量 $d$ は [LocalEvenAnchors.lean](../../PseudoPrime/PrimeTestBounds/MillerRabin/LocalEvenAnchors.lean) の値を使います。解析的な評価の適用には定理9の仮定が必要です。

### 四分の一上界の三つの上端を照合する

- 対数補正から得る上端は、[係数表の検算値](shared/coefficient-checks.csv) の $c=0.250$ の行で確認できます。 $g_*(645.605) < 1/4 < g_*(645.606)$ です。
- [一様型の証明](../../PseudoPrime/PrimeTestBounds/MillerRabin/QuarterUniformTo663.lean) は $\ln n=663$ までの区間をつなぎます。 [階段核と固定切断](../../PseudoPrime/PrimeTestBounds/MillerRabin/QuarterStairUKT.lean) で $679.09025$ まで延ばします。 [対数補正の証明](../../PseudoPrime/PrimeTestBounds/MillerRabin/FixedShortTransition.lean) でも $645.606 \le \ln n \le 679.09025$ でこの四分の一上界を使います。
- 研究資料の上端 $724.590777383930$ には、先行区間の評価と計算Bの有限比較が必要です。追加区間の前提と検算範囲は後述します。

検査項目 `check_quarter_certificates` では、日英共通の [一様型の数表](shared/quarter-comparisons.tex) を読み、対数を右端、負の冪を左端で抑えます。上の3行では [比較差の下界](../../PseudoPrime/PrimeTestBounds/MillerRabin/QuarterPsi08Certificates.lean) を調べます。下の6行のうち、[最初の2区間](../../PseudoPrime/PrimeTestBounds/MillerRabin/QuarterUniform532.lean) では $\psi$ の誤差係数 $0.7$ を使い、[残る4区間](../../PseudoPrime/PrimeTestBounds/MillerRabin/QuarterUniform556.lean) では $1/3$ と第一極の補正を使います。 [主指標側の計算](../../PseudoPrime/PrimeTestBounds/MillerRabin/SquarePrincipalWindow.lean) を反映した比較差が各行の下界を上回ることを確かめます。

さらに、[二シフトのEuler尾部](../../PseudoPrime/PrimeTestBounds/MillerRabin/QuarterTwoShiftEuler.lean) の三つの係数を下から評価します。 [反射Euler和](../../PseudoPrime/PrimeTestBounds/MillerRabin/QuarterBridgeReflect663.lean) では $2701$ 以下の素数冪で五つのモーメントの下界を検算します。これらの検査は、本文で用いる解析的な不等式を前提としています。

## 原稿の組版

各版のメインファイルは [ja/MR_Paper_JA.tex](ja/MR_Paper_JA.tex) と [en/MR_Paper_EN.tex](en/MR_Paper_EN.tex) です。各言語のディレクトリに要旨、本文、付録があります。TeXを変更したときは日英両版を組み直します。

~~~powershell
& ./doc/MillerRabinPaper/build.ps1 -Language Both
~~~

組版にはTeX Live 2026のLuaHBTeX 1.24.0、LuaTeX-ja、fontspec、minted、longtable、hyperrefを使います。コードの組版にはlatexmintedが必要です。日本語フォントは [ja/fonts.tex](ja/fonts.tex) で指定します。Noto CJKが見つからなければ原ノ味フォントを使います。欧文はLatin Modernです。

`build.ps1` は目次、定理索引、参照情報が安定するまでLuaLaTeXを実行します。既定の出力先は `.tmp/mr-paper-build/` です。`-Language Both` はその下の `ja/` と `en/`、日本語版だけの `-Language JA` は出力先の直下、英語版だけの `-Language EN` は `en/` に保存します。引数を省いた場合は日本語版だけです。出力先の変更には `-OutputDirectory` を指定してください。`TEXMFCACHE` を省略すると、フォントキャッシュも同じ出力先に保存されます。

組版中はファイル名に `working-` を付けます。最終回の検査に通ると、出力先に `MR_Paper_JA.pdf` または `MR_Paper_EN.pdf` としてコピーします。組版が途中で止まった場合は、作業中のログ `working-MR_Paper_JA.log` または `working-MR_Paper_EN.log` を確認してください。

初回は引用番号を読み込む前に未定義の警告が出ることがあります。最終回に未解決の参照、重複した文献キー、紙面からはみ出す図表や数式、欠落した文字が残ると、ビルドは失敗します。

[日英共通の文献一覧](shared/references.tex) には、112件の文献があります。主な引用キーとPDFでの表示を次の表に示します。

| TeXの引用キー | PDFでの表示 |
|---|---|
| `Monier` | [Mon] |
| `BachShallue` | [BS] |
| `FeitsmaGalway` | [FG] |
| `SPRP64` | [Izy] |
| `AlpogeClaude` | [AC] |
| `OAIATG` | [382] |
| `MROAI` | [OAI] |
| `OAIERHPaper` | [384] |
| `G3`、`B6`、`R1`、`G4`、`G5`、`G4T` | 各キーと同じ文字列 |

[PDFの検査スクリプト](check-pdfs.py) で使うのはPopplerの `pdfinfo`、`pdftotext`、`pdftohtml` です。表題、文献のリンク先、分布表12行の数値をTeXと照合し、4図の凡例と目盛りを本文中の図と比べます。第6節の検査対象は29341の通過底数と部分群の位数です。

命題9.1で確認するのはビット長の条件、床関数の位置、係数 $0.13$ の計算と二つの不等式 $0.13k^2 < n$、 $V_k < n$ です。ビット長の条件を一つずつ外した反例と、11ビットの判定例の乗算回数も調べます。

付録D.5では公開定理の主張と証明をLeanの抜粋と照合します。解説の検査対象は、解答にある五つの補題と自然数の除算に使う二つの補題の名前です。

係数表の検査対象は各行の四つの数値、計算法を示す右肩の記号とそのリンク先です。数値をCSVと照合し、リンクが該当の計算法に飛ぶことを確認します。

付録AとCでは、PDFから抽出したPythonコードと実行用ファイルの構文木を比較します。付録Cは複数ページにわたるため、等幅フォントの文字幅と印字位置から字下げを復元し、ページごとの余白の違いを取り除きます。

~~~powershell
python -B doc/MillerRabinPaper/check-pdfs.py --build-root .tmp/mr-paper-build
~~~

配布前に組版ログ、改ページ、数式の配置を確認し、両版のPDFを `doc/MillerRabinPaper/` にコピーしてください。`--build-root` を省くとコピー先を検査します。配布したPDFを識別する値がSHA-256です。再組版すれば、作成日時などの違いでハッシュが変わることがあります。

~~~powershell
git rev-parse HEAD
Get-FileHash ./.tmp/mr-paper-build/ja/MR_Paper_JA.pdf -Algorithm SHA256
Get-FileHash ./.tmp/mr-paper-build/en/MR_Paper_EN.pdf -Algorithm SHA256
~~~

## 日英の原稿を更新する

章と付録の順序は `shared/contents.tex`、参考文献は `shared/references.tex`、主要係数は `shared/bounds.json`、111係数の表は `shared/coefficient-intervals.csv` で管理します。図とLeanの抜粋は日英共通です。素数入力の通過定理、六つの判定定理、外部定理からGRHを導く証明、`psi_sinc` と `theta_sinc` はComparatorの解答から、GRHとERHの定義はライブラリから抽出します。

`maintain.py` は実行開始時に `HEAD` を一度だけ解決し、同じコミットからLeanソースと出題設定を読み取ります。作業中のLeanファイルを変更しても、コミットされるまでは論文の抜粋に反映されません。

ERHの定義は [ERH.lean](../../PseudoPrime/AnalyticNumberTheory/NumberField/ERH.lean) の `ExtendedRiemannHypothesis` です。[EquivalentForms.lean](../../PseudoPrime/AnalyticNumberTheory/NumberField/EquivalentForms.lean) の `AlpogeERH` はその別名なので、本文では定義本体と別名の宣言を続けて示します。

共通入力の再生成には `--generate`、書き換えずに照合するには `--check-generated` を使ってください。どちらもMiller–Rabinの六定理とChebyshevの二定理について出題と解答の定理文を比較します。命題9.1ではコミット済みの解答から五つの補題を読み取り、付録D.5で説明した式と補題の参照関係を確かめます。対数補正で照合するのは五区間の端点、素数冪和の下界、二つの核の差商とガンマ項の区間です。`--check-generated` は両版で実際に読み込む章と付録の引用キーも文献定義と照合します。

~~~powershell
$maintain = './doc/MillerRabinPaper/maintain.py'
python $maintain --generate
python $maintain --check-generated
python $maintain --check
~~~

`--check` はさらに、日英の各章と共通入力を [前回の対訳確認記録](translation-status.json) と照合します。`Paper inputs need review` に列挙された箇所は、前回の確認後に変更されています。`--record-review` を実行するのは、人が日英の主張を照合した後に限ってください。次の例では確認を終えた章だけを指定しています。すべて確認した場合は `--section` を省略できます。

~~~powershell
python $maintain --record-review --section sections/global-bounds
python $maintain --record-review --section shared --section comparator_excerpts
python $maintain --check
~~~

## 図と係数表を再生成する

4点の図をそれぞれPDFとSVGで出力します。原稿にはPDFを使います。各スクリプトは [主要係数](shared/bounds.json) を読み、図に使う数値と原稿の数値をそろえます。曲線を描くときは浮動小数点数を使います。交点や端点の判定は前述の有理計算で行います。

| 図 | 出力 | 生成スクリプト | 図の読み方 |
| --- | --- | --- | --- |
| 全域上限 | [PDF](figures/gaussian_bounds.pdf)・[SVG](figures/gaussian_bounds.svg) | [plot_gaussian_bounds.py](figures/plot_gaussian_bounds.py) | $10 \le L \le 60000$ で3定理を比較します。差 $10^3(\min(F,B_d)-B_*)/L^2$ が正なら対数補正が有利です。 |
| OEISの記録と個別の証人 | [PDF](figures/oeis_mr_bounds.pdf)・[SVG](figures/oeis_mr_bounds.svg) | [plot_oeis_mr_bounds.py](figures/plot_oeis_mr_bounds.py) | [記録](figures/oeis_mr_records.csv) はA006945とA014233に基づきます。階段状の累積最大値に、Bachの定理2、LLS、本稿の三つの全域上限を重ねます。菱形は最小証人19の例、正方形は $2^{64}$ での累積最大値37です。 |
| 111行の包絡 | [PDF](figures/low_mr_envelope.pdf)・[SVG](figures/low_mr_envelope.svg) | [plot_low_mr_envelope.py](figures/plot_low_mr_envelope.py) | (a) はOEISの掲載範囲、(b) は $\log 3000 \le L \le 800$、(c) は $\ln 9 \le L \le 10^6$ です。 |
| 係数ごとの上端 | [PDF](figures/coefficient_intervals.pdf)・[SVG](figures/coefficient_intervals.svg) | [plot_coefficient_intervals.py](figures/plot_coefficient_intervals.py) | 対数補正の上端と、研究資料の有限比較を使った到達点を同じ係数で比較します。係数間は補間しません。 |

4図の作成にはPython 3.14.6、Matplotlib 3.11.2、NumPy 2.5.1を使いました。`--check-figures` では、配布ファイルを変更せずに `.tmp` で4図を再描画して照合できます。描画環境が異なると、数値が同じでもフォントやファイルの内容に差が出ることがあります。図を更新するときは、次のコマンドで両形式を出力してから原稿を組み直してください。

~~~powershell
$paper = './doc/MillerRabinPaper'
foreach ($figure in 'gaussian_bounds', 'oeis_mr_bounds', 'low_mr_envelope', 'coefficient_intervals') {
    python -B "$paper/figures/plot_$figure.py"
    if ($LASTEXITCODE -ne 0) { throw "Figure failed $figure" }
}
& "$paper/build.ps1" -Language Both
~~~

## 111係数の計算をたどる

[係数表](shared/coefficient-intervals.csv) の各行は $c=0.160,0.161,\ldots,0.270$ に対応します。 $U$ は $L=\ln n$ の上端です。奇合成数について $8 \le L \le U$ なら $q_{\mathrm{MR}}(n) \le cL^2$ となる範囲を記録しています。本文の表で右肩の文字を選ぶと、その行の計算法に移動できます。

- `log_limit` は対数補正から導いた $U_{\mathrm f}$ です。 $g_*(U_{\mathrm f}) < c < g_*(U_{\mathrm f}+0.001)$ の両側を有理数で確かめます。[行別の検算値](shared/coefficient-checks.csv) の `g_upper` は左辺の上界を小数第14位まで切り上げた値です。`g_next_lower` は右辺の下界を同じ桁まで切り下げた値です。
- `join_from` は最後の延長を始める $U_{\mathrm a}$、 `reported_limit` はその到達点 $U_{\mathrm w}$ です。接続点までは先行する計算が必要です。追加区間は端点間の実数全体を覆います。 $U_{\mathrm w}$ は、適用可能な最大値を意味しません。
- 橙線 $H_{111}$ には有限分類と全域上限のほかに研究資料の111行を使います。各行を上端まで含め、同じ上端なら小さい係数を選びます。この有限比較は六つの公開判定定理からは独立です。

[日本語版の計算方法](ja/appendices/coefficient-intervals.tex) と [英語版](en/appendices/coefficient-intervals.tex) に、各行で使う不等式、丸め方向、区間の接続を記載しました。 `calculation` 列の読み方は次のとおりです。

| 記号 | 係数 | 計算の根拠と検算値 |
| --- | --- | --- |
| A | $0.160$ から $0.249$ | `Low.md`、`LowBand.md`、`Nested.md` と `NextBounds.md` を使います。 `direct` は非負の零点和との比較、`second root` は第2の根に対する偶数条件です。ほかの87行には、次の素数、高さ列の番号、格子の分子、零点数の半分の上界と下界を記録しました。列番号は0始まりで、格子の分母は2000です。 |
| B | $0.250$ | `PrimeStep.md` の節点の重みと核の値から、二素数の符号を固定したときの利得を求めます。`Reordered.md` の上端から `NextLocation.md` 第6節までの比較で40組に絞り、第四帯の位置を使って、右の1056通りと左の979通りを含むすべての配置を除きます。第7節では初期段階しか調べていないので、その上端は採用していません。 |
| C | $0.251$ | `Fine.md` の五帯の計算で、連続する素数、最初の四帯に残った個数の組、1組当たりの最大再帰呼出し数を記録しました。 |
| D | $0.252$ から $0.268$ | `FourShared.md` に従い、区間の左端で符号を固定する底の上限を取り直します。検算値は $\lfloor cU_{\mathrm a}^2\rfloor$ と延長幅です。 |
| E | $0.269$ と $0.270$ | `Cutoff.md` の式(1)を使います。幅1と幅0.01の区間数、その順で各区間に共通する正の余裕の下界を記録しました。次の小区間で下界が負になっても反例の存在は示せません。 |

### 研究資料を使った再計算

原稿の図と式の有理比較は、このリポジトリだけで再現できます。有限比較の分枝を再計算するには、隣のリポジトリにある `PseudoPrimeWork/20261212_MR` の原稿、数表、検査コードが必要です。以下はPowerShell 7.4以降、Python 3.14、mpmath 1.3、リポジトリの `g++-static.cmd` を使う手順です。標準出力へのリダイレクトは実行ファイルのバイト列を保ちます。

[再計算用スクリプト](replay-intervals.py) は、資料内の `check_outer.py` が別の比較用に置き換わったため、集計に必要な二つの整数と、係数 $0.251$ に必要な二つの関数だけを元のファイルから読み込みます。 `tight_weights` と `refined` の本体をそのまま実行し、十個の根を使う別の分岐は呼び出しません。検査コードと数表の原本には書き込みません。

~~~powershell
$ErrorActionPreference = 'Stop'
$PSNativeCommandUseErrorActionPreference = $true
$replay = (Resolve-Path ./doc/MillerRabinPaper/replay-intervals.py).Path
$d = (New-Item -ItemType Directory -Force ./.tmp/mr-paper-intervals).FullName
Push-Location ../PseudoPrimeWork/20261212_MR
try {
    python -B $replay --sources
    & ../../g++-static.cmd -O3 -std=c++17 endpoint_weights.cpp -o "$d/ew32.exe"
    & "$d/ew32.exe" > "$d/ew32.txt"
    & ../../g++-static.cmd -O3 -std=c++17 coupled.cpp -o "$d/coupled.exe"

    python -B $replay --low > "$d/low_initial_bands.txt"
    python -B check_nested.py > "$d/low_base.txt"
    python -B -c "import check_nested as n; print(list(n.search(*n.prepare(2000,10**6),number=12,refine=True,tau=10**6)))" > "$d/low_next.txt"
    python -B $replay --gain "$d/ew32.txt"
    python -B check_next_location.py "$d/ew32.txt" > "$d/quarter_next.txt"
    python -B $replay --five "$d/coupled.exe" > "$d/five_new.txt"
    python -B check_four_shared.py "$d/ew32.txt" > "$d/four_base.txt"
    python -B -c "import sys; from check_four_shared import Path,verify; verify(Path(sys.argv[1]),refine=True,exe=sys.argv[2],fine=True)" "$d/ew32.txt" "$d/coupled.exe" > "$d/four_next.txt"

    & ../../g++-static.cmd -O3 -std=c++17 cutoff.cpp -o "$d/cut_base.exe"
    & "$d/cut_base.exe" > "$d/psi_base.txt"
    python -B check_cutoff.py "$d/psi_base.txt" > "$d/cut_base.txt"
    & ../../g++-static.cmd -O3 -std=c++17 -DMR_NEXT cutoff.cpp -o "$d/cut_next.exe"
    & "$d/cut_next.exe" > "$d/psi_next.txt"
    python -B check_next_cut.py "$d/psi_next.txt" > "$d/cut_next.txt"
    python -B $replay --logs "$d"
} finally {
    Pop-Location
}
~~~

`--sources` は `BeyondPseudoPrime.md` 第2節の表と原稿を照合します。 `next_bounds.csv` の係数 $0.250$ の行だけは、後続稿の `NextLocation.md` に従って上端を $724.590777383930$ に更新しています。

`--gain` は二つの素数について、各素数の重みを二つの節点に分けた値と核の値を再計算します。合計から求めた利得が `check_prime_step.py` の値と一致することも確かめます。`--logs` は各計算が正常終了した後に実行し、区間の接続と検算値を照合します。検算値を別のファイルに出力する場合は `--write-csv` に出力先を指定します。

Aでは初期区間、一帯、異なる高さ列、細分後の計算を順に照合しました。BからEでは先行区間の結果を使います。Bは `Reordered.md` の接続点以降、Cは $765.612$ 以降、Dは `FourShared.md` の各区間とその延長、Eは $20103$ と $469090$ 以降が再計算の範囲です。Eでは臨界線上の100組の符号変化と素数冪の跳びの直前の値も検査しました。入力に使った素数冪の重み `ew32.txt` は再生成したファイルとバイト単位で一致しました。

## Leanの参照先

日英のPDFは [PseudoPrimeLean](https://github.com/mizar/PseudoPrimeLean) の `master` を参照します。リンク先は更新されるため、[検証記録](verification.json) の `revision_audit.lean_sources` に、参照したLeanファイルと [lean-toolchain](../../lean-toolchain)、[lake-manifest.json](../../lake-manifest.json)、二つの比較課題の設定ファイルのSHA-256を記録しました。`previous_publication.implementation_revision` は以前の増分ビルドの対象、`published_reference_audit` は旧版で公開URLを確認した記録です。

強Miller–Rabinテストの定義と六つの判定の定理文は [出題](../../ComparatorChallenges/PrimeMillerRabinWitness/PrimeMillerRabinWitnessCriterion.lean) にあります。証人の上界を導く際にライブラリで仮定するのはGRHです。[公開判定定理の証明](../../ComparatorChallenges/PrimeMillerRabinWitness/PrimeMillerRabinWitnessSolution.lean) ではOAIの定理から [ライブラリで使うGRH](shared/generated/grh.lean.txt) を導いてこの仮定を外します。命題9.1の根拠は、この手順で得た主定理1.3です。対数補正を使う判定は [FixedShortFinal.lean](../../PseudoPrime/PrimeTestBounds/MillerRabin/FixedShortFinal.lean) に基づきます。

定義1.2と定理1.1は、整数 $n > 1$ と整数底 $a$ を対象とします。 $n$ が偶数なら、 $n-1=2^s d$ の分解で $s=0$ となるため、通過条件は $a^{n-1}\equiv1\pmod n$ です。[付録Cのコード](shared/sequence_checks.py) では、 $n=2,4$ がともに底1を通過することを確かめます。棄却の例は $(n,a)=(2,2),(4,3)$ です。

定理1.1によれば、 $n \mid a$ なら $\neg\mathrm{Pass}(n,a)$ です。 $n$ が素数なら、通過の必要十分条件は $n \nmid a$ です。 $n$ が合成数なら、 $n \nmid a$ を満たす整数底の中にも $n$ を棄却するものがあります。素数底の上限を与える主定理は奇数 $n > 1$ を対象とします。

素数 $n$ と自然数底 $a$ について、 $n \nmid a$ から通過を導く [Leanの定理](shared/generated/strongMillerRabin_of_prime_of_not_dvd.lean.txt) は、底の素数性や $a < n$ を仮定せず、GRHも使いません。

数論テンソル幾何の下界は [Arithmetic tensor geometry（382）](https://github.com/openai/math/blob/main/preprints/Arithmetic-tensor-geometry-December-11-2026/paper.pdf)、数体のERHとその帰結は [The extended Riemann hypothesis for Dedekind zeta functions（384）](https://github.com/openai/math/blob/main/preprints/The-extended-Riemann-hypothesis-for-Dedekind-zeta-functions-December-11-2026/paper.pdf) の定理1.1と系1.2を参照してください。論文では、ERHの各形式の同値、Dirichlet指標に対するGRHの各形式の同値、ERHからGRHへの含意を分けて説明しています。

[OpenAIによる形式化の解説](https://github.com/openai/math/blob/main/lean/docs/384.md) には数体の定理とその帰結が記載されています。実際に解答が使うのは、[依存設定](../../lake-manifest.json) で固定したOAIの `OAI.NumberTheory.GRH.generalized_riemann_hypothesis` です。対象は法1を含む正の法の原始Dirichlet指標です。[解答からの抜粋](shared/generated/grh.lean.txt) に、この定理をPseudoPrimeのGRHへ移す箇所を示しました。

## 配布ファイルと検査記録を照合する

PseudoPrimeリポジトリのルートで実行します。

~~~powershell
python ./doc/MillerRabinPaper/check-verification.py
~~~

PDFはバイト単位で照合し、テキストでは改行コードだけの差を許容します。公理依存の照合対象は、過去に保存した宣言名と検査出力です。

既定ではGitの `HEAD` にあるLeanソースと設定ファイルも調べます。第9.7節の表で照合するのは、累積上界の定義と個々の定理文に現れる9組の閾値と係数です。最後の行では、累積上界の定理文にある増分も確かめます。

`--paper-only` を付けると対象は配布物と保存記録に限られます。どちらの場合もLeanは起動しません。

対数補正の区間比較には275ファイルを使います。PDFの参照先などと重複するものを除き、追加分のSHA-256を `revision_audit.fixed_range_comparisons.additional_source_sha256_lf` に記録しました。

`revision_audit` に日英のPDFの照合結果と数表の行ごとの検算結果を記録しています。隣のリポジトリに研究資料がある場合は、次のコマンドで論文に使った数表、計算プログラム、原稿のうち主なファイルの内容も照合できます。

~~~powershell
python ./doc/MillerRabinPaper/check-verification.py --interval-source-dir ../PseudoPrimeWork/20261212_MR
~~~

## 掲載した六つの判定を検証する

`check-verification.py` はGitにコミットしたソースを照合します。以下の再ビルドで読み込むのは作業中のファイルです。本稿と同じ条件で検証する場合は、Leanソースや設定に未コミットの変更がないことを確認してください。

リポジトリのルートで次のコマンドを実行すると、Comparatorの解答を増分ビルドし、課題の設定にある六定理について `#print axioms` を実行します。各定理の公理依存が `propext`、`Classical.choice`、`Quot.sound` と一致したときに成功します。

~~~powershell
& ./doc/MillerRabinPaper/verify-lean.ps1
~~~

既定の出力先は `.tmp/mr-paper-lean-audit/` です。`-Chebyshev` を指定すると、[Chebyshevの設定](../../ComparatorChallenges/Chebyshev/ChebyshevCriterion.json) に対象の二定理があることを確認し、解答のビルドと公理依存の検査を行います。こちらは `.tmp/mr-paper-chebyshev-audit/` に保存します。

どちらも `build.log` と `axioms.log` に実行結果を保存します。`environment.json` には実装のリビジョン、未コミットの変更、Lean、Mathlib、OAIのバージョン、実行時の引数を記録します。固定版の記録を作るときは `workingTreeChanges` が空であることを確認してください。

[比較課題の設定](../../ComparatorChallenges/PrimeMillerRabinWitness/PrimeMillerRabinWitnessCriterion.json) にある六つの判定のうち、4番目が命題9.1です。コミット済みの出題と解答で六つの定理文が一致します。

[検証記録](verification.json) の2026年12月18日の増分ビルドでは、未変更の作業ツリーでLean 4.37.0を使いました。公理依存を調べたのは底9の対数による判定と四つの主定理です。証人上界やChebyshev評価など14件の公理依存も別に調べました。

GRH節では、OAIの定式化を含む同値やRHへの帰着に関する7件と、数体のERHの同値やDirichlet指標への帰着に関する4件を検査しました。型検査の入力と公理依存の出力は、それぞれ `grh_formulation_audit` と `number_field_audit` にあります。

六定理の証明はPseudoPrime、Mathlib、OAIのソースを使ってLeanでビルドします。外部カーネルにはLeanが書き出した証明項と依存宣言を渡して再検査します。[外部Leanライブラリの利用方針](../ReviewPolicy/architecture/placement-imports.md)

### Linuxで定理文と証明を照合する

`bubblewrap` が使えるLinuxで対象のコミットを新規にチェックアウトし、ビルド前に一般ユーザーで次のコマンドを実行してください。`lake comparator` は、設定に列挙した六定理について、問題側と解答側の定理文を照合し、解答の公理依存と証明項を検査します。`--paranoid` を付けると、標準のLeanカーネルに加え、ツールチェーン付属の検査器すべてが証明を検査します。[Lakeの検証コマンド](https://lean-lang.org/doc/reference/latest/Build-Tools-and-Distribution/Lake/)

~~~sh
mkdir -p .tmp/mr-paper-comparator
lake comparator --paranoid --json \
  --config ComparatorChallenges/PrimeMillerRabinWitness/PrimeMillerRabinWitnessCriterion.json \
  > .tmp/mr-paper-comparator/report.json
~~~

終了コードが0であることを確かめ、`report.json` と実行時のコミット、`lean --version` の出力を保存します。JSONには定理文の照合、公理依存、カーネルごとの判定が記録されます。

次のコマンドで、JSONの対象が掲載した六定理と一致すること、隔離実行、定理文の照合、公理依存、六つの検査器の判定を確認できます。

~~~sh
python ./doc/MillerRabinPaper/check-verification.py --paper-only \
  --comparator-report .tmp/mr-paper-comparator/report.json
~~~

Windowsでも、WSLのLinux環境で `bubblewrap` が動作すれば、この手順を実行できます。WSL上のUbuntuで、Lean 4.37.0-rc2で検査した例は、自然数の加法の交換法則です。定理文と公理依存の検査が通り、標準のLeanカーネルと同梱の五つの検査器が証明を受理しました。同じ名前で別の命題を証明した解答は、定理文の照合で不合格になりました。

### Windowsで同梱の検査器を使う

Windowsでは上の `verify-lean.ps1` で解答をビルドして公理依存を調べた後、六定理の証明項とその依存宣言を `leanexport` でNDJSONに書き出せます。次の例にはPowerShell 7.4以降が必要です。lean4leanとNanodaは、どちらもこのNDJSONを読み込んで解答側の証明項を検査します。問題側との定理文の照合には上のLinux手順を使います。[Lean配布の外部カーネル](https://lean-lang.org/doc/reference/latest/External-Kernels/)

Windowsで小さな定理 `Nat.add_comm` を書き出し、lean4leanとNanodaの両方が受理することを確認しました。旧版の四定理をまとめた試験と、底9の判定だけを対象にした試験では、いずれも `leanexport` の私有メモリが19 GiBを超えたため途中で停止しました。本論文の六定理を外部カーネルで検査した場合の判定は未確認です。

Windowsで生成した `.olean` をWSLで読み込む試験では、双方でLean 4.37.0-rc2を使いました。仮想アドレス空間を12 GiBに制限すると、依存ファイルをメモリにマップできませんでした。制限を調整した再試験は、証明項を書き出す前にスレッド生成エラーで終了しました。再試験で観測した常駐メモリのピークは3.76 GiBでした。[検証記録](verification.json)

~~~powershell
$configPath = './ComparatorChallenges/PrimeMillerRabinWitness/PrimeMillerRabinWitnessCriterion.json'
$config = Get-Content -LiteralPath $configPath -Raw | ConvertFrom-Json
$out = (New-Item -ItemType Directory -Force .tmp/mr-paper-kernel-audit).FullName
$export = Join-Path $out 'solution.ndjson'
$theorems = @($config.theorem_names)
lake env leanexport $config.solution_module -- @theorems > $export
if ($LASTEXITCODE -ne 0) { throw 'leanexport failed' }
Get-FileHash -LiteralPath $export

lake env lean4lean --import $export 2>&1 |
  Tee-Object -FilePath (Join-Path $out 'lean4lean.log')
if ($LASTEXITCODE -ne 0) { throw 'lean4lean failed' }

$nanoda = Join-Path $out 'nanoda.json'
@{
  use_stdin = $false
  export_file_path = $export
  permitted_axioms = @($config.permitted_axioms)
  unpermitted_axiom_hard_error = $true
  num_threads = 1
  nat_extension = $true
  string_extension = $true
} | ConvertTo-Json | Set-Content -LiteralPath $nanoda -Encoding utf8
lake env nanoda_bin $nanoda 2>&1 |
  Tee-Object -FilePath (Join-Path $out 'nanoda.log')
if ($LASTEXITCODE -ne 0) { throw 'Nanoda failed' }
~~~

## 係数0.27の公開結果と認証費用

[RefinedFinite027.lean](../../PseudoPrime/PrimeTestBounds/MillerRabin/RefinedFinite027.lean) では、GRHと片側Chebyshev評価の下で、奇数 $n > 1$ の判定を $\ln n \le 300000$ まで証明しています。厳密な証人上界 $p < 0.27(\ln n)^2$ の対象は $8 \le \ln n \le 300000$ の奇合成数です。公開ライブラリでGRHだけを仮定した場合の上端は $\ln n = 245354$ です。

残りの区間で $X=0.27(\ln n)^2$ と置くと、 $X$ は $406340450883/25$ から $24300000000$ まで動きます。系9.2ではBütheの評価を使ってこの閉区間全体で必要な片側不等式を導きます。

片側評価を有限認証で証明する作業用のLean定理は `PseudoPrimeWork/20261129_MR/Finite027CriterionReplay.lean` にあります。先行区間と残区間のブロックおよび結合の個別ビルド時間を合計すると110059.2秒（約30時間34分）でした。この合計に素数計数、ソース生成、始点のビルド、最終接続は含まれません。成果物を再利用した残区間の再開実行は16647.2秒でした。共通検査器を変更した場合の再検査範囲は、importをたどった見積もりで830件です。[検証記録](verification.json)

この方式はビルド費用が [BUILD-02](../ReviewPolicy/quality/build-cost.md) に適合しないため、公開ライブラリへの採用を見送りました。個々のビルド時間の合計、並列実行の経過時間、単一プロセスのピーク私有メモリは別々に集計しています。

## 研究過程の記録

[研究過程の要約](research-summary.md) ではLLS論文のLean形式化から始め、GRHの下で素数判定の係数を改良し、公開定理でGRHの仮定を外した経緯を説明しています。[aiXivのガイド](https://aixiv.online/guide#agent) に沿って、証明の鍵となった評価や、精度が足りなかった方法、検算の範囲も記しました。

経緯は著者の説明と作業記録 `PseudoPrimeWork/progress.md` に基づいています。プロンプトの逐語記録は残っていません。系9.1と系9.2の導出と検算コードの作成にはOpenAI Codex（GPT-6）を使いました。初期の作業で使ったモデルのバージョンは特定できません。

| 2026年の作業記録 | 要約の根拠 |
|---|---|
| 9月20日「S1命名とS2のLLS本体への移設」 | [LLSの定理1.1](../LLSPaperStatements.md) の後半で使う、真部分群の外にある素数の評価 |
| 9月23日「Miller–Rabin 証人の無条件部分群補題」「GRH Miller–Rabin 証人上界の主証明」 | 通過する底を含む真部分群の構成と、小さい入力の検査を含む対数二乗上界 |
| 10月13日「三素因子Korselt分岐の係数0.283を完成」、11月「係数0.28の全域証明と上界の更新」 | 一様型での三指標の比較と、全域の上界に至る経緯 |
| 11月16日「MR紙上証明 §§199–203」 | 四分の一上界の反例候補を一様Korselt三素数積に絞った経緯 |
| 12月「四分の一上界の証明経路の整理」「査読で得た四分の一上端と全域係数の形式化」 | 対数663までの証明から階段核と固定切断値115288を使って679.09025に至る接続 |
| 12月15日「Miller–Rabin判定のGRH仮定を除去」 | OAIの定理からGRHを導き、上限を保ったまま四つの判定から仮定を外した経緯 |
| 12月16日「MR証人係数0.25の連続範囲を対数724.590777383930まで延長」 | 研究資料の有限比較で使った零点対の配置条件 |
| 12月17日「FixedShortの零点対と帯の比較」から「FixedShortの証人上界と素数判定」まで | 重みの総和が3の通常の790区間と、零点数を使う五区間、第五の判定への接続 |
| 12月31日「Miller–Rabinの最小証人の分布と判定例」 | 動画資料の分布表と公開一覧の照合、11ビットの判定例と乗算回数 |
| 12月31日「Miller–Rabin論文の通過底の個数と一様型の証人上界」 | 通過底の個数と、通過底が生成する部分群の位数の違い |
| 12月31日「Miller–Rabin論文の底の列挙と累積上界」 | 法30での列挙、系を加えた場合の検査回数、累積上界に必要な増分 |

定理文と仮定はコミット済みのLeanソースで確認できます。第3.13節でOAIのGRHとライブラリで使う零点条件の対応を示します。
