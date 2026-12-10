# Miller–Rabin論文の再現手順

## 原稿の組版

組版の入口は [ja/MR_Paper_JA.tex](ja/MR_Paper_JA.tex) と [MR_Paper_EN.tex](MR_Paper_EN.tex) です。日本語版の本文と付録は `ja/sections/` と `ja/appendices/`、英語版の原稿は `en/` にあります。[英語版PDF](MR_Paper_EN.pdf) は日本語版の本文と付録を収録した英訳版です。原稿を更新したときは両版の対応箇所を照合し、配布PDFを組み直します。

PseudoPrimeリポジトリのルート（`lakefile.toml` があるディレクトリ）からPowerShellで実行します。

~~~powershell
& ./doc/MillerRabinPaper/build.ps1 -Language Both
~~~

組版にはTeX Live 2026のLuaHBTeX 1.24.0を使用しました。主なパッケージはLuaTeX-ja、fontspec、minted、longtable、hyperrefです。日本語フォントの選択順は `ja/fonts.tex` で指定し、Noto CJKが見つからなければ原ノ味フォントを使います。欧文にはLatin Modernを使います。コードの組版にはlatexmintedが必要です。

ビルドは目次と参照情報が安定するまでLuaLaTeXを実行します。既定の出力先は `.tmp/mr-paper-build/` です。`-Language Both` では配下の `ja/` と `en/` にそれぞれ出力します。日本語版だけを組む場合は `-Language JA` または引数なしで実行し、出力先の直下を参照してください。英語版だけを組む場合は `-Language EN` で実行し、`en/` を参照してください。出力先は `-OutputDirectory` で指定できます。`TEXMFCACHE` が未設定の場合、フォントキャッシュの保存先は同じ出力先です。配布版を識別するときは、原稿と図を含むコミットと配布PDFのSHA-256を記録します。

~~~powershell
git rev-parse HEAD
Get-FileHash ./.tmp/mr-paper-build/ja/MR_Paper_JA.pdf -Algorithm SHA256
Get-FileHash ./.tmp/mr-paper-build/en/MR_Paper_EN.pdf -Algorithm SHA256
~~~

## 日英の原稿を更新する

章と付録の順序は `shared/contents.tex`、参考文献は `shared/references.tex`、主要係数と低域16区間の表は `shared/bounds.json` で管理します。図とLeanの抜粋は両版の共通入力です。Leanの抜粋はComparatorの解答から生成します。

数値やLeanの宣言を更新したら、`maintain.py --generate` で共通入力を再生成します。`--check` は日英それぞれの原稿と章から読み込まれるファイル、共通入力、抜粋した宣言を前回のハッシュと照合します。訳文と原文の主張を人が照合したあと、対象の章や共通入力を `--section` で指定して記録してください。全体を確認した場合は `--section` を省略できます。

~~~powershell
$maintain = './doc/MillerRabinPaper/maintain.py'
python $maintain --generate
python $maintain --record-review --section sections/global-bounds
python $maintain --record-review --section shared --section comparator_excerpts
python $maintain --check
~~~

## 図の生成

表のファイルはすべて [figures/](figures/) にあります。同じディレクトリにあるスクリプトを Python、Matplotlib、NumPy で実行します。各スクリプトは引数を取らず、スクリプトと同じディレクトリに図を保存する構成です。組版後の図番号はTeXのラベルから確認できます。

| TeXのラベル | 組版に使うPDF | 生成スクリプト | 入力と表示範囲 |
| --- | --- | --- | --- |
| `fig:gaussian` | `gaussian_bounds.pdf` | `plot_gaussian_bounds.py` | `shared/bounds.json`、対数尺度の $10 \le L \le 60000$ |
| `fig:oeis-mr-bounds` | `oeis_mr_bounds.pdf` | `plot_oeis_mr_bounds.py` | `oeis_mr_records.csv`、最初から最後の掲載記録まで |
| `fig:low-mr-envelope` | `low_mr_envelope.pdf` | `plot_low_mr_envelope.py` | 同じCSVと `shared/bounds.json`。(a) はOEIS掲載範囲、(b) は $\log 3000 \le L \le 679.09025$、(c) は $\ln 9 \le L \le 10^5$ |

`plot_low_mr_envelope.py` は同じ図を `low_mr_envelope.svg` にも出力します。

`plot_gaussian_bounds.py` と `plot_low_mr_envelope.py` が描く二次包絡は、[mr_prefix_profile.py](../../scripts/mr_prefix_profile.py) でLeanの係数と上端を読み取って作ります。全区間の被覆は [CoefficientRefinement.lean](../../PseudoPrime/PrimeTestBounds/MillerRabin/CoefficientRefinement.lean) の `exists_mr_prefix_lt_gaussian` で証明しています。

包絡の証明は `lake build PseudoPrime/PrimeTestBounds/MillerRabin/CoefficientRefinement.lean` で検証できます。`PseudoPrime.PrimeTestBounds` をインポートすると、`#print axioms PseudoPrime.PrimeTestBounds.MillerRabin.exists_mr_prefix_lt_gaussian` で公理依存を確認できます。

CSVは OEIS A006945 と A014233 に基づく原稿用のデータです。

## Leanの参照先

GRHと強Miller–Rabinテストの定義は作業ツリーの [出題](../../ComparatorChallenges/PrimeMillerRabinWitness/PrimeMillerRabinWitnessCriterion.lean) と [解答](../../ComparatorChallenges/PrimeMillerRabinWitness/PrimeMillerRabinWitnessSolution.lean) に照合しています。判定定理と証明の抜粋は解答に従います。四分の一上限は `log n ≤ 679.09025`、全域の二次上限の係数は `0.27006127589021` です。Gaussian補正形の二次項の係数は `9090/33659` です。全域の二次判定は `log n ≥ 8` の改良スプライン評価と小入力の四分の一評価を接続します。極の下界には [RefinedFixedTail.lean](../../PseudoPrime/PrimeTestBounds/MillerRabin/RefinedFixedTail.lean) の `refined_correlation_pole_certified` を使います。対象宣言と検証の範囲は原稿の「形式化との対応と再現性」を参照してください。

## 掲載した四つの判定を検証する

PseudoPrimeリポジトリのルートで次のコマンドを実行すると、Comparatorの解答を対象にLakeの増分ビルドを行い、論文に掲載した四定理に対して `#print axioms` を実行します。四定理の公理依存がそれぞれ `propext`、`Classical.choice`、`Quot.sound` と一致したときに成功します。

~~~powershell
& ./doc/MillerRabinPaper/verify-lean.ps1
~~~

既定の出力先は `.tmp/mr-paper-lean-audit/` です。`build.log` と `axioms.log` に実行結果を保存し、`environment.json` にソースのコミット、未コミットの変更一覧、Leanのバージョン、mathlibの固定リビジョン、実行した引数を記録します。固定版の検証記録を作るときは、そのコミットの作業ツリーで実行し、`workingTreeChanges` が空であることを確認して三つのファイルを保存してください。
