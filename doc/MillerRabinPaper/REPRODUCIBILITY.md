# Miller–Rabin論文の再現手順

## 検証する範囲を選ぶ

| 確認したいこと | 手順 | 得られる証拠 |
| --- | --- | --- |
| 原稿と配布物の整合 | [配布ファイルと検査記録を照合する](#配布ファイルと検査記録を照合する) | `maintain.py --check` で日英原稿と共通入力を確認し、`check-verification.py --paper-only` で配布物のハッシュと保存済みの公理検査記録を照合する。 |
| 掲載した五つの判定を手元で検査 | [掲載した五つの判定を検証する](#掲載した五つの判定を検証する) | 解答の増分ビルドと、その環境で取得した推移的公理依存。 |
| 五定理の出題と解答の照合・外部カーネルの検査 | [Linuxで定理文と証明を照合する](#linuxで定理文と証明を照合する) | クリーンビルド、定理文の照合、公理依存の検査、各カーネルによる判定。 |

個別の経過時間の合計、並列実行の開始から終了までの時間、単一プロセスのピーク私有メモリは、それぞれ別の指標です。実測値の対象は [verification.json](verification.json) で確認できます。

## 原稿の組版

組版の入口は [ja/MR_Paper_JA.tex](ja/MR_Paper_JA.tex) と [en/MR_Paper_EN.tex](en/MR_Paper_EN.tex) です。両版の要旨（`abstract.tex`）、本文（`sections/`）、付録（`appendices/`）は、各言語のディレクトリにあります。[英語版PDF](MR_Paper_EN.pdf) は日本語版の本文と付録を収録した英訳版です。原稿を更新したときは両版の対応箇所を照合し、配布PDFを組み直します。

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

章と付録の順序は `shared/contents.tex`、参考文献は `shared/references.tex`、主要係数と低域19区間の表は `shared/bounds.json` で管理します。図とLeanの抜粋は両版の共通入力です。判定定理とGRHの証明はComparatorの解答から、GRHとERHの定義はライブラリから抜粋します。生成時には対数補正の証明で使う5区間の端点と素数冪和の下界もLeanのソースと照合します。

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

日英のPDFでは、PseudoPrimeLeanのソースを `master` ブランチのパスで参照します。リンク先は更新されるため、検証時の実装を読むには [verification.json](verification.json) の `publication.implementation_revision` を使ってください。掲載したパスは手元のソースと照合しました。`published_reference_audit` は旧版の公開URLを調べた記録です。

強Miller–Rabinテストと五つの判定の定理文は [出題](../../ComparatorChallenges/PrimeMillerRabinWitness/PrimeMillerRabinWitnessCriterion.lean) を参照してください。[解答](../../ComparatorChallenges/PrimeMillerRabinWitness/PrimeMillerRabinWitnessSolution.lean) では、OAIの定理からライブラリのGRHを導いて各判定に適用します。呼び出し側でGRHを仮定する必要はありません。対数補正を使う判定の証人上界と素数判定の同値は [FixedShortFinal.lean](../../PseudoPrime/PrimeTestBounds/MillerRabin/FixedShortFinal.lean) にあります。

数論テンソル幾何の下界は [Arithmetic tensor geometry（382）](https://github.com/openai/math/blob/main/preprints/Arithmetic-tensor-geometry-December-11-2026/paper.pdf)、数体のERHとその帰結は [The extended Riemann hypothesis for Dedekind zeta functions（384）](https://github.com/openai/math/blob/main/preprints/The-extended-Riemann-hypothesis-for-Dedekind-zeta-functions-December-11-2026/paper.pdf) の定理1.1と系1.2を参照してください。論文では、ERHの各形式の同値、Dirichlet指標に対するGRHの各形式の同値、ERHからGRHへの含意を分けて説明しています。

## 配布ファイルと検査記録を照合する

PseudoPrimeリポジトリのルートで実行します。

~~~powershell
python ./doc/MillerRabinPaper/check-verification.py
~~~

配布PDFと図のPDFはファイルのバイト列を照合します。原稿などのテキストは、チェックアウト時に改行コードだけが変わった場合も照合できます。このコマンドは保存した公理検査の出力を記録中の対象宣言と照合します。有限認証の入力を取得した後は、入力ディレクトリを引数に渡してSHA-256を照合できます。Leanを起動して公理依存を確かめる手順は次節にあります。

## 掲載した五つの判定を検証する

PseudoPrimeリポジトリのルートで次のコマンドを実行すると、Comparatorの解答を対象にLakeの増分ビルドを行い、論文に掲載した五定理に対して `#print axioms` を実行します。五定理の公理依存がそれぞれ `propext`、`Classical.choice`、`Quot.sound` と一致したときに成功します。

~~~powershell
& ./doc/MillerRabinPaper/verify-lean.ps1
~~~

既定の出力先は `.tmp/mr-paper-lean-audit/` です。`build.log` と `axioms.log` に実行結果を保存し、`environment.json` にソースのコミット、未コミットの変更一覧、Leanのバージョン、mathlibの固定リビジョン、実行した引数を記録します。固定版の検証記録を作るときは、そのコミットの作業ツリーで実行し、`workingTreeChanges` が空であることを確認して三つのファイルを保存してください。

配布PDFと原稿のSHA-256、ビルド環境と出力、公理検査の入力と出力を [verification.json](verification.json) に保存しました。五つの判定は、未変更の作業ツリーでLean 4.37.0を使って増分ビルドしたものです。証人上界やChebyshev評価など14件についても、公理依存を確認しました。

GRH節では、OAIの定式化を含む同値やRHへの帰着に関する7件と、数体のERHの同値やDirichlet指標への帰着に関する4件を検査しました。型検査の入力と公理依存の出力は、それぞれ `grh_formulation_audit` と `number_field_audit` にあります。

五定理の証明はPseudoPrime、Mathlib、OAIのソースを使ってLeanでビルドします。外部カーネルにはLeanが書き出した証明項と依存宣言を渡して再検査します。[外部Leanライブラリの利用方針](../ReviewPolicy/architecture/placement-imports.md)

### Linuxで定理文と証明を照合する

`bubblewrap` が使えるLinuxで、対象のコミットを新規にチェックアウトし、ビルド前に一般ユーザーで次を実行します。`lake comparator` は、設定に列挙した五定理について、問題側と解答側の定理文を照合し、解答の公理依存と証明項を検査します。`--paranoid` を付けると、標準のLeanカーネルに加え、ツールチェーン付属の検査器すべてが証明を検査します。[Lakeの検証コマンド](https://lean-lang.org/doc/reference/latest/Build-Tools-and-Distribution/Lake/)

~~~sh
mkdir -p .tmp/mr-paper-comparator
lake comparator --paranoid --json \
  --config ComparatorChallenges/PrimeMillerRabinWitness/PrimeMillerRabinWitnessCriterion.json \
  > .tmp/mr-paper-comparator/report.json
~~~

終了コードが0であることを確かめ、`report.json` と実行時のコミット、`lean --version` の出力を保存します。JSONには定理文の照合、公理依存、カーネルごとの判定が記録されます。

次のコマンドで、JSONの対象が掲載した五定理と一致すること、隔離実行、定理文の照合、公理依存、六つの検査器の判定を確認できます。

~~~sh
python ./doc/MillerRabinPaper/check-verification.py --paper-only \
  --comparator-report .tmp/mr-paper-comparator/report.json
~~~

Windowsでも、WSLのLinux環境で `bubblewrap` が動作すれば、この手順を実行できます。WSL上のUbuntuで、旧版で使用したLean 4.37.0-rc2を使って自然数の加法の交換法則を検査しました。定理文と公理依存の検査が通り、標準のLeanカーネルと同梱の五つの検査器が証明を受理しました。同じ名前で別の命題を証明した解答は、定理文の照合で不合格になりました。

### Windowsで同梱の検査器を使う

Windowsでは、上の `verify-lean.ps1` で解答をビルドして公理依存を調べた後、五定理の証明項とその依存宣言を `leanexport` でNDJSONに書き出せます。次の例はPowerShell 7.4以降で実行します。Leanとは別の実装であるlean4leanとNanodaが、同じエクスポートを読み込んで検査します。この手順の対象は解答側の証明項です。問題側との定理文の照合には、上のLinux手順を使います。[Lean配布の外部カーネル](https://lean-lang.org/doc/reference/latest/External-Kernels/)

Windowsで小さな定理 `Nat.add_comm` を書き出し、lean4leanとNanodaの両方が受理することを確認しました。旧版の四定理をまとめた試験と、底9の判定だけを対象にした試験では、いずれも `leanexport` の私有メモリが19 GiBを超えたため途中で停止しました。本論文の五定理を外部カーネルで検査した場合の判定は未確認です。

WindowsのLean 4.37.0-rc2で生成した `.olean` を、WSL上のLean 4.37.0-rc2で読み込む方法も試しました。仮想アドレス空間を12 GiBに制限した試験は、依存ファイルをメモリにマップできずに終了しました。制限を調整した再試験は、証明項を書き出す前にスレッド生成エラーで終了しました。再試験で観測した常駐メモリのピークは3.76 GiBでした。[検証記録](verification.json)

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

[RefinedFinite027.lean](../../PseudoPrime/PrimeTestBounds/MillerRabin/RefinedFinite027.lean) の判定と厳密な証人上界は、対数300000までの範囲でGRHと片側Chebyshev評価を仮定します。GRHだけを仮定する公開結果の上端は対数245354です。

片側評価を有限認証で証明する作業用のLean定理は `PseudoPrimeWork/20261129_MR/Finite027CriterionReplay.lean` にあります。先行区間と残区間のブロックおよび結合の個別ビルド時間を合計すると110059.2秒（約30時間34分）でした。この合計に素数計数、ソース生成、始点のビルド、最終接続は含まれません。成果物を再利用した残区間の再開実行は16647.2秒でした。共通検査器を変更した場合の再検査範囲は、importをたどった見積もりで830件です。[検証記録](verification.json)

この方式はビルド費用が [BUILD-02](../ReviewPolicy/quality/build-cost.md) に適合しないため、公開ライブラリへの採用を見送りました。
