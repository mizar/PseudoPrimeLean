# Miller–Rabin論文の再現手順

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

## 配布ファイルと検査記録を照合する

PseudoPrimeリポジトリのルートで実行します。

~~~powershell
python ./doc/MillerRabinPaper/check-verification.py
~~~

配布PDFと図のPDFはファイルのバイト列を照合します。原稿などのテキストは、チェックアウト時に改行コードだけが変わった場合も照合できます。コマンドは、保存した公理検査の出力を記録中の対象宣言と照合し、隣接する `PseudoPrimeWork` にある係数0.27の再現用ソースをSHA-256で確認します。論文のリポジトリだけを取得した場合は `--paper-only` を指定してください。Leanを起動して公理依存を確かめる手順は次節にあります。

## 掲載した四つの判定を検証する

PseudoPrimeリポジトリのルートで次のコマンドを実行すると、Comparatorの解答を対象にLakeの増分ビルドを行い、論文に掲載した四定理に対して `#print axioms` を実行します。四定理の公理依存がそれぞれ `propext`、`Classical.choice`、`Quot.sound` と一致したときに成功します。

~~~powershell
& ./doc/MillerRabinPaper/verify-lean.ps1
~~~

既定の出力先は `.tmp/mr-paper-lean-audit/` です。`build.log` と `axioms.log` に実行結果を保存し、`environment.json` にソースのコミット、未コミットの変更一覧、Leanのバージョン、mathlibの固定リビジョン、実行した引数を記録します。固定版の検証記録を作るときは、そのコミットの作業ツリーで実行し、`workingTreeChanges` が空であることを確認して三つのファイルを保存してください。

配布PDFと原稿のSHA-256、対象ビルドの環境と出力、公理検査の入力と出力を [verification.json](verification.json) に保存しました。4判定の増分ビルド時に作業ツリーで変更されていたのは論文のファイルです。追加のライブラリ定理8件は既存のLean成果物から公理依存を確認しました。

GRH節については、四つの定式化をつなぐ三同値、法1とRHの同値、ゼータ関数によるRHの同値、GRHからRHへの帰着を型検査しました。対応する既存宣言6件の公理依存も確認し、Leanの入力と出力を同じ検査記録に保存しました。

## 係数0.27の有限区間を確認する

公開ソースの [RefinedFinite027.lean](../../PseudoPrime/PrimeTestBounds/MillerRabin/RefinedFinite027.lean) には、GRHと区間全体の片側Chebyshev評価を仮定した、$L\le 300000$ の判定と $8\le L\le 300000$ の厳密な証人上界があります。必要な誤差の関数は [Finite027Cutoff.lean](../../PseudoPrime/PrimeTestBounds/MillerRabin/Finite027Cutoff.lean) の `finite027PsiAllowance` にあります。GRHだけを仮定する公開結果は $L\le 245354$ までです。

保存済みのローカル認証では、片側評価 $\psi(X)\ge X-1.55\sqrt X$ を使っています。接続のLeanソースは `PseudoPrimeWork/20261129_MR/Finite027Criterion.lean` にあり、素数計数と格子証明の生成スクリプトは同じディレクトリの `generate_psi_prime_counts.py` と `build_psi_grid_blocks.py` です。生成した認証と検査記録はローカルの作業領域に保存しています。以下の実行には、生成済みの認証と対応するLean成果物を備えた作業領域が必要です。

~~~powershell
python .tmp/psi155-final-audit/audit_receipts.py
pwsh -NoProfile -File .tmp/psi155-final-audit/verify.ps1 -Phase Final
~~~

1行目では、残区間の741ブロックと51結合のソースおよびLean成果物について、SHA-256を検査記録と照合します。2行目では、保存済みの成果物を読み込んで最終接続を型検査し、判定と証人上界の公理依存を表示します。

### 残区間のソースを生成する

元の記録と同じブロックを生成するため、素数計数器とLeanソース生成器の版を以下のように固定します。PseudoPrimeリポジトリのルートから実行します。隣接するPseudoPrimeWorkリポジトリから、必要なファイルだけを一時領域に展開します。

~~~powershell
$replay = (New-Item -ItemType Directory -Path .tmp/psi027-replay -Force).FullName
$work = '20261129_MR'
git -C ../PseudoPrimeWork archive --format=tar --output="$replay/count.tar" 164a0e1ad8b050d7aeeda46773131761052b62cd "$work/Psi027CountGridAudit.cpp"
git -C ../PseudoPrimeWork archive --format=tar --output="$replay/tools.tar" dca340aca44c23460f35776e6735f3e2415126de "$work/build_psi_grid_blocks.py" "$work/generate_psi_prime_counts.py" "$work/generate_mertens_prefix_certificate.py"
tar -xf "$replay/count.tar" -C $replay
tar -xf "$replay/tools.tar" -C $replay
& ../g++-static.cmd -std=c++17 -O3 "$replay/$work/Psi027CountGridAudit.cpp" -o "$replay/grid-audit.exe"
& "$replay/grid-audit.exe" "$replay/splits.txt" "$replay/grid.csv"

python "$replay/$work/build_psi_grid_blocks.py" "$replay/grid.csv" "$replay/modules" 16562487296 24300000000 `
  --deficit-hundredths 155 --coarsen-after 16270393344 --coarsened-output "$replay/grid155.csv" `
  --cells-per-block 64 --max-candidates-per-block 535000 --inline-count-piece-width 65536 `
  --join-fanout 16 --join-order "$replay/join-order.txt"
~~~

Windowsで生成した `grid.csv` のSHA-256は `97c8c978a2d7f281f4f9fc6ac6a2b8f8f4f0d3f85ece32927d5b523544e3c138` です。分割表と51件の結合だけを生成する場合は、Pythonのコマンドに `--joins-only` を付けます。

741ブロックと51結合をすべて生成した場合は、次のコマンドでソースを照合できます。モジュール名の昇順でファイルを読み、改行をLFにそろえて照合するため、WindowsとUnix系OSの両方で同じ集約ハッシュを使えます。

~~~powershell
@'
import sys
from hashlib import sha256
from pathlib import Path

root = Path(sys.argv[1])
blocks = list(root.glob("Psi027GridBlock*.lean"))
joins = list(root.glob("Psi027GridJoin*.lean"))
assert (len(blocks), len(joins)) == (741, 51)
digest = sha256()
for path in sorted(blocks + joins, key=lambda p: p.name):
    source = path.read_bytes().replace(b"\r\n", b"\n")
    digest.update(path.name.encode("ascii") + b"\0" + sha256(source).digest())
assert digest.hexdigest() == "bb752ac5de8b450d7fa88ae57a34717fa7023f58a3935ecc2cc30baef0b57dec"
print("Matched all 792 Lean sources.")
'@ | python - "$replay/modules"
~~~

ここで生成するのは整数端点16562487296より後の区間です。この端点までの片側下界、候補検査器、結合に必要なLean成果物を用意し、各ブロックをLeanで検査してから `join-order.txt` の順に結合を検査します。先行区間の構成と実測費用は `PseudoPrimeWork/20261129_MR/MR_GRH_Gap_Closure_Implementation_Plan_20261207.md` に記録しています。C++とPythonの出力はLeanの入力です。片側下界の証明は、これらの入力を受け取るLeanの検査器に依拠します。

### 始点から先行区間を再検証する

次の手順で、Mertens表から始点の認証に必要な99モジュールを生成できます。C++が候補値を出し、Leanが表の再帰式と重み付き和を検査します。始点の定理は `Finite027AnchorReplay.lean` の `finite027_psi_anchor` です。

~~~powershell
$workSource = '../PseudoPrimeWork/20261129_MR'
& ../g++-static.cmd -std=c++17 -O3 "$workSource/psi_mobius_anchor.cpp" -o "$replay/anchor-table.exe"
if ($LASTEXITCODE -ne 0) { throw 'Could not build the table generator' }
& "$replay/anchor-table.exe" --compact-tables > "$replay/mertens.csv"
if ($LASTEXITCODE -ne 0) { throw 'Could not generate the Mertens table' }
python "$workSource/prepare_mertens_anchor_replay.py" "$replay/mertens.csv" "$replay/anchor"
if ($LASTEXITCODE -ne 0) { throw 'Could not prepare the anchor sources' }
~~~

残区間の生成で得た `grid155.csv` から、整数端点16253616128と16562487296の間を33ブロックと3結合に分けます。先行区間と残区間は、境界で同じ有理数の下界を使います。

~~~powershell
python "$replay/$work/build_psi_grid_blocks.py" "$replay/grid155.csv" "$replay/prefix" 16253616128 16562487296 `
  --deficit-hundredths 155 --cells-per-block 64 --max-candidates-per-block 535000 `
  --inline-count-piece-width 65536 --join-fanout 16 --join-order "$replay/prefix-order.txt"
if ($LASTEXITCODE -ne 0) { throw 'Could not prepare the prefix sources' }
~~~

素数計数の共通検査器を生成し、公開ライブラリの依存先をLakeでビルドします。

~~~powershell
$support = (New-Item -ItemType Directory -Path "$replay/support" -Force).FullName
$common = @('Finite027GridSpan', 'ChebyshevBatchCounts', 'ChebyshevPrimeGapList', 'ChebyshevFactorModulus')
foreach ($name in $common) { Copy-Item -LiteralPath "$workSource/$name.lean" -Destination $support }
python "$workSource/generate_psi_prime_modulus.py" $support
if ($LASTEXITCODE -ne 0) { throw 'Could not prepare the prime modulus sources' }

lake build `
  PseudoPrime/Analysis/LogAtanhTicks.lean `
  PseudoPrime/AnalyticNumberTheory/Arithmetic/ChebyshevMobius.lean `
  PseudoPrime/AnalyticNumberTheory/Arithmetic/ChebyshevPrimeBatch.lean `
  PseudoPrime/AnalyticNumberTheory/Arithmetic/ChebyshevSqrtBound.lean `
  PseudoPrime/AnalyticNumberTheory/Arithmetic/MertensExtension.lean `
  PseudoPrime/AnalyticNumberTheory/Arithmetic/MobiusSegment.lean `
  PseudoPrime/PrimeTestBounds/MillerRabin/Finite027Chebyshev.lean `
  PseudoPrime/PrimeTestBounds/MillerRabin/RefinedFinite027.lean
if ($LASTEXITCODE -ne 0) { throw 'Could not build the library imports' }
~~~

検査対象は最終宣言からたどれる946モジュールです。依存先から順に検査します。`--plan` を付けると、Leanを起動せずに順序だけを表示します。`LEAN_NUM_THREADS` を1にすると各Leanプロセス内の処理が直列になります。設定は任意です。

~~~powershell
Copy-Item -LiteralPath "$workSource/Finite027CriterionReplay.lean" -Destination $replay
python ./doc/MillerRabinPaper/check-verification.py --replay-dir $replay
if ($LASTEXITCODE -ne 0) { throw 'The generated Lean sources differ from the recorded inputs' }
python "$workSource/verify_psi027_replay.py" $replay
~~~

`lean-replay-logs/` にモジュールごとのログと検査記録を保存します。中断後は同じコマンドで再開できます。Leanのバージョン、プロジェクトのLeanソースと設定、各モジュールのソース、依存先の検査記録、成果物とログが前回と一致する場合は検査記録を再利用します。判定と厳密な証人上界の公理依存が標準の3公理と一致したことを最後に確認します。

再生成した先行区間の33ブロックと3結合はLeanの検査を通過しました。各検査の経過時間の合計は3428.3秒で、単一プロセスのピーク私有メモリは5.00 GiBでした。この先行区間と、保存済みの始点および残区間の成果物をつないだ試験では、最終宣言2件が標準の3公理だけに依存することを確認しました。この記録と再現用ソースのSHA-256も [verification.json](verification.json) に収録しています。始点と残区間を含む通し検査は継続中です。

### 再現用ZIPの内容

`psi027-replay-inputs.zip` のSHA-256は [verification.json](verification.json) の `source_archive` に記録しています。ZIPを展開すると、`PseudoPrimeWork/20261129_MR/` に始点と共通検査器の生成用ソースがあり、`pinned/` に残区間の生成に使う固定版があります。固定版を取り出せば、残区間の生成手順にある `git archive` を省略できます。

ZIPから始点の99モジュールと共通検査器の18モジュールを生成し、上の照合コマンドでハッシュの一致を確認しました。Leanでの再検査には、上の手順でビルドしたPseudoPrimeとMathlibの成果物を使います。
