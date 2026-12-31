# 投稿用の書庫を作る

PseudoPrimeLeanのルートで、Python 3.9以上とGitを使う。次のコマンドで英語原稿、日本語原稿、添付コードのZIPを作り、同じ入力から再現できるかを確かめる。

~~~sh
python -B doc/MillerRabinPaper/package-submission.py
python -B doc/MillerRabinPaper/package-submission.py --check
~~~

出力先は `.tmp/mr-paper-submission/`。各ZIPは別々の空のディレクトリに展開する。原稿と添付コードには同名のファイルがあり、添付コードには表の検算に必要な行だけを収めている。

|書庫|収録内容|展開後に読むファイル|
|---|---|---|
|`MR_Paper_EN_source.zip`|英語原稿と組版に必要なファイル|`BUILD.txt`|
|`MR_Paper_JA_source.zip`|日本語原稿と組版に必要なファイル|`BUILD.txt`|
|`MR_Paper_code.zip`|検算・作図用のPythonスクリプトと数表|`RUN.txt`|

`--only en`、`--only ja`、`--only code` で書庫を一つに絞れる。保存先を変えるには `--output-dir` にディレクトリを指定する。再作成すると同名のZIPを置き換える。実行結果に各ZIPのSHA-256が表示される。 `--check` は既存のZIPを変更せず、現在の入力と同じ環境で作り直したバイト列と照合する。

## 投稿前に収録範囲を確かめる

通常は `doc/MillerRabinPaper/` 以下でGitに登録したファイルから、作業ツリーの内容を読み取る。登録後の変更も反映する。Gitの除外対象、最終版の論文PDF、動画、作業ファイルは収録しない。必須ファイルが欠けている場合やGitの除外対象になっている場合は生成を中止する。

掲載用の抜粋を新たに生成し、まだGitに登録していない段階では `--preview` を使う。本文から直接参照する `shared/generated/*.lean.txt` に限り、Gitの除外対象でなければ未登録でも使える。該当ファイルの一覧を表示し、出力先の `preview/` に保存する。投稿用には抜粋を登録してから通常のコマンドで作り直す。

両言語の原稿には本文から読み込むTeX、図のPDF、掲載するPythonコードとLeanの抜粋をそのまま収める。展開後は `BUILD.txt` の手順でLuaLaTeXを実行する。原稿の組版にLeanは不要である。

## 添付コードの実行に必要なもの

添付コードにはLeanの証明や抜粋を収録しない。 `check-arithmetic.py` が日英の本文と手順書から読み取る表は、元の相対パスに検算対象の行を置く。展開先で次のコマンドを実行できる。

~~~sh
python -B shared/bit_criterion.py 2039 2047
python -B check-arithmetic.py
python -B check-witness-counts.py
~~~

四つの作図スクリプトにはNumPyとMatplotlibが必要になる。各図の生成方法と個別の検算コマンドは `RUN.txt` にまとめた。

`check-fixed-ranges.py` と `check-fixed-short.py` は現在のコミットに含まれる数値を `maintain.py` 経由で読み取る。この二つの検算は[公開リポジトリ](https://github.com/mizar/PseudoPrimeLean)を別に取得し、リポジトリのルートで実行する。

~~~sh
python -B doc/MillerRabinPaper/check-fixed-ranges.py
python -B doc/MillerRabinPaper/check-fixed-short.py
~~~

64ビットまでの全件照合に使う `2-SPRP-2-to-64.zip` は[配布元](https://miller-rabin.appspot.com/)から別途取得する。通常の検算には不要である。検査記録や形式証明の確認手順、追加の研究資料を使う計算については[再現手順](REPRODUCIBILITY.md)を参照する。書庫生成時に外部データを取得する処理はない。
