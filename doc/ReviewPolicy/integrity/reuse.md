# 既存APIの再利用

`REUSE-01`：変更に関係する既存の定理や定義をMathlib、OAI、PseudoPrimeで検索し、同じ契約の実装がないか確認する。再利用するかどうかは、仮定、結論、依存関係、利用側での使いやすさから判断する。OAIの宣言を再利用できるのは、[ソース配置と依存](../architecture/placement-imports.md) の `PLACE-07` に従い、`ComparatorChallenges/` 以下の解答ファイル（`*Solution.lean`）に限る。

`REUSE-02`：明白な重複によって成果の正確な評価やAPIの一貫性が損なわれる場合は具体的な既存宣言を示す。重大な場合は `block` とし、通常の改善は `request_changes` とする。所有者移設によって重複を解消する場合は、[一般化と所有者](../architecture/generality-ownership.md) の規準に従って対象ごとに審査する。
