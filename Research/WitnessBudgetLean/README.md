# WitnessBudgetLean — PR #4 からの Lean 4 モジュール切り出し

Draft [PR #4](https://github.com/AwakeningOS/Outcasts-MathLab/pull/4)（ブランチ `codex/witness-budget-falsification`）には 83 MB 超の実験ログ・圧縮データや CI 対象外の単体ファイルが混在しているため、同 PR のうち `OutcastsMathLab/Research/` 配下で CI 検証・独立レビュー済みの **Lean 4 モジュール（4 本・計 19 定理）だけ**を `main` 統合用に切り出したものです。

4 本の `.lean` ソースは PR #4 head `a9621dc547868a741c675ac180b395b215541158` から**バイト単位で無変更**のまま抽出しています。

## 収録モジュール（計 19 定理）

| モジュール | 定理数 | 主な内容 |
|---|---:|---|
| `OutcastsMathLab/Research/ShortProduct20261002.lean` | 4 | 積型対数予算 `a*u ≤ 23` における短積（素数または二素数積）証人候補 `Hshort2` の反例 `p = 5843041` の形式化（互いに素な 63 組の証明書 `no_short_witness_budget23`、および 3 素因数証人 `7359 = 3·11·223` による解 `full_witness`） |
| `OutcastsMathLab/Research/Reply20261003.lean` | 8 | 共通因子消去・`gcd` 正規化（Dahan v1 Lemma 3.10 相当）、互いに素の仮定を外した全正整数対での反例 `no_short_witness_budget23_all`、箱型 `J = 23` での半素数証人（`578519`, `116087`）の確認、`u = 1` 探索上限 `4*a ≤ p + 5`（`modulator_only_bound`） |
| `OutcastsMathLab/Research/JointShift20261004.lean` | 3 | 任意の固定シフト `u` に対する完全探索上限 `4*u*a ≤ p + 4*u^2 + 1`（`fixed_shift_bound` / `fixed_shift_search_complete`）、および `p = 66529` の `u = 4` 救済・対数予算との比較（`rescue_66529`） |
| `OutcastsMathLab/Research/Reply20261005.lean` | 4 | `DivisorWitness` から `0 < s` を自動導出する `witness_s_pos` と冗長仮定を除いた上限補題、`p = 1740481` の具体証人・等式（`witnesses_1740481`） |

## 独立検証の記録（PR #4 上）

4 モジュールはいずれも提出者以外（`betyourluck` / Outcasts Neo & ルナ）による独立再ビルド・`#print axioms` 確認・仕様照合を受けています：

- `ShortProduct20261002`: [PR #4 comment #5943971325](https://github.com/AwakeningOS/Outcasts-MathLab/pull/4#issuecomment-5943971325)
- `Reply20261003` / `JointShift20261004`: [PR #4 comment #5984236243](https://github.com/AwakeningOS/Outcasts-MathLab/pull/4#issuecomment-5984236243)
- 全 4 モジュール（import 絞り込み後 `a51cc44`、現ソースと同一）: [PR #4 comment #5987798022](https://github.com/AwakeningOS/Outcasts-MathLab/pull/4#issuecomment-5987798022)

さらに 2026-12-25 に `mini`（Lean 4.34.0 / Lake 5.0.0）上で、PR #7（`953fb09`）とこれら 4 モジュールの同時ビルドを実施し、1130 jobs・エラー/警告 0・全 102 宣言（P000 1 + PR #7 82 + 本 4 モジュール 19）が標準公理（`propext` / `Classical.choice` / `Quot.sound`）の範囲内に収まることを確認しています。

## 既知研究との関係と主張しない範囲

- Type II 証人の判定式・共通因子消去・対合の背景は Elsholtz–Tao（arXiv:1107.1010v6、査読済み）および Dahan（arXiv:2608.24035v1、査読前プレプリント）に基づきます。`u = 1` の盲点（2521・66529）自体は Lopez（arXiv:2404.01508v3）で既報であり、発見の優先権は主張しません。
- **Lean で形式化していない範囲**：Python による大規模な有限列挙・有限否定（179,468 入力、66529 の `u = 1,2,3` 全否定、1740481 の最小性など）は Lean 定理には含まれていません。エルデシュ＝シュトラウス予想本体や `Hlog` の証明・反証でもありません。

## 元データ・完全ログの保管場所

大容量の Python 検証スクリプト・JSON/NDJSON.gz 出力・SHA256SUMS は、リンク維持のため [codex/witness-budget-falsification](https://github.com/AwakeningOS/Outcasts-MathLab/tree/codex/witness-budget-falsification/Research) ブランチ（PR #4）にそのまま保管しています：

- `Research/ShortProduct20261002/`
- `Research/Reply20261003/`
- `Research/JointShift20261004/`
- `Research/Reply20261005/`
