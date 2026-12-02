# goldbach-replay

在公开平台 [goldbach-proofs](https://github.com/CGandGameEngineLearner/goldbach-proofs) 已经验证过的题目上，离线重放该平台自己的判定器。

- 每道题都检出到**平台验证该题时的父提交**，此时答案文件还不存在。
- 候选文件放到题目规定的位置，然后运行平台原版的 `tools/check-lean.mjs <file> <statement> check`。
- 预构建沿用平台的生产命令：`lake build checklemma +Mathlib +ResearchSupport.Defs`，构建期间先把 `Conjectures` 移开。
- 与平台自己的 workflow 一样，先建 swap 再运行判定器。

这里只放公开内容：题目清单（取自平台公开 API 的字段）、判定脚本与 workflow、提交来判定的候选文件。不放实验设计、预期判定或任何私有数据。

## 文件

| 路径 | 内容 |
| --- | --- |
| `tasks.json` | 16 道题：题目 id、模块名、文件位置、父提交、陈述原文及其 sha256 |
| `scope.py` | import 范围检查 |
| `judge_task.py` | 一个 job 判一道题；同一道题的多份候选共用一次预构建 |
| `queue/<batch>/` | 一批候选：`manifest.json` 加上 `<id>.lean` |
| `../.github/workflows/goldbach-replay-judge.yml` | 推送 `gr0j/<batch>` 分支即触发，每道题一个 job |

## 判定结果

| 情形 | 结果 |
| --- | --- |
| import 超出范围 | `REJECTED`（stage=scope），不运行判定器 |
| 判定器 exit 0 | `ACCEPTED` |
| 判定器 exit 1 | `REJECTED`，原因取判定器输出的最后一行 `REJECTED (...)` |
| exit 124／137 | `TIMEOUT`，每份候选上限 1200 秒 |
| 其他退出码 | `CHECKER_FAULT` |

**import 范围**只允许以下三类：
- Mathlib；
- `ResearchSupport.Defs`；
- 父提交里存在、且 import 闭包不碰平台 GRH 库的 `Conjectures.*` 模块。

GRH 库指 `Main`、`Statements`、`Lib.*`、`New.*` 与 `ResearchSupport.GRHSource`。它在标准 runner 上需要构建数小时，所以不在本重放的范围内。

本重放**不等于**平台判定：平台的隔离层（锁定账户、Jenkins）没有复现。

## 闸门

`tools/actions_gate.py` 由 `tools/githooks/pre-push` 调用，启用方法是 `git config core.hooksPath tools/githooks`。它在推送前做两类检查：
- 对 workflow 做静态检查：管道接 `tee` 要配 pipefail、判定循环要写 `shell: bash {0}`、timeout 要有实测依据、运行判定器的 job 要有 swap、动态矩阵要写上限、脚本不能与标准库同名；
- 检查推到触发分支的提交是否已在别的分支上，在的话 GitHub 不会起 run。
