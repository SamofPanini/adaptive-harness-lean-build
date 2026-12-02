upstream: CGandGameEngineLearner/goldbach-proofs@744ebd0d4c62ae4b46b5673dd20bb34c3aa651f1:.github/workflows/authoritative.yml

| 对方步骤 | 我方处置 | 理由 |
| --- | --- | --- |
| 检查输入和运行分支，准备工作目录 | 改写 | workflow 从批次清单读取任务并准备工作目录；未见相同的 PR、gap 和默认分支检查。理由不明，待查。 |
| 仅检出 BASE | 改写 | 取任务记录的 parent 并验证 HEAD；上游取运行的 GITHUB_SHA。理由不明，待查。 |
| 通过 API 检查 PR 和新增文件 | 省略 | 回放判定的是批次里的候选文件，不经 PR，没有可查的 PR。 |
| 下载并校验 PR 文件 | 改写 | 同上，不经 PR：judge_task.py 从批次读取候选文件。按 blob 校验未做，待查是否需要。 |
| 取得 statement 并检查 import 和依赖闭包 | 改写 | judge_task.py 从 tasks.json 写入 statement 并调用 scope；未见上游的 guard closure 和 base-imports.txt 生成。理由不明，待查。 |
| 授权作者提交的 lease | 省略 | lease 是平台的领题机制；回放不领题、不提交。 |
| 安装固定 Lean 工具链 | 改写 | 两边安装 lean-toolchain 指定版本并获取 lake 路径；公开 workflow 未见同样的 lake 和 lean 可执行检查。理由不明，待查。 |
| 获取 Mathlib 缓存并构建可信部分 | 改写 | 两边执行 cache get、移开 Conjectures 并构建 checklemma、Mathlib、ResearchSupport.Defs；公开 workflow 未读取 base-imports.txt，也未见上游的恢复陷阱和构建后检查。理由不明，待查。 |
| 为 verifier 创建 swap | 改写 | 两边按剩余空间创建 swap；公开 workflow 在单独步骤清理磁盘，清理项也不同。理由不明，待查。 |
| 放置文件并锁定目录树 | 改写 | judge_task.py 写入候选文件并在检查后删除；未见上游的 outsider 账户、目录权限和检查前哈希。理由不明，待查。 |
| 对文件运行 BASE checker | 改写 | judge_task.py 调用同一 check-lean 命令并设置 timeout；未见上游的 systemd 内存限制、锁定账户、采样和构建归属检查。理由不明，待查。 |
| 打印 checker 诊断、MANIFEST 和 verdict | 改写 | judge_task.py 保存 checker stdout/stderr 和结果行；未见上游的哈希比对及相同 verdict 输出逻辑。理由不明，待查。 |
| 从完整构建输出补印每个失败构建的前几条错误 | 改写 | 起初漏掉了（失败构建的诊断只剩最后若干行）。现由 `lake-log.sh` 保留每次 lake 调用的完整输出，`judge_task.py` 用同样的筛选（每个失败构建至多 8 处匹配、各带后 15 行）补印；放在日志最前面而不是 checker 输出之后，因为日志截取时保留的是开头。 |
