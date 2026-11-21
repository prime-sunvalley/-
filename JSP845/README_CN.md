# JSP-000845 完整 Lean 4 形式化证明

这是 Erdős Problem 1015、Burr–Erdős–Spencer 1975 年论文定理 6 的完整形式化证明工程。

## 已实现的数学结论

对于任意固定整数 `k ≥ 2`，当 `n` 足够大时，任意红蓝二染色完全图中，
可选取一些两两不共顶点的单色 `k` 阶完全子图，且剩余顶点数的最小统一保证为

    f(n,k) = r(k,k−1) − 1 + (n − r(k,k−1) + 1) mod k

不同子图允许不同颜色。`r(a,b)` 是红色 `K_a` 或蓝色 `K_b` 的最小 Ramsey 数。

`JSP845/FinalTheorem.lean` 中的 `JSP845.JSP_000845` 是完整的等式定理，
不是只证明上界、只证明特例或假设存在极端染色的条件定理。
工程同时形式化证明了临界 Ramsey 染色存在、对所有染色成立的上界，以及使下界取到的具体染色。

## 在 VS Code 中使用

1. 解压整个 `JSP845` 目录，使用 VS Code 的“打开文件夹”进入该目录。
2. 安装 Lean 4 扩展和 `elan` 工具链，确保 `lean-toolchain` 中的 Lean 4.36.0 可安装。
3. 打开 VS Code 终端，在项目根目录执行：

```bash
lake exe cache get
lake build JSP845
lake env lean Verification.lean
lake env leanchecker JSP845.FinalTheorem
lake env leanchecker-paranoid JSP845.FinalTheorem
```

初次运行需要下载 Mathlib 和编译缓存；Lean 插件的语法提示与 Lake 构建是两个不同环节。

## 已完成的检查

- 完整 Lean 项目构建成功：6394 个构建任务。
- `JSP845.JSP_000845` 公理审计只列出 `propext`、`Classical.choice`、`Quot.sound`。
- 不依赖 `sorryAx`、`admit`、自定义未证明公理。
- 普通 `leanchecker` 与严格 `leanchecker-paranoid` 两种校验均成功。
- 压缩包已通过 `unzip -t` 的完整性检查。

## 距离真正领奖还差什么

数学定理已经被本地 Lean 验证，但奖项申请不是自动完成的。当前官方目录仍记录这题
“Solved / Lean proof: No / Eligible to claim: No”。其中“Lean proof: No”
指官方尚未记录通过审核的形式化证明，并不禁止投稿。

必须由实际申领人将本工程推送到**自己有权控制的公开 GitHub 仓库**，形成可追溯的提交记录，
再按 `SUBMISSION.md` 向官方提交 PR。主办方还需审核证明语句是否对应原题、
作者归属、先后优先权、身份及其他申领资格。当前本地运行环境没有登录 GitHub，
所以没有擅自代表任何人提交官方申领。

英文技术说明见 `README.md`，逐项审计见 `AUDIT.md`，官方 PR 材料见 `SUBMISSION.md`。
