# IQP 电路中非同构图的精确概率重数碰撞

**版本：** 初步研究公开版 `v0.1.0`（2026-12-01）  
**状态：** 已给出候选反例图对、精确整数验证材料和部分 Lean 4 形式化；端到端、无额外信任依赖的 Lean 主定理尚未完成。

[English README](README.md) · [项目状态](docs/STATUS.md) · [形式化说明](docs/FORMALIZATION.md) · [复现说明](docs/REPRODUCIBILITY.md) · [公开范围](docs/RELEASE_SCOPE.md)

## 项目简介

本项目研究简单 IQP 电路所诱导的概率重数图不变量。项目记录了一对具体的非同构连通简单图，二者均有 10 个顶点、11 条边。现有精确计算表明：对每一个实数电路角度，以及每一个输出 Hamming weight 分组，两图对应的输出概率多重集相同（保留重数）。

记

\[
\mathcal P_G^{(w)}(\theta)
=\!\left\{P_G(x;\theta):x\in\{0,1\}^{10},\ |x|=w\right\}\!,
\]

其中花括号表示多重集。目标恒等式为

\[
\mathcal P_G^{(w)}(\theta)=\mathcal P_H^{(w)}(\theta),
\qquad \forall\theta\in\mathbb R,\quad w=0,\ldots,10.
\]

本项目受 Beasley 与 Montanaro 的论文 *Testing graph isomorphism using simple quantum circuits*（arXiv:2610.19962v1，2026）中 Definition 6.2 / Conjecture 6.5 的普遍区分性主张启发。当前仓库应被理解为**候选反例与研究记录**，不是经过同行评审的论文，也不宣称端到端严格形式化已经完成。

## 反例图对

两图均为顶点集 `0,...,9` 上的连通简单图。

```text
G = [(0,4), (5,6), (4,7), (1,8), (2,8), (7,8),
     (3,9), (5,9), (6,9), (7,9), (8,9)]

H = [(0,4), (1,7), (5,7), (2,8), (3,8), (6,8),
     (4,9), (5,9), (6,9), (7,9), (8,9)]
```

两图非同构。Lean 开发中使用的一个图不变量证书是：`G` 存在一个含两个二度顶点的三角形，而 `H` 不存在这样的三角形。

输出标签映射 `mate : {0,...,1023} → {0,...,1023}` 是一个保持 Hamming weight 的置换。它**不是图同构**，也不意味着两图同构。

## 数学路线

电路振幅可表示为含 12 个整数系数槽位的齐次多项式；概率进一步由精确整数分子向量决定。因此，只要证明每个 Hamming weight 分组内对应整数系数行的多重集相同，就足以推出所有实数角度下的概率多重集相同，无需浮点数采样。

循环空间压缩利用

\[
|E|-|V|+1=11-10+1=2
\]

这一事实：每张图的循环空间维数为 2，生成元为两个三角形回路。每个偶数 Hamming weight 的输出边界恰有四个边子集原像；奇数 weight 的边界没有原像。因此每个偶输出的边子集纤维可压缩为四个代表元。

## 仓库内容

- 图非同构、电路语义、系数表精化、概率代数/求值和概率多重集的早期 Lean 开发；
- 循环空间证书 `v2`、`v3`；
- 精确整数 Python 验证脚本；
- 图枚举、最小性审计和解析证明材料的归档；
- Lean Web 编译截图及带日期的复现记录。

## 形式化状态——引用前请阅读

1. 原始端到端 Lean 候选曾在 Lean Web 编译通过，但概率签名置换证明使用了 `native_decide`，`#print axioms` 中出现额外信任依赖，因此不符合本项目最终严格验收标准。
2. 后续循环空间证书 `v3` 已在 Lean Web（Lean `v4.37.0-rc1`）运行。现有 `#print axioms` 输出显示，循环空间相关已审计声明仅依赖标准基线公理（`propext`、`Classical.choice`、`Quot.sound`；`cycle_toggles_length` 为 `propext`、`Classical.choice`）。这些已审计声明没有报告 `sorryAx`、用户新增公理或 `native_decide` 生成的额外公理。
3. 循环空间证书尚未成功接回完整电路振幅/概率多重集证明。2026-12-01 尝试的追加式桥接代码编译失败，因此不纳入本次公开版。
4. 带有完整 Mathlib 版本固定的本地 Lake 构建尚未完成。网页证明环境与 Windows 本地 Lean 环境是两个不同环境。

因此，本版本**不宣称**最终定理 `IQPFinal.counterexample` 已经拥有完整审计、无额外信任依赖的证明链。

## 复现

循环空间独立检查脚本只使用 Python 标准库：

```bash
python3 verification/python/verify_iqp_cycle_space.py
```

其他脚本和历史输出位于 `verification/`。归档中的 `n=9` / `n=10` 图生成与筛选日志属于计算机辅助证据；2026-12-01 的 Python 重跑没有重新执行完整 C++ 穷举。具体范围见[复现说明](docs/REPRODUCIBILITY.md) · [公开范围](docs/RELEASE_SCOPE.md)。

## 参考文献

Samuel Beasley and Ashley Montanaro, “Testing graph isomorphism using simple quantum circuits,” arXiv:2610.19962v1 (2026).  
<https://arxiv.org/abs/2610.19962>

## AI 使用说明与许可

研究、代码和形式化过程中使用了 AI 辅助；数学结论与证明状态仍应由独立研究者复核。

本初步版本暂未指定许可证。GitHub 公开可见并不自动授予他人复用代码或文档的许可。
