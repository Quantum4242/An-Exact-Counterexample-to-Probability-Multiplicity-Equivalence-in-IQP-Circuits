# IQP 量子线路可区分性猜想的精确反例

[![Verify IQP](https://github.com/Quantum4242/An-Exact-Counterexample-to-Probability-Multiplicity-Equivalence-in-IQP-Circuits/actions/workflows/verify.yml/badge.svg?branch=main)](https://github.com/Quantum4242/An-Exact-Counterexample-to-Probability-Multiplicity-Equivalence-in-IQP-Circuits/actions/workflows/verify.yml)

**王嘉树 · v0.2.0，论文与形式化证书，2026 年 12 月 1 日**

[中文论文 PDF](paper/paper-zh.pdf) · [英文论文 PDF](paper/paper.pdf) · [LaTeX 源文件](paper/paper.tex) · [英文说明](README.md) · [原创性核查](docs/ORIGINALITY.md) · [研究历史](docs/RESEARCH_LOG.md)

针对 Beasley–Montanaro 的 [Conjecture 6.5](https://arxiv.org/html/2610.19962v1#S6)，给出两个互不同构的连通简单图（10 个顶点、11 条边）。对任意电路角度，每个汉明重量层内的概率多重集相同；更强地，存在一个固定的保重量输出置换，使配对振幅对所有角度均相等。

![实际反例图](figures/graph-pair.png)

## 本版主要更新

1. 补全严格 Lean 证书：`IQPFinal.counterexample` 的归档公理审计仅含 `propext`、`Classical.choice`、`Quot.sound`。合并 Codex 增量证明，`IQPFinal.connected_counterexample` 和 `IQPFinal.fixed_mate_amplitudes` 也仅依赖这三个标准公理。
2. 论文直接给出两三角形、五桥边的解析生成函数恒等式，不依赖数值采样和大规模搜索证明反例。
3. 整理一般图整数概率多项式判据、树图与经典 Ising 多项式的等价关系、有根图扩张保持定理，以及最短偶环对干涉首项的控制。
4. 提供图结构、整数系数证书、概率扇区曲线、偶环干涉曲线四幅可复现矢量图，并补充相关文献与独立复算。
5. 最小性和唯一性仍明确标为历史穷举计算证据；不是 Lean 形式化定理，本版没有重新执行 1200 万张图的全扫描。

经典 co-Ising 图和 IQP–Tutte/Ising 关系已有相关工作，故本版不将这些数学工具或底层图本身宣称为首创。对原猜想的直接反例与解析结果是稿件的重点。

## 补充结果：树图扇区刚性

本补充研究 IQP 概率多重数签名中的奇偶刚性，并将其应用于树图电路。

- **单扇区判据：** 若某个汉明重量为 2 的签名差异图连通且非二分，则图对的奇偶周期空间仅包含全局奇偶方向。
- **11 顶点树图证书：** 单个 `(汉明重量 2，概率分子 z^3)` 签名类即可通过 11 条边的有限证书推出上述结论。
- **有限穷举：** 对 1–14 个顶点的全部 5,447 棵非同构无标号树进行精确枚举，发现 11 对非同构碰撞树：11 阶 1 对、12 阶 2 对、13 阶 1 对、14 阶 7 对。

该穷举是有限范围内的计算结果，不是对任意阶树或任意图的完整分类定理。附带的 Lean 文件目前仍为有限形式化候选代码，尚未完成编译和主项目公理审计。

证明、数据和复现方法见[树图扇区刚性补充材料](supplementary/tree-sector-rigidity/README.md)。

## 复现与状态

见 [README.md](README.md) 的运行命令。英文稿及公式、图表均可重新编译。独立 Python/SymPy 复算的原始输出位于 `verification/`，原严格 Lean 审计位于 `lean/verification/`。本版准备期间未再次执行 Lean 编译；已检查来源文件的哈希及原始日志。本稿署名王嘉树（Jiashu Wang），未填写未经确认的单位或邮箱。许可状态见 LICENSE_STATUS.md。

AI 协助范围见论文末尾。增量构建与公理审计日志位于 `lean/verification/`。
