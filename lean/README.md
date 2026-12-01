# IQP 非同构图的概率重数碰撞

## 定理

在 10 个量子比特上，初态取全零态。对简单图的每条边 {u,v} 施加同角门 cos(θ)I + i sin(θ)XᵤXᵥ，最后在计算基测量。下面两张 11 边图不同构。对于每个实角 θ 和每个自然数 w，两图在汉明重量 w 层的全部输出概率列表互为排列，包含零概率和重复值。所有 θ 共用同一个输出置换。

- G 的边为 04、56、47、18、28、78、39、59、69、79、89。
- H 的边为 04、17、57、28、38、68、49、59、69、79、89。

每个两位数表示两个顶点。例如 04 表示 {0,4}。Lean 的存在性结论是 `IQPFinal.counterexample`，其中图用 `Fin 10` 的有序端点对列表表示，`Valid` 要求端点递增且边不重复。定理对任意 θ 量化。见 [主定理](IQP/Counterexample.lean)。

## 证明

1. **非同构。** G 中的 5、6、9 形成三角形，且 5、6 的度均为 2。H 的任何三角形都不含两个度为 2 的顶点。同构保持邻接关系及顶点度数。Lean 对具体图验证这一差异，并证明其在同构下保持。见 [图与电路语义](IQP/Semantics.lean)。

2. **循环空间与纤维。** 用 11 位掩码 s 表示所选边集。其边界 ∂s 是所有奇度顶点的 10 位掩码。对偶重量的输出 x，用生成树求一个边界为 x 的代表，再分别异或零、第一基回路、第二基回路以及二者之和。G 的两个基回路掩码为 386 和 1568，H 的为 644 和 1312。Lean 的 `exact_fibers_G` 和 `exact_fibers_H` 证明：对每个 x < 1024，给出的代表列表无重复，偶重量时长为 4，奇重量时长为 0；一个自然数 s 在该列表中，当且仅当 s < 2048 且 ∂s = x。见 [纤维定义](IQP/CycleDefs.lean) 和 [精确纤维定理](IQP/ExactFibers.lean)。

3. **精确系数。** 令 aⱼ(x,k) 计数前 j 条边中大小为 k、边界为 x 的选择。初值只有 a₀(0,0)=1。加入掩码为 m 的边时，新值等于 aⱼ(x,k) 加上 aⱼ(x xor m,k−1)，k=0 时第二项为 0。按边数 k 给循环空间的四个代表分类，得到每个输出的 12 项预测行。Lean 逐步验证两图全部 11 步的整数递推，证明最终行分别等于各自的预测行。逐步见证用每项三位的自然数打包，解包后每一步都与精确自然数运算核对。表生成器只提供数据。见 [递推校验](IQP/TableCheck.lean)、[G 的见证](IQP/RowsG.lean) 和 [H 的见证](IQP/RowsH.lean)。

4. **输出配对。** `mate_perm` 证明归档中的 1024 项列表是全部输出的排列。`matched_cycle_rows` 证明配对两端汉明重量和预测行均相等。通过第三步，这给出所有配对输出的递推系数相等。两个方向的递推到循环空间匹配均出现在主定理的证明链中。见 [置换证书](IQP/Permutation.lean)、[预测行配对](IQP/Paired.lean) 和 [桥接定理](IQP/Bridge.lean)。

5. **从系数到测量概率。** 令 c=cos(θ)、t=i sin(θ)。按边施门时，振幅函数 f 更新为 x ↦ c f(x) + t f(x xor m)。归纳定理 `graph_hom` 将第 x 个输出的振幅写成 Σₖ a₁₁(x,k) tᵏ c¹¹⁻ᵏ，其中 k 从 0 到 11。第四步逐项给出配对输出的复振幅相等，取复数模平方即得概率相等。按汉明重量筛选后，排列仍保留每一个重复值。整个证明使用齐次多项式求值，涵盖 cos(θ)=0 等特殊角度。

## 复现

依赖文件指定 Lean 4.36.0 和 Mathlib v4.36.0 的提交 `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`，传递依赖记录在 `lake-manifest.json` 中。在配有 elan、Git 和 Python 3 的机器，从解压后的项目根目录运行以下命令。首次获取依赖需要网络。

```sh
lake exe cache get
lake build IQP
lake env lean Audit.lean
python verification/verify_iqp_cycle_space.py
```

`Audit.lean` 从已编译的包重新导入主定理，并对主定理的公理输出做精确匹配。预期输出为 `[propext, Classical.choice, Quot.sound]`。Python 脚本只依赖标准库。运行 `python verification/generate_tables.py` 可重新生成两份 Lean 见证源文件。它们也已随包提供。

## 证据与范围

本项目沿用用户提供的 v0.1.0 归档中的图、输出置换、电路递推、齐次求值及非同构证明。原归档 SHA-256 为 `dc600d78eaaa85641733e2f4a5513cf2d246eab41f80adac50feaa3106127212`。本次使用的两份原始 Lean 主文件和 Python 审核脚本已与 ZIP 内对应条目逐项核对。远端 HEAD 未能核实。

这里证明具体碰撞反例的存在性。较小顶点数的穷举和最小性属于原项目的另一个计算结果，本次没有重跑该搜索或形式化其完备性。旧版本的签名多项式路线可在 v0.1.0 归档中查阅。本包直接从配对系数证明振幅相等。许可状态沿用原归档的 LICENSE_STATUS.md。
## 本次验证记录（2026-12-01）

- 在空的 IQP 构建目录以 Lean 4.36.0、Lake 5.0.0 和本机已有的 Mathlib 4.36.0 依赖缓存完成了 Lake 构建。退出码 0，Lake 报告 4016 个构建任务完成。日志含旧版条件化简名称、策略写法及模块导入风格提示。见 [构建原始输出](verification/lake-build.log)。
- 独立 Lean 进程重新导入 IQP，运行 Audit.lean 并通过输出断言。两个精确纤维定理、两个递推行定理、置换下的系数匹配、逐层概率排列以及最终反例均只列出三个标准公理。见 [公理审计原始输出](verification/axioms.log)。
- Python 3.12.16 重新枚举边集和边界，核对全部输出；另外两种精确方法给出相同的概率签名。五个高斯整数参数 0、1、2、3、7 的求值也一致。再生成的 48 行概率签名及其重数与 v0.1.0 的 TSV 逐行一致，总重数为 1024。复跑第二项时可在 verification 目录运行 `python independent10.py`。辅助模块 verify10.py 将 NetworkX 的导入延后至它自己的命令行入口。见 [循环空间复算](verification/python.log)、[独立计算](verification/independent.log) 和 [概率多项式系数](verification/certificate10.tsv)。
- 两份打包系数见证在另一目录重新生成后，SHA-256 与交付的 Lean 源文件分别完全相同。

本机离线复现可从新解压的项目根目录运行如下命令。将路径替换为具有已编译 Mathlib 及其传递依赖的 4.36.0 缓存。构建时只对软件包位置使用本地替换；可移植的发布清单仍记录 Git 提交。工作机的 Mathlib 目录为解包的缓存，其传递依赖清单的版本与项目锁文件逐一相符。没有在本次运行中重新从远端获取依赖。

```powershell
python verification/cache_overrides.py E:/mathlib4-4.36.0 | Set-Content -Encoding utf8 overrides.json
lake --packages=overrides.json --old build IQP
lake --packages=overrides.json env lean Audit.lean
```
