# IQP 发布前增量

将本包内容合并到已审计的 IQP 项目根目录（包含 lakefile.toml 的目录）。基准压缩包为 IQP-strict-counterexample.zip，SHA-256 为 d39aa570b1c1efd27be0a5cd8ba4442ea697ad8dc898f9443c9fa285b9b26e2b。SHA256SUMS.txt 校验的是合并后的完整项目。

三个 Lean 文件有改动。IQP/Bridge.lean 提取 circuitAmplitude_match，并让原 probabilityRow_match 直接调用它。IQP/Counterexample.lean 增加无证书前提的 fixed_mate_amplitudes，固定 mate 后，对每个 x < 1024 同时给出汉明重量相等和所有实数 c、s 的复振幅相等。

同一文件的 connected_G 和 connected_H 使用 Mathlib 的 SimpleGraph.Connected。顶点集仍为 Fin 10，每条原边解释为一条无向边。两张图各给一个父顶点表，沿表至多走三步即到顶点 9。Lean 对十个顶点检查每步沿真实边移动或停在原地，再用可达性的传递性和对称性证明连通。connected_counterexample 在同一对显式见证上合并有效性、连通性、非同构和所有角度、重量下的概率排列。

使用 Lean 4.36.0 和基准的锁文件、依赖缓存与 IQP 构建缓存。按以下命令增量验证，两个命令实际退出码均为 0。离线 overrides.json 的生成方法见基准 README。联网的常规 Lake 项目可省略 --packages=overrides.json。
```sh
lake --packages=overrides.json --old build IQP.Bridge IQP.Counterexample IQP
lake --packages=overrides.json env lean Audit.lean
```
increment-build.log 是成功构建的原始输出。Replayed 表示复用编译缓存。两张图的 RowsG、RowsH 及其他既有证书的 .olean 与基准缓存逐字节哈希相同。日志含原模块已有的提示，以及新导入 Mathlib 连通性模块的导入风格提示。

increment-axioms.log 是随后独立 Lean 进程的实际输出。五个新增公开定理及原反例定理均仅依赖 propext、Classical.choice、Quot.sound。两个最终定理的输出在 Audit.lean 中有精确匹配断言。私有连通性引理的审计也写入构建日志，仅列出 propext 和 Quot.sound。
