# 为什么 BHM 的序型恰为 $|Z_2|$

[主文件](BHMOrdinal.lean)中，`FiniteTerm` 是满足 `BHM.Standard (some L)` 的有限矩阵 $L$，`earlier` 是列优先的严格字典序，`bhmOrdinal` 是这个良序的序型。计入空矩阵，排除起始符号 `Limit`。

采用 Adam Goucher 的 [Comparison.lean](https://github.com/apgoucher/z2_eq_bm4/blob/fd800eccc0d345f9d23dddbe86781d92c0de86b0/Z2BM4/Comparison.lean) 中的定义。$|Z_2|$ 是自然数上满足以下要求的递归线序的序型上确界。比较有算术公式表示，且该公式所定义关系的最小元原理在完整二阶算术 $Z_2$ 中有 Hilbert 推导。上游 [Equality.lean](https://github.com/apgoucher/z2_eq_bm4/blob/fd800eccc0d345f9d23dddbe86781d92c0de86b0/Z2BM4/Equality.lean) 已在 Lean 中证明 $|Z_2| = \operatorname{otp}(\mathrm{BM4})$。

## 下界　保留每个 BM4 矩阵

1. [BM4Parents](BHMOrdinal/BM4Parents.lean)、[BM4Blocks](BHMOrdinal/BM4Blocks.lean) 和 [BM4Moves](BHMOrdinal/BM4Moves.lean) 把上游的父指针、删零行和复制操作对应到本仓库的普通选根规则。由 `fromBM4`，每个生成的 BM4 矩阵解码后都是普通选根项。由 `ltOfEarlier`，严格下降的传递闭包给出严格字典序。
2. 普通选根项可延拓到满足 [Plain](../BHM/OrdinaryRoll.lean) 的无限表。每个较早同层点的轨迹都不小于较晚者。BHM 允许更一般的选根，所以需要单独证明普通选根项仍在它的标准域里。
3. 对这种有限项 $T$，取不小于 $T$ 的最小 BHM 标准项 $X$。若 $X>T$，由最小性，$X$ 的每个基本列项都小于 $T$。当 $X$ 是 `Limit` 时取足够高的种子即可矛盾。否则下标零给出删末列的前缀，`straddle` 把 $T$ 与 $X$ 的首差定位到末列，`jump` 再用轨迹条件找到不小于 $T$ 的实际展开项。故 $X=T$。见 [backedStandard](../BHM/OrdinaryEmbedding.lean)。
4. [lower](BHMOrdinal.lean) 合成上述嵌入与 BM4 的序型等式，得到 $|Z_2|\leq\operatorname{otp}(\mathrm{BHM}_{\mathrm{fin}})$。`bm4Proper` 用单行项 `01001` 证明这个具体嵌入不满射。

## 上界　把一个真初段放在同一个种子以下

固定有限标准项 $x$。目标是同时控制所有 $y<x$，即证明

$$
\operatorname{otp}\{y:y<x\}< |Z_2|.
$$

**统一行界。** 给矩阵最前面添一行列地址 $0,1,2,\ldots$。地址行保持列优先比较，并使每个非空矩阵的首棵树覆盖全部列。由[第二列引理](../IHMS2/SecondColumn.lean)，较小矩阵的非零行数受 $x$ 的第二列统一约束。`boundedSegment` 因此能为这个真初段选定同一个正行界 $m$。

**编码生成历史。** 使用自然数编码从 `Limit` 开始的有限下标列。[History.run](IHMS2Z2/BM4HistoryRun.lean) 执行这条历史。[History.matrix](IHMS2Z2/BM4HistoryCode.lean) 检查结果加地址行后能否在 $m$ 行内完整表示，超界时返回空矩阵。只检查最终结果，允许中间项更高。`onto` 覆盖全部所需矩阵，`testPR` 与 `testIff` 给出原始递归的严格比较。不同历史可以得到同一矩阵，后面只使用严格比较的保持性。

**取得固定行界的推导。** [historyMinimum](IHMS2Z2/BM4ChartHistoryMinimum.lean) 在满足所有真算术句的 $Z_2$ 模型中，假设有一条下降分支。[keepBranch](IHMS2Z2/BM4ChartBranchTransfer.lean) 将分支保留在相应的内模型中。[assemble](IHMS2Z2/BM4ChartLeadBoard.lean) 对齐历史比较与首棵树的比较，[allLevels](IHMS2Z2/BM4ChartAllLevels.lean) 给出每一层所需的返回与比较性质，最后排除这条分支。这里的[返回标记](IHMS2Z2/BM4ChartRootWindow.lean) 取截至当前行的前缀，允许上方各行不同。

为消去额外的真算术假设，[finiteGuard](IHMS2Z2/BM4InternalArithmetic.lean) 用完备性取得有限推导，取其中用到的额外算术句的合取 $t$。把比较公式 $p(u,v)$ 改写为 $t\land p(u,v)$。在标准模型中 $t$ 真，比较完全相同。在 $t$ 假的模型中，新关系为空。于是 [historyDerivation](IHMS2Z2/BM4ChartHistoryMinimum.lean) 为每个固定 $m>0$ 给出仅用 $Z_2$ 的 Hilbert 推导。

**统一的 BM4 秩。** [boundedRank](BHMOrdinal/Rank.lean) 将这份推导送入上游的 `closedCommand` 和 `rankClosed`。所得映射把所有历史送到同一个 BM4 种子之下，并保持严格比较。对每个 $y<x$ 选一条生成历史，得到整个真初段的保序嵌入。这一步允许重复编码，因为不同的 $y$ 严格可比。

由此得到 [segment_lt](BHMOrdinal.lean)。如果 BHM 序型大于 $|Z_2|$，则存在某个 $x$，其真初段的序型恰好为 $|Z_2|$，矛盾。[upper 与 bhm_eq_z2](BHMOrdinal.lean) 完成证明。

这里在 Lean 中比较两个序型。对象理论 $Z_2$ 的推导逐个针对固定行界构造，全体行数的结论在外部通过真初段取得。

## 可执行数组的序型

`FiniteArray` 由可执行引擎从 `Limit` 出发生成的有限数组规范化而来。[valueOnto](../BHM/ArrayWell.lean) 给出每个标准项的可达代表，[canonicalEq](../BHM/ArrayOrder.lean) 保证补零等价类的规范代表唯一。`decoded_bijective` 与 `decoded_iff` 把解码提升为序同构，从而有 [array_eq_z2](BHMOrdinal.lean)。在这一步，左端直接使用引擎的布尔比较 `Engine.lt`。

## 复核

从本目录执行

```sh
lake build BHMOrdinal
lake env lean Check.lean
```

[Check.lean](Check.lean) 核对历史推导、统一秩、两个不等式和主定理。[lake-manifest.json](lake-manifest.json) 固定上游及其依赖。
