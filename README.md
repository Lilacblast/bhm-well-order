# BHM 的全行良序与精确序型

对 Bashicu hyper matrix（BHM），Lean 证明了从 `Limit` 经有限次基本列展开得到的全部有限标准项按列优先字典序组成良序，并且

$$
\operatorname{otp}(\mathrm{BHM}_{\mathrm{fin}}) = \operatorname{otp}(\mathrm{BM4}) = |Z_2|.
$$

这里的 $Z_2$ 是完整二阶算术。有限域含零项，起始符号 `Limit` 另作最大元。行数没有统一上限，允许同一行返回时更高行不同。

主定理 [bhm_eq_z2](ordinal/BHMOrdinal.lean) 采用标准矩阵定义。同文件的 `array_eq_z2` 直接给出可执行引擎生成的规范有限数组的序型。另见[全行良序的中文证明](BHM-全行良序证明.md)和[上下界证明导读](ordinal/README.md)。

```lean
import BHMOrdinal

example : BHM.OrdinalComparison.bhmOrdinal = Z2BM4.z2Ordinal :=
  BHM.OrdinalComparison.bhm_eq_z2
```

## 从哪里读起

| 问题 | 结论与 Lean 入口 |
| --- | --- |
| 标准项怎样生成？ | [BHM.Standard](BHM/Standard.lean) 只使用初始项、零和实际展开规则。[Engine.reachIff](BHM/ArrayOrder.lean) 证明它与可执行展开的可达域一致。 |
| 为什么所有行合在一起仍良序？ | [standardWellOrder](BHM/WellOrder.lean) 给出良序。[arrayWellOrder、fsExact、fsLess](BHM/ArrayWell.lean) 给出规范数组上的良序、展开对应及非零项的严格下降。 |
| 跨层返回如何处理？ | [SourceLaw](BHM/SourceLaw.lean) 给出同层返回的区间不等式。[RootLabel](BHM/RootLabel.lean) 只用截至当前行的前缀来标记返回，完整比较仍保留更高行。 |
| 为什么达到 $\lvert Z_2\rvert$？ | [Ordinary.embedding](BHM/OrdinaryEmbedding.lean) 和 [BM4Moves](ordinal/BHMOrdinal/BM4Moves.lean) 将 BM4 保序嵌入 BHM。 |
| 为什么没有超过它？ | [boundedRank](ordinal/BHMOrdinal/Rank.lean) 对固定行界的生成历史给出统一的 BM4 上界。[segment_lt](ordinal/BHMOrdinal.lean) 把每个真初段嵌入某个 BM4 种子以下。 |

## 两个可以直接核查的例子

**跨层复制。** 从 `Limit` 依次取下标 `[2,2,1,1,0,1,1,1,0,0]` 可达 `(0)(1,1)(1)(2)`。对每个自然数 $n$，它的第 $n$ 项是

$$
(0)\big[(1,1)(1)\big]^{n+1}.
$$

方括号的幂表示列块的重复次数。见 [Engine.mixedReach 和 Engine.mixedStep](BHM/CrossLayer.lean)。

**同序型的两个不同集合。** 从 `Limit` 取 `[1,2,1,1,1,0]` 可达单行 `01001`。按零起算，第 2、3 列都是零，但从两处起读的后缀满足 `001 < 01`，违反普通选根展开保持的轨迹次序。[zeroReturnNotOrdinary](BHM/CrossLayer.lean) 排除了任意复制长度约定下的普通选根生成，[bm4Proper](ordinal/BHMOrdinal.lean) 进一步证明 BM4 的上述嵌入遗漏这个标准项。

这个例子见曹知秋《[BHM标准式的充要条件](https://zhuanlan.zhihu.com/p/2115534692132852534)》第 4 节。[Pick.hits_selected](BHM/SelectedRoot.lean) 还证明了原实现的多候选根判定与只测试选中根的判定在所有可能抬升的行上一致。序型上界直接编码生成历史，无需预设标准式判定算法。

## 复核

根目录的良序证明只需 Lean 4.20.0 和随附的 Std。安装 elan 后，分别在两个目录运行以下命令。各自的 `lean-toolchain` 会选择版本。

```sh
lake build BHM
lake env lean Check.lean
```

序型证明使用 Lean 4.33.0-rc1。首次构建需要获取锁定的依赖。

```sh
cd ordinal
lake build BHMOrdinal
lake env lean Check.lean
```

[核心核查](Check.lean)与[序型核查](ordinal/Check.lean)列出定理类型和公理依赖。`standardWellOrder`、`lower`、`upper`、`bhm_eq_z2` 和 `array_eq_z2` 的 `#print axioms` 均为 `[propext, Classical.choice, Quot.sound]`。

## 定义与来源

- 展开与比较对应 [BHM.ts](https://github.com/Lilacblast/ne-rewritten/blob/5e1d0cb4bf6baadb7031a35445865288f44be62f/src/notations/BM-like/BHM.ts) 和 [BM.ts](https://github.com/Lilacblast/ne-rewritten/blob/5e1d0cb4bf6baadb7031a35445865288f44be62f/src/notations/BM-like/BM.ts)。Lean 按自然数精确计算，尾部全零行按补零等同。下方测试用于比对 TypeScript 实现。
- `IHMS2/` 和 `ordinal/IHMS2Z2/` 复用并调整了 [IHMS2 工程](https://github.com/Lilacblast/ihms2-well-order/tree/cd9d7493a34995b7f21608d25f4a62b4f089cad4) 的通用证明。所需源码已随仓库给出。跨层返回、标准域和上界中的历史关系按 BHM 定义。
- 序型部分依赖 Adam Goucher 的 [z2_eq_bm4](https://github.com/apgoucher/z2_eq_bm4/tree/fd800eccc0d345f9d23dddbe86781d92c0de86b0)，采用其中的 [Z2BM4.z2Ordinal](https://github.com/apgoucher/z2_eq_bm4/blob/fd800eccc0d345f9d23dddbe86781d92c0de86b0/Z2BM4/Comparison.lean) 定义及 [z2_eq_bm4](https://github.com/apgoucher/z2_eq_bm4/blob/fd800eccc0d345f9d23dddbe86781d92c0de86b0/Z2BM4/Equality.lean) 定理。

### 可选的 TypeScript 对照

使用 Node.js 24，在本仓库相邻目录检出上面固定提交的 `ne-rewritten`，或用 `BHM_NE_REWRITTEN_ROOT` / `NE_REWRITTEN_ROOT` 指定该目录。从本仓库根目录执行

```sh
node --test returns.test.mjs
lake build bhm-check
node compare-engine.mjs make 2000 | .lake/build/bin/bhm-check | node compare-engine.mjs check 2000
```

Windows 上可将可执行文件名写为 `bhm-check.exe`。比较器按列补零后核对每个结果。Lean 证明的构建独立于 Node.js 和 `ne-rewritten`。
