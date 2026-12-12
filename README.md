# 组合数学研究成果索引

2026 年 12 月 12 日。每个复现包包含论文源文件、Lean 项目和独立 Python 核验程序。

点「在线阅读」可在 GitHub 网页逐页阅读。需要检索、复制文字或打印时，使用「PDF 下载」。

## 组合博弈

| 课题 | 结论 | 文件 |
| --- | --- | --- |
| Petersen 图上的 Maker–Breaker 度数博弈 | 最优对弈下，Maker 恰在第 6 次落子取胜。若双方首边不相邻，则恰在第 5 次取胜。 | [在线阅读](combinatorial-games/petersen-degree-game/PAPER.md) · [PDF 下载](combinatorial-games/petersen-degree-game/petersen-degree-game.pdf?raw=true) · [项目源码](combinatorial-games/petersen-degree-game/) · [复现包](downloads/petersen-degree-game-reproducibility.zip) |
| Lengyel 多转移博弈 | 当竖直移除量为 1、水平移除量为正偶数且不超过奇数转移上限时，给出全部局面的格兰迪值及最小水平周期。 | [在线阅读](combinatorial-games/multitransfer-period/PAPER.md) · [PDF 下载](combinatorial-games/multitransfer-period/multitransfer-period.pdf?raw=true) · [项目源码](combinatorial-games/multitransfer-period/) · [复现包](downloads/multitransfer-period-reproducibility.zip) |
| 非加性二维减法博弈 | 对任意正整数 `a`，求出减法向量 `(a,2a)、(3a,4a)、(8a,12a)` 下的全部败势，并证明全局平移周期恰为 `(55a,84a)` 的非负整数倍。 | [在线阅读](combinatorial-games/nonadditive-subtraction-outcomes/PAPER.md) · [PDF 下载](combinatorial-games/nonadditive-subtraction-outcomes/nonadditive-subtraction-outcomes.pdf?raw=true) · [项目源码](combinatorial-games/nonadditive-subtraction-outcomes/) · [复现包](downloads/nonadditive-subtraction-outcomes-reproducibility.zip) |
| 非加性二维减法博弈的格兰迪值 | 对任意正整数尺度和初始局面给出精确的格兰迪值。整个棋盘由两张余数表和四个例外决定，可用来判定任意有限和局。 | [在线阅读](combinatorial-games/nonadditive-subtraction-grundy/PAPER.md) · [PDF 下载](combinatorial-games/nonadditive-subtraction-grundy/nonadditive-subtraction-grundy.pdf?raw=true) · [项目源码](combinatorial-games/nonadditive-subtraction-grundy/) · [复现包](downloads/nonadditive-subtraction-grundy-reproducibility.zip) |

## 叠杯问题

| 课题 | 结论 | 文件 |
| --- | --- | --- |
| 完全二叉树叠杯 | 7 顶点树的根不可达，反驳 arXiv 版猜想 30。高度 4 至 7 的全部目标均有合法叠杯证书。 | [在线阅读](cup-stacking/binary-tree-cup-stacking/PAPER.md) · [PDF 下载](cup-stacking/binary-tree-cup-stacking/binary-tree-cup-stacking.pdf?raw=true) · [项目源码](cup-stacking/binary-tree-cup-stacking/) · [复现包](downloads/binary-tree-cup-stacking-reproducibility.zip) |
| 离心率至多 3 的叠杯目标 | 给出四类带权精确覆盖模式。对树给出线性时间充要条件及叠杯构造。 | [在线阅读](cup-stacking/cup-stacking-obstructions/PAPER.md) · [PDF 下载](cup-stacking/cup-stacking-obstructions/cup-stacking-obstructions.pdf?raw=true) · [项目源码](cup-stacking/cup-stacking-obstructions/) · [复现包](downloads/cup-stacking-obstructions-reproducibility.zip) |
| 路径叠杯的最小运输代价 | 精确递推适用于任意目标。最优代价的统一首项为 `n log(n)/(2 log(1+√2))`，目标相关的上下界相差至多 `2(n−1)`。 | [在线阅读](cup-stacking/path-cup-transport/PAPER.md) · [PDF 下载](cup-stacking/path-cup-transport/path-cup-transport.pdf?raw=true) · [项目源码](cup-stacking/path-cup-transport/) · [复现包](downloads/path-cup-transport-reproducibility.zip) |

## 组合设计

| 课题 | 结论 | 文件 |
| --- | --- | --- |
| Steiner 三元系三倍化 | Bose 三倍化保持超过 3 点的系统的惰性燃烧数。坐标直积使该数量增加 1，当且仅当三元同态空间的维数等于原燃烧数。 | [在线阅读](combinatorial-designs/steiner-lazy-tripling/PAPER.md) · [PDF 下载](combinatorial-designs/steiner-lazy-tripling/steiner-lazy-tripling.pdf?raw=true) · [项目源码](combinatorial-designs/steiner-lazy-tripling/) · [复现包](downloads/steiner-lazy-tripling-reproducibility.zip) |
| 非退化 Steiner 三元系的坐标三倍化反例 | 对每个 `d ≥ 6` 构造非仿射、非退化的三元系。坐标三倍化将惰性燃烧数由 `d+1` 提高到 `d+2`。 | [在线阅读](combinatorial-designs/steiner-tripling-counterexample/PAPER.md) · [PDF 下载](combinatorial-designs/steiner-tripling-counterexample/steiner-tripling-counterexample.pdf?raw=true) · [项目源码](combinatorial-designs/steiner-tripling-counterexample/) · [复现包](downloads/steiner-tripling-counterexample-reproducibility.zip) |

## 图的着色与覆盖

| 课题 | 结论 | 文件 |
| --- | --- | --- |
| 笛卡尔积着色的支配数下界 | 构造 98 顶点反例及素数参数族，拟议下界与色数的差无界。 | [在线阅读](graph-visibility/rook-product-visibility/PAPER.md) · [PDF 下载](graph-visibility/rook-product-visibility/rook-product-visibility.pdf?raw=true) · [项目源码](graph-visibility/rook-product-visibility/) · [复现包](downloads/rook-product-visibility-reproducibility.zip) |
| 块图的 2-距离互可见着色 | 给出与团覆盖数相等的充要条件。给定各块后，两种最优值均可线性计算。 | [在线阅读](graph-visibility/block-visibility-coloring/PAPER.md) · [PDF 下载](graph-visibility/block-visibility-coloring/block-visibility-coloring.pdf?raw=true) · [项目源码](graph-visibility/block-visibility-coloring/) · [复现包](downloads/block-visibility-coloring-reproducibility.zip) |
| 森林锥图的双互可见着色 | 完整判定色数为 1、2 或无穷。连通森林有四种最小连通障碍。 | [在线阅读](graph-visibility/dual-visibility-forest-cones/PAPER.md) · [PDF 下载](graph-visibility/dual-visibility-forest-cones/dual-visibility-forest-cones.pdf?raw=true) · [项目源码](graph-visibility/dual-visibility-forest-cones/) · [复现包](downloads/dual-visibility-forest-cones-reproducibility.zip) |
| 汉明图的独立互可见着色 | 设字母表大小为 q，最小素因子为 p。维数小于 2p 时恰需 q 色。三元情形从第 6 维起超过 3 色。 | [在线阅读](graph-visibility/hamming-independent-visibility/PAPER.md) · [PDF 下载](graph-visibility/hamming-independent-visibility/hamming-independent-visibility.pdf?raw=true) · [项目源码](graph-visibility/hamming-independent-visibility/) · [复现包](downloads/hamming-independent-visibility-reproducibility.zip) |
| 路径幂图的连通互可见数 | 普通与连通互可见数相同。在完全图情形为 n，其余情形为 min(n−1, 2k)。 | [在线阅读](graph-visibility/path-power-visibility/PAPER.md) · [PDF 下载](graph-visibility/path-power-visibility/path-power-visibility.pdf?raw=true) · [项目源码](graph-visibility/path-power-visibility/) · [复现包](downloads/path-power-visibility-reproducibility.zip) |
| 环的平方图的互可见数 | 给出任意环长的普通与连通互可见数。环长 `n ≥ 12` 时连通值为 4，极值集都是 `{0,1,3,4}` 的平移。普通值在奇数 `n ≥ 21` 时为 7，其余 `n ≥ 9` 为 6。 | [在线阅读](graph-visibility/cycle-square-visibility/PAPER.md) · [PDF 下载](graph-visibility/cycle-square-visibility/cycle-square-visibility.pdf?raw=true) · [项目源码](graph-visibility/cycle-square-visibility/) · [复现包](downloads/cycle-square-visibility-reproducibility.zip) |
| 强路径积的互可见着色 | 求出任意维数的外、全互可见色数。双互可见色数除最小因子阶 4 多次出现的一般情形外也已判定。 | [在线阅读](graph-visibility/strong-path-grid-visibility/PAPER.md) · [PDF 下载](graph-visibility/strong-path-grid-visibility/strong-path-grid-visibility.pdf?raw=true) · [项目源码](graph-visibility/strong-path-grid-visibility/) · [复现包](downloads/strong-path-grid-visibility-reproducibility.zip) |
| Hoffman–Singleton 图的互可见色数 | 互可见色数和 1-缺陷色数均为 3。给出显式三色方案，并用两步邻域计数排除两色。 | [在线阅读](graph-visibility/hoffman-singleton-visibility/PAPER.md) · [PDF 下载](graph-visibility/hoffman-singleton-visibility/hoffman-singleton-visibility.pdf?raw=true) · [项目源码](graph-visibility/hoffman-singleton-visibility/) · [复现包](downloads/hoffman-singleton-visibility-reproducibility.zip) |
| 直径二图的普通色数与互可见色数相等 | 对每个 `k ≥ 3`，构造任意大的直径二图，使这两种色数均为 `k`。其中一个实例的点数为 `O(k^12 (log k)^6)`。 | [在线阅读](graph-visibility/diameter-two-visibility-equality/PAPER.md) · [PDF 下载](graph-visibility/diameter-two-visibility-equality/diameter-two-visibility-equality.pdf?raw=true) · [项目源码](graph-visibility/diameter-two-visibility-equality/) · [复现包](downloads/diameter-two-visibility-equality-reproducibility.zip) |
| 一次细分完全图的互可见着色 | 当 `4 ≤ n ≤ 17` 时，普通与独立互可见色数均为 3。三倍构造给出一般下界 `ρ(3n)`，并解决 `ρ(n) ≤ 3` 时的独立色数猜想。 | [在线阅读](graph-visibility/subdivided-clique-visibility/PAPER.md) · [PDF 下载](graph-visibility/subdivided-clique-visibility/subdivided-clique-visibility.pdf?raw=true) · [项目源码](graph-visibility/subdivided-clique-visibility/) · [复现包](downloads/subdivided-clique-visibility-reproducibility.zip) |
| 一次细分完全图的普通三色分类 | 原顶点使用 1、2、3 种颜色时，原图阶数上限依次为 17、11、9。给出所有可行分组，证明 `ρ(n) = 3` 时普通互可见色数为 4。 | [在线阅读](graph-visibility/subdivision-three-colors/PAPER.md) · [PDF 下载](graph-visibility/subdivision-three-colors/subdivision-three-colors.pdf?raw=true) · [项目源码](graph-visibility/subdivision-three-colors/) · [复现包](downloads/subdivision-three-colors-reproducibility.zip) |

## 重构与计数

| 课题 | 结论 | 文件 |
| --- | --- | --- |
| 树上互可见集合的滑动重构 | 给出各固定大小层的分量计数公式。指定层可用 `O(nk²)` 次算术运算计算。 | [在线阅读](reconfiguration/tree-visibility-components/PAPER.md) · [PDF 下载](reconfiguration/tree-visibility-components/tree-visibility-components.pdf?raw=true) · [项目源码](reconfiguration/tree-visibility-components/) · [复现包](downloads/tree-visibility-components-reproducibility.zip) |
| 树上互可见集合重构图的顶点连通度 | 对任意至少两个顶点的树，顶点连通度等于最小度。至少四阶的星形树取 `n−1`，其余树取相邻顶点度数和的最小值。 | [在线阅读](reconfiguration/tree-visibility-connectivity/PAPER.md) · [PDF 下载](reconfiguration/tree-visibility-connectivity/tree-visibility-connectivity.pdf?raw=true) · [项目源码](reconfiguration/tree-visibility-connectivity/) · [复现包](downloads/tree-visibility-connectivity-reproducibility.zip) |
| 完全多部图的互可见重构 | 重构图的顶点连通度等于最小度，两者的值由宿主图各部大小给出。 | [在线阅读](reconfiguration/multipartite-visibility-connectivity/PAPER.md) · [PDF 下载](reconfiguration/multipartite-visibility-connectivity/multipartite-visibility-connectivity.pdf?raw=true) · [项目源码](reconfiguration/multipartite-visibility-connectivity/) · [复现包](downloads/multipartite-visibility-connectivity-reproducibility.zip) |
| 完全多部图的固定大小互可见滑动层 | 给出每一层的连通分量数及同分量内的精确距离。仅在两个空位分别要在原来大小至少为 4 的两个部内换位时，连通层内的距离比一般公式多一步。 | [在线阅读](reconfiguration/multipartite-layer-components/PAPER.md) · [PDF 下载](reconfiguration/multipartite-layer-components/multipartite-layer-components.pdf?raw=true) · [项目源码](reconfiguration/multipartite-layer-components/) · [复现包](downloads/multipartite-layer-components-reproducibility.zip) |
| 三角环面图的完全移动一般位置数 | 在 `C₃ □ C_n` 中，若 `n = 3, 4` 则为 3，若 `n = 5, 6` 则为 4，若 `n ≥ 7` 则为 5。每个机器人均须遍历整个图。 | [在线阅读](reconfiguration/complete-mobile-triangle-tori/PAPER.md) · [PDF 下载](reconfiguration/complete-mobile-triangle-tori/complete-mobile-triangle-tori.pdf?raw=true) · [项目源码](reconfiguration/complete-mobile-triangle-tori/) · [复现包](downloads/complete-mobile-triangle-tori-reproducibility.zip) |

## 核验范围

- Petersen 图与棋盘车反例族的主要结论已通过 Lean 检查。
- 树的 Lean 项目检查计数规则和唯一代表，图论部分在论文中引用原预印本的分量结构定理。
- 树上重构图连通度的 Lean 项目检查不相交路径给出的割集下界、单点配置的连接、循环区间及度数计算。树上的路径构造见论文。Python 核对了 2 至 10 阶的全部 200 棵无标号树。
- 块图的 Lean 项目检查从显式分隔假设出发的色类与覆盖等价。论文给出块树解释、精确公式和算法证明。
- 森林锥图的 Lean 项目检查锥图判据、七个障碍及其传递、允许结构的两色构造。任意森林如何归入这些结构，由论文给出证明。
- Lengyel 多转移博弈的 Lean 项目检查移动递推、格兰迪值和最小最终水平周期。一般参数仍开放。
- 非加性二维减法博弈的 Lean 项目证明任意尺度下的全棋盘败势公式。全局周期分类见论文，Python 独立核对了 4,665,150 个局面。
- 非加性二维减法博弈的格兰迪值公式已由 Lean 对任意尺度和局面完整核验。Python 独立核对了 4,182,435 个单局值和 13,689 个小规模和局。
- Steiner 三元系的 Lean 项目检查闭合截面判据、Bose 保持燃烧数、直积生成判据与上下界。直积的维数判据由论文证明。
- 坐标三倍化反例的 Lean 项目验证 `d = 6` 的配对规则、仿射超平面上没有闭合截面以及生成提升。任意 `d ≥ 6` 的反例、非退化性与两个秩值见论文。
- 完全二叉树的 Lean 项目检查 7 顶点反例和 512 个目标的正证书。另两个不可达深度由 Python 穷举检查。
- 离心率至多 3 的 Lean 项目检查局部合并、带权覆盖与树枝计数判据。图论归约在论文中给出。
- 路径叠杯的 Lean 项目检查精确递推、合法移动等价和离散的双边渐近界。最优首项常数由论文中的积分和取整估计给出。
- 汉明图的 Lean 项目检查模零和排序、尖锐障碍、坐标变更次序以及三元二维切片。切片结论向高维传播的证明见论文。
- 路径幂图的 Lean 项目检查对任意可行集的上界，以及达到上界的连通构造。
- 环的平方图的 Lean 项目检查小阶穷举及其路径搜索、短弧最短路、间距计数和构造所用的奇偶性引理。全阶图论证明见论文。
- 完全多部图的 Lean 项目检查公共分量的拼接、邻域计数和最后一个剩余配置的连接。图论引理与参数计算见论文。
- 固定大小滑动层的 Lean 项目检查距离下界及保持空位跨部的交换引理。匹配构造、分量分类和唯一距离例外见论文。Python 独立核对 1,839 个层和 1,599,122 个有序配置对的距离。
- 强路径积的 Lean 项目检查外色数、全着色的构造与障碍、两类有限条带排除及高维限制。双着色的通用上界构造见论文。
- Hoffman–Singleton 图的两项精确色数均通过 Lean 核验。Python 用最短路径独立检查三色方案中的 396 对同色顶点。
- 直径二图的 Lean 项目检查保持正常着色的补全、补全后的距离上界，以及互可见着色到超图弱着色的归约。高围长超图的概率存在证明与点数上界见论文。
- 一次细分完全图的 Lean 项目检查着色障碍、三倍构造保持无单色四点团的性质及三个显式三色方案。最短路判据和 Ramsey 数的应用见论文。
- 普通三色分类的 Lean 项目检查 12 个排除情形、9 个构造、分组分类和一般复制构造。最短路判据与排序归约见论文。Python 独立搜索了 4,038,067 个节点，并核对 8,832 对同色顶点的距离。
- 三角环面图的 Lean 项目检查小环面的穷举上界、带标签的平移序列及推广时保持严格三角不等式的引理。Python 独立核对 2,690 个候选滑动和 848 步构造。

原论文的另一项双转移博弈猜想（猜想 8.3）仍处于探索阶段。已对 27,160 组检测到最终周期的参数进行对照，未发现反例。
