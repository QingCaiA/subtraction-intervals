# 减法博弈中，胜负记录能确定多少信息？

[完整公式与证明导读](PROOF.md) · [选题和优先权核查](PRIORITY.md) · [Lean 检查记录](verification.txt)

一堆石子有 $n$ 颗。每次从允许的正整数中选一个，取走相应数量，不能超取，不能行动者输。局面的 Sprague–Grundy 值（简称 SG 值）是后继局面没有出现的最小非负整数。值为零表示轮到行动的一方必败。

本轮证明了一个**逐段成立**的结论。给定下述区间规则，任意另一套正整数走法，哪怕有无穷多种，如果两者在堆大小 $0$ 到 $N-1$ 的胜负记录相同，那么在这 $N$ 个位置上，两者的 SG 值也逐项相同。定理对每个 $N$ 成立，见 [`prefix_rigidity`](Prefixes.lean)。

## 适用范围

取整数 $2a<b<c<3a$，记 $x=b-2a$，$y=c-b$，$z=3a-c$。考虑允许取 $a$ 颗，或者取 $b$ 到 $c$ 之间任意整数颗的游戏 $B$。

* 只保留 $a,b,c$，再加入 $2a+b$，得到的四步游戏在所有堆大小上都与 $B$ 有相同的 SG 值。
* 如果只保留 $a,b,c$，等价的充要条件是 $y\le x$。当 $y>x$ 时，第一次差异恰在 $2a+b+x$，三步游戏的值为 0，区间游戏的值为 4。此时往三步游戏里单独添加任一严格介于 $b,c$ 的步长，都会改变胜负序列。

### 周期与前周期

下表适用于 $B$、上述四步游戏以及任何生成相同胜负序列的规则。**对原始三步游戏只在 $y\le x$ 时适用。**

| 参数 | 胜负序列和 SG 序列共同的最小最终周期 |
|---|---|
| $y<z$ | $a+b$ |
| $y=z$ | $2a-y$，也就是 $a+b$ 与 $b+c$ 的最大公约数 |
| $y>z$ | $b+c$ |

胜负序列最早从 $q_0=b+\min(y,z)$ 开始重复。SG 序列在 $y\le x$ 时最早从 $q_0+a$ 开始重复，其他情形从 $2a+c-\max(0,y-x-z)$ 开始。两个起点都严格为正。

[`ward_region`](Results.lean) 把三步情形与 [Ward 在 2016 年公开的猜想 1 第二种情形](https://arxiv.org/pdf/1606.04029#page=2) 对接。最小周期至少整除一个两两和，而且等于所有被它整除的两两和的最大公约数。这里没有要求三个步长互素。一般猜想仍未全部解决。

## 哪些规则能产生相同的序列？

[Classification.lean](Classification.lean) 给出完整充要条件。所有走法都必须来自[明确列出的允许集合](PROOF.md#which-move-sets-work)，其中必须包括 $a,b,c$。此外，必须包含 $2a+b$，或在 $b$ 与 $c$ 严格之间每段连续 $x$ 个整数中至少选取一个步长。符合条件的规则既有相同的胜负记录，也有相同的全部 SG 值。

在所有允许步长最多为 $c$ 的竞争规则中，从堆大小 0 开始，要凭胜负记录确定整条 SG 序列，所需的**最少观测数**为

* 当 $y\le x$ 时，恰为 $a+c$ 个。
* 当 $y>x$ 时，恰为 $2a+c$ 个。

[Sharp.lean](Sharp.lean) 给出两种少看一个就会误判的构造。[Recognition.lean](Recognition.lean) 给出任意上界 $D\ge c$ 的判据，并证明在无界多组 $D$ 上恰好需要 $D+a$ 个观测。识别对象是 SG 序列，允许走法集合本身可以有多个。

## 证据边界

[REUF 团队的原表](https://github.com/ZacharyHenderson111/AIM2024/blob/a3ceccde3070b722f9613a370bfcc292c55fc841/CollectiveNotes/oldVerifiedCases/verifiedcases11Dec2021.tex#L366-L384) 已列出本轮三步区域的 SG 序列及周期分界。本轮给出包括最小性在内的 Lean 证明。与 Maki 猜想相关的两步无限反例也[已有公开先例](https://github.com/Matthew-Eucaristo/subtraction-game-minimum-set-disproof/blob/bdb68b5bc872181e26946c2a91c9363dbad0d199/proof.tex#L66-L108)，本轮给出正前周期三步族的推广。四步压缩、完整逆向分类、逐段确定性和最优观测长度均未在所查资料中找到覆盖相同范围的定理。全球首创、首个证明和首次形式化均未确认。

## 复核

安装 Lean 4.36.0 官方工具链并让 `lean` 和 `leanchecker` 可执行，使用 Python 3.9 或以上版本在仓库根目录运行 `python verify.py`。不需要 Mathlib。脚本在新目录内重建 13 个模块，审计 51 条公开定理及 2 个核心定义，再从空内核环境重放 `Results` 及其全部依赖。公理清单仅出现 `propext`、`Classical.choice`、`Quot.sound`。本研究由 AI 生成，尚未经过独立同行评审。
