# Formulas, proof guide and statement map

All declaration names below have prefix `Band.Params.` unless specified. The index starts at 0. A period pair $(s,p)$ means $p>0$ and equality at $n$ and $n+p$ for every $n\ge s$. The competing move sets are predicates on natural numbers with a proof that all members are positive.

## Definitions and the full word

[Game.lean](Game.lean) defines `Band.sg` recursively using only legal subtractions. The proof of `sgAux` supplies a missing value at every heap by bounding each earlier value by its index. The unreachable fallback in `Band.mex` carries no mathematical assumption. `Band.sg_iff` proves equivalence to two local conditions. Every move separates unequal labels, and every value below the current label occurs on an option. The corresponding zero-only criterion on a finite prefix is `Band.zero_prefix_iff` in [Sharp.lean](Sharp.lean).

[Basic.lean](Basic.lean) uses $x,y,z>0$, $a=x+y+z$, $b=2a+x$, $c=b+y$. The constructor `ofABC` in [Results.lean](Results.lean) takes the inequalities $2a<b<c<3a$ directly. Define

$$
T=a+c,\quad L=2a+b,\quad Q=2a+c,\qquad
R=\begin{cases}a+b & y\le z,\\ b+c & y>z.\end{cases}
$$

Here $R$ is `span`. It can exceed the least period. The following is a transcription of `head`, `cycle` and `g`. Each row starts at its left endpoint. For the cycle, use only indices $0\le i<R$.

| Prefix start $n<T$ | Label | Cycle start $i$ | Label |
|---:|:---:|---:|:---:|
| $0$ | 0 | $0$ | 0 |
| $a$ | 1 | $a-y$ | 2 if $i<a-y+x+z$, otherwise 4 |
| $2a$ | 0 | $a$ | 1 |
| $b$ | 2 | $2a-y$ | 0 |
| $3a$ | 1 | $b$ | 2 |
| $a+b$ | 3 | $b+z$ | 1 |
| | | $a+b$ | 0 |
| | | $2a+b-y$ | 2 |
| | | $2a+b$ | 1 |
| | | $3a+b-y$ | 3 |

For $n<T$ read the prefix. From $T$ onward read the cycle at $i=(n-T)\bmod R$, **overriding the value by 4 on $L+x\le n<Q$**. The override acts only at the indicated absolute heaps. This function $g$ is the SG sequence of $B=\{a\}\cup[b,c]$ by `band_sg` in [Classification.lean](Classification.lean).

## Which move sets work?

Define $E$ as follows. Include every integer in $[b,c]$ and all $a+kR$ for $k\ge0$. In addition, for every integer $k\ge0$ include

| Case | Additional moves |
|---|---|
| $y\le z$ | $c+kR$ |
| $y>z$ | $L+kR$ and every integer in $[b+z+kR,c+kR]$ |

For **any** positive move set $S$, the following conditions are equivalent.

1. Its losing positions coincide with those of $B$.
2. Its entire SG sequence equals $g$.
3. $\{a,b,c\}\subseteq S\subseteq E$ and either $L\in S$ or, for every integer $x\le j<y$, some $d\in S$ satisfies $b+j-x<d\le b+j$.

This is `outcome_iff`, `sg_classification` and `rigidity`. Conditions on the windows are vacuous when $y\le x$. The no-collision test from [Expansion.lean](Expansion.lean) is particularly short for this family. For each $d\ge0$,

$$
d\in E\iff(\forall i<a,\ g(i+d)\ne0)
\iff(\forall n\ge0,\ g(n+d)\ne g(n)).
$$

See `allowed_iff_first` and `allowed_iff`. The proof intersects shifted zero runs with the initial zero run to exclude illegal distances. It checks the permitted distances against prefix matches, tail matches and pairs straddling the boundary. Periodic reduction uses $R$, including on the diagonal $y=z$.

To see why the lower requirements occur, restrict first to the distances below $Q$. By `allowed_small` these can only be $a$, the interval $[b,c]$, and $L$. The need for a move to a zero at heaps $a,b,T-1$ forces $a,b,c$ respectively. At $L+j$ for $x\le j<y$ a zero option must use $L$ or land in $[2a,b)$ through the indicated window. This is `force_core`. For sufficiency, [Coverage.lean](Coverage.lean) verifies the lower-value requirements for the prefix, the first cycle and arbitrary later cycles. The only extra choice needed beyond the endpoints is a zero option at a label 4. `fourOption` handles both the first and recurring instances. `core_covers` combines the cases, and `realizes` applies the mex characterization.

The four-move compression and the exact boundary for deleting its long move are `four_sg` and `triple_iff`. When $x<y$, `triple_break` gives the first change at $L+x$ and `no_interior` exhibits two losing heaps separated by each strictly interior distance. `interior_dichotomy` translates this into the outcome-preservation test for adjoining one such move.

## Exact periods

[Period.lean](Period.lean) proves `period_pos`, `outcome_period_iff` and `grundy_period_iff`. The diagonal block folds in half. In the resulting primitive candidate the longest zero run has a unique starting residue. Translate a sufficiently late occurrence by any eventual period to force divisibility. The local mismatch one position before each proposed onset excludes an earlier onset even for larger multiples. [Results.lean](Results.lean) transports these two equivalences to the actual games in `all_periods`.

The specialization `ward_region` assumes $y\le x$. It bundles the SG formula, all period pairs and Ward's gcd statement. [Ward.lean](Ward.lean) proves exactly which sums are selected. The sum $a+c$ is never selected. The sum $a+b$ is selected for $y\le z$ and $b+c$ for $z\le y$, each with the converse. At equality these sums are $2p$ and $3p$. See `selected_sums`, `transition`, `ward_case_II`, `preperiod_bounds` and `flammenkamp_six`. In particular $0<q_0\le c<q_G<2c<bc$. All of the arithmetic statements about $p,q_0,q_G$ apply to the interval game. Their application to the bare triple uses `triple_sg`.

## From finite outcomes to complete information

In [Prefixes.lean](Prefixes.lean), `prefix_rigidity` states that for every $N$ and every positive $S$, outcome agreement with $g$ for all $n<N$ is equivalent to SG agreement on the same range. The idea is temporal. When a distance $d$ has been observed against all $a$ initial zeros, it is already known to be allowed. Before that time every observed comparison for $d$ is itself against a zero. This handles exclusion. For coverage of positive labels, `positive_options` needs only $a,b,c$ at times when the outcomes have already forced them. Zero options come directly from the observed outcomes.

Let $D\ge c$ bound the competing moves, and put $H=T$ for $y\le x$, $H=Q$ otherwise. [Recognition.lean](Recognition.lean) defines `identifies` by quantifying over every competitor with moves in $[1,D]$. A matching outcome prefix of length $N$ certifies agreement at all heaps of the entire SG sequence exactly under the following two conditions together.

* $H\le N$.
* For each $1\le d\le D$ outside $E$ there exists $0\le i<a$ with $i+d<N$ and $g(i+d)=0$.

This is `identifies_iff`, with the second condition stated contrapositively. If a forbidden distance escapes observation, adjoining it gives a competitor. If a necessary window escapes observation, [Sharp.lean](Sharp.lean) gives witnesses. Deleting $c$ first changes outcomes at $T-1$. For $x<y$, deleting $[c-x,c)$ first changes outcomes at $Q-1$. See `dropLast_sharp` and `dropWindow_sharp`.

Thus $N=\max(H,D+a)$ suffices. For $D=c$ the minimum is $H$. For $D=L+1+kR$ with $k\ge0$ the minimum is $D+a$. These bounds $D$ are unbounded. In the latter family the final initial-zero comparison is necessary. See `sufficient_length`, `exact_at_c`, `exact_at_testBound` and `unbounded_testBounds`. The max formula is an upper bound in general.

## Least realizations and a previously refuted conjecture

Write $W=\{n:g(n)=0\}$ and $M$ for the complement in the board of $W-W$. [Maki.lean](Maki.lean) uses addition witnesses for nonnegative differences. It proves $M=E$ (`maki_max_iff`). For $y\le x$, the triple $A=\{a,b,c\}$ is least among all rulesets with losing set $W$, including infinite competitors (`triple_least`). For $y>x$, a least member would lie inside both $B$ and the four-move realization. It would have to be the triple, which fails. See `least_iff`.

The intersection $(A-M)\cap W$ is exactly $[0,y]$ (`maki_interval`). The positive part of $W$ is not reflexive under the operation of taking positive losing positions (`maki_not_reflexive`). The family $(a,b,c)=(2y+1,5y+2,6y+2)$ realizes each positive $y$ (`maki_examples`). This specializes an already known type of obstruction to a positive-preperiod regime. See [the earlier two-move results](PRIORITY.md).
