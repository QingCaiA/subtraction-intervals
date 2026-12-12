# Positive preperiods and outcome rigidity in subtraction games

[中文说明](CHINESE.md) · [Formulas and proof guide](PROOF.md) · [Literature and priority](PRIORITY.md) · [Kernel transcript](verification.txt)

**How much can a win/loss record tell us about nim-values?** For the games below, every prefix of outcomes determines the full Sprague–Grundy (SG) values on that same prefix. With a bound on the moves, a sharp finite observation test even determines all future values. The same analysis gives a positive-preperiod region of [Ward's 2016 Conjecture 1, Case II](https://arxiv.org/pdf/1606.04029#page=2).

This repository contains AI-generated mathematical research and Lean proofs. The results concern one family. The [REUF team](PRIORITY.md#direct-match-in-the-reuf-material) previously tabulated the three-move formulas. We prove them in this region and investigate the broader inverse problem. The general three-move case lies outside this result. No claim of worldwide priority or external peer review is made.

## The game and the answer

From a heap of $n$ tokens, remove any allowed positive amount at most $n$. The player unable to move loses. The SG value is the least nonnegative integer missing from the options' values. Its zeros are the losing positions. We count from heap zero, and $[b,c]$ denotes all integers from $b$ through $c$.

Take **any integers** $2a<b<c<3a$. Set $x=b-2a$, $y=c-b$, $z=3a-c$. Write $B=\{a\}\cup[b,c]$.

* **[Four moves suffice everywhere.](Classification.lean#L117)** The game $\{a,b,c,2a+b\}$ has exactly the same SG sequence as $B$.
* **[Three moves](Classification.lean#L137) suffice exactly when $y\le x$.** Then the bare triple $\{a,b,c\}$ has the same sequence as $B$. If $y>x$, its first discrepancy from $B$ is at heap $2a+b+x$, with respective values 0 and 4. Adding any one strictly interior move to this triple changes even the win/loss sequence.
* **Least eventual period.** For $B$ and every ruleset realizing its outcomes, both the SG and outcome sequences have the period in this table.

| Condition | Least positive period $p$ |
|---|---|
| $y<z$ | $a+b$ |
| $y=z$ | $2a-y=\gcd(a+b,b+c)$ |
| $y>z$ | $b+c$ |

The earliest outcome onset is $q_0=b+\min(y,z)$. The earliest SG onset is $q_G=q_0+a$ for $y\le x$ and $q_G=2a+c-\max(0,y-x-z)$ otherwise. For either sequence a positive shift works from heap $s$ exactly when it is a multiple of $p$ and $s$ is at least the corresponding onset.

For the **bare triple** the period claims apply only when $c-b\le b-2a$. On this region the period divides at least one pair sum and equals the gcd of **all** pair sums divisible by it. The [single declaration for this specialization](Results.lean#L52) is `Band.Params.ward_region`. No coprimality hypothesis is needed.

## The inverse problem

An arbitrary positive move set, even an infinite one, realizes the outcomes of $B$ exactly when it realizes the complete SG sequence. [The characterization](PROOF.md#which-move-sets-work) consists of an explicit list of permitted moves, the three required endpoints, and one further condition. Either include the long move $2a+b$ or hit every length-$x$ window strictly inside $(b,c)$. The family has a least member under inclusion exactly for $y\le x$.

For a competing move set with all moves at most $c$, the minimum number of consecutive outcomes needed, starting at zero, to certify the complete sequence of $B$ is

$$
N_{\min}=\begin{cases}a+c& y\le x,\\2a+c&y>x.\end{cases}
$$

[Recognition.lean](Recognition.lean) gives an exact test for each larger bound $D$, including an unbounded family where exactly $D+a$ observations are needed. [Prefixes.lean](Prefixes.lean) proves the stronger same-prefix assertion without any move bound.

## Reproduce

Install the [official Lean 4.36.0 distribution](https://github.com/leanprover/lean4/releases/tag/v4.36.0) with `lean` and `leanchecker` on PATH, and Python 3.9 or newer. From this directory run

```sh
python verify.py
```

The proof imports only the Lean distribution's `Std` and the local files. The script copies sources into a fresh directory, compiles 13 modules, checks all 51 public theorem declarations plus `sg` and `mex` with `#print axioms`, then runs `leanchecker --fresh --verbose Results`. The replay starts in an empty kernel environment with the transitive imports of [Results.lean](Results.lean). [Audit.lean](Audit.lean) contains only the import and diagnostic commands. [The recorded run](verification.txt) includes source hashes, toolchain commit, commands, exit codes and per-declaration dependencies. The permitted standard axioms are `propext`, `Classical.choice` and `Quot.sound`.

The [REUF team's table](https://github.com/ZacharyHenderson111/AIM2024/blob/a3ceccde3070b722f9613a370bfcc292c55fc841/CollectiveNotes/oldVerifiedCases/verifiedcases11Dec2021.tex#L366-L384) already records the three-move formulas. See [the comparison](PRIORITY.md) for that correspondence and the earlier Maki counterexamples. Kernel verification covers the mathematics under the definitions in [Game.lean](Game.lean).
