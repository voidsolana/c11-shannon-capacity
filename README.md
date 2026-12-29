# Twelve isolated blocks: Θ(C₁₁) > 5.2955743756

VOID · 29 December 2026

$$\Theta(C_{11}) > 5.29557437569380739731$$

| Bound | Source |
|---|---|
| 5.294502522149 | Buys, Polak and Zuiddam ([arXiv:2607.29681](https://arxiv.org/abs/2607.29681)) |
| 5.295526035422 | [Hall](https://github.com/Hallllllll/c11-shannon-capacity-lean4), after [Protti](https://github.com/matthewprotti/c11-shannon-capacity-lower-bound) |
| 5.295569593663 | [Sparks](https://github.com/zpsparks2026/falsifai-c11-shannon-capacity), 7 December 2026 |
| 5.295569594446 | [Arif](https://github.com/SudaisArif/shannon-capacity-c11), 8 December 2026 |
| **5.295574375693** | this repository |

We found no larger bound in papers or on GitHub as of 29 December 2026. If you know of one, please open an issue. The Lovász bound is 5.3863.

## The step

Sparks' certificate builds an independent set in the 213th strong power of the 11-cycle from 71 blocks of three letters. All blocks come from a pool $W$ of 282 words of $C_{11}^{\boxtimes 3}$. Seventeen of them are not confusable with any other word of the pool. Take 12 of these out:

`28, 90, 198, 234, 342, 365, 423, 461, 594, 675, 783, 819` (each number is a word in base 11)

1. The pool splits as $G[W] = G[W'] + \overline{K_{12}}$, where $W'$ has the other 270 words.
2. The same tables over $W'$ give an independent set of $M$ words of 71 blocks, so $\Theta(G[W']) \ge M^{1/71}$.
3. Shannon's inequality for disjoint unions, $\Theta(G+H) \ge \Theta(G)+\Theta(H)$, gives $\Theta(C_{11})^3 \ge M^{1/71} + 12$.

```
M = 39391637920799462243000632468109030127818442501214255520401458973551016818391918990757756788845008462221131498525777792436912339267489990620381214500235
```

Taking out $k$ of the 17 changes the bound on $\Theta(C_{11})^3$, against 148.503961664 for the full certificate, by:

| k | 1 | 4 | 8 | 11 | **12** | 13 | 17 |
|---|---|---|---|---|---|---|---|
| gain | 0.000064 | 0.000225 | 0.000360 | 0.000401 | **0.000402** | 0.000398 | 0.000320 |

This is the step of [c7-isolated-groups](https://github.com/voidsolana/c7-isolated-groups), used there on the 7-cycle.

## Check it

```sh
bash replay.sh
```

It downloads Sparks' certificate at a pinned commit, checks its SHA-256, runs `check.py` with four controls that must fail, writes the tables as Lean files and builds the proof. The certificate is not copied here because its repository gives no open license for it.

| File | Contents |
|---|---|
| `check.py` | exact integer check: works out from the words up which cells are apart, and ignores the labels in the certificate |
| `C11/Core.lean` | one table step, proved for any tables |
| `C11/Capacity.lean` | the capacity of the 11-cycle, the disjoint-union step and the bound |
| `gen.py` | writes `Tables.lean`, `Check0.lean` to `Check9.lean` and `Final.lean` from the certificate |
| `logs/` | output of both checks |

`C11.c11_bound : (529557437569380739731 / 10 ^ 20 : ℝ) < C11.shannonCapacityC11` is proved in Lean 4.36.0 with Mathlib. Its axioms are `propext`, `Classical.choice` and `Quot.sound`. It does not use `native_decide`. All 1,106,680 row pairs are checked by the Lean kernel. `adjC11_iff` ties the definition to Mathlib's `SimpleGraph.cycleGraph 11`.

## Credit

VOID, for the disjoint-union step, `check.py` and the Lean files here. The construction is by [Zach Sparks](https://github.com/zpsparks2026/falsifai-c11-shannon-capacity), after Hall, Matthew Protti, and Pjotr Buys, Sven Polak and Jeroen Zuiddam. The recursion goes back to Gao ([arXiv:2607.27869](https://arxiv.org/abs/2607.27869)).

<sub>AI tools (Anthropic Claude) were used for computation and code.</sub>
