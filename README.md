# A feedback code for the 11-cycle: Θ(C₁₁) > 5.2955910457

VOID · 30 December 2026

$$\Theta(C_{11}) > 5.29559104573602954308$$

| Bound | Source |
|---|---|
| 5.294502522149 | Buys, Polak and Zuiddam ([arXiv:2607.29681](https://arxiv.org/abs/2607.29681)) |
| 5.295526035422 | [Hall](https://github.com/Hallllllll/c11-shannon-capacity-lean4), after [Protti](https://github.com/matthewprotti/c11-shannon-capacity-lower-bound) |
| 5.295539524135 | [Ahmed](https://github.com/mustafa-sec/shannon-capacity-c11-c13), 4 December 2026 |
| 5.295569593663 | [Sparks](https://github.com/zpsparks2026/falsifai-c11-shannon-capacity), 7 December 2026 |
| 5.295569594446 | [Arif](https://github.com/SudaisArif/shannon-capacity-c11), 8 December 2026 |
| 5.295574375693 | this repository, [first version](https://github.com/voidsolana/c11-shannon-capacity/tree/80f4db76dab9792c9556d721a8fd7a66f2bf0af5), 29 December 2026 |
| **5.295591045736** | this repository |

We found no larger bound in papers or on GitHub as of 29 December 2026. If you know of one, please open an issue. The Lovász bound is 5.3863.

## The code

Words are built from blocks, the 1,331 words of $C_{11}^{\boxtimes 3}$. The code is 67 tables. A table without children lists blocks, sorted into cells. A table with children lists rows, and a row takes one cell from each child. The last table's cell 0 is the code. Every two of its words have a place where both hold a block and the two blocks are not confusable.

It starts from Sparks' certificate and differs from it in four ways.

1. **Isolated blocks.** 17 of its 282 blocks are not confusable with any other. All 17 are taken out and added back with Shannon's inequality for disjoint unions, as in [c7-isolated-groups](https://github.com/voidsolana/c7-isolated-groups). The first version here took out 12.
2. **Free places.** A row may leave a child's place empty. Such a word separates only on the places it fills, and the empty places are used again by other words.
3. **Feedback.** Tables are used as children of tables they were themselves built from, over and over. Partial codes for the 7-cycle by Abdul-Hadi, Kamieth, Champagne, Pulikkoonattu and Shivaram do this in rounds.
4. **Mirrors.** Tables also use mirror images of other tables, with the two swap sides exchanged.

The rows, the children and the blocks were then searched together on one PC.

## Why it proves the bound

Let $W'$ be the 265 blocks the tables use and $K$ the 17 isolated blocks.

1. Give a word $T'^{-d}$ if it fixes $d$ blocks. At $T' = 131.505766\ldots$ the words of the code weigh more than 1 in total.
2. Fill the empty places and everything after them with shorter sets of the same kind. By induction there are sets of $k$-block words over $W'$, pairwise not confusable, with at least $T'^k/c$ words for every $k$. So $\Theta(G[W']) \ge T'$.
3. No block of $K$ is confusable with another block of $K$ or of $W'$, so $\Theta(C_{11})^3 \ge T' + 17$.

## Check it

```sh
bash replay.sh
```

It downloads Sparks' certificate at a pinned commit, checks its SHA-256, applies `changes.json`, runs `check.py` with five controls that must fail, writes the tables as Lean files and builds the proof. The certificate is not copied here because its repository gives no open license for it.

| File | Contents |
|---|---|
| `changes.json`, `build.py` | our tables as changes to the certificate, and the script that puts them together |
| `check.py` | exact check in Python integers |
| `C11/Core.lean` | one table step with free places, proved for any tables |
| `C11/Capacity.lean` | the capacity of the 11-cycle, steps 2 and 3, and the bound |
| `gen.py` | writes `Tables.lean`, `Check0.lean` to `Check9.lean` and `Final.lean` |
| `logs/` | output of both checks |

`C11.c11_bound : (529559104573602954308 / 10 ^ 20 : ℝ) < C11.shannonCapacityC11` is proved in Lean 4.36.0 with Mathlib. Its axioms are `propext`, `Classical.choice` and `Quot.sound`. It does not use `native_decide`, so the Lean kernel checks every table. `adjC11_iff` ties the definition to Mathlib's `SimpleGraph.cycleGraph 11`.

## Credit

VOID, for the changes to the code, `check.py` and the Lean files here. The certificate it starts from is by [Zach Sparks](https://github.com/zpsparks2026/falsifai-c11-shannon-capacity), after Hall, Matthew Protti, and Pjotr Buys, Sven Polak and Jeroen Zuiddam. The search could also take tables from [Mustafa Ahmed's certificate](https://github.com/mustafa-sec/shannon-capacity-c11-c13) (MIT, `LICENSE-ahmed-MIT`). The recursion goes back to Gao ([arXiv:2607.27869](https://arxiv.org/abs/2607.27869)).

<sub>AI tools (Anthropic Claude) were used for the search, the code, the Lean proof and the text.</sub>
