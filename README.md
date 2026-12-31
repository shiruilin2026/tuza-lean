# A 49/20 Bound for Tuza's Conjecture

Lean 4 formalization of [Ruilin Shi's manuscript](paper/Tuza.pdf). In a finite simple graph, let $\nu$ be the maximum size of a packing of edge-disjoint triangles and $\tau$ the fewest edges meeting every triangle. Theorem 1.1 gives $\tau\le(49/20)\nu$. When $\nu$ is positive, the [revised abstract](paper/Tuza.tex#L46) gives the sharper bound

$$
20\tau \le 49\nu-\max\left\lbrace \kappa, c\sqrt{\nu}, \frac{c_1\nu}{4\Delta}\right\rbrace.
$$

Here $\Delta$ is the maximum degree and $\kappa$ counts components in the graph on triangles joined when they share an edge. The constants below are positive and independent of the graph. Section 23 also retains the deficit $d=\nu-p$, where $p$ is the minimum number of groups among feasible families of maximum score. The conjectured factor two remains open here.

## Where to start

| Question | Declaration |
|---|---|
| What is proved using only standard graph and set notation? | [triangle_packing_covering](Tuza/GraphTheorem.lean#L13) provides a packing and a cover. [graph_bound_with_saving](Tuza/AbstractBound.lean#L25) spells out their optimality and the uniform square-root saving. Both allow any finite vertex type. |
| Where is the result in the abstract? | [combined_abstract_bound](Tuza/CombinedAbstract.lean#L14) combines all three savings for the same graph, with both constants chosen before the graph. |
| Where is Theorem 1.1? | [theorem1_1](Tuza/Manuscript.lean#L64) gives the real inequality. [tuza49](Tuza/Manuscript.lean#L135) is its integer form. |
| Where is the payment rule constructed? | [Registry.build](Tuza/Direct22Final.lean#L59) handles every normalized family of positive packing number. [Rows](Tuza/DirectComparison.lean#L20) records both bounds and the overlap target. |
| How do the savings fit together? | [all_graphs](Tuza/Manuscript.lean#L101) gives the constants and the component, square-root, support and maximum-degree conclusions. [normalized](Tuza/Manuscript.lean#L25) applies to any normalized optimum. |

The [proof map](STATUS.md) locates all 38 numbered statements and explains the arguments between them. The [verification record](VerificationReport.pdf) includes a review sheet keyed to the revised source lines.

## From the two covers to the inequality

1. A [triangle](Tuza/Graph.lean#L10) is a set of three unordered edges. [IsPacking](Tuza/Basic.lean#L13) requires pairwise disjointness of these sets. [IsCover](Tuza/Basic.lean#L16) requires a hit on every triangle. [coveringNumber_le_iff](Tuza/Graph.lean#L66) shows that a cover of the required size can be chosen inside the graph's edge set.
2. [The family](Tuza/Books.lean#L42) maximizes the score $3p+a$ with $a$ books and $p$ groups, then minimizes $p$. [Lemma 2.1](Tuza/ScoreExternal.lean#L184) holds even without the tie-break. The comparison uses [normalized blocks](Tuza/Normalize.lean).
3. [The common construction](Tuza/Direct22Final.lean#L48) fixes instructions at each contact before exposing vertex bits. Its [cost bound](Tuza/Direct20Registry.lean#L97) and [coverage argument](Tuza/Direct15Registry.lean#L129) apply to the same choices. [The two rows](Tuza/DirectComparison.lean#L36) use net deterministic saving $b$ and expected cut saving $F$. With $s$ singles, $J_0$ initial releases and $v$ regular sites they satisfy $44b+116F+14J_0\ge 30s+v/4$.
4. [Combining the rows](Tuza/DirectComparison.lean#L69) gives $160\tau+128d+z\le392\nu$ with $z\ge0$. The zero case uses empty covers. [Local bills](Tuza/Manuscript.lean#L49) on heads are sums of at most $30\nu$ integer terms, each reading at most 21 bits. At both constant strings the upper count is at least $3\nu$.
5. The [sign estimate](Tuza/Signs.lean#L293) and [random sign replacement](Tuza/DirectGradient.lean#L56) give the two savings. The constants are $c=9/(3^{21}2^{11})$ and $c_1=9/(32\cdot30\cdot21\cdot2^{21}\cdot3^{63})$. The [support radius](Tuza/Support.lean#L26) is the minimum number of vertices meeting at least $\nu/4$ distinct support edges.

## Reproduce the checks

The project pins Lean and Mathlib v4.35.0 in [lean-toolchain](lean-toolchain) and [lake-manifest.json](lake-manifest.json). From the project directory, run

```sh
lake exe cache get
lake build Tuza
lake env lean Verify.lean
```

The first command fetches the Mathlib cache and may be skipped when the dependencies are available. A full build can take some time. To limit concurrency on a machine with modest memory, use `LEAN_NUM_THREADS=4 lake build Tuza`.

[Verify.lean](Verify.lean) inspects every project declaration in the imported modules, including generated and private declarations. It rejects a project axiom or a dependency beyond `propext`, `Classical.choice` and `Quot.sound`. It also follows references in the endpoint proof terms to check that they use the common construction, §12 matrix duality and §23 random replacement, and that the earlier conditional reductions are absent. The [saved output](verification.txt) prints the formal statements. The declaration count includes generated theorems and has no direct relation to the number of manuscript results.

For an additional kernel replay of the project and its imports, use `LEAN_NUM_THREADS=1 lake env leanchecker --fresh Tuza` after building. The archive contains sources and a [checksum manifest](SHA256SUMS). To verify the archive contents after unpacking, run `shasum -a 256 -c SHA256SUMS`.

## Scope and provenance

This repository includes the proof modules, the [revised manuscript](paper/Tuza.tex), the [proof map](STATUS.md) and the [verification report](VerificationReport.pdf). The initial commit preserves the earlier manuscript and its Lean project. The revision adds a direct Lean statement of the combined bound in the abstract.

Codex wrote and checked the Lean sources at the author's request. The manuscript's “How AI Used” paragraph describes the development and review. The machine checks apply to the displayed Lean statements. Independent review of their correspondence with the paper is pending.
