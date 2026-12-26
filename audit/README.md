# Audit of the classical Newhouse theorem in Lean

26 December 2026

> **Update after the original audit.** The comparison discussed below is now proved in [WhitneyTopology.lean](../WhitneyTopology.lean). See the [new verification record](../verification/README.md). The original ZIP fingerprint, counts and limitations below describe [the initial publication](https://github.com/marchonmarchon/newhouse-sinks-lean/tree/e942740fdc079ba5cc4e262f448cf6b5afd058bc).

**Finding.** The public declaration faithfully states the finite-regularity existence theorem on page 9 of Sheldon Newhouse’s [Diffeomorphisms with infinitely many sinks](https://users.math.msu.edu/users/newhous7/Papers/PDF/Diffeomorphisms-with-infinitely-many-sinks.pdf), *Topology* 13 (1974), 9–18. I found no missing geometric hypothesis in the final statement. I found no earlier public mechanization of this full result in the searches described below. Priority is unconfirmed.

The same AI system assisted with development and this technical audit. It provides a reproducible check independent of the package’s earlier build logs. It has no independent human referee or second proof checker.

## Artifact and evidence

The archive under review is `Newhouse_Theorem_Lean.zip`, SHA-256 `acbfe33613ef2b72deebf2cf5cf352b80c8a65f1cbbf4c59ac8975350c0c3b01`. The principal public theorem is `NewhouseClassical.newhouse_diffeomorphisms` in `NewhouseTheory/examples/Classical.lean`. It is more informative for review than the short internal declaration `Newhouse.ManifoldTarget.newhouse`.

All 208 manifest entries matched. With Lean 4.28.0 and the preinstalled Mathlib v4.28.0 dependencies, a separate build script traversed the public file’s imports and compiled 137 library files plus an unchanged copy of the public file under the name PublicResult. The initial search path excluded earlier project objects. This focused audit does not recount all 182 library modules. The other 45 modules are outside the public file's import closure. Imports include auxiliary declarations that the proof may not use.

The public type’s 137 referenced constants all resolved to Lean or Mathlib. This count is unrelated to the coincidentally equal number of library files. The public result and the added check reported only `propext`, `Classical.choice` and `Quot.sound`. Kernel replay passed for 2,141 theorem entries across all 138 modules. The project replay tool uses the same Lean kernel. It imports the external dependencies and replays the selected declarations without any project module preloaded. Neither a fresh network download nor an independent implementation of the kernel was used.

## Mathematical comparison

| Point | Audit |
| --- | --- |
| Manifolds | The real normed model is finite dimensional with dimension at least two. The identity model with corners gives a boundaryless smooth manifold. Compactness, Hausdorffness and nonemptiness are explicit. The nonempty convention excludes the empty space, on which the claim would fail. There is no orientability or connectedness restriction. |
| Regularity | The regularity index is a natural number at least two. Mathlib’s Diffeomorph requires both directions to be Cʳ. This covers every finite r in the paper. |
| Map topology | The public type is on Mathlib’s diffeomorphisms with an explicit topology. Tests use all pairs of smooth charts in the maximal atlas, compact subsets of the input chart, and valid output coordinates. They control derivatives from order zero through r, so values are included. |
| Genericity | A single nonempty open U is chosen before the countably many relatively open dense sets. Their intersection is itself proved dense. The added Lean check selects a nonempty dense Gδ inside U. |
| Counting sinks | One sequence of points is chosen for each map in that intersection. Distinct indices have disjoint forward orbits for every pair of times. This prevents counting phases of one periodic orbit as different sinks. |
| Return derivative | Each marked point has a positive least period p. Its return is expressed in the same smooth chart at input and output. The supplemental theorem proves HasFDerivAt for the exact operator in the spectral test. |
| Complex spectrum | Writing a complex eigenvector as u + iv and its eigenvalue as a + ib gives D u = a u − b v and D v = b u + a v. The exclusion of the zero pair and universal strict modulus bound are correct. The conditions include real and nonreal eigenvalues. |

### The topology question

The main potential mismatch is the use of compact chart tests where Newhouse says uniform Cʳ. Compare [Hirsch, Differential Topology, Chapter 2, §§1 and 4](https://virtualmath1.stanford.edu/~ralph/math215b/Hirsch.pdf). The chart tests are the usual weak Cʳ subbasic conditions restricted to diffeomorphisms. A compact subset of input coordinates corresponds to a compact subset of the manifold by the chart homeomorphism. The output-chart condition makes the coordinate expressions valid near each tested point. On compact sets, continuity gives a uniform margin for a strict bound. Finite intersections allow distinct tolerances and charts. On a compact source, locally finite families of nonempty chart tests are finite, so the strong and weak topologies agree. Finite-dimensional norm choices yield equivalent tests.

This identification is a mathematical comparison. The public theorem spells out the topology instead of proving equality to a separately implemented Whitney topology. The check of the constants in the type alone could not establish this equivalence.

### The derivative question

Lean's total fderiv can return zero at a point with no derivative. To rule that out, the new file `Audit.lean` proves `audited_newhouse`. Periodicity puts the returned point in the source chart. Smoothness of the chart, its inverse and the Cʳ iterate gives differentiability of the composition there. The resulting derivative satisfies precisely the spectral inequalities. This proof also derives explicit nonemptiness of the dense Gδ. It uses the released theorem for the existence argument.

### Where the difficult hypotheses go

The construction starts with the moving planar strips and fold. The finite orbit estimates appear in `LinkedHorseshoe.Flex.Good.bounded_pass` (the file is FlexRegion, the namespace is LinkedHorseshoe.Flex). In higher dimensions, `GraphInvariant` constructs the moving graph, `GraphRank` controls transverse errors, and `GraphAmbient` assembles the full pass. `ProductControls` supplies uniform estimates for changes supported in a fixed compact set. `LocalModel.conclusion` applies that support condition to auxiliary coordinate representatives of all nearby manifold maps. `ChartDensity` proves density through supported changes. The public statement imposes no support, fixed-strip, Baire-space, graph, parameter or tangency hypothesis.

The result establishes existence of an open region. It does not assert that every neighborhood of a prescribed dissipative homoclinic tangency contains such a region, that every map in U has infinitely many sinks, or that a given finite-dimensional biological family intersects the residual set. It does not formalize every proposition or the original proof route in the paper.

## Prior work and search limits

I searched GitHub repository metadata, README files, code and commit messages, the local Mathlib tree, indexed web and arXiv results, and targeted searches of the Isabelle Archive of Formal Proofs, Rocq, Lean community pages and Zenodo. Queries combined Newhouse, homoclinic tangency, Newhouse phenomenon, infinitely many sinks, the paper title, formalization, proof assistant and prover names. I tried code filters for Lean, Isabelle, Coq, Agda and ML. Representative searches can be rerun for [Newhouse in Lean](https://github.com/search?q=Newhouse+extension%3Alean&type=code), [the exact sink phrase](https://github.com/search?q=%22infinitely+many+sinks%22+extension%3Alean&type=code) and [homoclinic tangency](https://github.com/search?q=%22homoclinic+tangency%22+extension%3Alean&type=code). GitHub may require sign-in.

Relevant matches inspected directly include the following.

* [Google DeepMind, CantorSumset/Thickness.lean](https://github.com/google-deepmind/formal-papers/blob/a83cc06f548cf3e81555fba2de928e8d66fbe8e5/PaperLib/MeasureTheory/Geometric/CantorSumset/Thickness.lean) contains `PaperLib.MeasureTheory.newhouse_gap_lemma`. This is a genuine related formalization of a Cantor-set intersection result.
* [MiddleAlphaThickness.lean](https://github.com/google-deepmind/formal-papers-2013/blob/6b60e80b298aef2db83865b8c3d1d138ea6e2d18/arxiv/1306.5879/Papers/arxiv_1306_5879/MiddleAlphaThickness.lean) develops thickness estimates. [MainResults.lean](https://github.com/google-deepmind/formal-papers-2013/blob/6b60e80b298aef2db83865b8c3d1d138ea6e2d18/arxiv/1306.5879/Papers/arxiv_1306_5879/MainResults.lean) concerns Cantor-set intersections.
* [TopologicalAnosovRigidity/DeckRank.lean](https://github.com/google-deepmind/formal-papers/blob/a83cc06f548cf3e81555fba2de928e8d66fbe8e5/PaperLib/Dynamics/TopologicalAnosovRigidity/DeckRank.lean) concerns the Franks–Newhouse–Hiraide theorem. The shared name does not establish overlap with the sink theorem.

These are matches in the available indexes. Repository names and arXiv dates do not date the associated formalizations. I did not establish an ordering of the related developments. Search coverage is limited by indexing, result caps, names in other languages, private repositories and unpublished results.

## Recheck the supplemental theorem

After running the Lake build from the repository root, run these commands there. The temporary module name reproduces the import used in the audit. The public theorem file is unchanged.

```sh
set -eu
tmp=$(mktemp -d)
cp examples/Classical.lean "$tmp/PublicResult.lean"
lake env lean --root="$tmp" -o "$tmp/PublicResult.olean" "$tmp/PublicResult.lean"
lake env env EXTRA="$tmp" sh -c 'LEAN_PATH="$EXTRA:$LEAN_PATH" lean audit/Audit.lean'
```
