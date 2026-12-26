# A Lean Formalization of Newhouse’s Theorem on Diffeomorphisms with Infinitely Many Sinks

**March Delfin**

*For Mosche Delfin and Mitzie Delfin.*

## Abstract

Newhouse proved in 1974 that infinitely many attracting periodic orbits can coexist generically in an open region of the space of diffeomorphisms. This note describes a Lean 4 proof of the finite-regularity existence theorem. The construction uses a planar fold, long orbit segments and a local correction of the return derivative. A contracting extension handles higher dimensions. The formalization also compares two descriptions of the topology and establishes density of the final countable intersection.

## 1. Statement and scope

Let M be a nonempty compact smooth manifold without boundary, of dimension at least two. Fix a finite integer r ≥ 2. In the strong Whitney topology on the space of Cʳ diffeomorphisms of M there exists a nonempty open set U and a sequence of relatively open dense subsets Wₙ of U whose intersection is dense in U. Every member of that intersection has infinitely many distinct sink orbits.

The order of the quantifiers matters. One map must carry all the orbits. A sequence of nearby maps carrying successively more sinks would leave that assertion open. The formal conclusion chooses representatives with pairwise disjoint forward orbits. For each representative it tests the complex spectrum of the derivative of the first positive return in a common chart. Every eigenvalue must have modulus strictly below one.

The target is the existence statement on page 9 of Newhouse [1]. The proof constructs an open region. It gives no localization at an arbitrarily prescribed homoclinic tangency and makes no assertion about a specific parameter family.

## 2. Comparing the topologies

The public declaration tests coordinate derivatives of orders zero through r on compact subsets of chart coordinates. A nearby map must keep the tested points inside the output chart. The second formulation uses locally finite families of compact subsets of M with a separate positive tolerance for each window.

A chart transports a compact set in its domain to a compact set in coordinates. On a nonempty compact set each continuous derivative difference attains its maximum in norm. Thus a strict pointwise inequality gives a uniform bound below the tolerance. Empty sets impose no restriction. A single window suffices for one inclusion. For the other, compactness of M leaves only finitely many nonempty members of a locally finite family. The simultaneous condition is therefore a finite intersection of open tests. WhitneyTopology.lean proves the equality.

---

## 3. From a fold to a long return

The model contains two strips. On each, the map sends (x, y) to (s + x/3, 5(y − t)/2), with (s, t) equal to (0, 0) or (2/3, 3/5). A quadratic fold lies in the gap. Perturbations may change both strips and the fold. Solving for the incoming vertical and outgoing horizontal coordinates gives contracting equations with prescribed data at opposite ends of a segment.

The proof controls distortion uniformly in the length of a common symbolic prefix. This allows two families of curved leaves to be compared through their transverse Cantor sets. In the fold region, minimize the signed difference between the image height of one leaf and the height of the other at the same horizontal coordinate. The coupled gap argument selects leaves for which this minimum is zero. Differentiation at the interior minimum gives the required alignment of tangent directions.

Finite words then join independently prescribed symbolic tails. For each fixed distance from either endpoint, the corresponding points converge to the prescribed limiting trajectory. This gives actual orbit segments with a controlled entrance, exit and derivative.

## 4. Why the mixed error matters

Write the derivative along a long segment in the form

> Jₙ z = Pₙ z + tₙ mₙ(z) uₙ.

Here Pₙ tends to zero, the covectors mₙ and directions uₙ converge, and tₙ may be large. The additional estimate is that tₙ Pₙ tends to zero. The planar bounds in FlexRank.lean give decay at rates 0.41ⁿ for the remainder and 0.9ⁿ for its product with the expansion.

To see the role of this estimate, let Bₙ denote the corrected derivative at the closing step. The rank-one part of Bₙ Jₙ has square zero when mₙ(Bₙ uₙ) = 0. The limiting tangency permits a small correction imposing this exact identity. Squaring the full return leaves a quadratic error in Pₙ and two mixed terms controlled by tₙ Pₙ. Consequently the norm of the square becomes less than one, which places every eigenvalue of the return inside the unit disk.

The correction also closes the orbit. Its support lies in a neighborhood of the landing avoided by the intermediate images. This keeps the intermediate steps unchanged and excludes an earlier return. The theorem protected_birth produces sinks of least period n + 1 for all sufficiently long segments, with perturbations tending to the original map.

---

## 5. Higher dimensions and genericity

In higher dimensions the local model adds strongly contracting transverse coordinates. A nearby map can couple them to the planar variables. The invariant graph construction supplies a moving graph with controlled derivative. A finite-time projection follows the ambient derivative, projects to the base and pulls back by the inverse base derivative. The projections converge, and the transverse error decays fast enough to retain the mixed estimate of Section 4. This step controls the entire return derivative.

The compactly supported construction fits into a manifold chart. For each natural number N, consider the condition that the working region contains a sink with least period greater than N. Persistence makes this condition open. Long returns and the closing correction produce arbitrarily small changes satisfying it.

To obtain a single map satisfying every such condition, fix a map in the open region and any neighborhood of it. Pull back the neighborhood by postcomposition with changes supported in a fixed compact subset of the chart. The open parameter neighborhood contains the identity. It lies in a Baire space of supported changes, and the construction gives open dense conditions there for every N. Their intersection meets the neighborhood. Mapping a witness back proves density in the original region. A finite collection of periodic orbits would have bounded least periods, so the resulting map has infinitely many sink orbits.

## 6. Verification and attribution

The formal statements appear in examples/Classical.lean. The declaration newhouse_diffeomorphisms expands the topology using Lean and Mathlib vocabulary. The corollary newhouse_whitney uses the equality of Section 2. The supplemental audit checks nonemptiness and differentiability at the selected periodic points.

The Lean 4.28.0 replay recorded in verification/whitney.log covers 2,986 theorem entries in 185 modules. The reported axiom dependencies are propext, Classical.choice and Quot.sound. Replay uses Lean’s own kernel. Assessing the match to the original mathematical statement remains a question for readers.

March Delfin directed the project. OpenAI Codex generated substantial portions of the formal development, performed verification and drafted this note. This is a software release note and mathematical exposition without external peer review.

## References

[1] S. E. Newhouse. Diffeomorphisms with infinitely many sinks. Topology 13 (1974), 9–18.

[2] M. Delfin. Newhouse sinks in Lean, version 1.0.0. https://github.com/marchonmarchon/newhouse-sinks-lean
