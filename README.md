# Diffeomorphisms with infinitely many sinks

**March Delfin** · Version 1.0.0 · [Apache-2.0](LICENSE)

*For Mosche Delfin and Mitzie Delfin.*

[Manuscript](Manuscript.md) · [Printable PDF](Newhouse-Sinks.pdf) · [Citation](CITATION.cff) · [Verification workflow](https://github.com/marchonmarchon/newhouse-sinks-lean/actions/workflows/verify.yml)

This Lean 4 project proves the finite-regularity existence theorem in S. E. Newhouse, [Diffeomorphisms with infinitely many sinks](https://users.math.msu.edu/users/newhous7/Papers/PDF/Diffeomorphisms-with-infinitely-many-sinks.pdf), *Topology* **13** (1974), 9–18, theorem on page 9.

For each nonempty compact Hausdorff smooth manifold M without boundary, of dimension at least two, and each integer r ≥ 2, the space of Cʳ diffeomorphisms of M contains a **nonempty open set U** with a **dense Gδ subset** consisting of maps with infinitely many distinct sink orbits. Each sink is a periodic orbit for which every complex eigenvalue of the derivative of the least return has modulus strictly less than one.

The proof constructs the open set. Its hypotheses require no prescribed family of maps, affine strips, pre-existing tangency, invariant graph, perturbation scheme or Baire property of the full diffeomorphism space.

## Inspect the result

| File | Declaration | What to inspect |
| --- | --- | --- |
| [examples/Classical.lean](examples/Classical.lean) | `NewhouseClassical.newhouse_diffeomorphisms` | Full statement on Mathlib’s diffeomorphism type with explicit topology |
| [WhitneyTopology.lean](WhitneyTopology.lean) | `Newhouse.Whitney.strong_eq_coordinate` | Equality of the strong Whitney and compact chart topologies on a compact source |
| [examples/Classical.lean](examples/Classical.lean) | `NewhouseClassical.newhouse_whitney` | The same sink conclusion in the strong Whitney topology |
| [ClassicalTheorem.lean](ClassicalTheorem.lean) | `Newhouse.ManifoldTarget.newhouse` | Proof of `ClassicalTarget E M` in all dimensions at least two |
| [examples/Classical.lean](examples/Classical.lean) | `NewhouseClassical.classical_sink_cycles` | Expanded quantifiers, disjoint cycles, positive least periods and the spectral test |
| [CompactManifold.lean](CompactManifold.lean) | `Maps`, `tests`, `isSink`, `cycles`, `Conclusion`, `ClassicalTarget` | Topology and definitions in the namespace `Newhouse.ManifoldTarget` |
| [SurfaceNewhouse.lean](SurfaceNewhouse.lean) | `Newhouse.ManifoldTarget.surface_newhouse` | Direct proof for surfaces without the transverse graph construction |
| [FlexRegion.lean](FlexRegion.lean) | `LinkedHorseshoe.Flex.plane_newhouse` | Full planar map space, unbounded sink periods and open dense finite coexistence in a common bounded patch |
| [examples/Plane.lean](examples/Plane.lean) | `NewhousePlane.plane_attracting_cycles` | Increasing least periods, disjoint orbits, spectral inequalities and local attraction in phase |

The proof uses a different construction from the paper. In particular it closes finite passages between two independently coded leaves and bounds their derivatives directly. It does not require the homoclinic-class accumulation assertion in Proposition 3 of the paper. The theorem proved here is the existence statement. It does not establish a Newhouse region near every given dissipative homoclinic tangency, apply to r = ∞, or certify a particular Ricker model.

## Topology and interpretation

`Maps r E M` wraps Mathlib's `Diffeomorph 𝓘(ℝ,E) 𝓘(ℝ,E) M M r`. The chosen topology is defined directly by compact-open Cʳ forward chart tests. In **every pair of smooth charts in the maximal atlas**, take a compact set of input coordinates mapped inside the output chart. Nearby maps must stay in that chart there and the differences of coordinate derivatives of each order 0 through r must have norm less than ε on the compact set. Order zero tests values. This is the chart formulation of uniform Cʳ control on a compact manifold.
[WhitneyTopology.lean](WhitneyTopology.lean) separately defines the **strong Whitney Cʳ topology** using simultaneous chart conditions centered at one diffeomorphism. Each compact subset of the manifold has its own pair of charts and positive tolerance. The family of compact subsets must be locally finite. Each derivative order through r must admit a uniform bound on the difference strictly below that tolerance.

The proof transports compact sets between the manifold and its coordinates. Continuity of the coordinate derivatives gives a maximum on each nonempty compact set, so the original pointwise strict tests imply the uniform bounds. Single windows give one inclusion on any source. Compactness of the source gives the reverse inclusion because only finitely many windows have nonempty compact sets. The proof allows arbitrary index universes. The public corollary specializes to families indexed in `Type 0`.

The comparison uses the chart definition of Whitney topology. It does not construct a metric or a jet bundle.

The `W n` in the statement are open and dense in the subtype U. Their intersection is explicitly proved dense, so the assertion cannot be satisfied by an empty residual intersection. Each map there has infinitely many sink **orbits**. The expanded proof chooses representatives whose forward orbits are pairwise disjoint. The spectral condition tests real and imaginary parts of a nonzero complex eigenvector of the least-return derivative in a smooth chart.

`newhouse_open` also proves the conclusion for a nonempty Hausdorff smooth manifold without the compactness assumption, using exactly these compact-open tests.

## How the proof fits together

1. Build a smooth planar horseshoe with two padded strips and a fold in the gap. Solve the perturbed mixed boundary equations and obtain quantitative estimates on the entire closed rectangles.
2. Control distortion through arbitrarily long common symbolic prefixes. Prove differentiability of the plaques and bounds on the thickness of the two moving transverse Cantor sets. Minimize the signed separation at the fold to get a tangency for each perturbed map.
3. Connect the two symbolic tails by finite physical trajectories. Their derivatives have a rank-one part, a contracting remainder and a vanishing mixed term. An affine correction with fixed bump support closes the orbit and makes the square of the corrected return derivative small.
4. In higher dimensions, add strong transverse contraction. Prove persistence of a C¹ graph with Lipschitz derivative under coupled perturbations, control the induced planar map, and transfer the derivative estimates to every ambient direction.
5. Fit the construction into a chart by a compactly supported diffeomorphism. Use the continuous family of global coordinate representatives of nearby maps to obtain passes for all maps in an open neighborhood. Pull neighborhoods back to Baire spaces of supported changes to get a dense intersection in the full manifold space.

See [Proof guide](Proof-guide.md) for the intermediate statements and estimates, [Related results](Related-results.md) for earlier constructions and auxiliary criteria, and [Verification](verification/README.md) for the exact checks.

## Replay the proof

The project is pinned to Lean 4.28.0 and Mathlib v4.28.0. From the project root, after installing elan and fetching the dependencies, run the following commands.

```sh
lake update
lake exe cache get
lake build
lake env bash verification/check.sh
```

`NewhouseClassical.newhouse_diffeomorphisms` in [examples/Classical.lean](examples/Classical.lean) states the theorem directly on Mathlib's `Diffeomorph` type and writes out all the chart tests that generate the topology. Only Lean and Mathlib vocabulary appears in this declaration's type. The proof identifies this space with the project's wrapper by a homeomorphism. An automated check at the end of that file verifies the module of origin of all 137 constants in the elaborated statement, including implicit instances. Both declarations have separate axiom checks.

To see the shorter internal statement, save the following as a temporary file and check it with `lake env lean`.

```lean
import ClassicalTheorem
open Newhouse.ManifoldTarget
#print ClassicalTarget
#print Conclusion
#print isSink
#check newhouse
#print axioms newhouse
```

To rerun the project-wide kernel replay after a successful build, use Bash from the same directory.

```bash
modules=()
for file in *.lean; do
  if [[ "$file" != NewhouseAudit.lean ]]; then
    modules+=("${file%.lean}")
  fi
done
lake env lean --run verification/Replay.lean "${modules[@]}"
```

The script imports the external dependencies and replays the project declarations with Lean's own kernel. It fails if a project module was already imported or if a theorem is absent after replay. This is a second check with the same underlying Lean kernel. The audit additionally checks all project theorem dependencies against the allowlist `propext`, `Classical.choice` and `Quot.sound`.

To rebuild sources to a new output directory, use `python3 verify.py --out fresh --jobs 4`. The optional `--direct` flag expects an existing Lean installation with Mathlib and dependencies in LEAN_PATH. The project archive excludes binaries.

## Scope and provenance

This is a research formalization of the main existence result of Newhouse (1974). It builds on the earlier 111-module project, which proved the relative strip theorem. The new proof uses moving strips and curved leaves. The earlier auxiliary results and examples are retained for comparison. No claim of priority or peer review is made.

## Authorship and citation

March Delfin directed this project. OpenAI Codex generated substantial portions of the Lean definitions and proofs, developed the verification scripts, ran the reported checks, and drafted the documentation and manuscript. The same AI system assisted with the audit. External review of the mathematical interpretation is welcome.

Delfin, March. *A Lean Formalization of Newhouse’s Theorem on Diffeomorphisms with Infinitely Many Sinks*. Version 1.0.0. [Source release](https://github.com/marchonmarchon/newhouse-sinks-lean/releases/tag/v1.0.0). Cite Newhouse (1974) separately for the theorem.

Copyright 2026 March Delfin. This project's original material is distributed under the [Apache License, Version 2.0](LICENSE). Dependencies retain their own licenses.
