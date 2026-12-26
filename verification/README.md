# Verification record

## Whitney topology update

[whitney.log](whitney.log) records the new checks with Lean 4.28.0 and Mathlib v4.28.0. The new module, the expanded public example and the supplemental audit were compiled against the 182 unchanged library objects from the earlier clean build. The project audit checks all 183 library modules. The kernel replay includes those modules plus the public example and the supplemental audit. The 137-constant check still applies to the original expanded declaration. The Whitney corollary deliberately names the project's strong topology.

To reproduce after `lake build`, run the following in Bash at the repository root.

```bash
set -eu
tmp=$(mktemp -d)
export LEAN_PATH="$tmp:$(lake env printenv LEAN_PATH)"
lean -o "$tmp/WhitneyTopology.olean" WhitneyTopology.lean
cp examples/Classical.lean "$tmp/PublicResult.lean"
lean --root="$tmp" -o "$tmp/PublicResult.olean" "$tmp/PublicResult.lean"
lean -o "$tmp/Audit.olean" audit/Audit.lean
lean NewhouseAudit.lean
mods=()
for f in *.lean; do
  if [[ "$f" != NewhouseAudit.lean ]]; then mods+=("${f%.lean}"); fi
done
lean --run verification/Replay.lean "${mods[@]}" PublicResult Audit
```

## Original release checks before the Whitney extension

Lean 4.28.0 on Linux x86-64 with Mathlib v4.28.0. The exact compiler commit is printed at the top of [clean-build.log](clean-build.log).

| Check | Result |
| --- | --- |
| Independent source build | 182 library modules and the audit passed, 0 failed and 0 blocked |
| Lake with local dependencies | 185 jobs completed |
| Transitive theorem audit | 2,964 theorem declarations across all 182 library modules, including generated declarations. There are 1,959 non-internal names |
| Kernel replay | 182 modules, 2,964 theorem entries, all present after replay |
| Expanded examples | Six files passed against both builds with matching output |
| Compiler lint | 67 nonfatal warnings in the clean build. See [lint.log](lint.log) |

## Checks performed

* [clean-build.log](clean-build.log) records a build from an empty project output directory. The command was `python3 verify.py --direct --jobs 6 --out ../cleanAmbient`. The initial LEAN_PATH contained only Mathlib and its dependencies. The verifier put the empty build directory first and compiled project files in dependency order. Each number following PASS is elapsed time in seconds.
* [lake.log](lake.log) records the successful incremental Lake build. Lean and matching Mathlib artifacts were installed locally. The local test configuration used the distributed library targets with the upstream dependency stanza removed and the preinstalled external libraries linked into Lake's search path. A fresh network fetch via the distributed lakefile was not tested.
* [audit.log](audit.log) records the clean source build of `NewhouseAudit.lean`. It imports all 182 library files, rejects project axioms, traverses transitive dependencies of every theorem with Lean's `CollectAxioms` and rejects any axiom outside `propext`, `Classical.choice`, `Quot.sound`. An admitted proof depending on `sorryAx` would fail this check. The audit file does not count toward the 182 library modules.
* [kernel-replay.log](kernel-replay.log) records [Replay.lean](Replay.lean) run against the Lake library objects. It loads the external dependencies with none of the project modules preloaded. It calls the Lean distribution's `Lean.Environment.replay'` on the collected constants and verifies that each theorem is in the resulting kernel environment. This is separate from elaboration and the axiom audit. It uses the same Lean kernel. The standard replay utility skips unsafe and partial definitions.
* A source check rejected proof placeholders, native decision shortcuts and local axiom declarations. The main theorem and examples use no external numerical oracle.

## Example checks

These files live outside the project module count. They each print their theorem dependencies. The [classical theorem log](classical.log) covers both the version on the project wrapper and the explicit theorem on Mathlib's diffeomorphism type. A further command checked the module of origin of all 137 distinct constants in the elaborated type of `NewhouseClassical.newhouse_diffeomorphisms`, including implicit instances. They all came from Init, Std, Lean or Mathlib.

| Source | Recorded output |
| --- | --- |
| [Classical.lean](../examples/Classical.lean) | [classical.log](classical.log) |
| [CompactSurface.lean](../examples/CompactSurface.lean) | [compactsurface.log](compactsurface.log) |
| [Plane.lean](../examples/Plane.lean) | [plane.log](plane.log) |
| [Region.lean](../examples/Region.lean) | [region.log](region.log) |
| [Surface.lean](../examples/Surface.lean) | [surface.log](surface.log) |
| [Statement.lean](../examples/Statement.lean) | [statement.log](statement.log) |

The kernel checks the formal statements. Mathematical interpretation of the topology, the scope of Newhouse's paper, and relevance to any separate application require reading the statements. See the [main README](../README.md) and [proof guide](../Proof-guide.md).

## Integrity

Run `sha256sum -c SHA256SUMS` from the project root on a system with sha256sum. The manifest covers every distributed file except the manifest itself.
