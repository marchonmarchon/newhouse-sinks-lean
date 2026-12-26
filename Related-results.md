# Related constructions and auxiliary criteria

The main existence theorem is in [ClassicalTheorem.lean](ClassicalTheorem.lean). The following earlier results have different hypotheses. In particular, the relative open-set construction fixes both strips, and its parameter space has empty ambient interior. The main theorem uses the separate construction in [FlexRegion.lean](FlexRegion.lean) in which both strips can move.

## A relative open set of plane diffeomorphisms

The prescribed-strip class S is the set of Cʳ diffeomorphisms F satisfying both formulas below for 0 ≤ x,y ≤ 1.

    F(x, 2y/5)       = (x/3, y)
    F(x, 3/5 + 2y/5) = (2/3 + x/3, y)

There is no exact equation on the nonlinear fold. Here is how the proof obtains a common region for all period thresholds.

1. **Choose a base map.** The explicit smooth family at d = 1/2 belongs to S. Its two projected Cantor sets have thickness at least 1 and 2. The family has an additional fold in the open gap between the horizontal strips.
2. **Continue the contact test.** On the rectangle [0,1] × [11/25,14/25], write u = 5(v − 1/2)/6. Near the base map the first coordinate lies in (1/3,2/3), the second coordinate is within 1/1000 of x − 1/2 + u², and its derivative with respect to x lies in (9/10,11/10). Compactness gives these estimates throughout an ambient neighborhood. Minimization in v and the gap lemma produce Cantor labels x,y, a height v in the horizontal gap and a point (a,y) in the vertical gap with F(x,v) = (a,y) and vertical derivative of the second component zero. See `LinkedHorseshoe.gate_neighborhood_gap`. These are initially fixed geometric lines. The strip equations give them their dynamical meaning.
3. **Select an orbit.** The beginning of a binary word controls one endpoint and its reversed end controls the other. `create_words` selects words of each length n so that entries approach (a,y) and exits approach (x,v). Every intermediate landing is outside the vertical gap. The derivative along the strips is diagonal with entries (1/3)ⁿ and (5/2)ⁿ. The mixed error decays like (5/6)ⁿ.
4. **Close inside the gap.** `Newhouse.protected_birth` adjusts the position and derivative at the last step with one supported perturbation. It converges to the original map in Cʳ and leaves the strip images untouched. The return derivative squared has norm below one. Avoidance of the support at earlier landings gives least period n+1, and the whole orbit stays in the open square.
5. **Use Baire category.** `fixed_baire` proves the subspace S is Baire. `strip_birth` gives the required density inside S itself. Continuation of sinks of a specified least period and the Baire theorem give `strip_domain` on U ∩ S. The fixed-strip class forces F(0) = 0. A small supported translation breaks this equality, which proves `fixed_empty_interior`.

### A folded horseshoe with residual coexistence

Import `LinkedLoops` and open `LinkedHorseshoe`. The theorems for `family d`
require no hypotheses on unknown return maps or preexisting tangencies.
The family consists of global smooth diffeomorphisms of the plane. Both
directions are jointly smooth in the parameter and the point
(`smooth_family`, `smooth_family_inverse`).

* `strips` and `gate` verify two affine branches and a quadratic fold for
  the same map. The invariant Cantor product is compact and mixing, with
  dense periodic points. On it the derivative of the nth iterate is
  diagonal with entries (1/3)ⁿ and (5/2)ⁿ. See `core_invariant`,
  `core_compact`, `mixing`, `periodic` and `hyperbolic`.
* The projected Cantor sets have thickness lower bounds 1 and 2.
  `persistent` gives quadratic tangencies between forward and backward
  asymptotic plaques throughout [−1,1]. By `dense_homoclinic`, parameters
  with actual homoclinic tangencies to the fixed origin are dense there.
* `center_sink` gives an attracting cycle for every binary word. A word
  of length n gives least period n+1. Its return derivative squares to
  −(5/6)ⁿ⁺¹ times the identity. By `windows`, each neighborhood of every
  parameter in [−1,1] contains open windows for every sufficiently large
  least period. `coexistence` gives a dense Gδ in (−1,1) with infinitely
  many distinct attracting cycles inside the open unit square. For each
  finite N, having at least N such cycles is open and dense there.
* `continuous_curve` realizes the family in the compact-open Cʳ
  topology on plane diffeomorphisms. For r ≥ 1, any ambient neighborhood
  of a map on this curve over (−1,1) contains a map with infinitely many
  sinks (`ambient_infinite`). For every finite N it also contains a
  nonempty ambient open set with at least N sinks and a common sink
  period greater than N (`ambient_finite`).
* `in_loops` turns pairs of eventually-zero addresses into exact
  homoclinic chart loops by transporting the unstable direction through
  both parts of the orbit and the fold. Thus `in_closure_loops` places
  every map over [−1,1] in the ambient closure of the chart-loop set.

The residual assertion uses the topology of the parameter interval.
An open Newhouse region in the full space of surface diffeomorphisms
requires a separate perturbation argument.

### Perturbing both graph families

Import `ParabolaContact`. The theorem
`LinkedHorseshoe.Parabola.robust_contact` treats the graphs
x − 1/2 + t² + E(x,t) and y + F(y,t) on [−1,1] with x and y in the
two Cantor sets above. Each error is differentiable in t and bounded
by 1/16 in absolute value and in Lipschitz constant with respect to
the label. A pair of leaves has one-sided tangency at some |t| ≤ 1/2.
An arbitrarily small vertical translation gives a contact with both
addresses eventually zero (`finite_contact`).
Under the additional bound 1/2 on each absolute second derivative
in t, `quadratic_contact` gives a second derivative of the gap at least
1 and separation at least (z − t)²/2 for every z in [−1,1]. These
hypotheses concern the graphs. Deducing them for invariant manifolds
of arbitrary nearby diffeomorphisms is a separate step.

### Reading the planar conclusion

Run `lake env lean examples/Surface.lean`. The statement of
`NewhouseExample.planar_residual_attracting_cycles` uses only Lean and
Mathlib definitions. It gives a jointly smooth one-parameter family of
plane diffeomorphisms with jointly smooth inverses. For each parameter
in a dense Gδ subset of (−1, 1), one map has a sequence of pairwise
disjoint cycles in the open unit square with strictly increasing least
periods. Every complex multiplier of the least return at the marked
point has modulus below one. Starting sufficiently near any phase of
the cycle gives convergence to its future trajectory.

For this same family, every neighborhood of any parameter in [−1, 1]
contains an open interval of parameters realizing a prescribed least
period, for every sufficiently large prescribed period. That interval
can depend on the period. The dense Gδ conclusion is relative to the
one-dimensional parameter interval.

## Passage through a nonlinear saddle

The local result uses a chart with coordinates in a real normed space E and one real expanding coordinate. The chart straightens the stable and unstable sets. Its local representation g is C² at the fixed point and preserves the two coordinate axes near zero. The fixed-point derivative is block diagonal with stable block A and scalar γ satisfying |γ| > 1 and ‖A‖ |γ| < 1.

* `AxisChart.lean` constructs the chart from a pair of C² local invariant graphs tangent to the coordinate axes at zero. Adding their two parametrizations gives a map whose derivative at zero is the identity. The inverse function theorem supplies the C² inverse, and differentiating the invariant axes gives the block diagonal derivative. The existence of the local invariant graphs is an input. `GraphLoop.lean` transports a finite excursion and its tangent equation directly from those graphs into the chart used by the closing theorem.
* `SmallSaddle.lean` derives the one-step inequalities on every sufficiently small box. It estimates the first derivative by subtracting the derivative on the corresponding invariant axis. The resulting off-diagonal estimates have the factors ‖x‖ and |y| needed for iteration. `GermChart.lean` produces the corresponding local models using only a local coordinate change near the fixed point.
* `NonlinearPass.lean` solves the mixed boundary value problem by contracting bounded sequences. It prescribes the stable coordinate at time zero and the unstable coordinate at time n. Every intermediate point stays in the box. If s is the forward stable bound and b the backward unstable bound, the remaining endpoint coordinates have norms at most sⁿ and bⁿ.
* `PassRank.lean` proves the derivative estimates by propagating two cones. A vector whose final unstable component vanishes starts with unstable component bounded by bⁿ times its stable norm. Its image has norm bounded by sⁿ times its original stable norm. The image of a vertical unit vector has nonzero vertical component and slope at most sⁿ. Consequently the derivative J admits the decomposition Jz = Pz + t m(z) u. Here t is the signed final vertical component of the vertical unit vector. The remainder satisfies ‖P‖ ≤ sⁿ and ‖tP‖ ≤ (sL)ⁿ, where L bounds the one-step derivative norm and sL < 1. The covectors m converge to vertical projection and the vectors u converge to the vertical unit vector.
* `SaddlePassage.lean` separates all positive iterates in the local box from the limiting point on the stable axis. This permits a fixed support radius for the closing perturbations.
* `LoopTails.lean` propagates a tangency along convergent stable and unstable tails with invariant tangent spaces. The extended excursion has length 2i + k after adding i steps to each end. `TailCharts.lean` realizes the resulting data in the chart-loop formulation.

Deriving the invariant graphs from hyperbolicity alone and constructing a robust supply of tangencies in an open set of maps are separate issues. A single loop allows nearby maps with large-period sinks. Coexistence of infinitely many sinks requires further recurrence or density arguments.

### A fixed map with open sets of prescribed periods

`ConcreteLoop.lean` instantiates the argument for the explicit four-shear diffeomorphism at parameter zero. Its incoming and outgoing tails are (4⁻ⁱ,0) and (0,2⁻ⁱ), and its derivative at (0,1) takes the vertical unit vector to (1/4,0). For each finite r ≥ 1, `QuadraticBirth.contact_open_windows` proves that every Cʳ neighborhood of this map contains a nonempty open set of maps with a sink of least period m, for each sufficiently large m. The open set is allowed to vary with m.

## Controlled nonlinear returns and ambient tangencies

The local passage and the global transition are separate. The transition may have an arbitrary finite flight time k. It must send the exit on the unstable axis to a nonzero point on the stable axis and send the unstable tangent into the stable tangent space. Quadratic contact is sufficient for this first-order equation. The closing argument does not require a nonzero second derivative or an exact quadratic normal form.

### Why the large derivative can be controlled

Let the derivative of a long passage be Jₙ = Pₙ + tₙ uₙ ⊗ mₙ. The small quantities are Pₙ and tₙ Pₙ. The vectors uₙ and covectors mₙ converge to u and m. The derivative Bₙ of the remaining excursion tends to an invertible map B with m(Bu) = 0. A very large tₙ makes the limiting equality alone inadequate.

`Newhouse.RankProfile.tilt` constructs Lₙ tending to zero with the exact cancellation

    mₙ((I + Lₙ) Bₙ uₙ) = 0

for all sufficiently large n. The resulting large rank-one term squares to zero. All terms in the square of the corrected return derivative contain Pₙ twice or tₙ Pₙ once. Hence the square tends to zero in operator norm. A translation compensates for the change in value so that the orbit actually closes. A fixed support radius suffices along the sequence. The proof controls the derivative at the new periodic point. This approach avoids a uniform estimate over a whole parameter box.

`Newhouse.ChartLoop.closing_sequence` constructs Cʳ diffeomorphisms converging to the original map, with marked sinks of **least** period n+k for all sufficiently large n. Different n can use different maps. `Newhouse.CrDiffeo.birth_in_closure` extends the neighborhood conclusion to every point of the closure of the chart loops. `open_of_closure` and `open_domain` obtain residual coexistence on open regions in this closure. Nonemptiness of its interior is an input to `open_domain`.

### Intersections when both families bend

For the two graphs U(x,t) and S(y,t), minimize U(x,t) − S(y,t) over a compact interval in t. The resulting function D(x,y) can couple both Cantor labels. The proof applies a gap argument to the implicit zero set of D. In `CoupledGap.lean` the extension of the matching coordinate is the supremum over y of

    y + min(ℓ D(x,y), L D(x,y)).

Uniform secant bounds recover exactly the zeros with y in the second Cantor set. If the original label secants lie in [a,A] and [b,B], the effective thickness factor is ab/(AB). `MovingGraphs.touch` uses three corner signs and the adjusted product bound ≥ 1. A strict margin and continuity give persistence. The contact location need not move continuously or be unique.

`FoldedDomain.lean` defines two separate sets of attainable position and tangent data. The forward excursions leave the local unstable axis and the other legs land on the stable axis. A realization requires one-sided approximation in these two sets, with a common protected region. The gap lemma chooses a common limiting pair. The local tilt turns it into an exact chart loop. In `Fold.folded_domain` the two frames and the chart may depend on the map. A fixed-frame variant `Fold.fixed_frames` continues the strict tests from a base map.

### Ambient perturbations and the Baire property

The phase space X is a finite-dimensional real normed vector space.
`Newhouse.CrDiffeo r X` bundles a homeomorphism whose two directions are
Cʳ, for a finite natural number r. The topology uses only the forward
jets, including the function itself. By `CrDiffeo.tendsto_iff`, convergence
means uniform convergence on every compact set in every order through r.

* `LocalPerturbation.shift` adds χ(x)(w + Lx) to x, where χ is a fixed
  smooth bump. It agrees with the affine formula on the inner ball and
  fixes the complement of the outer ball. For all sufficiently small
  parameters it is a global diffeomorphism with a smooth inverse.
  `tendstoUniformly_comp` proves uniform convergence of the derivatives
  in each available order after composition with a fixed diffeomorphism.
  `local_return` controls a whole neighborhood of a protected orbit segment.
* In `DiffeoTopology`, `CrDiffeo.stateC1` proves joint continuity of
  evaluation and its state derivative for r ≥ 1. `tendsto_perturb` gives
  convergence in the ambient topology. The total function `perturb` falls
  back to the original map if the proposed composition is not a
  diffeomorphism. `eventually_perturb` proves the desired formula for
  every sufficiently small parameter.
* `DiffeoJets` shows that limits in the jet closure are genuine Cʳ maps.
  In `DiffeoBaire`, `CrDiffeo.isGδ_range_embed` characterizes the
  diffeomorphism jets as a dense Gδ in this completely metrizable
  closure. The proof tests injectivity, derivative invertibility and
  coverage on each closed ball. `CrDiffeo.baireSpace` gives the Baire
  property for r ≥ 1.

### From separated approximate contacts to tangency

`Newhouse.contact_tilt` and `curve_contact` in `ContactTilt` turn two
approaching points with tangent vectors approaching a common nonzero
vector into matching first-order data. A rank-one correction matches
the velocities, and a translation matches the points. The perturbation
acts on the first curve. This proves first-order contact, without any
claim about quadratic nondegeneracy.

`OrbitTilt` uses the same correction once between two protected orbit
segments. `NearContact.mem_closure` converts a sequence of such approximate
contacts into membership in the closure of the chart loops in the Cʳ
topology. The intervening flight times may vary. The construction
requires a fixed saddle chart, a fixed ball separated from its image,
and avoidance of this ball at all other landings. It allows
reparametrization of the unstable tangent. It does not construct the
saddle chart or prove the existence of these approximating excursions
on an open neighborhood of an arbitrary homoclinic tangency.

`NearContact.coexistence` applies the open-domain theorem when such
approximations exist on a dense subset of an open set.
`AsymptoticTilt` gives an independent version for germs of curves
converging under positive and negative iterates to a common fixed point.
The asymptotic hypothesis and ball avoidance apply to each point of the
curve germ. The germ of the diffeomorphism at the fixed point is
unchanged. No assumption of hyperbolicity is built into
`AsymptoticContact`.

## Earlier results and related criteria

| Mathematical result | Lean entry point | Scope |
| --- | --- | --- |
| Smooth family on ℝ³ | `QuadraticBirth.Layers.smooth_residual` | Dense Gδ of real parameters and open dense finite coexistence, without hypotheses |
| One smooth map on ℝ³ | `QuadraticBirth.Layers.single_diffeomorphism` | Infinitely many distinct sinks in a bounded region |
| Expanded family statement | `NewhouseExample.residual_attracting_cycles` | Independent check in the examples directory |
| Quadratic unfolding and explicit windows | `QuadraticBirth.quadratic_unfolding`, `QuadraticBirth.band_period` | Smooth planar diffeomorphism family, one prescribed least period per band |
| Supremal presentation thickness and optimal decreasing-width order | `NewhouseGap.thickness_greatest`, `NewhouseGap.sorted_bound` | Compact subsets of the line with a bounded complementary gap |
| Gap lemma at product ≥ 1 | `NewhouseGap.numerical_gap` | Overlapping closed hulls and mutual noncontainment in a gap |
| Gap-free cases and level bounds | `NewhouseGap.newhouse_gap_closed_hulls_ge` | Uses lower bounds on the two bridges of each gap |
| Continuation with unchanged least period | `Newhouse.StateC1.continue_sink` | Open localization set, arbitrary topological parameter space, complete real normed state space |
| Openness of finite coexistence | `Newhouse.StateC1.isOpen_atLeast` | Counts distinct orbit sets even at equal period |
| Complex multipliers | `Newhouse.all_multipliers_stable` | Every complex eigenvalue of the true least return has modulus < 1, in real and imaginary coordinates |
| Compact nesting | `Newhouse.Renewal.coexistence` | A single successor of larger least period for each compact region suffices |
| Local estimate and parameter selection | `Newhouse.CenteredReturn.sink`, `Newhouse.Unfolding.birth` | Uses a crossing and a vanishing correction to the splitting equation |
| Residual infinitely many orbits | `Newhouse.newhouse_of_frames` | Conditional parameter theorem, detailed below |
| Interval from a strict thickness and linkage test | `Newhouse.newhouse_interval`, `Newhouse.binary_interval` | Requires transversality and controlled returns |
| Borderline thickness | `Newhouse.middle_thirds_interval` | Requires controlled returns at specified contacts |
| One common parameter | `Newhouse.Coexistence.witness` | Requires a nonempty parameter space |

## A smooth family with residual coexistence

Theorem `QuadraticBirth.Layers.smooth_residual` in `SmoothCoexistence.lean` has no assumptions. Its parameter is real, and the phase space is ℝ × (ℝ × ℝ). It constructs a one-parameter family of bijections for which both the maps and their inverses are jointly C∞. The conclusion `Newhouse.Coexistence` gives a dense Gδ of parameter values with unbounded least periods and infinitely many distinct sink orbits in the ball of radius 2 in the maximum norm. For every finite N, the parameters with at least N such orbits form an open dense set. The corollary `QuadraticBirth.Layers.single_diffeomorphism` selects one globally smooth diffeomorphism with infinitely many such orbits.

The construction uses a real coordinate x and a planar coordinate z. Write G for the planar family of `SmoothQuadratic.lean`. The three-dimensional map is

    Fₜ(x,z) = (h(x), G_{μ(t,x)}(z)).

1. At each level bₙ = 2⁻ⁿ, a smooth bump is one on the inner interval of radius bₙ/8 and vanishes outside radius bₙ/4. The outer intervals are disjoint.
2. Choose h(x) = x + g(x) with g locally equal to dₙ(bₙ − x) near bₙ. The coefficient dₙ is positive and at most 1/2. Each plane x = bₙ is invariant, and the normal direction contracts there. The global bound |g′| ≤ 1/2 ensures smooth invertibility, proved via a contracting inverse equation.
3. Choose a sequence rₙ dense in ℝ. The scalar control μ(t,x) equals aₙ(t − rₙ) throughout a neighborhood of bₙ, with aₙ positive. Small coefficients allow arbitrary splitting centers. The supports accumulate at zero. Smoothness there follows from bounds on derivatives of the infinite series in `SmallSeries.lean`. For each derivative order the tail is dominated by a summable geometric sequence.
4. Near rₙ the planar calculation produces arbitrarily large least periods. The parameter is locally constant in x near bₙ. A finite return in a neighborhood of the marked point thus has a product derivative, with both blocks contracting in the chosen chart. The lift preserves the least period and confines the entire orbit to [0,1] × [−5/4,5/4]².
5. Density of the rₙ gives density of parameters with a sink above each period threshold. Persistence makes these sets open. Their countable intersection is dense by the Baire category theorem.

This family has been designed with infinitely many invariant planes. The statement concerns its parameter line. It proves neither persistence of this construction under arbitrary perturbations of a diffeomorphism nor genericity in an open subset of a space of maps. The smooth three-dimensional construction uses no thickness hypothesis. The gap lemma and the conditional geometric interval theorem address a different route to coexistence.

## A concrete homoclinic unfolding

`QuadraticBirth.lean` works with two exact branch formulas. Write the parameter as μ and the phase as (x,y). On |x| ≤ 5/4, |y| ≤ 3/4 the map is (ℓx, gy). On |x| ≤ 3/4, |y−1| ≤ 1/8 it is

    (1+(y−1)/4, μ + c x − (y−1)²).

The source strips are disjoint. The hypotheses |g| ≥ 2 and |ℓg| < 1 allow either sign of g. The stable arc (1+a/4,0) tends forward to the saddle. The unstable arc (1+a/4,μ−a²) has a backward orbit converging to it. Their graph heights differ by μ−a². The proof uses actual one-step formulas along both trajectories.

Set t = g⁻ᵏ, q = c(ℓg)ᵏ and μ = t − cℓᵏ + t²M. On the input ball of radius 1/8 the affine substitution (1+t z₁, t(1+t z₂)) gives an actual return after k+1 steps with normalized coordinates

    (z₂/4, M − z₂² + q z₁).

For k ≥ 1, |q| ≤ 1/4 and |M| ≤ 1/64, the contraction proof gives a sink. A marker in the first coordinate proves its least period is k+1. Every phase stays in [−5/4,5/4]². `birth_windows` obtains an open parameter interval for each sufficiently large least period in every neighborhood of zero.

`SmoothQuadratic.lean` realizes the model with ℓ = 1/4, g = 2 and c = −2. It composes the linear saddle with four shears. Each is an explicit bijection. The family and inverse are jointly smooth. `QuadraticContact.lean` checks the saddle differential, common nonzero tangent, second normal derivative −2 and unfolding derivative 1.

`ExplicitBands.lean` gives closed bands with nonempty interior centered at t + 2t², of half-width t²/64, with t = 2⁻ᵏ. Every k ≥ 3 gives a least-period k+1 sink throughout the band. `LocalAttraction.lean` converts derivative contraction to local convergence in phase, including all intermediate iterates of a continuous map. The bands are pairwise disjoint. The proof leaves open which other sinks occur at the same parameters.

`QuadraticResidual.lean` proves a separate conditional theorem. If a dense set of parameters in a Baire space admits the exact two-branch normal form for affine conjugates of iterates, with open parameter reparametrizations and controlled intermediate trajectories, a dense Gδ has infinitely many localized sink orbits. The proof uses a lower bound on the least period under conjugation of an iterate. It does not impose a false equality between the period of a map and the period of its iterate. Density of such exact models is restrictive and is not established for the displayed smooth family. The nonlinear saddle construction above uses a separate perturbation argument.

## How the conditional interval theorem works

`Newhouse.newhouse_interval` uses two moving images of fixed compact frames. For each chart, upper and lower bounds M and m on its secant slopes give a thickness factor m/M. The product of the two adjusted bounds must exceed one at a base parameter, with strictly interleaved projected endpoints. Continuity of the product and endpoints preserves intersection in a neighborhood. The conclusion is an open interval containing the base parameter with residual coexistence, subject to the other hypotheses below. The base parameter itself need not be a point of infinite coexistence.

The state space is E × ℝ with the maximum norm. The parameter P may be an actual open interval represented as a subtype or a different Baire space. The hypothesis `StateC1` means joint continuity of the map and of its derivative in the state variable. No parameter derivative of the full map is used for continuation. The region U is open. Each orbit must be entirely inside U.

In the related criterion `Newhouse.newhouse_of_frames`, the critical and stable height ranges contain interleaved compact sets with a sufficient thickness product at every parameter. The height difference varies continuously in each argument. At each zero, a parameter path has nonzero derivative of the height difference. This yields dense contacts for any dense set G of labels.

At a contact with label in G, `Unfolding` asks for a patch and continuous corrections to the height function tending pointwise to zero, together with periods tending to infinity. For all sufficiently large indices, a root in the patch must give the following data.

* A true nonlinear return chart with inverse first derivatives, a local conjugacy, confinement of the orbit and a first-return section.
* A centered cross form on the chart ball, a scale 0 < e ≤ 1 and a fixed weight 0 < δ ≤ 1.
* A zero-centered remainder with derivative norm at most aₖ e on the input ball of radius e/(8δ), where aₖ ≥ 0 tends to zero. The linear coefficient satisfies δ‖v‖ ≤ 1/4.

These are significant hypotheses. The code proves existence of a root by the intermediate value theorem. The mean value inequality gives a secant bound. Rescaling yields a contraction with a fixed point in the interior. Derivative conjugacy and the itinerary yield a localized sink of the prescribed least period. Continuation makes each large-period region open. Baire category then produces a dense intersection on which the least periods are unbounded. A finite union of periodic orbits cannot have unbounded least periods.

The abstract leaf charts contain scalar data. A user applying this theorem must show that each required chart and return belongs to the dynamics of the same family. Without that link, a contact between scalar graphs carries no homoclinic implication.

## Two distinctions that matter

The contraction in `LocalSink` can be for a multiple of the least period. The proof of continuation uses the fact that iterates commute. Applying the shorter return to the new fixed point gives a second fixed point of the contracting return nearby. Uniqueness identifies the two. Finitely many strict inequalities exclude all earlier returns. The multiplier proof handles the same issue by passing to a power of the least-return derivative.

The conclusion of compact nesting is weaker than the residual conclusion. In `Renewal`, one has to build a smaller valid compact region inside each parent, preserving old sinks while a new longer period appears. Neither a sequence of disjoint windows nor a sequence of isolated parameters supplies this premise.

## Gap, distortion and contact results

### Gap criterion

For a nonempty compact subset of the real line, `NewhouseGap.Frame` records the two hull endpoints. A gap is a bounded complementary open interval with both endpoints in the set. `Thick K τ` requires distance at least τ times the gap width to the hull endpoints and to each gap of at least that width on either side. `thick_iff_bridges` identifies the same predicate via one bridge on each side of each gap.

`NewhouseGap.newhouse_gap_closed_hulls_ge` proves intersection when the hulls meet, neither set is contained in a gap of the other, and two positive thickness lower bounds have product at least one. Strictly crossed gaps yield strict descent in the sum of gap widths even at equality of the product. Under disjointness, compactness gives a positive separation. Each crossed gap must have at least that width, so finite packing rules out descent.

`HolonomyThickness.image_thick` proves that increasing charts with lower and upper secant constants m and M preserve at least the factor m/M in thickness. Width ordering can change. The proof bounds separation by the smaller of the two preimage widths. `persistent_intersection` gives a neighborhood of intersections from continuous endpoint motion, strict interleaving, and a nearby product bound. `difference_eq_interval` proves that the full hull difference occurs when the span of each set dominates the possible gaps of the other.

### Actual Cantor sets

`CantorRefinement.Presentation.perfect_of_mesh` and `nowhere_dense_of_mesh` prove the topological properties under uniform mesh decay. `RankedBridges.binary_thick` only compares the two children to the gap they flank at each subdivision. It allows later gaps to exceed earlier ones. `AffineCantor.any_exact_thickness` constructs perfect nowhere-dense compact sets with any prescribed positive thickness. `AffineCantor.full_difference_iff` gives the sharp transition at contraction ratio 1/3 for a symmetric two-branch set.

`SignedDistortion.ratio_transport` treats monotone inverse branches of either orientation. `FiniteBranchThickness.finite_branch_thick` derives the limit-set estimate for a finite alphabet from explicit first-level cut bounds. For two increasing branches, `DynamicalCantor.System.dynamical_thickness_ranked` uses uniform distortion without the earlier extra smallness condition on the product of distortion and contraction. `dynamical_cantor` proves perfectness and nowhere density.

### Quadratic contacts

`DynamicalCantor.System.dense_long_periodic` builds the forward map by inverting the two disjoint branches. Closing an itinerary gives a point in the actual limit set. Appending one right branch followed by N left branches excludes every positive period at most N. The resulting points are dense in the relative topology for each N.

`LeafHolonomy.OrderedLeaves.height_thick` uses a relative derivative bound on pairwise leaf separation, then transfers the bounds to the minima even when the minimizers vary. `LeafTangencies.LeafChart.crossing_of_derivative` derives a path crossing from a nonzero derivative of the scalar height difference along a parameter curve. `DynamicalContacts.robust_long_contacts` combines these ingredients. Given two scalar systems, ordered leaf families, identification of the critical and stable height charts, and parameter regularity and transversality, strict linkage and a strict distorted thickness margin at a single parameter give a neighborhood where quadratic contacts with two arbitrarily long least-period labels occur densely.

`DynamicalContacts.quadratic_closure` specializes to two middle-thirds systems, parabolas of height x and horizontal lines of height y + p. For every N the parameter closure of quadratic contacts between labels of least periods greater than N is exactly [−1, 1].

### Scope

The expanding maps and their least periods concern the scalar label systems. The chart results do not identify those systems and their leaves with the invariant sets and invariant manifolds of a given smooth ambient family. Such an identification and a return-map construction are needed before these contact statements imply ambient homoclinic tangencies and sinks.

### Link to the parameter theorem

`Newhouse.binary_interval` specializes the abstract interval theorem to two increasing binary inverse-branch systems. It derives thickness, label continuity and dense long-period labels. Its remaining dynamical assumption is a controlled unfolding for the given family at the specified height coincidences. `Newhouse.middle_thirds_interval` gives a separate criterion at the borderline product one. A state-C¹ family with the required controlled returns at the specified middle-thirds contact parameters has residual coexistence on the entire open interval (−1, 1). Neither conditional theorem constructs those returns in a specific ambient diffeomorphism.

## Symbolic dynamics and explicit models

### What the models establish

* `CrossHorseshoe` builds a two-sided code by contracting the space of bounded sequences in the uniform metric. Agreement on longer finite blocks controls the central coordinate exponentially. `OneSidedLeaves` builds stable and unstable graphs and proves uniqueness of their intersection.
* `ReturnHorseshoe` constructs the two inverse strips of a quadratic map with the specified perturbation bounds. `ShiftDynamics` proves that the full trajectories, equipped with the product topology, are homeomorphic to the full binary shift. The compact set obtained by evaluating at time zero is invariant. Every positive integer occurs as a least period, and the periodic points of least period greater than any fixed threshold are dense. This result does not classify their stability. The homeomorphism concerns trajectories because the ambient map may identify distinct pasts.
* `TentSurvivor` and `TentThickness` prove the induced inverse-branch identity for the survivor set, classify its gaps, and prove that the largest admissible thickness bound is exactly 2^N − 1. The calculation includes a gap whose bridge attains the bound.
* `NearCriticalHorseshoe` realizes the perturbed induced equations on a padded interval. `SurvivorLeaves` identifies every fixed-base transversal of its stable graphs with a product of finite alphabets. If each angular error has modulus at most ε, every point of a transversal lies within ε of the exact survivor set and conversely. At zero error each transversal equals the survivor set. General angular errors can depend on the stable coordinate.
* `TransversalContacts` uses the gap lemma to compute the full difference interval of two such exact transversals. Under angular errors bounded by ε it proves a two-sided approximation bound of 2ε. This bound alone does not prove thickness or interval containment for the perturbed sets.
* `MovingSections` realizes exact motion of the transversals by perturbing branch j by d + 2d/r(j), where r(j) = 2^(−j). It proves an explicit open interval of admissible parameters and exact coincidence for every parameter there. `AsymptoticSections` proves that orbits with a constant future tail converge to the corresponding branch fixed point. For any prescribed pair of branch fixed points, a dense subset of that interval admits a common point of their two stable sets. These are stable sets for two different induced models.
* `FirstHorseshoeSlope`, `NearCriticalSlope` and `LeafTransport` give derivative comparison estimates for the two models. The gap recurrence follows from the map equations and the choice of base sequence from an actual forward orbit. The derivative bounds and derivative recurrence remain explicit hypotheses.

### Scope

A homoclinic tangency requires the stable and unstable manifolds of an actual saddle of one map to make contact. The stable-set coincidence calculation uses two related return models. The two induced models alone give no such realization. The separate folded horseshoe construction does realize its two plaque families in a single smooth map. The existence of many periodic points in the two-strip model also does not imply the existence of many sinks.

## Mathematical references and provenance

* S. E. Newhouse, [Diffeomorphisms with infinitely many sinks](https://users.math.msu.edu/users/newhous7/Papers/PDF/Diffeomorphisms-with-infinitely-many-sinks.pdf), Topology 13 (1974), 9–18. This is the classical target theorem.
* S. V. Gonchenko, L. P. Shil'nikov and D. V. Turaev, [Dynamical phenomena in systems with structurally unstable Poincaré homoclinic orbits](https://labs.ni.gsu.edu/ashilnikov/lp/lp_papers/chaos1996.pdf), Chaos 6 (1996), 15–31. Compare the normal forms and Theorem 8.
* The relative construction first appeared in the 111-module project, extending an earlier 64-module project. The original standalone material contained 37 draft modules. Historical draft status notes, unrelated application data and old binary archives are excluded.
