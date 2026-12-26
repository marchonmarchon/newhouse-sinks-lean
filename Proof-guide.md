# Proof guide

The main route runs from `FlexRegion` through `GraphAmbient` and `LocalModel` to `ClassicalTheorem`. The stronger conclusion for the planar map also has a direct proof. This guide uses unqualified file names for the Lean modules at the project root.

## Continuing the two strips

For every finite r ≥ 2, `LinkedHorseshoe.Flex.eventually_good` gives a neighborhood of an explicit planar diffeomorphism in the compact-open Cʳ topology. Every map in this neighborhood admits contracting cross equations on P = [−0.0001, 1.0001]. Both strips and the quadratic gate may change under perturbation.

* `FlexMap.lean` constructs the base map by composing the diagonal saddle with four smooth shears. The cutoffs leave room around both closed slabs, where the map agrees locally with (x,y) ↦ (s + x/3, (5/2)(y − t)) for (s,t) = (0,0) or (2/3,3/5). On a neighborhood of P × [0.45,0.55] the map is exactly (1/2 − u, x − 1/2 + u²) with u = (5/6)(y − 1/2).
* `FlexJets.lean` proves `eventually_jets`. It uses compact control of derivatives through order two to bound the values and first derivatives and to bound the Lipschitz constant of the derivative on each slab.
* `FlexCross.lean` uses tolerance 10⁻⁵. For fixed (x,y′) ∈ P², the intermediate value theorem finds y within 10⁻⁵ of t + 2y′/5 with F(x,y) = (x′,y′). The derivative bounds on the convex slab give a Lipschitz constant of 1/2 for each mixed coordinate x′, y as a function of (x,y′).
* `FlexForward.lean` integrates the derivative along each source segment. Its average takes source differences exactly to image differences and equals the derivative on the diagonal. The derivative Lipschitz bound controls simultaneous variation of both endpoints.
* `FlexInverse.lean` bounds the inverse operator norm by four and the Lipschitz constant of inversion by sixteen. `FlexSecants.lean` uses coordinate exchange and inversion to obtain the reverse field. `Good.fields` supplies both fields with their required 1/5000 bounds, diagonal derivative identity and cancellation. `Good.reverse_forward` proves cancellation for distinct endpoints as well.
* `FlexOrbit.lean` proves `Good.orbit_paths` for the finite orbit segments of `FlexWord.lean`. The products are derivatives of actual iterates. At every fixed distance from the corresponding endpoint, the forward and reverse operators converge to those of the prescribed infinite trajectories. The reverse products transport the normalized expanding vector back along the segment.

These results supply the local continuation and secant estimates. The Cantor thickness, tangency and sink arguments use separate lemmas.

### Distortion under arbitrary finite prefixes

`FlexCone` and `FlexProduct` transport directions through sequences of secant operators. The vertical expansion depends on the slope of the transported vector. The proof therefore bounds both the change of slope and the accumulated error in the product of successive vertical factors. `FlexCompare` proves a lower comparison factor of 0.996 in either order, for moving the base coordinate and for changing both tails after a common prefix. These bounds are uniform in prefix length.

In `FlexHolonomy`, a gap measured at a different base coordinate is bounded between 0.99 and 1.011 times its original size. Theorem `Field.gap` in `FlexCylinders` scales the gap after adding a prefix by its own vertical expansion. The resulting quantity is between 0.989 and 1.012 times the gap before the prefix. Combining these comparisons gives the four-point estimate used to control the widths of the surviving intervals relative to their neighboring gaps.

`FlexLimit` proves uniqueness of a slope whose forward linearized trajectories stay bounded. If two distinct slopes remained bounded their difference would contradict exponential expansion of a vertical vector. Compactness and this uniqueness give convergence when the matrices at each fixed time converge. `FlexDerivative` applies the result to secants of a single leaf.

### Distorted binary transversals

Import `FlexTree` and open `LinkedHorseshoe.Flex`. For a coding
`L : Code → ℝ`, the structure `Control ρ L` asks for exponential decay
of common-prefix diameters, preservation of order under prefixes, a
four-point distortion factor of 21/20, and estimates on the first two
branches. Both inner endpoints must be controlled. Containment in two
intervals alone would allow arbitrarily thin Cantor sets.

For `h : Control ρ L`, `h.frame` has carrier `Set.range L` and endpoints
at the constant codes. The proofs derive continuity and injectivity,
build the interval presentation and identify its limit set. Theorems
`h.thirds_thick` and `h.fifths_thick` give thickness lower bounds 9/10
for ρ = 1/3 and 9/5 for ρ = 2/5. Their product is 81/50.

`FlexPlacement` derives the four endpoint estimates in both time directions
from the affine strip approximation. The recurrence is applied twelve
times to each constant code. This also yields separation of at least
19/100 at the first differing bit.

### Curved plaques in a perturbed gate

`FlexGate` proves `LinkedHorseshoe.Flex.gate_contact` for a Cʳ
diffeomorphism with r ≥ 1, the estimates in `Good`, and the two labeled
families in `Flex.Plaques`. The proof minimizes the actual output height
minus the other plaque's height at the actual output abscissa. The
coupled gap lemma gives a zero of this minimum. Differentiation then
gives equality of the transported unstable and stable tangent directions.
The result locates the contact inside the gaps of the two pairs of strips.

`FlexLamination` proves `Field.plaques`. The first derivative of a
leaf is obtained as the limit of difference quotients. The forward
linearized products applied to the tangent vector stay in the unit
ball. Label ordering, thickness and the secant estimates follow from
the placement and distortion estimates for the same cross form.

### Finite passages with independent symbolic tails

Import `FlexWord` and open `LinkedHorseshoe.Flex`. The theorem
`finite_passages` constructs a finite segment for each length n, with
independently prescribed forward and backward codes. At each fixed
distance from the entrance or exit, its position converges to the
corresponding point on the coded leaf and its symbol eventually agrees
with the chosen code. The reversed segment uses the dual cross system
and swaps the two coordinates.

`finite_passages_with_ends` also records the exact initial horizontal
and final vertical coordinates. A constant terminal branch imposes
the second boundary condition in the contraction problem.
`finite_cylinder` bounds the position error at time i by D kᵐ if
the equations agree up to time i + m. `Good.realizes_segment` identifies
the segment with iterates of the physical map given the strip identities.
These conclusions concern finite trajectories. Closing an orbit and
controlling its derivative require additional arguments.

### Derivative products

In `FlexRank`, `Path.rank` splits a finite derivative product into an
explicit rank-one map and a contracting remainder. It bounds the
remainder by 0.41ⁿ and its product with the vertical expansion by
0.9ⁿ. The mixed bound uses the stronger slab hypothesis `Good.first`.
The coarser cone condition alone would allow diagonal entries 0.4 and 3,
whose product exceeds 1. The proof obtains a horizontal rate of 0.34
and a vertical upper bound of 2.55. `Path.reverse_bound` gives a unit
bound along the whole normalized vertical trajectory.

### Closing a nonlinear return

`Good.bounded_pass` in `FlexRegion` constructs separated orbits in the actual diffeomorphism. The limiting orbit enters through a gap, so the intermediate iterates miss one fixed open neighborhood of the landing. The expanding coefficient has absolute value at most 3ⁿ. This bound survives restriction to a moving graph, where it is needed to control transverse errors.



`protected_birth` gives perturbations in the full Cʳ topology whose least period is n+1 in this construction. Avoidance of the support on intermediate steps excludes every shorter return. The small derivative of the second return implies the required strict spectral inequalities. Sink persistence and the Baire argument in `plane_newhouse` then give unbounded sink periods at one and the same map for every map in the dense intersection.

## Compactly supported realization

The folded model has a global smooth realization that is the identity outside a closed ball. The realization can match the model on an arbitrarily large compact set. In particular, the two strips and the quadratic gate keep all their formulas on neighborhoods of the closed rectangles.

* `SmoothLocalization.lean` works in any finite-dimensional real normed space. Fix a parameter p in a jointly smooth family f and a compact set K. Choose a smooth bump χ equal to one on fₚ(K). For q near p the displacement x ↦ χ(x)(f_q(fₚ⁻¹(x)) − x) has derivative norm at most 1/2. This follows by compactness of the bump's supporting ball, since the derivative is jointly continuous and vanishes at p. Adding the displacement to the identity gives a global smooth diffeomorphism. The parameters reachable by such changes form a clopen set, so connectedness gives the full family. The proof requires a smooth inverse for each fixed parameter.
* `DilationIsotopy.lean` handles a diffeomorphism h equal to the identity near zero. The family x ↦ t⁻¹h(tx) extends smoothly through t = 0 by the identity. Near each point (0,x) this formula already equals x whenever t ≠ 0.
* `FlexSupport.lean` joins the positive saddle diagonal to the identity by positive polynomial factors. Composing the folded map with the inverse diagonal leaves the four shears, whose composition equals the identity near zero. Applying the dilation argument to the shears and composing both supported changes gives `supported_on` and `supported_base`.
* `FlexApprox.lean` chooses representatives agreeing on expanding balls. Each compact set eventually lies inside those balls, so every derivative agrees there. The representatives converge in the compact-open Cʳ topology. Theorem `supported_in_nhds` gives exact agreement on the closed ball of radius three in any prescribed neighborhood of the base map. Theorem `supported_germ` expresses this as equality of germs throughout the closed ball of radius two.

## Invariant graphs for a strongly contracting extension

Write the ambient map on the plane times a finite-dimensional normed space as F(x,y) = (A(x),0) + e(x,y), where A is a planar diffeomorphism. The norm on the product is the maximum norm. Suppose the inverse of A and the derivative of A have Lipschitz constants at most L, with L ≥ 4. The value of e has norm at most ε on ‖y‖ ≤ 1. Its derivative has norm and Lipschitz constant at most ε everywhere. The sufficient smallness condition used here is 1000 L⁴ ε ≤ 1.

* `GraphData.lean` records these hypotheses and the class of C¹ graphs g whose values, derivatives and derivative Lipschitz constants are bounded by one.
* `GraphHorizontal.lean` writes the horizontal map H(x) = F(x,g(x))₁ in the coordinate A(x). Its displacement from the identity is Lε-Lipschitz. Hence H is a C¹ diffeomorphism with inverse Lipschitz constant at most 2L.
* `GraphDifferentials.lean` bounds the derivative of the vertical coordinate V(x) = F(x,g(x))₂ by ε. The derivatives of H and V have Lipschitz constants at most 2L and 2ε. `GraphInverse.lean` bounds the Lipschitz constant of the derivative of H⁻¹ by (2L)⁴.
* `GraphSequence.lean` proves that the image graph V ∘ H⁻¹ belongs to the same class. For two input graphs, compare both image points at one input abscissa. Their horizontal and vertical differences are each bounded by ε times the original gap. Moving along the second image graph costs at most the horizontal difference. The transform contracts uniform distances by at least a factor of two.
* `GraphLimit.lean` identifies the derivative of a pointwise limit using uniform quadratic Taylor bounds and compactness of the ball of linear maps. `GraphInvariant.lean` passes the exact image identities to the limit. The resulting graph is C¹ with Lipschitz derivative.
* `GraphLocal.lean` realizes the product of the planar core with a positive transverse contraction on any prescribed compact set. Positive diagonal maps handle the linear part, and dilation localizes the remaining map, which agrees with the identity near zero.

The global derivative bounds concern the auxiliary model used for the graph transform. Compact localization prescribes the map on a compact region and gives no such bound outside that region.

### Why global estimates are available

`core_exists` supplies a planar diffeomorphism A with bounded inverse derivative and bounded second derivative. Choose ε ≤ 10⁻⁶ satisfying the graph-transform bound, then choose 0 < δ ≤ ε/2. Set B(x,y) = (A(x), δy). For any fixed compact K, `uniform_change` gives global control of a sufficiently small perturbation F − B which vanishes off K. Inside K this follows from compact jet tests. Outside K all derivatives vanish because the complement is open. The mean value estimate gives the global Lipschitz bound for the first derivative. In `product_estimates`, adding the linear term (0, δy) gives the bounds relative to the collapsed map.

`graph_error` bounds the value and derivative errors for the induced planar map relative to A by ε, and the derivative Lipschitz error by 2ε. The latter term includes the change in derivative of the graph. Therefore `graph_jets` recovers the planar estimates even though the graph was only proved C¹ with Lipschitz derivative. `ambient_graph_pass` combines these results with the lifted derivative estimate.

### Lifting a long pass to a normally contracting graph

Import `GraphRank`. The theorem `Newhouse.ManifoldTarget.lift_graph_pass`
takes a pass of the induced C¹ base diffeomorphism and lifts it to a
pass of the original product diffeomorphism. It applies to any complete
real normed base, including the plane. The graph and its derivative
have norm at most 1, the derivative of the inverse base map has norm at
most L ≥ 4, and the derivative along vertical vectors has norm at most
1/(10L) times the vector norm. The expanding coefficient of the base
profile must be eventually bounded by C·3ⁿ in absolute value.

The proof uses a finite-time projection, obtained by applying the full
derivative, projecting horizontally, and pulling back by the inverse
base derivative. `GraphLift.Data.proj_dist` bounds the change under
truncation at m by (1/5)ᵐ uniformly in the starting point. This gives
a limiting projection even as the entrance point varies. Each finite
projection undoes the tangent embedding exactly. The induced splitting
of the ambient derivative has a normal remainder of norm at most
2·(1/5)ⁿ, so its product with the expanding coefficient also tends to
zero. The entrance region lifts to a cylinder. Invariance and the
tangent identity transport the contact, the tangency and orbit avoidance.

`PassConjugacy` provides `PassData.conjugate`, transferring the data to
a linearly conjugate system on an arbitrary real normed space. This
uses the two constant changes of coordinates for the exit tangent and
entrance covector. The expanding coefficients remain unchanged.

## From the local model to the manifold

### Fitting a compact model into a chart

`Newhouse.ManifoldTarget.big_chart` in `BigChart` places any prescribed
compact subset of the real normed model space inside a chart target on
a nonempty smooth manifold. The proof shrinks the compact set into a
neighborhood of a chart point and postcomposes that chart by the inverse
affine change of coordinates. `enlarge_chart` proves that the chart source
stays unchanged and the enlarged chart belongs to the maximal smooth
atlas. This step needs neither compactness of the manifold nor finite
dimensionality of the model space.

### Continuous chart representatives

Import `ChartModel` and open `Newhouse.ManifoldTarget`.
For finite-dimensional real model spaces and any integer r ≥ 1,
`exists_chart_model` produces an open neighborhood U of a manifold
diffeomorphism f and a continuous family G of global Euclidean
Cʳ diffeomorphisms. Its input is a chart in the maximal smooth atlas
and a Euclidean diffeomorphism B agreeing with f in that chart on the
closed ball of radius 3. Both the ball and its image under B must be in
the chart target. The output satisfies G(f) = B and the chart formula
for every nearby map on the ball of radius 2.

`exists_bump_model` works for a bump at any center. On the inner closed
ball the representatives agree exactly with the chart expression and
land inside the chart target. Outside the outer closed ball they equal B.

The construction multiplies the displacement of B⁻¹ composed with the
local coordinate map by the bump. `Representative.chartJets` proves
joint continuity of each coordinate derivative in the map and point.
`JetAt.prodMk` and `JetAt.comp` preserve it for the displacement and for
the final composition with B. The first derivative is uniformly small
near f by compactness. `eventually_small_diffeo` gives the global inverse
and its finite regularity. The same jet calculation proves continuity
in the full compact-open Cʳ topology. The construction allows arbitrary
nearby manifold diffeomorphisms. It does not require a choice of
continuously varying inverses or a global Baire hypothesis.

### Supported perturbations on a manifold

Import `LiftedBirth` and open `Newhouse.ManifoldTarget`. All chart
results work on Hausdorff smooth manifolds modeled on a finite-dimensional
real normed space. They do not require global compactness.

* `exists_lift` extends a Euclidean Cʳ diffeomorphism supported on a compact
  subset of the chart target to a global manifold diffeomorphism. Its
  inverse extends the Euclidean inverse. Both maps fix the complement
  of the transported compact set.
* `tendsto_of_joint` proves convergence in the topology generated by
  compact forward jet tests in arbitrary chart pairs. It uses joint Cʳ
  regularity in the parameter and the state, only near the base parameter.
  `Lift.tendsto_post` and `Lift.eventually_continuous` apply it to
  postcomposition by supported affine corrections with a fixed bump.
* `Lift.realize` realizes the corrected Euclidean model in any prescribed
  neighborhood inside an open family. It gives agreement on the part of the
  working region whose original image belongs to the chart target.
  Connectedness of the small parameter ball keeps the chosen continuous
  local representatives in that target. This avoids a uniform margin
  assumption on all intermediate landings.
* `birth_near_pass` gives sinks of every sufficiently large exact least
  period arbitrarily near a map admitting a separated pass.
  `of_lifted_passes` proves the manifold conclusion with no local extension
  hypothesis. It requires the limiting landing to belong to the chart
  target. In `of_interior_passes` that follows from containment of the
  closure of the working region in the chart target.

### Perturbations supported in a chart

`ChartAction` proves `Newhouse.ManifoldTarget.continuous_action` at every
supported Euclidean diffeomorphism. Fix a Cʳ manifold diffeomorphism f,
an atlas chart c and a compact subset K of its target. The parameter space
`Support r K` consists of Cʳ Euclidean diffeomorphisms fixing every point
outside K, with the subspace topology of compact-open forward jets. The
map `action` lifts such a change of coordinates to the manifold and
postcomposes f by that lift. The manifold uses the topology generated by
the compact chart tests in `CompactManifold`. The model space is finite
dimensional. The manifold is Hausdorff and smooth. No compactness of the
manifold itself is required for this continuity result.

The ingredient in `ChartJets` is `JetAt.comp`. It proves joint continuity
of the partial jets of a composition using the finite Faà di Bruno
formula with a purely topological parameter space. Inside the chosen
chart this applies to the coordinate changes, the parameter map and f.
Outside the chart every lift agrees with the identity on a common
neighborhood because the support is compactly contained in the chart.

### Obtaining the dense intersection

The theorem `of_supported_passes` in `ChartDensity` avoids assuming that the entire manifold diffeomorphism space is Baire. On the open set of manifold maps, use open conditions asserting existence of a local sink of least period greater than N. To prove density of their intersection, fix any map in that set and any open neighborhood of it. Postcompose by coordinate changes supported on a fixed compact neighborhood K of the working region. Their parameter space is closed in the Euclidean diffeomorphism space and is Baire by the Gδ embedding argument in `support_baire`. The preimage of the open region is open and contains the identity.

The theorem `action_post` keeps the perturbation inside the space of supported changes. `birth_along_action` creates sinks of arbitrarily large least period on its open preimage. Applying Baire there and mapping the selected point back proves density in the chosen neighborhood of the original manifold map. Finally `Patch.infinite` transfers infinitely many distinct Euclidean sink orbits to distinct manifold orbits.

### Quantifier order

`LocalModel` supplies one center B and one working region V. The center is realizable by a compactly supported smooth diffeomorphism on any prescribed compact set. For each fixed compact support K, all sufficiently close maps equal to B off K have the required passes. `LocalModel.conclusion` first fixes a bump and a chart, then chooses the neighborhood. The representatives of **all** nearby manifold maps agree with B off the bump. Thus the support condition is imposed only on the auxiliary representatives.

`LocalModel.change` transports this construction along any continuous linear equivalence. `model_all` chooses the complementary dimension dim E − 2 and uses equality of finite ranks. The case dim E = 2 is included. `newhouse_open` applies the construction to the chart-test topology, and `newhouse` specializes it to the compact target.

### Reading the expanded theorem

`examples/Classical.lean` gives the statement
`NewhouseClassical.classical_sink_cycles`. The hypotheses describe a
nonempty compact Hausdorff smooth manifold without boundary, modeled
on a finite-dimensional real normed space of dimension at least two,
and an integer regularity r ≥ 2. The conclusion quantifies a nonempty
open set of Cʳ diffeomorphisms and a countable family of relatively open
dense sets with dense intersection. For each map in the intersection it
selects pairwise disjoint periodic orbits, records the positive least
period of each, and gives the complex eigenvalue test in real coordinates
for the derivative of the least return. The manifold and model space can
belong to different Lean universes.
