import ModelTransport
import GraphCenter
import GraphLocal
import GraphAmbient
import ProductControls
noncomputable section
open Set Filter Topology Function Metric LocalPerturbation ClassicalNewhouse1996
open scoped Manifold ContDiff
namespace Newhouse.ManifoldTarget
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [T2Space M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {r : ℕ} {c : OpenPartialHomeomorph M E} {V K : Set E}

/-!
# Diffeomorphisms with infinitely many sinks

This is the finite-regularity existence statement for arbitrary real
model spaces of dimension at least two. Transverse variables may couple
to both coordinates of the original planar example. The local graph
and its induced planar map depend on the perturbed diffeomorphism.
-/
open QuadraticBirth LinkedHorseshoe.Flex

theorem product_model (Y : Type*) [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [FiniteDimensional ℝ Y] {r : ℕ} (hr : 2 ≤ r) : LocalModel r (Plane × Y) := by
  obtain ⟨A,L,hA⟩ := core_exists
  obtain ⟨ε,δ,he,hε,hs,hd,hd',hde⟩ := choose_constants hA.large
  obtain ⟨B,hB⟩ := hA.product_diffeo (Y := Y) r hd
  refine ⟨B,region ×ˢ ball (0:Y) (3/2),open_region.prod isOpen_ball,compact_tube,?_,?_⟩
  · intro K hK
    rw [show (⇑B) = (fun z : Plane × Y => (A z.1,δ • z.2)) from funext hB]
    exact hA.join_product hd hd' hK
  · intro K hK
    filter_upwards [product_estimates hr B hB hA.large hA.inv hA.alp he hs hd hde hK] with F hF
    exact fun h => ambient_graph_pass (hF h) hA.agrees hε

/-- The local construction works in every finite-dimensional real model space
of dimension at least two, including the case of a zero-dimensional complement. -/
theorem model_all (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (hd : 2 ≤ Module.finrank ℝ E) {r : ℕ} (hr : 2 ≤ r) :
    LocalModel r E := by
  obtain ⟨e⟩ := split_model E hd
  exact (product_model _ hr).change (by omega) e

/-- Compactness of the manifold can be dropped for the compact-open
topology specified by the chart tests. -/
theorem newhouse_open (E M : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [T2Space M] [Nonempty M]
    [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] (hd : 2 ≤ Module.finrank ℝ E)
    {r : ℕ} (hr : 2 ≤ r) : Conclusion r E M :=
  (model_all E hd hr).conclusion M (by omega)

/-- The original compact-manifold target. -/
theorem newhouse (E M : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [T2Space M] [Nonempty M] [CompactSpace M]
    [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] : ClassicalTarget E M :=
  fun hd _ hr => newhouse_open E M hd hr


end Newhouse.ManifoldTarget
