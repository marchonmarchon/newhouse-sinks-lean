import ChartDensity
import FlexNeighborhood
import ChartModel
noncomputable section
open Set Filter Topology Function Metric LocalPerturbation ClassicalNewhouse1996
open scoped Manifold ContDiff
namespace Newhouse.ManifoldTarget
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [T2Space M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {r : ℕ} {c : OpenPartialHomeomorph M E} {V K : Set E}

/-- Transfer robust passes near a chart representative to the full
diffeomorphism space. The representative need only agree on the ball. -/
theorem of_local_passes (hr : 1 ≤ r)
    (hc : c ∈ IsManifold.maximalAtlas 𝓘(ℝ,E) ∞ M)
    (hk : closedBall (0:E) 3 ⊆ c.target) (B : CrDiffeo r E)
    (ho : IsOpen V) (hv : closure V ⊆ ball (0:E) 2)
    (hpass : ∀ᶠ F in 𝓝 B, Nonempty (PassData F V))
    (hb : B '' closedBall (0:E) 3 ⊆ c.target)
    (f : Maps r E M) (hf : ∀ x ∈ closedBall (0:E) 3, f (c.symm x) = c.symm (B x)) :
    Conclusion r E M := by
  obtain ⟨U,hU,hfU,G,hG,h0,hstep⟩ := exists_chart_model hr hc hk B hb f hf
  obtain ⟨W,hW,hw,hBW⟩ := mem_nhds_iff.mp hpass
  let A := G ⁻¹' W
  have hA : IsOpen A := hw.preimage hG
  let Z : Set (Maps r E M) := Subtype.val '' A
  have hZ : IsOpen Z := hU.isOpenMap_subtype_val A hA
  have hfZ : f ∈ Z := ⟨⟨f,hfU⟩,show G ⟨f,hfU⟩ ∈ W by rw [h0]; exact hBW,rfl⟩
  have hZU : Z ⊆ U := image_subset_iff.mpr (fun t _ => t.property)
  let j : Z → U := inclusion hZU
  have hj : Continuous j := continuous_inclusion _
  have hjA (s : Z) : j s ∈ A := by
    obtain ⟨t,ht,he⟩ := s.property
    rwa [show j s = t from Subtype.ext he.symm]
  have hK : closedBall (0:E) 2 ⊆ c.target :=
    (closedBall_subset_closedBall (by norm_num : (2:ℝ) ≤ 3)).trans hk
  apply of_supported_passes hr hZ ⟨f,hfZ⟩ (hG.comp hj) (c := c) (V := V) _
    (hv.trans (interior_maximal ball_subset_closedBall isOpen_ball)) hK (isCompact_closedBall _ _)
  · exact fun t => hW (hjA t)
  · exact fun t => ⟨hc,ho,((subset_closure.trans hv).trans ball_subset_closedBall).trans hK,
      fun x hx => hstep (j t) x (hv (subset_closure hx))⟩

open QuadraticBirth LinkedHorseshoe.Flex

/-- The Newhouse existence theorem on smooth boundaryless surfaces.
No affine restrictions, parameter family, tangency, or Baire hypothesis. -/
theorem surface_newhouse (M : Type*) [TopologicalSpace M] [T2Space M] [Nonempty M]
    [ChartedSpace Plane M] [IsManifold 𝓘(ℝ,Plane) ∞ M]
    {r : ℕ} (hr : 2 ≤ r) : Conclusion r Plane M := by
  obtain ⟨c,hc,hk,B,hpass,hb,f,hf⟩ := exists_surface_base M hr
  exact of_local_passes (by omega) hc hk B open_region region_inside hpass hb f hf

theorem classical_surface (M : Type*) [TopologicalSpace M] [T2Space M] [Nonempty M]
    [CompactSpace M] [ChartedSpace Plane M] [IsManifold 𝓘(ℝ,Plane) ∞ M] :
    ClassicalTarget Plane M :=
  fun _ _ hr => surface_newhouse M hr


end Newhouse.ManifoldTarget
