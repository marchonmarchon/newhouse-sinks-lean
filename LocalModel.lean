import ChartDensity
import ChartModel
import BigChart
import SmoothLocalization
noncomputable section
open Set Filter Topology Function Metric LocalPerturbation ClassicalNewhouse1996
open scoped Manifold ContDiff
namespace Newhouse.ManifoldTarget
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [T2Space M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {r : ℕ} {c : OpenPartialHomeomorph M E} {V K : Set E}

open Newhouse.Localization

/-- One fixed global model. Robustness is tested for changes supported
in *any* fixed compact set. The neighborhood may depend on that set. -/
def LocalModel (r : ℕ) (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] : Prop :=
  ∃ (B : CrDiffeo r E) (V : Set E), IsOpen V ∧ IsCompact (closure V) ∧
    (∀ K : Set E, IsCompact K → Join K id (⇑B)) ∧
    ∀ K : Set E, IsCompact K → ∀ᶠ F : CrDiffeo r E in 𝓝 B,
      (∀ x ∉ K, F x = B x) → Nonempty (PassData F V)

theorem LocalModel.conclusion (M : Type*) [TopologicalSpace M] [T2Space M] [Nonempty M]
    [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    (H : LocalModel r E) (hr : 1 ≤ r) : Conclusion r E M := by
  obtain ⟨B,V,ho,hv,hjoin,hpass⟩ := H
  obtain ⟨R,hR⟩ := hv.exists_bound_of_continuousOn (continuous_id (X := E)).continuousOn
  let a := max 1 (R+1)
  have ha : 0 < a := lt_max_of_lt_left zero_lt_one
  have hin : closure V ⊆ ball (0:E) a := by
    intro x hx
    rw [mem_ball,dist_zero_right]
    exact lt_max_of_lt_right (lt_add_of_le_of_pos (hR x hx) zero_lt_one)
  let χ : ContDiffBump (0:E) := ⟨a,a+1,ha,by linarith⟩
  let K := closedBall (0:E) χ.rOut
  have hk : IsCompact K := isCompact_closedBall _ _
  obtain ⟨P,S,_,hp,hi,hfix,he⟩ := hjoin K hk
  have hS := isCompact_closedBall (0:E) S
  obtain ⟨c,hc,hsub⟩ := big_chart M _ ((hS.union hk).union (hk.image B.homeo.continuous))
  have hs : closedBall (0:E) S ⊆ c.target := fun _ hx => hsub (Or.inl (Or.inl hx))
  have hK : K ⊆ c.target := fun _ hx => hsub (Or.inl (Or.inr hx))
  have hB : B '' K ⊆ c.target := fun _ hx => hsub (Or.inr hx)
  obtain ⟨f,hf,_⟩ := exists_lift hc hs hS P (contDiff_infty.mp hp r) (contDiff_infty.mp hi r) hfix
  have hstep (x : E) (hx : x ∈ K) : f (c.symm x) = c.symm (B x) := by
    rw [hf,paste_symm (hK hx)]
    exact congrArg c.symm (he x hx)
  obtain ⟨U,hU,hfU,G,hG,h0,hm⟩ := exists_bump_model hr hc χ hK B hB f hstep
  obtain ⟨W,hW,hw,hBW⟩ := mem_nhds_iff.mp (hpass K hk)
  let A := G ⁻¹' W
  have hA : IsOpen A := hw.preimage hG
  let Z : Set (Maps r E M) := Subtype.val '' A
  have hZ : IsOpen Z := hU.isOpenMap_subtype_val A hA
  have hfZ : f ∈ Z := ⟨⟨f,hfU⟩,show G ⟨f,hfU⟩ ∈ W by rw [h0]; exact hBW,rfl⟩
  have hZU : Z ⊆ U := image_subset_iff.mpr (fun t _ => t.property)
  let j : Z → U := inclusion hZU
  have hj : Continuous j := continuous_inclusion _
  have hjA (s : Z) : j s ∈ A := by
    obtain ⟨t,ht,he'⟩ := s.property
    rwa [show j s = t from Subtype.ext he'.symm]
  have haK : closedBall (0:E) a ⊆ c.target :=
    (closedBall_subset_closedBall χ.rIn_lt_rOut.le).trans hK
  apply of_supported_passes hr hZ ⟨f,hfZ⟩ (hG.comp hj) (c := c) (V := V) _
    (hin.trans (interior_maximal ball_subset_closedBall isOpen_ball)) haK (isCompact_closedBall _ _)
  · exact fun t => hW (hjA t) (hm (j t)).2
  · exact fun t => ⟨hc,ho,((subset_closure.trans hin).trans ball_subset_closedBall).trans haK,
      fun x hx => ((hm (j t)).1 x (ball_subset_closedBall (hin (subset_closure hx)))).1⟩

end Newhouse.ManifoldTarget
