import StripBase
import ChartAction
import SupportedLift
noncomputable section
open Set Filter Topology Function Metric LocalPerturbation ClassicalNewhouse1996
open scoped Manifold ContDiff
namespace Newhouse.ManifoldTarget
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [T2Space M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {r : ℕ} {c : OpenPartialHomeomorph M E} {V K : Set E}

theorem support_closed (r : ℕ) (K : Set E) : IsClosed (Support r K) := by
  have he : Support r K = ⋂ x, ⋂ _ : x ∉ K, {g : CrDiffeo r E | g x = x} := by
    ext g
    simp only [Support, mem_setOf_eq, mem_iInter]
  rw [he]
  refine isClosed_iInter fun x => isClosed_iInter fun _ => isClosed_eq ?_ continuous_const
  exact CrDiffeo.continuous_eval.comp (continuous_id.prodMk continuous_const)

open TopologicalSpace in
theorem support_baire (hr : 1 ≤ r) (K : Set E) : BaireSpace (Support r K) := by
  haveI : IsCompletelyMetrizableSpace (CrDiffeo.JetSpace r E) :=
    IsCompletelyMetrizableSpace.of_completeSpace_metrizable (X := CrDiffeo.JetSpace r E)
  haveI : IsCompletelyMetrizableSpace (CrDiffeo.Limits r E) :=
    isClosed_closure.isCompletelyMetrizableSpace
  exact LinkedHorseshoe.closed_subspace_baire CrDiffeo.embedding_embed
    (CrDiffeo.isGδ_range_embed hr) (support_closed r K)

def unitChange (r : ℕ) (K : Set E) : ↥(Support r K) :=
  ⟨⟨Homeomorph.refl E,contDiff_id,contDiff_id⟩,fun _ _ => rfl⟩

variable (hc : c ∈ IsManifold.maximalAtlas 𝓘(ℝ,E) ∞ M)
    (hK : K ⊆ c.target) (hk : IsCompact K) (f : Maps r E M)

omit [FiniteDimensional ℝ E] in
theorem action_unit : action hc hK hk f (unitChange r K) = f := by
  apply congrArg Maps.mk
  refine DFunLike.ext _ _ fun x => ?_
  change action hc hK hk f (unitChange r K) x = f x
  rw [action_apply]
  change paste c id (f x) = f x
  rw [paste_id]
  rfl

/-- A chart perturbation of the parameter can be realized by moving in
any prescribed relative neighborhood of the current supported change. -/
theorem action_post {A : Set ↥(Support r K)} (hA : IsOpen A)
    (p : A) {W : Set A} (hW : IsOpen W) (hp : p ∈ W)
    {q : E} {χ : ContDiffBump q} (hz : Lift.Zone c χ) (hin : closedBall q χ.rOut ⊆ K) :
    ∀ᶠ b in 𝓝 (0 : Param E), ∃ t ∈ W, action hc hK hk f t.val =
      Lift.post c χ (action hc hK hk f p.val) b := by
  obtain ⟨Z,hZ,h⟩ := isOpen_induced_iff.mp (hA.isOpenMap_subtype_val W hW)
  have hpZ : p.val.val ∈ Z := show p.val ∈ Subtype.val ⁻¹' Z by
    rw [h]
    exact ⟨p,hp,rfl⟩
  filter_upwards [CrDiffeo.eventually_perturb χ p.val.val,
    (CrDiffeo.tendsto_perturb χ p.val.val).eventually (hZ.mem_nhds hpZ),
    Lift.eventually_post hz (action hc hK hk f p.val)] with b hb hm he
  let g := CrDiffeo.perturb χ p.val.val b
  have hg : g ∈ Support r K := by
    intro x hx
    change (CrDiffeo.perturb χ p.val.val b : E → E) x = x
    rw [hb,comp_apply,p.val.property _ hx]
    exact Lift.fixed b x (fun hh => hx (hin hh))
  have hgw : (⟨g,hg⟩ : ↥(Support r K)) ∈ Subtype.val '' W := by
    rw [← h]
    exact hm
  obtain ⟨t,ht,heq⟩ := hgw
  refine ⟨t,ht,?_⟩
  apply congrArg Maps.mk
  refine DFunLike.ext _ _ fun x => ?_
  change action hc hK hk f t.val x = (Lift.post c χ (action hc hK hk f p.val) b : M → M) x
  rw [he,comp_apply,action_apply,action_apply,heq]
  change paste c (⇑(CrDiffeo.perturb χ p.val.val b)) (f x) = _
  rw [hb]
  by_cases hfx : f x ∈ c.source
  · rw [paste_on hfx,paste_on (h := ⇑p.val.val) hfx,
      paste_symm (paste_target p.val.val.homeo.injective hK p.val.property (c.map_source hfx))]
    rfl
  · simp [paste,hfx]

end Newhouse.ManifoldTarget
