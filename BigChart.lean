import Mathlib.Geometry.Manifold.IsManifold.Basic

/-!
# Enlarging a chart target by an affine change of coordinates

A compact subset of the model space can be moved into any nonempty
open set by an affine contraction. Postcomposing a given chart with
the inverse affine map preserves its source and gives a chart of the
maximal smooth atlas. No change of manifold structure is involved.
-/
noncomputable section
open Set Filter Topology Function
open scoped Manifold ContDiff
namespace Newhouse.ManifoldTarget

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private def enlarge (x : E) {t : ℝ} (ht : 0 < t) : E ≃ₜ E where
  toFun y := t⁻¹ • (y-x)
  invFun y := t • y + x
  left_inv y := by dsimp only; rw [smul_inv_smul₀ ht.ne',sub_add_cancel]
  right_inv y := by dsimp only; rw [add_sub_cancel_right,inv_smul_smul₀ ht.ne']
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

private theorem enlarge_groupoid (x : E) {t : ℝ} (ht : 0 < t) :
    (enlarge x ht).toOpenPartialHomeomorph ∈ contDiffGroupoid ∞ 𝓘(ℝ,E) := by
  have h : ContDiff ℝ ∞ (fun y : E => t⁻¹ • (y-x)) :=
    (contDiff_id.sub contDiff_const).const_smul _
  have h' : ContDiff ℝ ∞ (fun y : E => t • y + x) :=
    (contDiff_id.const_smul _).add contDiff_const
  exact ⟨h.contDiffOn,h'.contDiffOn⟩

private theorem shrink_into {U K : Set E} (hk : IsCompact K) {x : E} (hx : U ∈ 𝓝 x) :
    ∃ t : ℝ, 0 < t ∧ ∀ y ∈ K, t • y + x ∈ U := by
  have h : ∀ᶠ t : ℝ in 𝓝 0, ∀ y ∈ K, t • y + x ∈ U := by
    apply hk.eventually_forall_of_forall_eventually
    intro y _
    have hc : Continuous (fun z : ℝ × E => z.1 • z.2 + x) := by fun_prop
    apply (hc.tendsto (0,y)).eventually
    simpa using hx
  have hpos : ∀ᶠ t : ℝ in 𝓝[>] (0:ℝ), 0 < t := self_mem_nhdsWithin
  exact (hpos.and (h.filter_mono nhdsWithin_le_nhds)).exists

section
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M]

/-- The enlarged chart has exactly the same source as the given chart. -/
theorem enlarge_chart {c : OpenPartialHomeomorph M E}
    (hc : c ∈ IsManifold.maximalAtlas 𝓘(ℝ,E) ∞ M) (hne : c.source.Nonempty)
    (K : Set E) (hk : IsCompact K) :
    ∃ d ∈ IsManifold.maximalAtlas 𝓘(ℝ,E) ∞ M, d.source = c.source ∧ K ⊆ d.target := by
  obtain ⟨p,hp⟩ := hne
  obtain ⟨t,ht,hs⟩ := shrink_into hk (c.open_target.mem_nhds (c.map_source hp))
  let e := (enlarge (c p) ht).toOpenPartialHomeomorph
  let G := contDiffGroupoid ∞ 𝓘(ℝ,E)
  have he : e ∈ G := enlarge_groupoid _ _
  refine ⟨c.trans e,?_,?_,?_⟩
  · intro a ha
    have h := hc a ha
    constructor
    · rw [OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm,
        OpenPartialHomeomorph.trans_assoc]
      exact G.trans (G.symm he) h.1
    · rw [← OpenPartialHomeomorph.trans_assoc]
      exact G.trans h.2 he
  · rw [OpenPartialHomeomorph.trans_source,show e.source = univ from rfl]
    simp
  · intro y hy
    exact ⟨mem_univ y,hs y hy⟩

end

/-- Any prescribed compact region of the model space fits inside
one chart target of the maximal smooth atlas. -/
theorem big_chart (M : Type*) [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ,E) ∞ M] [Nonempty M] (K : Set E) (hk : IsCompact K) :
    ∃ c ∈ IsManifold.maximalAtlas 𝓘(ℝ,E) ∞ M, K ⊆ c.target := by
  obtain ⟨p⟩ := ‹Nonempty M›
  obtain ⟨c,hc,_,h⟩ := enlarge_chart (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ,E))
    (n := ∞) p) ⟨p,mem_chart_source E p⟩ K hk
  exact ⟨c,hc,h⟩

end Newhouse.ManifoldTarget
