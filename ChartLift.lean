import CompactManifold
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

/-!
# Extending a compactly supported change of coordinates

A Euclidean Cʳ diffeomorphism fixing the complement of a compact subset
of the chart target gives a global Cʳ diffeomorphism. Its inverse is the
extension of the Euclidean inverse. No compactness of the manifold is
needed for this construction.
-/

noncomputable section
open Function Set Filter Topology LocalPerturbation
open scoped Manifold ContDiff
namespace Newhouse.ManifoldTarget
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] {r : ℕ}

section Paste
variable {c : OpenPartialHomeomorph M E} {K : Set E} {h : E → E}

/-- Change coordinates in the chosen chart and act by the identity elsewhere. -/
def paste (c : OpenPartialHomeomorph M E) (h : E → E) (y : M) : M := by
  classical
  exact if y ∈ c.source then c.symm (h (c y)) else y

omit [NormedSpace ℝ E] [ChartedSpace E M] in
theorem paste_on {y : M} (hy : y ∈ c.source) :
    paste c h y = c.symm (h (c y)) := by simp [paste, hy]

omit [NormedSpace ℝ E] [ChartedSpace E M] in
theorem paste_symm {x : E} (hx : x ∈ c.target) :
    paste c h (c.symm x) = c.symm (h x) := by
  rw [paste_on (c.map_target hx), c.right_inv hx]

omit [NormedSpace ℝ E] [ChartedSpace E M] in
theorem paste_off {y : M} (hy : y ∉ c.symm '' K) (hh : ∀ x ∉ K, h x = x) :
    paste c h y = y := by
  by_cases hm : y ∈ c.source
  · have hk : c y ∉ K := fun hk => hy ⟨c y, hk, c.left_inv hm⟩
    rw [paste_on hm, hh _ hk, c.left_inv hm]
  · simp [paste, hm]

omit [NormedSpace ℝ E] [ChartedSpace E M] in
@[simp] theorem paste_id : paste c id = id := by
  funext y
  exact paste_off (K := ∅) (by simp) (fun _ _ => rfl)

omit [NormedSpace ℝ E] [ChartedSpace E M] in
theorem paste_target (hi : Injective h) (hK : K ⊆ c.target)
    (hh : ∀ x ∉ K, h x = x) {x : E} (hx : x ∈ c.target) : h x ∈ c.target := by
  by_contra hn
  have he : h x = x := hi (hh (h x) (fun hmem => hn (hK hmem)))
  exact hn (he.symm ▸ hx)

omit [NormedSpace ℝ E] [ChartedSpace E M] in
private theorem paste_left {j : E → E} (hi : LeftInverse j h) (hK : K ⊆ c.target)
    (hh : ∀ x ∉ K, h x = x) : LeftInverse (paste c j) (paste c h) := by
  intro y
  by_cases hy : y ∈ c.source
  · rw [paste_on hy, paste_symm (paste_target hi.injective hK hh (c.map_source hy)),
      hi (c y), c.left_inv hy]
  · simp [paste, hy]

omit [NormedSpace ℝ E] [ChartedSpace E M] in
theorem paste_outside [T2Space M] (hK : K ⊆ c.target) (hk : IsCompact K)
    {y : M} (hy : y ∉ c.source) : ∀ᶠ z in 𝓝 y, z ∉ c.symm '' K := by
  have hc := (hk.image_of_continuousOn (c.continuousOn_symm.mono hK)).isClosed
  exact hc.isOpen_compl.mem_nhds (by
    rintro ⟨x, hx, rfl⟩
    exact hy (c.map_target (hK hx)))

variable [IsManifold 𝓘(ℝ,E) ∞ M]

theorem chart_regular (r : ℕ) (hc : c ∈ IsManifold.maximalAtlas 𝓘(ℝ,E) ∞ M) {y : M} (hy : y ∈ c.source) :
    ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) r c y :=
  contMDiffAt_infty.mp (contMDiffAt_of_mem_maximalAtlas hc hy) r

theorem symm_regular (r : ℕ) (hc : c ∈ IsManifold.maximalAtlas 𝓘(ℝ,E) ∞ M) {x : E} (hx : x ∈ c.target) :
    ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) r c.symm x :=
  contMDiffAt_infty.mp (contMDiffAt_symm_of_mem_maximalAtlas hc hx) r

variable [T2Space M]

theorem paste_regular (hc : c ∈ IsManifold.maximalAtlas 𝓘(ℝ,E) ∞ M) (hK : K ⊆ c.target) (hk : IsCompact K)
    (hi : Injective h) (hd : ContDiff ℝ r h) (hh : ∀ x ∉ K, h x = x) :
    ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,E) r (paste c h) := by
  intro y
  by_cases hy : y ∈ c.source
  · have h1 := hd.contDiffAt.contMDiffAt.comp y (chart_regular r hc hy)
    have h2 := symm_regular r hc (paste_target hi hK hh (c.map_source hy))
    apply (h2.comp y h1).congr_of_eventuallyEq
    filter_upwards [c.open_source.mem_nhds hy] with z hz
    exact paste_on hz
  · apply contMDiffAt_id.congr_of_eventuallyEq
    filter_upwards [paste_outside hK hk hy] with z hz
    exact paste_off hz hh

/-- The lift acts by a single Euclidean diffeomorphism in a chart. -/
theorem exists_lift (hc : c ∈ IsManifold.maximalAtlas 𝓘(ℝ,E) ∞ M) (hK : K ⊆ c.target) (hk : IsCompact K)
    (H : E ≃ₜ E) (hd : ContDiff ℝ r H) (hd' : ContDiff ℝ r H.symm)
    (hh : ∀ x ∉ K, H x = x) :
    ∃ G : Maps r E M, (G : M → M) = paste c H ∧
      (G.diffeo.symm : M → M) = paste c H.symm := by
  have hh' : ∀ x ∉ K, H.symm x = x := by
    intro x hx
    exact H.injective ((H.apply_symm_apply x).trans (hh x hx).symm)
  let e : M ≃ M := ⟨paste c H, paste c H.symm,
    paste_left H.left_inv hK hh, paste_left H.right_inv hK hh'⟩
  exact ⟨⟨⟨e, paste_regular hc hK hk H.injective hd hh,
    paste_regular hc hK hk H.symm.injective hd' hh'⟩⟩, rfl, rfl⟩

end Paste
end Newhouse.ManifoldTarget
