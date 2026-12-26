import LocalModel
import ChartTransportLinear
import PassConjugacy
import QuadraticBirth
noncomputable section
open Set Filter Topology Function Metric LocalPerturbation ClassicalNewhouse1996
open scoped Manifold ContDiff
namespace Newhouse.ManifoldTarget
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [T2Space M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {r : ℕ} {c : OpenPartialHomeomorph M E} {V K : Set E}

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]

/-- No special norm on the ambient space is required. All estimates
can first be proved in a product with the maximum norm. -/
theorem LocalModel.change (H : LocalModel r X) (hr : 1 ≤ r) (e : X ≃L[ℝ] E) :
    LocalModel r E := by
  obtain ⟨B,V,ho,hv,hj,hp⟩ := H
  have hk : IsCompact (closure (e '' V)) :=
    (hv.image e.continuous).of_isClosed_subset isClosed_closure
      (closure_minimal (image_mono subset_closure) (hv.image e.continuous).isClosed)
  refine ⟨transport e B,e '' V,e.toHomeomorph.isOpenMap V ho,hk,transport_join e B hj,?_⟩
  intro K hK
  have ht := (continuous_transport (r := r) e.symm).tendsto (transport e B)
  rw [transport_back] at ht
  filter_upwards [ht.eventually (hp _ (hK.image e.symm.continuous))] with F hF
  intro hf
  have hfix : ∀ x ∉ e.symm '' K, transport e.symm F x = B x := by
    intro x hx
    have h : e x ∉ K := fun h => hx ⟨e x,h,e.symm_apply_apply x⟩
    change e.symm (F (e x)) = B x
    rw [hf _ h,transport_apply,e.symm_apply_apply]
  obtain ⟨D⟩ := hF hfix
  apply D.conjugate hr e
  intro x
  exact (e.apply_symm_apply (F (e x))).symm

open QuadraticBirth
theorem split_model (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (hd : 2 ≤ Module.finrank ℝ E) :
    Nonempty ((Plane × (Fin (Module.finrank ℝ E - 2) → ℝ)) ≃L[ℝ] E) := by
  refine ⟨ContinuousLinearEquiv.ofFinrankEq ?_⟩
  simp only [Plane,Module.finrank_prod,Module.finrank_self,Module.finrank_fin_fun]
  omega

end Newhouse.ManifoldTarget
