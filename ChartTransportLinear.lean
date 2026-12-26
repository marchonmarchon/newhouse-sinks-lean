import ChartModel
import SmoothLocalization
noncomputable section
open Set Filter Topology Function Metric LocalPerturbation ClassicalNewhouse1996
open scoped Manifold ContDiff
namespace Newhouse.ManifoldTarget
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [T2Space M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {r : ℕ} {c : OpenPartialHomeomorph M E} {V K : Set E}

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]

def transport (e : X ≃L[ℝ] E) (B : CrDiffeo r X) : CrDiffeo r E where
  homeo := (e.symm.toHomeomorph.trans B.homeo).trans e.toHomeomorph
  regular := e.contDiff.comp (B.regular.comp e.symm.contDiff)
  inverse_regular := e.contDiff.comp (B.inverse_regular.comp e.symm.contDiff)

theorem transport_apply (e : X ≃L[ℝ] E) (B : CrDiffeo r X) (x : X) :
    transport e B (e x) = e (B x) := by
  change e (B (e.symm (e x))) = _
  rw [e.symm_apply_apply]

theorem transport_back (e : X ≃L[ℝ] E) (B : CrDiffeo r X) :
    transport e.symm (transport e B) = B := by
  apply CrDiffeo.ext
  intro x
  change e.symm (transport e B (e x)) = _
  rw [transport_apply,e.symm_apply_apply]

theorem continuous_transport (e : X ≃L[ℝ] E) :
    Continuous (transport (r := r) e) := by
  have h (z : CrDiffeo r X × X) : JetAt r (fun F : CrDiffeo r X => (⇑F)) z :=
    ⟨Eventually.of_forall fun w => w.1.regular.contDiffAt,
      CrDiffeo.continuous_eval.continuousAt,
      fun i hi => (CrDiffeo.continuous_jet_eval i hi).continuousAt⟩
  have hj (z : CrDiffeo r X × E) :
      JetAt r (fun F : CrDiffeo r X => (⇑(transport e F))) z := by
    have hs : JetAt r (fun _ : CrDiffeo r X => (⇑e.symm)) z :=
      JetAt.const e.symm.contDiff.contDiffAt
    have ht := (h (z.1,e.symm z.2)).comp hs
    exact (JetAt.const (f := (⇑e)) e.contDiff.contDiffAt).comp ht
  rw [CrDiffeo.embedding_jets.isInducing.continuous_iff]
  apply continuous_pi
  intro i
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact continuous_iff_continuousAt.mpr fun z => (hj z).jets _ i.property

open Newhouse.Localization

/-- Smooth local realizability is preserved by a linear change of model space. -/
theorem transport_join (e : X ≃L[ℝ] E) (B : CrDiffeo r X)
    (h : ∀ K : Set X, IsCompact K → Join K id (⇑B)) (K : Set E) (hk : IsCompact K) :
    Join K id (⇑(transport e B)) := by
  obtain ⟨G,R,hR,hf,hi,hfix,he⟩ := h _ (hk.image e.symm.continuous)
  obtain ⟨S,hS⟩ := (isCompact_closedBall (0:X) R).exists_bound_of_continuousOn e.continuous.continuousOn
  refine ⟨(e.symm.toHomeomorph.trans G).trans e.toHomeomorph, max 1 S,
    lt_max_of_lt_left zero_lt_one, e.contDiff.comp (hf.comp e.symm.contDiff),
    e.contDiff.comp (hi.comp e.symm.contDiff), ?_,?_⟩
  · intro z hz
    change e (G (e.symm z)) = z
    rw [hfix, e.apply_symm_apply]
    intro hmem
    have hm := hS _ hmem
    apply hz
    rw [mem_closedBall,dist_zero_right,← e.apply_symm_apply z]
    exact hm.trans (le_max_right _ _)
  · intro z hz
    exact congrArg e (he (e.symm z) (mem_image_of_mem _ hz))

end Newhouse.ManifoldTarget
