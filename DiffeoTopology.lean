import LocalPerturbation
import SinkPersistence
import Mathlib.Topology.UniformSpace.CompactConvergence

/-!
# The compact-open Cʳ topology on diffeomorphisms

We use the forward topology, initial for all derivatives from order zero to
order r with the compact-open topology on each continuous-map space. The
inverse must be Cʳ for membership. For a fixed diffeomorphism, localized
affine perturbations converge in this topology by global derivative bounds.
-/

open scoped ContDiff Topology
open Function Filter Set LocalPerturbation

noncomputable section
namespace Newhouse

/-- A real Cʳ diffeomorphism of a normed vector space. -/
structure CrDiffeo (r : ℕ) (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] where
  homeo : X ≃ₜ X
  regular : ContDiff ℝ r homeo
  inverse_regular : ContDiff ℝ r homeo.symm

namespace CrDiffeo
variable {r : ℕ} {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

instance : CoeFun (CrDiffeo r X) (fun _ => X → X) := ⟨fun f => f.homeo⟩

@[ext] theorem ext {f g : CrDiffeo r X} (h : ∀ x, f x = g x) : f = g := by
  have he : f.homeo = g.homeo := Homeomorph.ext h
  cases f
  cases g
  congr

/-- Forward derivatives, including the map at order zero. -/
def jets (f : CrDiffeo r X) (i : Iic r) : C(X, X [×i.val]→L[ℝ] X) :=
  ⟨iteratedFDeriv ℝ i.val f, f.regular.continuous_iteratedFDeriv (Nat.cast_le.mpr i.property)⟩

instance : TopologicalSpace (CrDiffeo r X) := TopologicalSpace.induced jets inferInstance

theorem embedding_jets : Topology.IsEmbedding (jets (r := r) (X := X)) := by
  refine ⟨⟨rfl⟩, ?_⟩
  intro f g h
  apply ext
  intro x
  have h0 := congrArg (fun J => J ⟨0, Nat.zero_le r⟩ x 0) h
  change iteratedFDeriv ℝ 0 f x 0 = iteratedFDeriv ℝ 0 g x 0 at h0
  simpa only [iteratedFDeriv_zero_apply] using h0

instance : T2Space (CrDiffeo r X) := embedding_jets.t2Space

/-- Convergence is uniform on every compact set at each order ≤ r. -/
theorem tendsto_iff {ι : Type*} {l : Filter ι} {F : ι → CrDiffeo r X} {f : CrDiffeo r X} :
    Tendsto F l (𝓝 f) ↔ ∀ i : ℕ, i ≤ r → ∀ K : Set X, IsCompact K →
      TendstoUniformlyOn (fun j => iteratedFDeriv ℝ i (F j)) (iteratedFDeriv ℝ i f) l K := by
  rw [embedding_jets.isInducing.tendsto_nhds_iff, tendsto_pi_nhds]
  constructor
  · intro h i hi
    exact ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mp (h ⟨i, hi⟩)
  · intro h i
    exact ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mpr (h i i.property)

variable [FiniteDimensional ℝ X]

theorem continuous_jet_eval (i : ℕ) (hi : i ≤ r) :
    Continuous (fun z : CrDiffeo r X × X => iteratedFDeriv ℝ i z.1 z.2) := by
  have hc : Continuous (fun f : CrDiffeo r X => jets f ⟨i, hi⟩) :=
    (continuous_apply _).comp embedding_jets.continuous
  exact (hc.comp continuous_fst).eval continuous_snd

theorem continuous_eval :
    Continuous (fun z : CrDiffeo r X × X => z.1 z.2) := by
  have hc := (continuousMultilinearCurryFin0 ℝ X X).continuous.comp
    (continuous_jet_eval (X := X) 0 (Nat.zero_le r))
  simpa only [comp_def, continuousMultilinearCurryFin0_apply, iteratedFDeriv_zero_apply] using hc

/-- The evaluation family meets the joint continuity hypotheses for
persistence of arbitrary finite collections of sinks. -/
theorem stateC1 (hr : 1 ≤ r) : StateC1 (fun f : CrDiffeo r X => (f : X → X)) := by
  refine ⟨continuous_eval, fun f => f.regular.differentiable (by simpa using Nat.ne_of_gt hr), ?_⟩
  have heq : (fun z : CrDiffeo r X × X => fderiv ℝ z.1 z.2) =
      (continuousMultilinearCurryFin1 ℝ X X) ∘
        (fun z : CrDiffeo r X × X => iteratedFDeriv ℝ 1 z.1 z.2) := by
    funext z
    ext x
    rw [comp_apply, continuousMultilinearCurryFin1_apply, iteratedFDeriv_one_apply, Fin.snoc_zero]
  rw [heq]
  exact (continuousMultilinearCurryFin1 ℝ X X).continuous.comp (continuous_jet_eval 1 hr)

variable {p : X} (χ : ContDiffBump p) (f : CrDiffeo r X)

/-- The composition is a Cʳ diffeomorphism for all small parameters. -/
theorem eventually_exists_perturb :
    ∀ᶠ a in 𝓝 (0 : Param X), ∃ g : CrDiffeo r X, (g : X → X) = shift χ a ∘ f := by
  filter_upwards [eventually_diffeo χ] with a ha
  obtain ⟨H, he, hH, hI⟩ := ha
  refine ⟨⟨f.homeo.trans H, (contDiff_infty.mp hH r).comp f.regular,
    f.inverse_regular.comp (contDiff_infty.mp hI r)⟩, ?_⟩
  change (H : X → X) ∘ f = _
  rw [he]

/-- A total parameter map with the desired formula near zero.
Outside the range of diffeomorphisms it defaults to the original map. -/
def perturb (a : Param X) : CrDiffeo r X := by
  classical
  exact if h : ∃ g : CrDiffeo r X, (g : X → X) = shift χ a ∘ f then h.choose else f

theorem eventually_perturb :
    ∀ᶠ a in 𝓝 (0 : Param X), (perturb χ f a : X → X) = shift χ a ∘ f := by
  filter_upwards [eventually_exists_perturb χ f] with a ha
  simp only [perturb, dif_pos ha]
  exact ha.choose_spec

@[simp] theorem perturb_zero : perturb χ f 0 = f := by
  have h := (eventually_perturb χ f).self_of_nhds
  rw [shift_zero, id_comp] at h
  exact ext (congrFun h)

theorem tendsto_perturb : Tendsto (perturb χ f) (𝓝 0) (𝓝 f) := by
  apply tendsto_iff.mpr
  intro i hi K _
  have hs := f.regular.of_le (Nat.cast_le.mpr hi)
  refine (tendstoUniformly_comp χ i (f := f.homeo) hs).tendstoUniformlyOn.congr ?_
  filter_upwards [eventually_perturb χ f] with a ha
  intro x _
  rw [ha]

theorem eventually_mem_perturb {U : Set (CrDiffeo r X)} (hU : U ∈ 𝓝 f) :
    ∀ᶠ a in 𝓝 (0 : Param X), ∃ g ∈ U, (g : X → X) = shift χ a ∘ f := by
  filter_upwards [(tendsto_perturb χ f).eventually hU, eventually_perturb χ f] with a ha he
  exact ⟨perturb χ f a, ha, he⟩

end CrDiffeo
end Newhouse
