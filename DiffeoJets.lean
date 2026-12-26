import DiffeoTopology
import Mathlib.Analysis.Calculus.UniformLimitsDeriv

/-!
# Limits of forward jets

The closure of the jets of diffeomorphisms still consists of genuine
jets of Cʳ maps. The maps themselves need not be diffeomorphisms.
-/

open scoped ContDiff Topology
open Function Filter Set Metric

noncomputable section
namespace Newhouse.CrDiffeo

abbrev JetSpace (r : ℕ) (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] :=
  ∀ i : Iic r, C(X, X [×i.val]→L[ℝ] X)

abbrev Limits (r : ℕ) (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] :=
  ↥(closure (range (jets (X := X) (r := r))))

variable {r : ℕ} {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

def embed (f : CrDiffeo r X) : Limits r X := ⟨jets f, subset_closure (mem_range_self f)⟩

theorem embedding_embed : Topology.IsEmbedding (embed (r := r) (X := X)) :=
  Topology.IsEmbedding.of_comp_iff Topology.IsEmbedding.subtypeVal |>.mp embedding_jets

theorem denseRange_embed : DenseRange (embed (r := r) (X := X)) := by
  exact ((denseRange_inclusion_iff subset_closure).2 subset_rfl).comp
    rangeFactorization_surjective.denseRange (continuous_inclusion subset_closure)

def eval (J : Limits r X) (x : X) : X := J.val ⟨0, Nat.zero_le _⟩ x 0

@[simp] theorem eval_embed (f : CrDiffeo r X) : eval (embed f) = f := by
  funext x
  exact iteratedFDeriv_zero_apply 0

variable [FiniteDimensional ℝ X]

private theorem derivative_limit (J : Limits r X) (m : ℕ) (hm : m < r) (x : X) :
    HasFDerivAt (J.val ⟨m, hm.le⟩)
      ((continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (m + 1) => X) X)
        (J.val ⟨m + 1, hm⟩ x)) x := by
  let l := comap (jets (X := X) (r := r)) (𝓝 J.val)
  haveI : l.NeBot := by
    apply comap_neBot_iff.mpr
    intro U hU
    obtain ⟨_, hy, f, rfl⟩ := mem_closure_iff_nhds.mp J.property U hU
    exact ⟨f, hy⟩
  have hc := tendsto_pi_nhds.mp
    (show Tendsto jets l (𝓝 J.val) from tendsto_comap)
  have h1 := ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mp
    (hc ⟨m + 1, hm⟩) _ (isCompact_closedBall x 1)
  let A := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (m + 1) => X) X
  have h2 := A.isometry.uniformContinuous.comp_tendstoUniformlyOn (h1.mono ball_subset_closedBall)
  refine hasFDerivAt_of_tendstoUniformlyOn
    (f := fun f : CrDiffeo r X => iteratedFDeriv ℝ m f)
    isOpen_ball h2 ?_ ?_ (mem_ball_self one_pos)
  · intro f y _
    exact ((contDiff_nat_iff_continuous_differentiable.mp f.regular).2 m hm y).hasFDerivAt
  · intro y _
    exact ((continuous_eval_const y).tendsto _).comp (hc ⟨m, hm.le⟩)

/-- Every component in the closure is the corresponding derivative of
the function reconstructed from the component at order zero. -/
theorem jet_eq (J : Limits r X) (m : ℕ) (hm : m ≤ r) :
    iteratedFDeriv ℝ m (eval J) = J.val ⟨m, hm⟩ := by
  induction m with
  | zero =>
    funext x
    ext v
    rw [iteratedFDeriv_zero_apply]
    exact congrArg (J.val ⟨0, hm⟩ x) (Subsingleton.elim _ _)
  | succ m ih =>
    rw [iteratedFDeriv_succ_eq_comp_left, ih (Nat.le_of_succ_le hm)]
    funext x
    rw [comp_apply, (derivative_limit J m hm x).fderiv]
    exact LinearIsometryEquiv.symm_apply_apply _ _

theorem regular_eval (J : Limits r X) : ContDiff ℝ r (eval J) := by
  apply contDiff_nat_iff_continuous_differentiable.mpr
  constructor
  · intro m hm
    rw [jet_eq J m hm]
    exact (J.val _).continuous
  · intro m hm
    rw [jet_eq J m hm.le]
    exact fun x => (derivative_limit J m hm x).differentiableAt

theorem stateC1_eval (hr : 1 ≤ r) : StateC1 (eval (X := X) (r := r)) := by
  have hc (m : ℕ) (hm : m ≤ r) :
      Continuous (fun z : Limits r X × X => iteratedFDeriv ℝ m (eval z.1) z.2) := by
    simp only [jet_eq _ m hm]
    have hh : Continuous (fun J : Limits r X => J.val ⟨m, hm⟩) :=
      (continuous_apply _).comp continuous_subtype_val
    exact (hh.comp continuous_fst).eval continuous_snd
  constructor
  · have h := (continuousMultilinearCurryFin0 ℝ X X).continuous.comp (hc 0 (Nat.zero_le r))
    simpa only [comp_def, continuousMultilinearCurryFin0_apply, iteratedFDeriv_zero_apply] using h
  · exact fun J => (regular_eval J).differentiable (by simpa using Nat.ne_of_gt hr)
  · have heq : (fun z : Limits r X × X => fderiv ℝ (eval z.1) z.2) =
        (continuousMultilinearCurryFin1 ℝ X X) ∘
          (fun z : Limits r X × X => iteratedFDeriv ℝ 1 (eval z.1) z.2) := by
      funext z
      ext x
      rw [comp_apply, continuousMultilinearCurryFin1_apply, iteratedFDeriv_one_apply, Fin.snoc_zero]
    rw [heq]
    exact (continuousMultilinearCurryFin1 ℝ X X).continuous.comp (hc 1 hr)

end Newhouse.CrDiffeo
