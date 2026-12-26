import GraphCore
import FlexNeighborhood
noncomputable section
open Set Filter Topology QuadraticBirth Newhouse CrossHorseshoe Function
namespace LinkedHorseshoe.Flex

open Metric ManifoldTarget
variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
    {A : CrDiffeo 2 Plane} {L δ : ℝ}

omit [FiniteDimensional ℝ Y] in
theorem Core.product_diffeo (h : Core A L) (r : ℕ) (hd : 0 < δ) :
    ∃ B : CrDiffeo r (Plane × Y), ∀ z, B z = (A z.1,δ • z.2) := by
  have hf : ContDiff ℝ r (fun z : Plane × Y => (A z.1,δ • z.2)) :=
    ((contDiff_infty.mp h.smooth r).comp contDiff_fst).prodMk (contDiff_const.smul contDiff_snd)
  have hi : ContDiff ℝ r (fun z : Plane × Y => (A.homeo.symm z.1,δ⁻¹ • z.2)) :=
    ((contDiff_infty.mp h.backward r).comp contDiff_fst).prodMk (contDiff_const.smul contDiff_snd)
  let P : Plane × Y ≃ₜ Plane × Y := {
    toFun := fun z => (A z.1,δ • z.2)
    invFun := fun z => (A.homeo.symm z.1,δ⁻¹ • z.2)
    left_inv := fun z => Prod.ext (A.homeo.symm_apply_apply z.1) (inv_smul_smul₀ hd.ne' z.2)
    right_inv := fun z => Prod.ext (A.homeo.apply_symm_apply z.1) (smul_inv_smul₀ hd.ne' z.2)
    continuous_toFun := hf.continuous
    continuous_invFun := hi.continuous }
  exact ⟨⟨P,hf,hi⟩,fun _ => rfl⟩

theorem compact_tube : IsCompact (closure (region ×ˢ ball (0:Y) (3/2))) := by
  have hc := (isCompact_closedBall (0:Plane) 2).prod (isCompact_closedBall (0:Y) (3/2))
  exact hc.of_isClosed_subset isClosed_closure (closure_minimal
    (prod_mono ((subset_closure.trans region_inside).trans ball_subset_closedBall)
      ball_subset_closedBall) hc.isClosed)

end LinkedHorseshoe.Flex
