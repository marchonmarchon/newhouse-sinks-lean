import FlexRegion
import FlexApprox
import BigChart
import ChartLift

/-!
# A surface realization of the robust planar model

We approximate the planar model within the open set of maps admitting
passes. One enlarged chart contains both the compact support of the
approximation and the image of the working ball.
-/
open Set Filter Topology Metric QuadraticBirth LinkedHorseshoe.Flex
open scoped Manifold ContDiff
namespace Newhouse.ManifoldTarget

theorem region_inside : closure region ⊆ ball (0 : Plane) 2 := by
  refine (closure_minimal (t := closedBall (0 : Plane) (3/2)) ?_
    isClosed_closedBall).trans (closedBall_subset_ball (by norm_num))
  intro z hz
  have bound {x : ℝ} (h : x ∈ Ioo (-1/100 : ℝ) (1+1/100)) : ‖x‖ ≤ 3/2 := by
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith [h.1, h.2]
  rw [mem_closedBall, dist_zero_right, Prod.norm_def, max_le_iff]
  exact ⟨bound hz.1, bound hz.2⟩

theorem exists_surface_base (M : Type*) [TopologicalSpace M] [ChartedSpace Plane M]
    [T2Space M] [IsManifold 𝓘(ℝ,Plane) ∞ M] [Nonempty M] {r : ℕ} (hr : 2 ≤ r) :
    ∃ c ∈ IsManifold.maximalAtlas 𝓘(ℝ,Plane) ∞ M, closedBall (0 : Plane) 3 ⊆ c.target ∧
    ∃ B : CrDiffeo r Plane, (∀ᶠ F in 𝓝 B, Nonempty (PassData F region)) ∧
      B '' closedBall (0 : Plane) 3 ⊆ c.target ∧
    ∃ f : Maps r Plane M, ∀ x ∈ closedBall (0 : Plane) 3, f (c.symm x) = c.symm (B x) := by
  obtain ⟨B, hB, R, hR, hfix, _⟩ :=
    supported_in_nhds (r := r) (ambient_passes hr).eventually_nhds
  have hk := isCompact_closedBall (0 : Plane) R
  have hL := isCompact_closedBall (0 : Plane) 3
  obtain ⟨c, hc, hsub⟩ := big_chart M _ (hk.union (hL.image B.homeo.continuous))
  have hs : closedBall (0 : Plane) R ⊆ c.target := fun _ hx => hsub (Or.inl hx)
  have hb : closedBall (0 : Plane) 3 ⊆ c.target :=
    (closedBall_subset_closedBall hR.le).trans hs
  obtain ⟨f,hf,_⟩ := exists_lift hc hs hk B.homeo B.regular B.inverse_regular hfix
  refine ⟨c,hc,hb,B,hB,fun _ hx => hsub (Or.inr hx),f,?_⟩
  intro x hx
  rw [hf, paste_symm (hb hx)]

end Newhouse.ManifoldTarget
