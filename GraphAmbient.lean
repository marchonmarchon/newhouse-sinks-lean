import GraphRestriction
import GraphInvariant
import GraphNormal
import GraphRank
import FlexRegion
noncomputable section
open Set Filter Topology QuadraticBirth Newhouse CrossHorseshoe Function
namespace LinkedHorseshoe.Flex

open Graph ManifoldTarget Metric

theorem ambient_graph_pass {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [FiniteDimensional ℝ Y] {r : ℕ} {F : CrDiffeo r (Plane × Y)}
    {A : CrDiffeo 2 Plane} {L ε : ℝ} (H : Bounds F A L ε)
    (hA : EqOn (⇑A) (⇑(base 2)) (closedBall 0 3)) (hε : ε ≤ 1/1000000) :
    Nonempty (PassData F (region ×ˢ ball (0:Y) (3/2))) := by
  obtain ⟨g,hg,G,hi,_,hG⟩ := H.invariant
  obtain ⟨H'⟩ := of_jets (le_refl 1) (graph_jets H hg hi hA hε)
  obtain ⟨D,ht⟩ := H'.bounded_pass (le_refl 1)
  have J := H.normal_data hg hi hG
  refine lift_graph_pass (C := 1) J.reg J.smooth hg.val J.slope J.invariant J.bound J.inverse
    J.vertical D (Eventually.of_forall fun n => ?_)
  rw [one_mul]
  exact ht n

end LinkedHorseshoe.Flex
