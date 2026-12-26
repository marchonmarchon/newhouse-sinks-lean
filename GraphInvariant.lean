import GraphLimit
import GraphSequence

/-! # Global invariant C¹,¹ graphs for strongly contracting transverse dynamics -/
open QuadraticBirth
namespace Newhouse.Graph

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
variable {r : ℕ} {F : CrDiffeo r (Plane × Y)} {A : CrDiffeo 2 Plane} {L ε : ℝ}

/-- The graph is invariant in both directions since the induced map on
the plane is a diffeomorphism. Its inverse has a global first-order bound. -/
theorem Bounds.invariant (H : Bounds F A L ε) :
    ∃ g : Plane → Y, Admissible g ∧ ∃ G : CrDiffeo 1 Plane,
    (∀ x, F (x,g x) = (G x,g (G x))) ∧
    (∀ x z, ‖G.homeo.symm x - G.homeo.symm z‖ ≤ 2*L*‖x-z‖) ∧
    ∀ x, ‖fderiv ℝ (⇑G.homeo.symm) x‖ ≤ 2*L := by
  obtain ⟨u, hu, hd, hs⟩ := H.sequence
  obtain ⟨g, hg, h⟩ := invariant_of_sequence (F := F) hu hd hs
  obtain ⟨G, hG, hL, hD⟩ := H.horizontal_diffeo hg
  refine ⟨g, hg, G, ?_, hL, hD⟩
  intro x
  rw [hG, h]
  rfl

end Newhouse.Graph
