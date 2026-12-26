import DiffeoTopology
import QuadraticBirth

/-! # Quantitative hypotheses for the graph transform -/

noncomputable section
open Set Filter Topology Function QuadraticBirth
namespace Newhouse.Graph

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
variable {r : ℕ} {F : CrDiffeo r (Plane × Y)} {A : CrDiffeo 2 Plane} {L ε : ℝ}

def err (F : CrDiffeo r (Plane × Y)) (A : CrDiffeo 2 Plane) (p : Plane × Y) : Plane × Y :=
  F p - (A p.1,0)

structure Bounds (F : CrDiffeo r (Plane × Y)) (A : CrDiffeo 2 Plane) (L ε : ℝ) : Prop where
  hr : 1 ≤ r
  hL : 4 ≤ L
  he : 0 ≤ ε
  small : 1000 * L^4 * ε ≤ 1
  inv : ∀ x z, ‖A.homeo.symm x - A.homeo.symm z‖ ≤ L * ‖x-z‖
  alp : ∀ x z, ‖fderiv ℝ (⇑A) x - fderiv ℝ (⇑A) z‖ ≤ L * ‖x-z‖
  val : ∀ p : Plane × Y, ‖p.2‖ ≤ 1 → ‖err F A p‖ ≤ ε
  der : ∀ p, ‖fderiv ℝ (err F A) p‖ ≤ ε
  lip : ∀ p q, ‖fderiv ℝ (err F A) p - fderiv ℝ (err F A) q‖ ≤ ε * ‖p-q‖

structure Admissible (g : Plane → Y) : Prop where
  reg : ContDiff ℝ 1 g
  val : ∀ x, ‖g x‖ ≤ 1
  der : ∀ x, ‖fderiv ℝ g x‖ ≤ 1
  lip : ∀ x z, ‖fderiv ℝ g x - fderiv ℝ g z‖ ≤ ‖x-z‖

def horizontal (F : CrDiffeo r (Plane × Y)) (g : Plane → Y) (x : Plane) := (F (x,g x)).1

end Newhouse.Graph
