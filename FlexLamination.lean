import FlexCylinders
import FlexDerivative

/-!
# Constructing differentiable plaques from a cross form

Intersect the leaves with the line at base 1/2 for their real labels.
The ordering, thickness, and holonomy bounds come from the secant field.
Differentiability comes from convergence of the secant slopes along a
single itinerary. The tangent has bounded forward transport.
-/

noncomputable section
namespace LinkedHorseshoe.Flex
open Set Filter Topology CrossHorseshoe

namespace Field

theorem plaques {C : System} {ρ : ℝ} (D : Field C) (E : Placement C ρ) :
    ∃ A : Plaques C ρ, ∀ x ∈ range A.L, ∀ a : I, a.val ∈ Ioo (0:ℝ) 1 →
      (D.path (A.s x) (A.s x) a).Bounded (deriv (A.Y x) a.val) := by
  let o : I := ⟨1/2,by constructor <;> norm_num⟩
  let L := fun s => leaf C s o
  let s := Function.invFun L
  have hindex : ∀ x ∈ range L, L (s x) = x := fun _ hx => Function.invFun_eq hx
  let A : Plaques C ρ := {
    s := s
    L := L
    h := D.control E o
    index := hindex
    Y := fun x => extend C (s x)
    realize := fun x _ a => extend_coe C (s x) a
    deriv := fun x _ _ ha => D.leaf_differentiable (s x) ha
    slope := by
      intro x _ a b
      rw [extend_coe,extend_coe]
      exact D.leaf_slope (s x) a b
    secant := by
      intro x hx y hy hxy a
      rw [extend_coe,extend_coe]
      rcases hxy.eq_or_lt with rfl|hlt
      · simp
      have h₁ : leaf C (s x) o = x := hindex x hx
      have h₂ : leaf C (s y) o = y := hindex y hy
      have hs := D.holonomy E.opposite (s y) (s x) o a (by rwa [h₁,h₂])
      rw [h₁,h₂] at hs
      constructor <;> linarith
    normalize := by
      intro x hx
      change extend C (s x) o.val = x
      rw [extend_coe]
      exact hindex x hx
  }
  exact ⟨A,fun x _ a ha => (D.tangent (s x) a ha).2⟩


end Field
end LinkedHorseshoe.Flex
