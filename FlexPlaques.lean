import FlexField
import FlexTree

/-! # A labeled family of differentiable plaques with secant bounds -/
noncomputable section
namespace LinkedHorseshoe.Flex
open Set

structure Plaques (C : System) (ρ : ℝ) where
  s : ℝ → Code
  L : Code → ℝ
  h : Control ρ L
  index : ∀ x ∈ range L, L (s x) = x
  Y : ℝ → ℝ → ℝ
  realize : ∀ x ∈ range L, ∀ a : I, Y x a.val = leaf C (s x) a
  deriv : ∀ x ∈ range L, ∀ a ∈ Ioo (0:ℝ) 1, DifferentiableAt ℝ (Y x) a
  slope : ∀ x ∈ range L, ∀ a b : I, |Y x a.val-Y x b.val| ≤ 1/5000*|a.val-b.val|
  secant : ∀ x ∈ range L, ∀ y ∈ range L, x ≤ y → ∀ a : I,
    98/100*(y-x) ≤ Y y a.val-Y x a.val ∧ Y y a.val-Y x a.val ≤ 102/100*(y-x)
  normalize : ∀ x ∈ range L, Y x (1/2) = x

end LinkedHorseshoe.Flex
