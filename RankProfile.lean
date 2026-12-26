import SinkPersistence
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! # Long passes with one dominant direction

The large coefficient t is not required to be positive. The mixed error
t times P must vanish. No estimate on the rate of convergence of the
entrance covector or the exit direction is required.
-/
noncomputable section
open Filter Topology
namespace Newhouse
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

structure RankProfile (J : ℕ → X →L[ℝ] X) (m : X →L[ℝ] ℝ) (u : X) where
  P : ℕ → X →L[ℝ] X
  t : ℕ → ℝ
  cov : ℕ → X →L[ℝ] ℝ
  dir : ℕ → X
  small : Tendsto P atTop (𝓝 0)
  mixed : Tendsto (fun n => t n • P n) atTop (𝓝 0)
  first : Tendsto cov atTop (𝓝 m)
  last : Tendsto dir atTop (𝓝 u)
  decomp : ∀ᶠ n in atTop, ∀ z, J n z = P n z + (t n * cov n z) • dir n

end Newhouse
