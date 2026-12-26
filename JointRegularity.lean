import SinkPersistence
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.FDeriv.Prod

/-!
# Joint regularity and the state derivative

Fixing the parameter restricts the total derivative to the state summand.
Composition with this fixed inclusion preserves continuity in both variables.
-/

open scoped ContDiff

namespace Newhouse.StateC1

variable {P X : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup X] [NormedSpace ℝ X] {F : P → X → X}

/-- Joint C¹ regularity suffices for continuation of marked sinks. -/
theorem of_joint_c1 (hf : ContDiff ℝ 1 (fun a : P × X => F a.1 a.2)) : StateC1 F := by
  refine of_derivatives hf.continuous
    (fun a => (fderiv ℝ (fun b : P × X => F b.1 b.2) a).comp
      (ContinuousLinearMap.inr ℝ P X))
    ((hf.continuous_fderiv one_ne_zero).clm_comp continuous_const) ?_
  intro p x
  exact ((hf.differentiable one_ne_zero) (p,x)).hasFDerivAt.comp x
    (hasFDerivAt_prodMk_right p x)

/-- A jointly smooth family satisfies the state regularity used in sink persistence. -/
theorem of_joint (hf : ContDiff ℝ ∞ (fun a : P × X => F a.1 a.2)) : StateC1 F :=
  of_joint_c1 (hf.of_le (by simp))

end Newhouse.StateC1

