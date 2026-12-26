import SmoothQuadratic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Saddle derivative and quadratic order of contact

Here we differentiate the arcs whose actual infinite-time dynamical
itineraries were proved in `contact_arcs`. This checks nonzero common
tangent, nonzero second normal derivative, and nonzero unfolding speed.
-/

noncomputable section
open Filter Topology Function
namespace QuadraticBirth

def diagonal (l g : ℝ) : Plane →L[ℝ] Plane :=
  (l • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (g • ContinuousLinearMap.snd ℝ ℝ ℝ)

theorem Model.derivative {f : Plane → Plane} {l g c μ : ℝ}
    (H : Model f l g c μ) : HasFDerivAt f (diagonal l g) 0 := by
  apply (diagonal l g).hasFDerivAt.congr_of_eventuallyEq
  filter_upwards [Metric.ball_mem_nhds (0 : Plane) (by norm_num : (0:ℝ) < 3/4)] with p hp
  have hn : ‖p‖ < 3/4 := by simpa only [Metric.mem_ball,dist_zero_right] using hp
  have hx : |p.1| ≤ 5/4 := by
    rw [← Real.norm_eq_abs]
    exact (norm_fst_le p).trans (hn.le.trans (by norm_num))
  have hy : |p.2| ≤ 3/4 := by
    rw [← Real.norm_eq_abs]
    exact (norm_snd_le p).trans hn.le
  exact H.linear p.1 p.2 hx hy

/-- In these coordinates the two eigenlines are the coordinate axes. -/
theorem example_saddle (μ : ℝ) :
    let D := fderiv ℝ (⇑(smoothFamily μ)) 0
    D (1,0) = (1/4,0) ∧ D (0,1) = (0,2) := by
  dsimp only
  rw [(smooth_model μ).derivative.fderiv]
  change ((1/4:ℝ)*1,(2:ℝ)*0) = (1/4,0) ∧ ((1/4:ℝ)*0,(2:ℝ)*1) = (0,2)
  norm_num

def gap (μ a : ℝ) : ℝ := (unstableArc μ a).2 - (stableArc a).2

theorem gap_derivative (μ a : ℝ) : HasDerivAt (gap μ) (-2*a) a := by
  have h := (((hasDerivAt_id' a).mul (hasDerivAt_id' a)).const_sub μ).sub_const 0
  rw [show -2*a = -(1*a+a*1) by ring]
  change HasDerivAt (fun x : ℝ => μ-x^2-0) _ a
  simpa only [pow_two,Pi.mul_apply] using h

theorem quadratic_unfolding :
    unstableArc 0 0 = stableArc 0 ∧
    HasDerivAt stableArc (1/4,0) 0 ∧ HasDerivAt (unstableArc 0) (1/4,0) 0 ∧
    ((1/4,0) : Plane) ≠ 0 ∧
    HasDerivAt (gap 0) 0 0 ∧ HasDerivAt (deriv (gap 0)) (-2) 0 ∧
    HasDerivAt (fun μ => gap μ 0) 1 0 := by
  have hx : HasDerivAt (fun x : ℝ => 1 + x/4) (1/4) 0 :=
    ((hasDerivAt_id' (0:ℝ)).div_const 4).const_add 1
  have hy : HasDerivAt (gap 0) 0 0 := by simpa using gap_derivative 0 0
  have hq : HasDerivAt (fun x : ℝ => 0-x^2) 0 0 := by
    change HasDerivAt (fun x : ℝ => 0-x^2-0) 0 0 at hy
    simpa only [sub_zero] using hy
  refine ⟨by simp [stableArc,unstableArc],hx.prodMk (hasDerivAt_const _ _),hx.prodMk hq,
    ?_,hy,?_,?_⟩
  · intro he
    have hh := congrArg Prod.fst he
    norm_num at hh
  · have h : deriv (gap 0) = fun a => -2*a := funext fun a => (gap_derivative 0 a).deriv
    rw [h]
    simpa using (hasDerivAt_id' (0:ℝ)).const_mul (-2)
  · simpa [gap,stableArc,unstableArc] using hasDerivAt_id' (0:ℝ)

end QuadraticBirth

