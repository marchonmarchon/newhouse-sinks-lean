import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

noncomputable section

/-! Quantitative transverse projection along a graph, in a scalar chart.
This controls projection in a fixed graph chart. It is not a theorem
about holonomy regularity across a general hyperbolic lamination. -/
namespace TransverseProjection

/-- A transverse linear projection of a Lipschitz graph is bi-Lipschitz
whenever its inclination is sufficiently small. -/
theorem projection_bounds (h : ℝ → ℝ) (b : ℝ) (k : NNReal)
    (hh : LipschitzWith k h) (x y : ℝ) :
    (1-|b| *(k:ℝ))*|x-y| ≤ |(x-b*h x)-(y-b*h y)| ∧
    |(x-b*h x)-(y-b*h y)| ≤ (1+|b| *(k:ℝ))*|x-y| := by
  have hdiff : |h x-h y| ≤ (k:ℝ)*|x-y| := by
    simpa only [Real.dist_eq] using hh.dist_le_mul x y
  have hb : |b*(h x-h y)| ≤ |b| *((k:ℝ)*|x-y|) := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left hdiff (abs_nonneg b)
  have he : (x-b*h x)-(y-b*h y) = (x-y)-b*(h x-h y) := by ring
  rw [he]
  constructor
  · have ht := abs_add_le ((x-y)-b*(h x-h y)) (b*(h x-h y))
    rw [sub_add_cancel] at ht
    linarith only [ht,hb,show (1-|b| *(k:ℝ))*|x-y| =
      |x-y|-|b| *((k:ℝ)*|x-y|) by ring]
  · have ht : |(x-y)-b*(h x-h y)| ≤ |x-y|+|b*(h x-h y)| := by
      simpa only [Real.norm_eq_abs] using norm_sub_le (x-y) (b*(h x-h y))
    linarith only [ht,hb,show (1+|b| *(k:ℝ))*|x-y| =
      |x-y|+|b| *((k:ℝ)*|x-y|) by ring]

/-- Separation of projected points yields quantitative separation of
their coordinates, without presupposing differentiable holonomy. -/
theorem inverse_projection_bound (h : ℝ → ℝ) (b : ℝ) (k : NNReal)
    (hh : LipschitzWith k h) (hk : |b| *(k:ℝ) < 1) (x y : ℝ) :
    |x-y| ≤ |(x-b*h x)-(y-b*h y)|/(1-|b| *(k:ℝ)) := by
  apply (le_div_iff₀ (by linarith : 0 < 1-|b| *(k:ℝ))).mpr
  rw [mul_comm]
  exact (projection_bounds h b k hh x y).1

/-- A secant bound for an inverse-branch interval presentation loses
at most the ratio of the upper and lower projection constants. -/
theorem projected_bridge (m M τ l g l' g' : ℝ)
    (hm : 0 < m) (hM : 0 < M) (hτ : 0 ≤ τ)
    (hbridge : τ*g ≤ l) (hl : m*l ≤ l') (hg : g' ≤ M*g) :
    (m/M)*τ*g' ≤ l' := by
  have hh : (m*τ)*g' ≤ (m*τ)*(M*g) :=
    mul_le_mul_of_nonneg_left hg (mul_nonneg hm.le hτ)
  have hh' : m*(τ*g) ≤ m*l := mul_le_mul_of_nonneg_left hbridge hm.le
  have ht : (m*τ)*g' ≤ l'*M := by nlinarith only [hh,mul_le_mul_of_nonneg_left (hh'.trans hl) hM.le]
  have h := (div_le_iff₀ hM).mpr ht
  calc
    _ = (m*τ*g')/M := by ring
    _ ≤ _ := h

end TransverseProjection
