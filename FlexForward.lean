import FlexCross
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# A field of secant operators for the continued horseshoe

Integrating the physical derivative along the segment between two source
points gives a linear operator carrying their difference to the corresponding
image difference. This formula agrees with the derivative on the diagonal.
The second derivative estimate on each convex slab controls motion of
both endpoints at once.
-/

noncomputable section
open Set Filter Topology Function Newhouse QuadraticBirth CrossHorseshoe MeasureTheory
namespace LinkedHorseshoe.Flex

variable {r : ℕ} {F : CrDiffeo r Plane}

/-- Average along the segment from z to a. -/
def meanD (F : CrDiffeo r Plane) (a z : Plane) : Op :=
  ∫ t in (0:ℝ)..1, fderiv ℝ (⇑F) (AffineMap.lineMap z a t)

theorem meanD_self (F : CrDiffeo r Plane) (a : Plane) :
    meanD F a a = fderiv ℝ (⇑F) a := by
  simp [meanD,intervalIntegral.integral_const]

private theorem along_cont (hr : 1 ≤ r) (F : CrDiffeo r Plane) (a z : Plane) :
    Continuous (fun t : ℝ => fderiv ℝ (⇑F) (AffineMap.lineMap z a t)) :=
  (F.regular.continuous_fderiv (by simpa using (by omega : r ≠ 0))).comp
    AffineMap.lineMap_continuous

theorem meanD_move (hr : 1 ≤ r) (F : CrDiffeo r Plane) (a z : Plane) :
    meanD F a z (a-z) = F a - F z := by
  have hc := along_cont hr F a z
  have hd := F.regular.differentiable (by simpa using (by omega : r ≠ 0))
  have hv (t : ℝ) (_ : t ∈ uIcc (0:ℝ) 1) :
      HasDerivAt (fun t : ℝ => F (AffineMap.lineMap z a t))
        (fderiv ℝ (⇑F) (AffineMap.lineMap z a t) (a-z)) t :=
    (hd _).hasFDerivAt.comp_hasDerivAt t AffineMap.hasDerivAt_lineMap
  unfold meanD
  rw [ContinuousLinearMap.intervalIntegral_apply (hc.intervalIntegrable _ _),
    intervalIntegral.integral_eq_sub_of_hasDerivAt hv
      ((hc.clm_apply continuous_const).intervalIntegrable _ _)]
  simp

private theorem segment_distance (x y x' y' : Plane) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    ‖AffineMap.lineMap x y t - AffineMap.lineMap x' y' t‖ ≤
      max (dist x x') (dist y y') := by
  let D := max (dist x x') (dist y y')
  rw [AffineMap.lineMap_apply_module,AffineMap.lineMap_apply_module,
    add_sub_add_comm,← smul_sub,← smul_sub]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,norm_smul,Real.norm_of_nonneg (sub_nonneg.mpr ht.2),
    Real.norm_of_nonneg ht.1,← dist_eq_norm,← dist_eq_norm]
  calc
    _ ≤ (1-t) * D + t * D :=
      add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) (sub_nonneg.mpr ht.2))
        (mul_le_mul_of_nonneg_left (le_max_right _ _) ht.1)
    _ = D := by ring

private theorem difference_bound {f g : ℝ → Op} {C : ℝ} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ t ∈ Icc (0:ℝ) 1, ‖f t - g t‖ ≤ C) :
    ‖(∫ t in (0:ℝ)..1, f t) - (∫ t in (0:ℝ)..1, g t)‖ ≤ C := by
  rw [← intervalIntegral.integral_sub (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _)]
  have hh (t : ℝ) (ht : t ∈ uIoc (0:ℝ) 1) : ‖f t - g t‖ ≤ C := by
    rw [uIoc_of_le zero_le_one] at ht
    exact h t (Ioc_subset_Icc_self ht)
  simpa using (intervalIntegral.norm_integral_le_of_norm_le_const
    (f := fun t => f t - g t) hh)

namespace Good
variable (G : Good F)

include G in
theorem slab_derivative_lip (_hr : 1 ≤ r) (b : Bool) {x y : Plane}
    (hx : x ∈ slab b) (hy : y ∈ slab b) :
    ‖fderiv ℝ (⇑F) x - fderiv ℝ (⇑F) y‖ ≤ 1/100000 * ‖x-y‖ := by
  exact G.second b x y hx hy

include G in
theorem meanD_bound (hr : 1 ≤ r) (b : Bool) {x y : Plane}
    (hx : x ∈ slab b) (hy : y ∈ slab b) :
    ‖meanD F x y - QuadraticBirth.diagonal (1/3) (5/2)‖ ≤ 1/100000 := by
  have h := difference_bound (along_cont hr F x y)
    (continuous_const (y := QuadraticBirth.diagonal (1/3) (5/2)))
    (fun t ht => G.first b _ ((slab_convex b).lineMap_mem hy hx ht))
  simpa only [intervalIntegral.integral_const,sub_zero,one_smul] using h

include G in
theorem meanD_lip (hr : 1 ≤ r) (b : Bool) {x y x' y' : Plane}
    (hx : x ∈ slab b) (hy : y ∈ slab b) (hx' : x' ∈ slab b) (hy' : y' ∈ slab b) :
    ‖meanD F x y - meanD F x' y'‖ ≤ 1/100000 * max (dist x x') (dist y y') := by
  refine difference_bound (along_cont hr F x y) (along_cont hr F x' y') ?_
  intro t ht
  refine (G.slab_derivative_lip hr b ((slab_convex b).lineMap_mem hy hx ht)
    ((slab_convex b).lineMap_mem hy' hx' ht)).trans ?_
  rw [max_comm (dist x x')]
  exact mul_le_mul_of_nonneg_left (segment_distance _ _ _ _ ht) (by norm_num)

def secant (b : Bool) (a z : Pt) : Op := meanD F (src G.C b a) (src G.C b z)

theorem secant_bound (hr : 1 ≤ r) (b : Bool) (a z : Pt) :
    ‖G.secant b a z - QuadraticBirth.diagonal (1/3) (5/2)‖ ≤ 1/100000 :=
  G.meanD_bound hr b (G.src_mem b a) (G.src_mem b z)

theorem secant_lip (hr : 1 ≤ r) (b : Bool) (a z a' z' : Pt) :
    ‖G.secant b a z - G.secant b a' z'‖ ≤
      1/100000 * max (dist a a') (dist z z') :=
  (G.meanD_lip hr b (G.src_mem b a) (G.src_mem b z) (G.src_mem b a') (G.src_mem b z')).trans
    (mul_le_mul_of_nonneg_left (max_le_max (src_dist _ _ _ _) (src_dist _ _ _ _)) (by norm_num))

def forward (hr : 1 ≤ r) : Field G.C where
  M := G.secant
  d := 1/3
  g := 5/2
  hd := by constructor <;> norm_num
  hg := by constructor <;> norm_num
  sm := G.small
  bound := fun b a z => (G.secant_bound hr b a z).trans (by norm_num)
  lip := fun b a z a' z' => (G.secant_lip hr b a z a' z').trans
    (mul_le_mul_of_nonneg_right (by norm_num) (le_max_of_le_left dist_nonneg))
  move := by
    intro b a z
    unfold secant
    rw [meanD_move hr]
    exact congrArg₂ (· - ·) (G.graph b a.1 a.2) (G.graph b z.1 z.2)

theorem forward_self (hr : 1 ≤ r) (b : Bool) (p : Pt) :
    (G.forward hr).M b p p = fderiv ℝ (⇑F) (src G.C b p) := meanD_self _ _

end Good
end LinkedHorseshoe.Flex
