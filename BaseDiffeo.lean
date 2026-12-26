import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A smooth perturbation of the identity with small derivative has a
global smooth inverse. The parameterized fixed point gives a quantitative
Lipschitz estimate on the inverse. -/

noncomputable section
open scoped ContDiff NNReal
namespace QuadraticBirth

theorem base_diffeo (g : ℝ → ℝ) (hg : ContDiff ℝ ∞ g)
    (hb : ∀ x, |deriv g x| ≤ 1/2) :
    ∃ h : ℝ ≃ ℝ, (∀ x, h x = x + g x) ∧ ContDiff ℝ ∞ h ∧ ContDiff ℝ ∞ h.symm := by
  let K : ℝ≥0 := ⟨1/2,by norm_num⟩
  have hd : Differentiable ℝ g := hg.differentiable (by simp)
  have hl : LipschitzWith K g := by
    apply lipschitzWith_of_nnnorm_deriv_le hd
    intro x
    change ‖deriv g x‖ ≤ (1:ℝ)/2
    rw [Real.norm_eq_abs]
    exact hb x
  let T : ℝ → ℝ → ℝ := fun y x => y - g x
  have hc (y : ℝ) : ContractingWith K (T y) := by
    refine ⟨?_,lipschitzWith_iff_dist_le_mul.mpr ?_⟩
    · change (1:ℝ)/2 < 1
      norm_num
    · intro x z
      have he : dist (T y x) (T y z) = dist (g z) (g x) := by
        simp only [T,Real.dist_eq]
        congr 1
        ring
      rw [he,dist_comm (g z)]
      exact hl.dist_le_mul x z
  let inv : ℝ → ℝ := fun y => ContractingWith.fixedPoint (T y) (hc y)
  have hfix (y : ℝ) : y - g (inv y) = inv y := (hc y).fixedPoint_isFixedPt
  have hinv : LipschitzWith 2 inv := by
    apply lipschitzWith_iff_dist_le_mul.mpr
    intro y z
    have hdiff (x : ℝ) : dist (T y x) (T z x) ≤ dist y z := by
      simp only [T,Real.dist_eq,sub_sub_sub_cancel_right,le_refl]
    have h := (hc y).fixedPoint_lipschitz_in_map (hc z) hdiff
    change dist (inv y) (inv z) ≤ dist y z / (1-1/2) at h
    push_cast
    exact h.trans_eq ((div_eq_iff (by norm_num : (1 : ℝ)-1/2 ≠ 0)).mpr (by ring))
  have hf : ContDiff ℝ ∞ (fun x => x + g x) := contDiff_id.add hg
  let e : ℝ ≃ₜ ℝ :=
    { toFun := fun x => x + g x
      invFun := inv
      left_inv := by
        intro x
        exact ((hc (x + g x)).fixedPoint_unique
          (show Function.IsFixedPt (T (x + g x)) x from add_sub_cancel_right x (g x))).symm
      right_inv := by
        intro y
        change inv y + g (inv y) = y
        linarith [hfix y]
      continuous_toFun := hf.continuous
      continuous_invFun := hinv.continuous }
  refine ⟨e.toEquiv,fun _ => rfl,hf,?_⟩
  have hn (x : ℝ) : 1 + deriv g x ≠ 0 := by
    linarith [(abs_le.mp (hb x)).1]
  have he (x : ℝ) : HasDerivAt e (1 + deriv g x) x :=
    (hasDerivAt_id' x).add (hd x).hasDerivAt
  exact e.contDiff_symm_deriv hn he hf

end QuadraticBirth
end
