import FlexField

/-!
# Uniform inversion near the affine strip derivative

All operators act on the plane with its maximum norm. We bound inverse
norms by four and prove a Lipschitz bound of sixteen for inversion.
Swapping coordinates preserves the estimates.
-/

noncomputable section
open Set Filter Topology Function Newhouse QuadraticBirth CrossHorseshoe
namespace LinkedHorseshoe.Flex

namespace Inversion
abbrev L := QuadraticBirth.diagonal (1/3) (5/2)
abbrev T := QuadraticBirth.diagonal 3 (2/5)

theorem undo (z : Plane) : T (L z) = z := by
  ext <;> simp [T,L,QuadraticBirth.diagonal]; ring

theorem redo (z : Plane) : L (T z) = z := by
  ext <;> simp [T,L,QuadraticBirth.diagonal]; ring

theorem norm_T : ‖T‖ ≤ 3 := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) ?_
  intro z
  rw [Prod.norm_def]
  change max ‖(3:ℝ)*z.1‖ ‖(2/5:ℝ)*z.2‖ ≤ 3 * ‖z‖
  rw [norm_mul,norm_mul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 3),
    Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2/5)]
  exact max_le (mul_le_mul_of_nonneg_left (norm_fst_le z) (by norm_num))
    (mul_le_mul (by norm_num) (norm_snd_le z) (norm_nonneg _) (by norm_num))

variable {A B : Op}

theorem lower (h : ‖A - L‖ ≤ 1/100000) (z : Plane) : ‖z‖ ≤ 4 * ‖A z‖ := by
  have h₁ := (T.le_opNorm (L z)).trans
    (mul_le_mul_of_nonneg_right norm_T (norm_nonneg _))
  rw [undo] at h₁
  have h₂ := ((A-L).le_opNorm z).trans (mul_le_mul_of_nonneg_right h (norm_nonneg _))
  rw [ContinuousLinearMap.sub_apply,norm_sub_rev] at h₂
  linarith [norm_sub_norm_le (L z) (A z),norm_nonneg z]

theorem injective (h : ‖A - L‖ ≤ 1/100000) : Injective A := by
  intro x y he
  have hh := lower h (x-y)
  rw [map_sub,he,sub_self,norm_zero,mul_zero] at hh
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hh)

def equiv (A : Op) (h : ‖A - L‖ ≤ 1/100000) : Plane ≃L[ℝ] Plane :=
  (LinearEquiv.ofInjectiveEndo A.toLinearMap (injective h)).toContinuousLinearEquiv

def inv (A : Op) (h : ‖A - L‖ ≤ 1/100000) : Op :=
  (equiv A h).symm.toContinuousLinearMap

theorem inv_apply (h : ‖A - L‖ ≤ 1/100000) (v : Plane) : inv A h (A v) = v :=
  (equiv A h).symm_apply_apply v

theorem apply_inv (h : ‖A - L‖ ≤ 1/100000) (v : Plane) : A (inv A h v) = v :=
  (equiv A h).apply_symm_apply v

theorem norm_inv (h : ‖A - L‖ ≤ 1/100000) : ‖inv A h‖ ≤ 4 := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun v => ?_
  simpa only [apply_inv h] using lower h (inv A h v)

private theorem inv_est (h : ‖A - L‖ ≤ 1/100000)
    (S : Op) (hB : ∀ v, B (S v) = v) (hS : ‖S‖ ≤ 4) :
    ‖inv A h - S‖ ≤ 16 * ‖A - B‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  rw [ContinuousLinearMap.sub_apply]
  have he : A (inv A h v - S v) = (B-A) (S v) := by
    rw [map_sub,apply_inv h,ContinuousLinearMap.sub_apply,hB]
  calc
    _ ≤ 4 * ‖A (inv A h v - S v)‖ := lower h _
    _ = 4 * ‖(B-A) (S v)‖ := by rw [he]
    _ ≤ 4 * (‖B-A‖ * (4 * ‖v‖)) := by
      refine mul_le_mul_of_nonneg_left (((B-A).le_opNorm (S v)).trans ?_) (by norm_num)
      exact mul_le_mul_of_nonneg_left ((S.le_opNorm v).trans
        (mul_le_mul_of_nonneg_right hS (norm_nonneg _))) (norm_nonneg _)
    _ = _ := by rw [norm_sub_rev B A]; ring

theorem inv_lip (h : ‖A - L‖ ≤ 1/100000) (hB : ‖B - L‖ ≤ 1/100000) :
    ‖inv A h - inv B hB‖ ≤ 16 * ‖A - B‖ :=
  inv_est h _ (apply_inv hB) (norm_inv hB)

theorem inv_bound (h : ‖A - L‖ ≤ 1/100000) : ‖inv A h - T‖ ≤ 1/5000 := by
  exact (inv_est h T redo (norm_T.trans (by norm_num))).trans (by linarith)

def flipOp (A : Op) : Op :=
  let S := (ContinuousLinearEquiv.prodComm ℝ ℝ ℝ).toContinuousLinearMap
  S.comp (A.comp S)

theorem flip_apply (A : Op) (x : Plane) : flipOp A x = (A x.swap).swap := rfl

theorem flip_T : flipOp T = QuadraticBirth.diagonal (2/5) 3 := by
  apply ContinuousLinearMap.ext
  intro z
  rfl

theorem flip_lip (A B : Op) : ‖flipOp A - flipOp B‖ ≤ ‖A-B‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v => ?_
  have hh := (A-B).le_opNorm v.swap
  rw [ContinuousLinearMap.sub_apply,flip_apply,flip_apply]
  have he : (A v.swap).swap - (B v.swap).swap = ((A-B) v.swap).swap := rfl
  rw [he]
  simpa only [Prod.norm_def,Prod.fst_swap,Prod.snd_swap,max_comm] using hh

end Inversion
end LinkedHorseshoe.Flex

