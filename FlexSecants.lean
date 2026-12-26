import FlexForward
import FlexInverse

/-!
# Compatible fields for both time directions

Reverse the secant operator by inverting it and swapping coordinates.
This gives exact cancellation, including at coincident endpoints.
-/

noncomputable section
open Set Filter Topology Function Newhouse QuadraticBirth CrossHorseshoe
namespace LinkedHorseshoe.Flex.Good

variable {r : ℕ} {F : CrDiffeo r Plane}
variable (G : Good F) (hr : 1 ≤ r)

private theorem swap_dist (p q : Pt) : dist p.swap q.swap = dist p q := by
  simp [Prod.dist_eq,max_comm]

def reverse : Field G.C.dual where
  M := fun b a z => Inversion.flipOp
    (Inversion.inv (G.secant b a.swap z.swap) (G.secant_bound hr b _ _))
  d := 2/5
  g := 3
  hd := by constructor <;> norm_num
  hg := by constructor <;> norm_num
  sm := G.small
  bound := by
    intro b a z
    rw [← Inversion.flip_T]
    exact (Inversion.flip_lip _ _).trans (Inversion.inv_bound _)
  lip := by
    intro b a z a' z'
    refine (Inversion.flip_lip _ _).trans ((Inversion.inv_lip _ _).trans ?_)
    have he := G.secant_lip hr b a.swap z.swap a'.swap z'.swap
    rw [swap_dist, swap_dist] at he
    refine (mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ) ≤ 16)).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by norm_num) (le_max_of_le_left dist_nonneg)
  move := by
    intro b a z
    change (Inversion.inv (G.secant b a.swap z.swap) (G.secant_bound hr b _ _)
      (dst G.C b a.swap - dst G.C b z.swap)).swap =
      (src G.C b a.swap - src G.C b z.swap).swap
    have hh : G.secant b a.swap z.swap (src G.C b a.swap - src G.C b z.swap) =
        dst G.C b a.swap - dst G.C b z.swap := (G.forward hr).move b a.swap z.swap
    rw [← hh, Inversion.inv_apply]

theorem reverse_forward (b : Bool) (p q : Pt) (z : Plane) :
    (G.reverse hr).M b p.swap q.swap (((G.forward hr).M b p q z).swap) = z.swap :=
  congrArg Prod.swap (Inversion.inv_apply (G.secant_bound hr b p q) z)

theorem forward_reverse (b : Bool) (p q : Pt) (z : Plane) :
    (G.forward hr).M b p q (((G.reverse hr).M b p.swap q.swap z).swap) = z.swap :=
  Inversion.apply_inv (G.secant_bound hr b p q) z.swap

theorem reverse_self (b : Bool) (p : Pt) (z : Plane) :
    (G.reverse hr).M b p.swap p.swap (fderiv ℝ (⇑F) (src G.C b p) z).swap = z.swap := by
  rw [← G.forward_self hr b p]
  exact G.reverse_forward hr b p p z

include hr in
theorem fields :
    ∃ D : Field G.C, ∃ E : Field G.C.dual,
      (∀ b p, D.M b p p = fderiv ℝ (⇑F) (src G.C b p)) ∧
      (∀ b (p : Pt) z, E.M b p.swap p.swap (D.M b p p z).swap = z.swap) :=
  ⟨G.forward hr, G.reverse hr, G.forward_self hr, fun b p => G.reverse_forward hr b p p⟩

end LinkedHorseshoe.Flex.Good

