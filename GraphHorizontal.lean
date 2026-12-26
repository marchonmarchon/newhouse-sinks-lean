import GraphData
import ChartSmall

/-!
# Horizontal reparametrization of a small graph

In the coordinates of the base diffeomorphism the projection of the image
of a graph is a small Lipschitz perturbation of the identity. Consequently
each image is a graph over the entire plane.
-/

noncomputable section
open Set Filter Topology Function QuadraticBirth
open scoped NNReal ContDiff
namespace Newhouse.Graph

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
variable {r : ℕ} {F : CrDiffeo r (Plane × Y)} {A : CrDiffeo 2 Plane} {L ε : ℝ}
variable {g : Plane → Y}

theorem Admissible.close (hg : Admissible g) (x z : Plane) : ‖g x-g z‖ ≤ ‖x-z‖ := by
  have h := (convex_univ : Convex ℝ (univ : Set Plane)).norm_image_sub_le_of_norm_fderiv_le
    (fun p _ => hg.reg.differentiable one_ne_zero p) (fun p _ => hg.der p)
    (mem_univ z) (mem_univ x)
  simpa only [one_mul] using h

theorem Admissible.graph_close (hg : Admissible g) (x z : Plane) :
    ‖(x,g x) - (z,g z)‖ ≤ ‖x-z‖ := by
  rw [Prod.norm_def]
  exact max_le le_rfl (hg.close x z)

namespace Bounds
variable (H : Bounds F A L ε)
include H

theorem pos : 0 < L := by linarith [H.hL]

theorem le4 : L ≤ L^4 := by
  have h : 1 ≤ L := by linarith [H.hL]
  exact le_self_pow₀ h (by decide)

theorem tight : ε * L ≤ 1/1000 := by
  have h := mul_le_mul_of_nonneg_left H.le4 H.he
  linarith [H.small]

theorem tiny : ε ≤ 1/1000 := by
  have h := mul_le_mul_of_nonneg_left H.hL H.he
  linarith [H.tight,H.he]

theorem err_reg : ContDiff ℝ 1 (err F A) := by
  have ha : ContDiff ℝ 1 (⇑A) := A.regular.of_le (by norm_num)
  exact (F.regular.of_le (by exact_mod_cast H.hr : (1 : WithTop ℕ∞) ≤ r)).sub
    ((ha.comp contDiff_fst).prodMk contDiff_const)

theorem err_close (x z : Plane × Y) :
    ‖err F A x - err F A z‖ ≤ ε * ‖x-z‖ :=
  (convex_univ : Convex ℝ (univ : Set (Plane × Y))).norm_image_sub_le_of_norm_fderiv_le
    (fun p _ => H.err_reg.differentiable one_ne_zero p) (fun p _ => H.der p)
    (mem_univ z) (mem_univ x)

private theorem correction (hg : Admissible g) :
    ∃ S : CrDiffeo 1 Plane, (∀ x, S (A x) = horizontal F g x) ∧
      ∀ x z, ‖S.homeo.symm x - S.homeo.symm z‖ ≤ 2 * ‖x-z‖ := by
  let a := A.homeo.symm
  let u := fun x => (err F A (a x, g (a x))).1
  have ha : ContDiff ℝ 1 a := A.inverse_regular.of_le (by norm_num)
  have hu : ContDiff ℝ 1 u := (H.err_reg.comp (ha.prodMk (hg.reg.comp ha))).fst
  have huLip : LipschitzWith (1/2:ℝ≥0) u := by
    apply lipschitzWith_iff_norm_sub_le.mpr
    intro x z
    have he := H.err_close (a x,g (a x)) (a z,g (a z))
    refine (norm_fst_le _).trans (he.trans ?_)
    have h := (hg.graph_close (a x) (a z)).trans (H.inv x z)
    refine (mul_le_mul_of_nonneg_left h H.he).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by norm_num; linarith [H.tight]) (norm_nonneg _)
  obtain ⟨S,he,hS,hI⟩ := ManifoldTarget.small_diffeo (r := 1) le_rfl u
    (by simpa using hu) huLip (by norm_num)
  refine ⟨⟨S,hS,hI⟩,?_,?_⟩
  · intro x
    change S (A x) = _
    simp [he,u,a,err,horizontal]
  · intro x z
    change ‖S.symm x - S.symm z‖ ≤ _
    have h (x : Plane) : S.symm x + u (S.symm x) = x := by
      simpa only [he] using S.apply_symm_apply x
    have h₁ := huLip.norm_sub_le (S.symm x) (S.symm z)
    norm_num at h₁
    have hh : S.symm x - S.symm z = (x-z) - (u (S.symm x)-u (S.symm z)) := by
      apply (eq_sub_iff_add_eq).mpr
      rw [sub_add_sub_comm,h,h]
    have hb := norm_sub_le (x-z) (u (S.symm x)-u (S.symm z))
    rw [← hh] at hb
    linarith

theorem horizontal_diffeo (hg : Admissible g) :
    ∃ G : CrDiffeo 1 Plane, (⇑G) = horizontal F g ∧
      (∀ x z, ‖G.homeo.symm x - G.homeo.symm z‖ ≤ 2*L*‖x-z‖) ∧
      ∀ x, ‖fderiv ℝ (⇑G.homeo.symm) x‖ ≤ 2*L := by
  obtain ⟨S,he,hs⟩ := H.correction hg
  let G : CrDiffeo 1 Plane :=
    ⟨A.homeo.trans S.homeo,S.regular.comp (A.regular.of_le (by norm_num)),
      (A.inverse_regular.of_le (by norm_num)).comp S.inverse_regular⟩
  have hb (x z : Plane) : ‖G.homeo.symm x - G.homeo.symm z‖ ≤ 2*L*‖x-z‖ := by
    refine (H.inv (S.homeo.symm x) (S.homeo.symm z)).trans ?_
    exact (mul_le_mul_of_nonneg_left (hs x z) H.pos.le).trans_eq (by ring)
  refine ⟨G,funext he,hb,?_⟩
  intro x
  have hd := G.inverse_regular.differentiable (by simp) x
  have hl : LipschitzWith (⟨2*L,by have := H.pos; positivity⟩ : ℝ≥0) G.homeo.symm :=
    lipschitzWith_iff_norm_sub_le.mpr hb
  exact hd.hasFDerivAt.le_of_lipschitz hl

end Bounds
end Newhouse.Graph
