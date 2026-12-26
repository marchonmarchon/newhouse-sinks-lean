import GraphHorizontal

/-! # Uniform estimates for the derivatives of the two image coordinates -/

noncomputable section
open Set Filter Topology Function QuadraticBirth
namespace Newhouse.Graph

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
variable {r : ℕ} {F : CrDiffeo r (Plane × Y)} {A : CrDiffeo 2 Plane} {L ε : ℝ}
variable {g : Plane → Y}

theorem op_variation {U V W : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    (A B : V →L[ℝ] W) (C D : U →L[ℝ] V) :
    ‖A.comp C - B.comp D‖ ≤ ‖A‖ * ‖C-D‖ + ‖A-B‖ * ‖D‖ := by
  have h : A.comp C - B.comp D = A.comp (C-D) + (A-B).comp D := by
    apply ContinuousLinearMap.ext
    intro v
    simp only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.sub_apply,
      ContinuousLinearMap.add_apply,map_sub]
    abel
  rw [h]
  exact (norm_add_le _ _).trans (add_le_add (A.opNorm_comp_le _) ((A-B).opNorm_comp_le _))

def graph (g : Plane → Y) (x : Plane) := (x,g x)

theorem Admissible.graph_reg (hg : Admissible g) : ContDiff ℝ 1 (graph g) :=
  contDiff_id.prodMk hg.reg

theorem Admissible.dgraph (hg : Admissible g) (x : Plane) :
    fderiv ℝ (graph g) x = (ContinuousLinearMap.id ℝ Plane).prod (fderiv ℝ g x) :=
  ((hasFDerivAt_id (𝕜 := ℝ) x).prodMk
    (hg.reg.differentiable one_ne_zero x).hasFDerivAt).fderiv

theorem Admissible.graph_der (hg : Admissible g) (x : Plane) :
    ‖fderiv ℝ (graph g) x‖ ≤ 1 := by
  rw [hg.dgraph]
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro v
  rw [Prod.norm_def,one_mul]
  exact max_le le_rfl (((fderiv ℝ g x).le_opNorm v).trans
    (mul_le_of_le_one_left (norm_nonneg _) (hg.der x)))

theorem Admissible.graph_lip (hg : Admissible g) (x z : Plane) :
    ‖fderiv ℝ (graph g) x - fderiv ℝ (graph g) z‖ ≤ ‖x-z‖ := by
  rw [hg.dgraph,hg.dgraph]
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro v
  rw [Prod.norm_def]
  change max ‖v-v‖ ‖(fderiv ℝ g x - fderiv ℝ g z) v‖ ≤ _
  rw [sub_self,norm_zero,max_eq_right (norm_nonneg _)]
  exact ((fderiv ℝ g x - fderiv ℝ g z).le_opNorm v).trans
    (mul_le_mul_of_nonneg_right (hg.lip x z) (norm_nonneg _))

def residual (F : CrDiffeo r (Plane × Y)) (A : CrDiffeo 2 Plane) (g : Plane → Y) :=
  err F A ∘ graph g

def vertical (F : CrDiffeo r (Plane × Y)) (g : Plane → Y) (x : Plane) := (F (x,g x)).2

namespace Bounds
variable (H : Bounds F A L ε)
include H

theorem residual_reg (hg : Admissible g) : ContDiff ℝ 1 (residual F A g) :=
  H.err_reg.comp hg.graph_reg

theorem dres (hg : Admissible g) (x : Plane) :
    fderiv ℝ (residual F A g) x =
      (fderiv ℝ (err F A) (graph g x)).comp (fderiv ℝ (graph g) x) :=
  fderiv_comp x (H.err_reg.differentiable one_ne_zero _) (hg.graph_reg.differentiable one_ne_zero x)

theorem residual_der (hg : Admissible g) (x : Plane) :
    ‖fderiv ℝ (residual F A g) x‖ ≤ ε := by
  rw [H.dres hg]
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    ((mul_le_of_le_one_right (norm_nonneg _) (hg.graph_der x)).trans (H.der _))

theorem residual_lip (hg : Admissible g) (x z : Plane) :
    ‖fderiv ℝ (residual F A g) x - fderiv ℝ (residual F A g) z‖ ≤ 2 * ε * ‖x-z‖ := by
  rw [H.dres hg,H.dres hg]
  refine (op_variation _ _ _ _).trans ?_
  rw [two_mul,add_mul]
  refine add_le_add (mul_le_mul (H.der _) (hg.graph_lip x z) (norm_nonneg _) H.he) ?_
  exact (mul_le_of_le_one_right (norm_nonneg _) (hg.graph_der z)).trans
    ((H.lip _ _).trans (mul_le_mul_of_nonneg_left (hg.graph_close x z) H.he))

theorem horizontal_der (hg : Admissible g) (x : Plane) :
    fderiv ℝ (horizontal F g) x = fderiv ℝ (⇑A) x +
      (ContinuousLinearMap.fst ℝ Plane Y).comp (fderiv ℝ (residual F A g) x) := by
  have h : horizontal F g = fun z => A z + (residual F A g z).1 := by
    funext z
    simp [horizontal,residual,err,graph]
  rw [h]
  exact ((A.regular.differentiable (by norm_num) x).hasFDerivAt.add
    (((H.residual_reg hg).differentiable one_ne_zero x).hasFDerivAt.fst)).fderiv

theorem horizontal_lip (hg : Admissible g) (x z : Plane) :
    ‖fderiv ℝ (horizontal F g) x - fderiv ℝ (horizontal F g) z‖ ≤ 2*L*‖x-z‖ := by
  rw [H.horizontal_der hg,H.horizontal_der hg,add_sub_add_comm]
  refine (norm_add_le _ _).trans ?_
  rw [two_mul,add_mul]
  refine add_le_add (H.alp x z) ?_
  apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg H.pos.le (norm_nonneg _))
  intro v
  let D := fderiv ℝ (residual F A g) x - fderiv ℝ (residual F A g) z
  exact (norm_fst_le (D v)).trans ((D.le_opNorm v).trans (mul_le_mul_of_nonneg_right
    ((H.residual_lip hg x z).trans (mul_le_mul_of_nonneg_right
      (by linarith [H.hL,H.tiny]) (norm_nonneg _))) (norm_nonneg _)))

theorem vertical_reg (hg : Admissible g) : ContDiff ℝ 1 (vertical F g) := by
  have hf : ContDiff ℝ 1 (⇑F) := F.regular.of_le (by exact_mod_cast H.hr)
  exact (hf.comp hg.graph_reg).snd

theorem vertical_value (hg : Admissible g) (x : Plane) : ‖vertical F g x‖ ≤ ε := by
  simpa only [err,Prod.snd_sub,sub_zero,vertical] using
    (norm_snd_le _).trans (H.val (x,g x) (hg.val x))

theorem vertical_der (hg : Admissible g) (x : Plane) :
    fderiv ℝ (vertical F g) x =
      (ContinuousLinearMap.snd ℝ Plane Y).comp (fderiv ℝ (residual F A g) x) := by
  have h : vertical F g = fun z => (residual F A g z).2 := by
    funext z
    simp [vertical,residual,err,graph]
  rw [h]
  exact ((H.residual_reg hg).differentiable one_ne_zero x).hasFDerivAt.snd.fderiv

theorem vertical_small (hg : Admissible g) (x : Plane) :
    ‖fderiv ℝ (vertical F g) x‖ ≤ ε := by
  rw [H.vertical_der hg]
  apply ContinuousLinearMap.opNorm_le_bound _ H.he
  intro v
  let D := fderiv ℝ (residual F A g) x
  exact (norm_snd_le (D v)).trans ((D.le_opNorm v).trans
    (mul_le_mul_of_nonneg_right (H.residual_der hg x) (norm_nonneg _)))

theorem vertical_lip (hg : Admissible g) (x z : Plane) :
    ‖fderiv ℝ (vertical F g) x - fderiv ℝ (vertical F g) z‖ ≤ 2*ε*‖x-z‖ := by
  rw [H.vertical_der hg,H.vertical_der hg]
  apply ContinuousLinearMap.opNorm_le_bound _
    (mul_nonneg (mul_nonneg (by norm_num) H.he) (norm_nonneg _))
  intro v
  let D := fderiv ℝ (residual F A g) x - fderiv ℝ (residual F A g) z
  exact (norm_snd_le (D v)).trans ((D.le_opNorm v).trans
    (mul_le_mul_of_nonneg_right (H.residual_lip hg x z) (norm_nonneg _)))

end Bounds
end Newhouse.Graph
