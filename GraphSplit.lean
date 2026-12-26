import GraphProject
/-!
# Derivative splitting along the invariant graph

The pulled back projection gives exact agreement of the horizontal
components after n iterations. The residual normal displacement shrinks
geometrically, including after multiplication by the scale of the
dominant rank-one term.
-/
noncomputable section
open Function Set Filter Topology
namespace Newhouse.ManifoldTarget.GraphLift
variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {r : ℕ}
    {F : CrDiffeo r (X × Y)} {G : CrDiffeo 1 X} {g : X → Y} {L : ℝ}

def residual (F : CrDiffeo r (X × Y)) (G : CrDiffeo 1 X) (g : X → Y) (n : ℕ) (x : X) :=
  fderiv ℝ (⇑F)^[n] (embed g x) - (tang g ((⇑G)^[n] x)).comp
    ((fderiv ℝ (⇑G)^[n] x).comp (proj F G g n x))

namespace Data
variable (H : Data F G g L)
include H

theorem recover (n : ℕ) (x : X) (z : X × Y) :
    fderiv ℝ (⇑G)^[n] x (proj F G g n x z) =
      (fderiv ℝ (⇑F)^[n] (embed g x) z).1 := by
  induction n generalizing x z with
  | zero => simp [proj]
  | succ n ih =>
    rw [iterate_succ,iterate_succ,
      fderiv_comp _ ((c1_iterate (regG G) n).differentiable one_ne_zero _)
        ((regG G).differentiable one_ne_zero _),
      fderiv_comp _ ((c1_iterate H.regF n).differentiable one_ne_zero _)
        (H.regF.differentiable one_ne_zero _),
      proj,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply,(inverse_right G),ih,ContinuousLinearMap.comp_apply,
      show F (embed g x) = embed g (G x) from H.invariant x]

theorem residual_eq (n : ℕ) (x : X) (z : X × Y) :
    residual F G g n x z = normal g ((⇑G)^[n] x) (fderiv ℝ (⇑F)^[n] (embed g x) z) := by
  rw [residual, ContinuousLinearMap.sub_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, H.recover]
  rfl

theorem strip (x : X) (z : X × Y) :
    normal g (G x) (fderiv ℝ (⇑F) (embed g x) z) =
      normal g (G x) (fderiv ℝ (⇑F) (embed g x) (normal g x z)) := by
  have ht (y v : X) : (tang g y v).1 = v := by rw [H.tangent]
  unfold normal
  rw [map_sub,H.intertwine,Prod.fst_sub,ht,map_sub]
  abel

theorem decay (x : X) (z : X × Y) :
    ‖normal g (G x) (fderiv ℝ (⇑F) (embed g x) z)‖ ≤ 1/5*‖normal g x z‖ := by
  rw [H.strip]
  refine (H.normal_bound _ _).trans ?_
  have hh : 1/(10*L) ≤ 1/10 := by
    apply one_div_le_one_div_of_le (by norm_num)
    linarith [H.bound]
  have hu := (H.step x z).trans (mul_le_mul_of_nonneg_right hh (norm_nonneg _))
  linarith

theorem bound_residual (n : ℕ) (x : X) : ‖residual F G g n x‖ ≤ 2*(1/5:ℝ)^n := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro z
  rw [H.residual_eq]
  induction n with
  | zero =>
    rw [iterate_zero,iterate_zero,fderiv_id,pow_zero,mul_one]
    exact H.normal_bound x z
  | succ n ih =>
    rw [iterate_succ_apply',iterate_succ',
      fderiv_comp _ (H.regF.differentiable one_ne_zero _)
        ((c1_iterate H.regF n).differentiable one_ne_zero _),
      ContinuousLinearMap.comp_apply,H.motion]
    refine (H.decay _ _).trans ?_
    rw [pow_succ]
    linarith

end Data
end Newhouse.ManifoldTarget.GraphLift
