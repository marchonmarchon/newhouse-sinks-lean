import GraphData

/-! # Lipschitz control of the differential of a global inverse -/
noncomputable section
open Function QuadraticBirth
namespace Newhouse.Graph

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem inverse_compositions (G : CrDiffeo 1 E) (x : E) :
    let a := fderiv ℝ (⇑G) (G.homeo.symm x)
    let b := fderiv ℝ (⇑G.homeo.symm) x
    a.comp b = ContinuousLinearMap.id ℝ E ∧ b.comp a = ContinuousLinearMap.id ℝ E := by
  have hg := G.regular.differentiable (by simp)
  have hi := G.inverse_regular.differentiable (by simp)
  have h₁ := fderiv_comp x (hg (G.homeo.symm x)) (hi x)
  have h₂ := fderiv_comp (G.homeo.symm x) (hi (G (G.homeo.symm x))) (hg _)
  rw [show (⇑G) ∘ G.homeo.symm = id from funext G.homeo.apply_symm_apply,fderiv_id] at h₁
  rw [show (⇑G.homeo.symm) ∘ G = id from funext G.homeo.symm_apply_apply,fderiv_id,
    G.homeo.apply_symm_apply] at h₂
  exact ⟨h₁.symm,h₂.symm⟩

private theorem operator_identity (a b c d : E →L[ℝ] E)
    (h : b.comp a = ContinuousLinearMap.id ℝ E)
    (k : c.comp d = ContinuousLinearMap.id ℝ E) :
    b-d = b.comp ((c-a).comp d) := by
  apply ContinuousLinearMap.ext
  intro v
  have hh : b (a (d v)) = d v := DFunLike.congr_fun h (d v)
  have hk : c (d v) = v := DFunLike.congr_fun k v
  simp only [ContinuousLinearMap.sub_apply,ContinuousLinearMap.comp_apply,map_sub,hh,hk]

/-- Four Lipschitz factors occur when passing from DG to D(G⁻¹). -/
theorem inverse_lip (G : CrDiffeo 1 E) {K : ℝ} (hk : 0 ≤ K)
    (h : ∀ x z, ‖fderiv ℝ (⇑G) x - fderiv ℝ (⇑G) z‖ ≤ K*‖x-z‖)
    (hi : ∀ x z, ‖G.homeo.symm x-G.homeo.symm z‖ ≤ K*‖x-z‖)
    (hd : ∀ x, ‖fderiv ℝ (⇑G.homeo.symm) x‖ ≤ K) (x z : E) :
    ‖fderiv ℝ (⇑G.homeo.symm) x - fderiv ℝ (⇑G.homeo.symm) z‖ ≤ K^4 * ‖x-z‖ := by
  have he := (h (G.homeo.symm z) (G.homeo.symm x)).trans
    (mul_le_mul_of_nonneg_left (hi z x) hk)
  rw [norm_sub_rev z x] at he
  rw [operator_identity _ _ _ _ (inverse_compositions G x).2 (inverse_compositions G z).1]
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  calc
    _ ≤ K * (K * (K * ‖x-z‖) * K) :=
      mul_le_mul (hd x) ((ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul he (hd z) (norm_nonneg _) (by positivity))) (norm_nonneg _) hk
    _ = _ := by ring

end Newhouse.Graph
