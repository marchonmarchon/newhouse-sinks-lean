import LoopTails
import PhysicalLoop

/-!
# Homoclinic tails produce the chart-loop data

When the stable and unstable axes are straight in the ambient coordinates
near the fixed point, homotheties give the required family of local models.
-/

noncomputable section
open Function Filter Topology Metric Set
namespace Newhouse.TangencyTails
open SaddleBlock

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {f : E × ℝ → E × ℝ} (T : TangencyTails f)

private def scalarModel (f : E × ℝ → E × ℝ) {δ : ℝ} (hδ : 0 < δ) :
    LocalModel f (zoom f δ) where
  put x := δ • x
  get x := δ⁻¹ • x
  jet _ _ := (contDiff_id.const_smul δ).contDiffAt
  invJet _ _ := (contDiff_id.const_smul δ⁻¹).contDiffAt
  left _ _ := Eventually.of_forall fun z => inv_smul_smul₀ hδ.ne' z
  right _ _ := Eventually.of_forall fun z => smul_inv_smul₀ hδ.ne' z
  motion _ _ := Eventually.of_forall fun z => (smul_inv_smul₀ hδ.ne' (f (δ • z))).symm

theorem chart_loops {A : E →L[ℝ] E} {γ : ℝ}
    (hf : ContDiff ℝ 1 f) (h2 : ContDiffAt ℝ 2 f 0)
    (hx : ∀ᶠ y in 𝓝 (0 : ℝ), (f (0,y)).1 = 0)
    (hy : ∀ᶠ x in 𝓝 (0 : E), (f (x,0)).2 = 0)
    (h0 : ∀ v, fderiv ℝ f 0 v = (A v.1, γ * v.2))
    (hexp : 1 < |γ|) (hdiss : ‖A‖ * |γ| < 1) :
    ∀ᶠ i : ℕ in atTop, ∃ D : ChartLoop E f,
      D.C.put (D.a,0) = (T.a i,0) ∧ D.C.put (0,D.v) = (0,T.v i) ∧
      D.k = i+T.k+i := by
  obtain ⟨δ,⟨H⟩,hp⟩ := ((small_zoom h2 hx hy h0 hexp hdiss).and
    (self_mem_nhdsWithin : Ioi (0:ℝ) ∈ 𝓝[>] (0:ℝ))).exists
  change 0 < δ at hp
  filter_upwards [T.entry.eventually (closedBall_mem_nhds _ hp),
    T.exit.eventually (closedBall_mem_nhds _ hp)] with i h₁ h₂
  let M := scalarModel f hp
  let a := δ⁻¹ • T.a i
  let v := δ⁻¹ • T.v i
  have ha : ‖a‖ ≤ 1 := by
    unfold a
    rw [norm_smul,norm_inv,Real.norm_of_nonneg hp.le,inv_mul_le_iff₀ hp,mul_one]
    simpa only [mem_closedBall,dist_zero_right] using h₁
  have hv : ‖v‖ ≤ 1 := by
    unfold v
    rw [norm_smul,norm_inv,Real.norm_of_nonneg hp.le,inv_mul_le_iff₀ hp,mul_one]
    simpa only [mem_closedBall,dist_zero_right] using h₂
  have hq : M.put (a,0) = (T.a i,0) :=
    Prod.ext (smul_inv_smul₀ hp.ne' (T.a i)) (smul_zero δ)
  have hw : M.put (0,v) = (0,T.v i) :=
    Prod.ext (smul_zero δ) (smul_inv_smul₀ hp.ne' (T.v i))
  have hk := T.positive
  obtain ⟨hl,ht⟩ := T.longer hf i
  refine ⟨⟨zoom f δ,M,H,a,v,i+T.k+i,ha,hv,
    smul_ne_zero (inv_ne_zero hp.ne') (T.off i),by omega,?_,?_⟩,hq,hw,rfl⟩
  · rwa [hq,hw]
  · rw [hq,hw]
    have hd (r : ℝ) (x : E × ℝ) : fderiv ℝ (fun z => r • z) x =
        r • ContinuousLinearMap.id ℝ (E × ℝ) :=
      ((hasFDerivAt_id x).const_smul r).fderiv
    change (fderiv ℝ (fun z => δ⁻¹ • z) (T.a i,0)
      (fderiv ℝ (f^[i+T.k+i]) (0,T.v i) (fderiv ℝ (fun z => δ • z) (0,v) (0,1)))).2 = 0
    rw [hd,hd,ContinuousLinearMap.smul_apply,ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.id_apply,ContinuousLinearMap.id_apply,map_smul,
      inv_smul_smul₀ hp.ne']
    exact ht

end Newhouse.TangencyTails

