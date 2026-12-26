import DilationIsotopy
import FlexMap

/-!
# A compactly supported realization of the folded horseshoe

The diagonal saddle is joined to the identity by positive diagonal maps.
The remaining four shears, as a single composition, agree with the identity
near the origin, so conjugation by dilations gives their isotopy. Both
isotopies may be realized on arbitrarily large compact sets.
-/

noncomputable section
open Set Filter Topology Function Metric QuadraticBirth Newhouse Newhouse.Localization
open scoped ContDiff
namespace LinkedHorseshoe.Flex

namespace Supported
private abbrev D := QuadraticBirth.diagonal (1/3) (5/2)
private abbrev T := QuadraticBirth.diagonal 3 (2/5)
private def a (t : ℝ) := 1/3+2/3*(1-t)^2
private def b (t : ℝ) := 1+3/2*t^2

private def path (t : ℝ) : Plane → Plane := QuadraticBirth.diagonal (a t) (b t)

private theorem path_smooth : ContDiff ℝ ∞ (fun z : ℝ × Plane => path z.1 z.2) := by
  change ContDiff ℝ ∞ (fun z : ℝ × Plane => (a z.1 * z.2.1,b z.1 * z.2.2))
  unfold a b
  fun_prop

private theorem path_inv (t : ℝ) :
    ∃ g, ContDiff ℝ ∞ g ∧ LeftInverse g (path t) ∧ RightInverse g (path t) := by
  have ha : a t ≠ 0 := by unfold a; positivity
  have hb : b t ≠ 0 := by unfold b; positivity
  refine ⟨_,(QuadraticBirth.diagonal (a t)⁻¹ (b t)⁻¹).contDiff,?_,?_⟩
  · intro z
    ext <;> simp [path,QuadraticBirth.diagonal,ha,hb]
  · intro z
    ext <;> simp [path,QuadraticBirth.diagonal,ha,hb]

variable {K : Set Plane}

private theorem saddle_join (hK : IsCompact K) : Join K id D := by
  have h := Localization.join hK path_smooth path_inv 0 1
  have h₀ : path 0 = id := by
    funext z
    ext <;> norm_num [path,QuadraticBirth.diagonal,a,b]
  have h₁ : path 1 = D := by norm_num [path,a,b,D]
  rwa [h₀,h₁] at h

private theorem undo (z : Plane) : T (D z) = z := by
  ext <;> simp [T,D,QuadraticBirth.diagonal]; ring

private theorem redo (z : Plane) : D (T z) = z := by
  ext <;> simp [T,D,QuadraticBirth.diagonal]; ring

private theorem germ (μ : ℝ) : (⇑(paddedFamily μ)) =ᶠ[𝓝 0] (⇑D) := by
  have hx : ∀ᶠ z : Plane in 𝓝 0, z.1 < 1001/1000 :=
    continuous_fst.continuousAt.eventually (gt_mem_nhds (by norm_num))
  have hy : ∀ᶠ z : Plane in 𝓝 0, z.2 < 403/1000 :=
    continuous_snd.continuousAt.eventually (gt_mem_nhds (by norm_num))
  filter_upwards [hx,hy] with z h₁ h₂
  have h : (z.1/3,5*z.2/2) = D z := by
    ext <;> simp [D,QuadraticBirth.diagonal] <;> ring
  exact (bottom μ z.1 z.2 h₁.le h₂.le).trans h

/-- Removing the initial diagonal leaves a composition of shears with
the identity germ at zero. -/
private theorem shear_join (hK : IsCompact K) (F : Plane ≃ Plane)
    (hf : ContDiff ℝ ∞ (⇑F)) (hi : ContDiff ℝ ∞ (⇑F.symm))
    (hD : (⇑F) =ᶠ[𝓝 0] (⇑D)) : Join K id (F ∘ T) := by
  refine realize_germ (f := F ∘ T) (g := D ∘ F.symm)
    hK (hf.comp T.contDiff) ?_ (D.contDiff.comp hi) ?_ ?_
  · have hc : Tendsto T (𝓝 0) (𝓝 0) := by simpa using T.continuous.tendsto 0
    exact (hc.eventually hD).mono fun z hz => hz.trans (redo z)
  · intro z
    simp only [comp_apply,Equiv.symm_apply_apply,redo]
  · intro z
    simp only [comp_apply,undo,Equiv.apply_symm_apply]

private theorem family_join (hK : IsCompact K) (F : ℝ → Plane ≃ Plane)
    (hf : ContDiff ℝ ∞ (fun z : ℝ × Plane => F z.1 z.2))
    (hi : ContDiff ℝ ∞ (fun z : ℝ × Plane => (F z.1).symm z.2))
    (μ : ℝ) (hD : (⇑(F μ)) =ᶠ[𝓝 0] (⇑D)) : Join K id (F μ) := by
  have hμ : ContDiff ℝ ∞ (fun x : Plane => (μ,x)) := contDiff_const.prodMk contDiff_id
  obtain ⟨H,R,hR,hH,hI,hfix,he⟩ := shear_join (hK.image D.continuous) (F μ)
    (hf.comp hμ) (hi.comp hμ) hD
  apply (saddle_join hK).trans
  refine ⟨H,R,hR,hH,hI,hfix,?_⟩
  intro z hz
  simpa only [comp_apply,undo] using he (D z) (mem_image_of_mem D hz)

/-- Realization on any compact set, at every value of the gate parameter. -/
theorem padded_join (hK : IsCompact K) (μ : ℝ) : Join K id (paddedFamily μ) :=
  family_join hK paddedFamily padded_smooth padded_smooth_inverse μ (germ μ)

end Supported

/-- A smooth representative of the base map agreeing on any compact set.
The support bound can be taken larger than any prescribed constant. -/
theorem supported_on (r : ℕ) {K : Set Plane} (hK : IsCompact K) (L : ℝ) :
    ∃ (F : CrDiffeo r Plane) (R : ℝ), L < R ∧
      (∀ x ∉ closedBall (0 : Plane) R, F x = x) ∧
      EqOn (⇑F) (⇑(base r)) K := by
  obtain ⟨H,R,_,hf,hi,hfix,he⟩ := Supported.padded_join hK (1/2)
  refine ⟨⟨H,contDiff_infty.mp hf r,contDiff_infty.mp hi r⟩,max R (L+1),
    lt_max_of_lt_right (by linarith),?_,fun z hz => he z hz⟩
  exact fun z hz => hfix z (fun h => hz (closedBall_subset_closedBall (le_max_left _ _) h))

/-- Agreement on the closed ball of radius three gives a neighborhood
of the entire closed ball of radius two. -/
theorem supported_base (r : ℕ) :
    ∃ (F : CrDiffeo r Plane) (R : ℝ), 3 < R ∧
      (∀ x ∉ closedBall (0 : Plane) R, F x = x) ∧
      EqOn (⇑F) (⇑(base r)) (closedBall 0 3) :=
  supported_on r (isCompact_closedBall _ _) 3

end LinkedHorseshoe.Flex
