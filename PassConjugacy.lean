import ManifoldPass
import ChartTransport

/-! # Transport of a separated long pass by a linear change of coordinates -/
noncomputable section
open Function Set Filter Topology
namespace Newhouse.ManifoldTarget
variable {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r : ℕ} {F : CrDiffeo r X} {G : CrDiffeo r E} {V : Set X}

/-- The two limiting tangent maps are the linear chart and its inverse.
The expanding coefficients and the exact return times are unchanged. -/
theorem PassData.conjugate (D : PassData F V) (hr : 1 ≤ r) (e : X ≃L[ℝ] E)
    (h : ∀ x, G (e x) = e (F x)) : Nonempty (PassData G (e '' V)) := by
  have hf : ContDiff ℝ 1 (⇑F) := F.regular.of_le (by exact_mod_cast hr)
  have hi (n : ℕ) (x : X) : (⇑G)^[n] (e x) = e ((⇑F)^[n] x) := by
    induction n with
    | zero => rfl
    | succ n ih => rw [iterate_succ_apply',iterate_succ_apply',ih,h]
  have hj (n : ℕ) (x : X) :
      fderiv ℝ (⇑G)^[n] (e x) = e.toContinuousLinearMap.comp
        ((fderiv ℝ (⇑F)^[n] x).comp e.symm.toContinuousLinearMap) := by
    have he : (⇑G)^[n] = e ∘ (⇑F)^[n] ∘ e.symm := by
      funext y
      simp only [comp_apply,← hi,e.apply_symm_apply]
    have hd := (c1_iterate hf n).differentiable one_ne_zero
    have hd' := e.hasFDerivAt.comp (e x)
      ((hd (e.symm (e x))).hasFDerivAt.comp (e x) e.symm.hasFDerivAt)
    rw [he]
    simpa only [e.symm_apply_apply] using hd'.fderiv
  have ht : Tendsto (fun _ : ℕ => e.toContinuousLinearMap) atTop (𝓝 e.toContinuousLinearMap) :=
    tendsto_const_nhds
  have hs : Tendsto (fun _ : ℕ => e.symm.toContinuousLinearMap) atTop
      (𝓝 e.symm.toContinuousLinearMap) := tendsto_const_nhds
  refine ⟨⟨e D.q,e D.w,e D.u,D.m.comp e.symm.toContinuousLinearMap,
    fun n => e (D.x n),e '' D.O,e.toHomeomorph.isOpenMap _ D.opened,
    mem_image_of_mem _ D.inside,(e.continuous.tendsto _).comp D.entry,?_,?_,?_,
    D.profile.transport ht hs (Eventually.of_forall fun n => hj n (D.x n)),?_,?_,?_⟩⟩
  · exact ((e.continuous.tendsto _).comp D.exit).congr'
      (Eventually.of_forall fun n => (hi n (D.x n)).symm)
  · intro n j hj'
    rw [hi]
    exact mem_image_of_mem _ (D.loc n j hj')
  · intro n j hj' hj''
    rw [hi]
    rintro ⟨y,hy,he⟩
    exact D.miss n j hj' hj'' (e.injective he ▸ hy)
  · obtain ⟨v,d,hv,hd⟩ := D.dual
    exact ⟨e v,d.comp e.symm.toContinuousLinearMap,by simp [hv],by simp [hd]⟩
  · rw [h,D.contact]
  · have h1 := hj 1 D.w
    rw [iterate_one,iterate_one] at h1
    simp [h1,D.tangent]

end Newhouse.ManifoldTarget
