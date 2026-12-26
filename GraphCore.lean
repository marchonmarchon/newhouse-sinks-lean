import FlexSupport
noncomputable section
open Set Filter Topology QuadraticBirth Newhouse CrossHorseshoe Function
namespace LinkedHorseshoe.Flex

open Metric Newhouse.Localization
open scoped ContDiff
structure Core (A : CrDiffeo 2 Plane) (L : ℝ) : Prop where
  agrees : EqOn (⇑A) (⇑(base 2)) (closedBall 0 3)
  smooth : ContDiff ℝ ∞ A.homeo
  backward : ContDiff ℝ ∞ A.homeo.symm
  large : 4 ≤ L
  inv : ∀ x z, ‖A.homeo.symm x - A.homeo.symm z‖ ≤ L * ‖x-z‖
  alp : ∀ x z, ‖fderiv ℝ (⇑A) x - fderiv ℝ (⇑A) z‖ ≤ L * ‖x-z‖

theorem core_exists : ∃ A L, Core A L := by
  have hk := isCompact_closedBall (0:Plane) 3
  obtain ⟨H,R,_,hf,hi,hfix,he⟩ := Supported.padded_join hk (1/2)
  let A : CrDiffeo 2 Plane := ⟨H,contDiff_infty.mp hf 2,contDiff_infty.mp hi 2⟩

  have hfd : ContDiff ℝ 1 (fderiv ℝ (⇑H)) :=
    (contDiff_infty.mp hf 2).fderiv_right (by norm_num)
  have hi' : ContDiff ℝ 1 (⇑H.symm) := by simpa using contDiff_infty.mp hi 1
  have hK := isCompact_closedBall (0:Plane) R
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn
    (hi'.continuous_fderiv one_ne_zero).continuousOn
  obtain ⟨N, hN⟩ := hK.exists_bound_of_continuousOn
    (hfd.continuous_fderiv one_ne_zero).continuousOn
  let L := max 4 (max M N)
  have hL : 4 ≤ L := le_max_left _ _
  have outside (p : Plane) (hp : p ∉ closedBall 0 R) : (⇑H) =ᶠ[𝓝 p] id := by
    filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hp] with x hx
    exact hfix x hx
  have hb (p : Plane) : ‖fderiv ℝ (⇑H.symm) p‖ ≤ L := by
    by_cases hp : p ∈ closedBall 0 R
    · exact (hM p hp).trans ((le_max_left _ _).trans (le_max_right _ _))
    have h : (⇑H.symm) =ᶠ[𝓝 p] id := by
      filter_upwards [outside p hp] with x hx
      exact H.symm_apply_eq.mpr hx.symm
    rw [h.fderiv_eq, fderiv_id]
    exact ContinuousLinearMap.norm_id_le.trans (by linarith)
  have ha (p : Plane) : ‖fderiv ℝ (fderiv ℝ (⇑H)) p‖ ≤ L := by
    by_cases hp : p ∈ closedBall 0 R
    · exact (hN p hp).trans ((le_max_right _ _).trans (le_max_right _ _))
    have h : fderiv ℝ (⇑H) =ᶠ[𝓝 p] fun _ => ContinuousLinearMap.id ℝ Plane := by
      filter_upwards [(outside p hp).eventuallyEq_nhds] with x hx
      rw [hx.fderiv_eq, fderiv_id]
    rw [h.fderiv_eq, fderiv_const_apply]
    exact (norm_zero (E := Plane →L[ℝ] (Plane →L[ℝ] Plane))).trans_le (by linarith)
  refine ⟨A, L, fun x hx => he x hx, hf, hi, hL, ?_, ?_⟩
  · intro x z
    exact (convex_univ : Convex ℝ (univ : Set Plane)).norm_image_sub_le_of_norm_fderiv_le
      (fun p _ => hi'.differentiable one_ne_zero p) (fun p _ => hb p)
      (mem_univ z) (mem_univ x)
  · intro x z
    exact (convex_univ : Convex ℝ (univ : Set Plane)).norm_image_sub_le_of_norm_fderiv_le
      (fun p _ => hfd.differentiable one_ne_zero p) (fun p _ => ha p)
      (mem_univ z) (mem_univ x)

end LinkedHorseshoe.Flex
