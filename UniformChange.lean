import FlexJets
noncomputable section
open Set Filter Topology QuadraticBirth Newhouse CrossHorseshoe Function
namespace LinkedHorseshoe.Flex

open Metric
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {r : ℕ} {δ : ℝ}

theorem uniform_change (hr : 2 ≤ r) (B : CrDiffeo r E) {K : Set E} (hk : IsCompact K)
    (hδ : 0 < δ) :
    ∀ᶠ F : CrDiffeo r E in 𝓝 B, (∀ z ∉ K, F z = B z) →
      (∀ z, ‖(⇑F - ⇑B) z‖ ≤ δ) ∧ (∀ z, ‖fderiv ℝ (⇑F - ⇑B) z‖ ≤ δ) ∧
      ∀ x y, ‖fderiv ℝ (⇑F - ⇑B) x - fderiv ℝ (⇑F - ⇑B) y‖ ≤ δ * ‖x-y‖ := by
  filter_upwards [compact_jets hr B hk hδ] with F hF
  intro hm
  have h : ∀ z, ‖F z - B z‖ ≤ δ ∧
      ‖fderiv ℝ (⇑F) z - fderiv ℝ (⇑B) z‖ ≤ δ ∧
      ‖iteratedFDeriv ℝ 2 (⇑F) z - iteratedFDeriv ℝ 2 (⇑B) z‖ ≤ δ := by
    intro z
    by_cases hz : z ∈ K
    · exact ⟨(hF z hz).1.le,(hF z hz).2.1.le,(hF z hz).2.2.le⟩
    have hg : (⇑F) =ᶠ[𝓝 z] (⇑B) := Filter.Eventually.mono
      (hk.isClosed.isOpen_compl.mem_nhds hz) (fun p hp => hm p hp)
    rw [hg.self_of_nhds,hg.fderiv_eq,(hg.iteratedFDeriv ℝ 2).self_of_nhds]
    simp [hδ.le]
  have h₂ (G : CrDiffeo r E) : ContDiff ℝ 2 (⇑G) := G.regular.of_le (by exact_mod_cast hr)
  have h₁ (G : CrDiffeo r E) : ContDiff ℝ 1 (fderiv ℝ (⇑G)) :=
    (h₂ G).fderiv_right (by norm_num)
  have he : fderiv ℝ (⇑F - ⇑B) = fderiv ℝ (⇑F) - fderiv ℝ (⇑B) := by
    funext x
    exact fderiv_sub ((h₂ F).differentiable (by norm_num) x)
      ((h₂ B).differentiable (by norm_num) x)
  refine ⟨fun z => (h z).1,?_,?_⟩
  · rw [he]; exact fun z => (h z).2.1
  intro x y
  rw [he]
  refine (convex_univ : Convex ℝ (Set.univ : Set E)).norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => ((h₁ F).sub (h₁ B)).differentiable one_ne_zero z) ?_ (mem_univ y) (mem_univ x)
  intro z _
  have hj : iteratedFDeriv ℝ 2 (⇑F - ⇑B) z =
      iteratedFDeriv ℝ 2 (⇑F) z - iteratedFDeriv ℝ 2 (⇑B) z := by
    apply ContinuousMultilinearMap.ext
    intro m
    rw [ContinuousMultilinearMap.sub_apply, iteratedFDeriv_two_apply,iteratedFDeriv_two_apply,
      iteratedFDeriv_two_apply, he, fderiv_sub ((h₁ F).differentiable one_ne_zero z)
        ((h₁ B).differentiable one_ne_zero z)]
    rfl
  rw [← he,← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv,hj]
  exact (h z).2.2

end LinkedHorseshoe.Flex
