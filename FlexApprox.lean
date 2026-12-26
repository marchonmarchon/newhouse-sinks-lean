import FlexSupport

/-!
# Compactly supported representatives in every neighborhood

Exact agreement on expanding balls gives convergence of all compact forward
jet tests. Thus the realization can be chosen in any specified neighborhood
of the original diffeomorphism.
-/

noncomputable section
open Set Filter Topology Function Metric QuadraticBirth Newhouse

namespace Newhouse.CrDiffeo
variable {r : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Agreement on expanding closed balls implies compact-open Cʳ convergence. -/
theorem tendsto_of_expanding {f : CrDiffeo r E} {G : ℕ → CrDiffeo r E}
    (h : ∀ n, EqOn (⇑(G n)) (⇑f) (closedBall 0 (n:ℝ))) :
    Tendsto G atTop (𝓝 f) := by
  apply tendsto_iff.mpr
  intro i _ K hK
  obtain ⟨R,hR⟩ := hK.isBounded.subset_closedBall 0
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop R)] with n hn
  intro x hx
  have hx' : x ∈ ball (0 : E) (n:ℝ) := (mem_closedBall.mp (hR hx)).trans_lt hn
  have he : (⇑(G n)) =ᶠ[𝓝 x] (⇑f) :=
    (eventually_mem_set.mpr (closedBall_mem_nhds_of_mem hx')).mono fun _ hy => h n hy
  rw [(he.iteratedFDeriv ℝ i).self_of_nhds,dist_self]
  exact hε

end Newhouse.CrDiffeo

namespace LinkedHorseshoe.Flex
variable {r : ℕ}

theorem supported_in_nhds {W : Set (CrDiffeo r Plane)} (hW : W ∈ 𝓝 (base r)) :
    ∃ F ∈ W, ∃ R : ℝ, 3 < R ∧ (∀ x ∉ closedBall (0 : Plane) R, F x = x) ∧
      EqOn (⇑F) (⇑(base r)) (closedBall 0 3) := by
  choose G R hr hfix he using fun n : ℕ =>
    supported_on r (isCompact_closedBall (0 : Plane) (n:ℝ)) 3
  have ht := CrDiffeo.tendsto_of_expanding (G := G) (f := base r) he
  obtain ⟨n,hn,hle⟩ := ((ht.eventually hW).and (eventually_ge_atTop 3)).exists
  exact ⟨G n,hn,R n,hr n,hfix n,(he n).mono
    (closedBall_subset_closedBall (by exact_mod_cast hle))⟩

theorem supported_germ {W : Set (CrDiffeo r Plane)} (hW : W ∈ 𝓝 (base r)) :
    ∃ F ∈ W, HasCompactSupport (⇑F - id) ∧
      ∀ x ∈ closedBall (0 : Plane) 2, (⇑F) =ᶠ[𝓝 x] (⇑(base r)) := by
  obtain ⟨F,hF,R,_,hfix,he⟩ := supported_in_nhds hW
  refine ⟨F,hF,?_,?_⟩
  · apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Plane) R)
    intro x hx
    by_contra hout
    exact hx (sub_eq_zero.mpr (hfix x hout))
  · intro x hx
    have h : x ∈ ball (0 : Plane) 3 := (mem_closedBall.mp hx).trans_lt (by norm_num)
    exact (eventually_mem_set.mpr (closedBall_mem_nhds_of_mem h)).mono fun _ hy => he hy

end LinkedHorseshoe.Flex
