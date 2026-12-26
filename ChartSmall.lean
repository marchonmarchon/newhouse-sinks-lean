import ChartTests
/-!
# Uniformly small displacements of finite regularity
For a parameterized family with support in a fixed compact set,
joint continuity of the first derivatives suffices to produce
diffeomorphisms throughout a neighborhood of a zero displacement.
-/
noncomputable section
open Function Set Filter Topology Metric
open scoped NNReal ContDiff
namespace Newhouse.ManifoldTarget

variable {E T : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace T] {r : ℕ}

/-- The finite-order version of the small Lipschitz perturbation lemma. -/
theorem small_diffeo (hr : 1 ≤ r) (u : E → E) (hu : ContDiff ℝ r u)
    {c : ℝ≥0} (hLip : LipschitzWith c u) (hc : c < 1) :
    ∃ H : E ≃ₜ E, (H : E → E) = (fun x => x + u x) ∧
      ContDiff ℝ r H ∧ ContDiff ℝ r H.symm := by
  letI := FiniteDimensional.complete ℝ E
  let f := fun x => x + u x
  let I := ContinuousLinearEquiv.refl ℝ E
  have happ : ApproximatesLinearOn f (I : E →L[ℝ] E) univ c := by
    intro x _ y _
    change ‖x + u x - (y + u y) - (x - y)‖ ≤ (c : ℝ) * ‖x - y‖
    rw [show x + u x - (y + u y) - (x - y) = u x - u y by abel]
    exact hLip.norm_sub_le x y
  have hcond : Subsingleton E ∨ c < ‖(I.symm : E →L[ℝ] E)‖₊⁻¹ := by
    rcases subsingleton_or_nontrivial E with hs | hs
    · exact Or.inl hs
    right
    change c < ‖ContinuousLinearMap.id ℝ E‖₊⁻¹
    simpa using hc
  let H := happ.toHomeomorph f hcond
  have hf : ContDiff ℝ r (H : E → E) := contDiff_id.add hu
  refine ⟨H, rfl, hf, ?_⟩
  have hex : ∀ x, ∃ e : E ≃L[ℝ] E, HasFDerivAt H (e : E →L[ℝ] E) x := by
    intro x
    let D := fderiv ℝ u x
    have hD : HasFDerivAt u D x := (hu.differentiable (by simpa using Nat.ne_of_gt hr) x).hasFDerivAt
    have hbound : ‖D‖ < 1 := (hD.le_of_lipschitz hLip).trans_lt hc
    let A := ContinuousLinearMap.id ℝ E + D
    have hinj : Injective A := by
      intro y z hyz
      by_contra hne
      have hh : A (y - z) = 0 := by rw [map_sub, hyz, sub_self]
      change y - z + D (y - z) = 0 at hh
      have hlt := (D.le_opNorm (y - z)).trans_lt
        (mul_lt_of_lt_one_left (norm_pos_iff.mpr (sub_ne_zero.mpr hne)) hbound)
      rw [eq_neg_of_add_eq_zero_right hh, norm_neg] at hlt
      exact lt_irrefl _ hlt
    let e := (LinearEquiv.ofInjectiveEndo A.toLinearMap hinj).toContinuousLinearEquiv
    exact ⟨e, (hasFDerivAt_id (𝕜 := ℝ) x).add hD⟩
  choose e he using hex
  exact H.contDiff_symm (f₀' := e) he hf

theorem eventually_small_diffeo (hr : 1 ≤ r) {u : T → E → E} {t : T}
    {K : Set E} (hK : IsCompact K) (hoff : ∀ s x, x ∉ K → u s x = 0)
    (hz : ∀ x, u t x = 0)
    (hu : ∀ᶠ s in 𝓝 t, ContDiff ℝ r (u s))
    (hd : ∀ x ∈ K, ContinuousAt (fun z : T × E => fderiv ℝ (u z.1) z.2) (t,x)) :
    ∀ᶠ s in 𝓝 t, ∃ H : E ≃ₜ E, (H : E → E) = (fun x => x + u s x) ∧
      ContDiff ℝ r H ∧ ContDiff ℝ r H.symm := by
  have hb : ∀ᶠ s in 𝓝 t, ∀ x ∈ K, ‖fderiv ℝ (u s) x‖ < 1/2 := by
    apply hK.eventually_forall_of_forall_eventually
    intro x hx
    refine (hd x hx).norm.eventually (gt_mem_nhds ?_)
    change ‖fderiv ℝ (u t) x‖ < 1/2
    rw [show u t = fun _ => 0 from funext hz, fderiv_const_apply]
    norm_num
  filter_upwards [hb,hu] with s hs hs'
  apply small_diffeo hr (u s) hs' (c := (1/2:ℝ≥0)) _ (by norm_num)
  apply lipschitzWith_of_nnnorm_fderiv_le (hs'.differentiable (by simpa using Nat.ne_of_gt hr))
  intro x
  rw [← NNReal.coe_le_coe,coe_nnnorm]
  by_cases hx : x ∈ K
  · simpa using (hs x hx).le
  have he : u s =ᶠ[𝓝 x] fun _ => 0 :=
    (eventually_mem_set.mpr (hK.isClosed.isOpen_compl.mem_nhds hx)).mono
      (fun y hy => hoff s y hy)
  rw [he.fderiv_eq,fderiv_const_apply]
  simp

end Newhouse.ManifoldTarget
