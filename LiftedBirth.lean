import PatchLift

/-!
# Manifold sink creation without a local extension hypothesis

A separated pass is closed by one supported affine perturbation lifted
in a chart. Its landing must lie in the chart target. The intermediate
orbit points need no uniform distance from the chart boundary.
-/

noncomputable section
open Function Set Filter Topology LocalPerturbation Metric ClassicalNewhouse1996
open scoped Manifold ContDiff
namespace Newhouse.ManifoldTarget

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
    {r : ℕ} {c : OpenPartialHomeomorph M E} {V : Set E}

/-- Close within the open set on which the input and output coordinates
are both valid. The last original landing belongs to the chart because
it converges to the marked point. -/
theorem PassData.chart_shift_in {F : CrDiffeo r E} (D : PassData F V) (hr : 1 ≤ r)
    (hc : c ∈ IsManifold.maximalAtlas 𝓘(ℝ,E) ∞ M) (hin : V ⊆ c.target) (hq : D.q ∈ c.target)
    {K : Set E} (hK : K ∈ 𝓝 D.q) :
    ∃ (χ : ContDiffBump D.q) (a : ℕ → Param E), Lift.Zone c χ ∧ closedBall D.q χ.rOut ⊆ K ∧
      Tendsto a atTop (𝓝 0) ∧ ∀ᶠ n in atTop,
        LocalSink (V ∩ (⇑F) ⁻¹' c.target) (shift χ (a n) ∘ F) (D.x n) ∧
        minimalPeriod (shift χ (a n) ∘ F) (D.x n) = n+1 := by
  obtain ⟨R, hR, hball⟩ := nhds_basis_closedBall.mem_iff.mp
    (inter_mem (inter_mem (D.opened.mem_nhds D.inside) hK) (c.open_target.mem_nhds hq))
  let χ : ContDiffBump D.q := ⟨R/2, R, half_pos hR, half_lt_self hR⟩
  have hzone : Lift.Zone c χ := ⟨hc, fun _ hx => (hball hx).2⟩
  have hf : ContDiff ℝ 1 F.homeo := F.regular.of_le (by exact_mod_cast hr)
  have hi : ContDiff ℝ 1 F.homeo.symm := F.inverse_regular.of_le (by exact_mod_cast hr)
  obtain ⟨T, hT⟩ := invertible_jet F.homeo hf hi D.w 1
  rw [iterate_one] at hT
  let B := fun n => fderiv ℝ (⇑F) ((⇑F)^[n] (D.x n))
  have hB : Tendsto B atTop (𝓝 (T : E →L[ℝ] E)) := by
    rw [← hT]
    exact ((hf.continuous_fderiv one_ne_zero).tendsto _).comp D.exit
  have htan := D.tangent
  rw [hT] at htan
  obtain ⟨L, hL, hlim⟩ := D.profile.tilt D.dual hB htan
  have hend : Tendsto (fun n => (⇑F)^[n+1] (D.x n)) atTop (𝓝 D.q) := by
    simp_rw [iterate_succ_apply']
    rw [← D.contact]
    exact (hf.continuous.tendsto D.w).comp D.exit
  let a := fun n => affineClose (D.x n) ((⇑F)^[n+1] (D.x n)) (L n)
  refine ⟨χ, a, hzone, fun _ hx => (hball hx).1.2, affineClose_limit D.entry hend hL, ?_⟩
  filter_upwards [D.entry.eventually (ball_mem_nhds D.q χ.rOut_pos),
    hend.eventually (ball_mem_nhds D.q χ.rIn_pos),
    hend.eventually (c.open_target.mem_nhds hq),
    hlim.norm.eventually (gt_mem_nhds (by simp : ‖(0 : E →L[ℝ] E)‖ < 1))]
    with n hx hy ht hn
  have hd : HasFDerivAt (⇑F)^[n+1] (B n * passJac F D.x n) (D.x n) := by
    rw [iterate_succ']
    exact (hf.differentiable one_ne_zero _).hasFDerivAt.comp _
      ((c1_iterate hf n).differentiable one_ne_zero _).hasFDerivAt
  have hav : ∀ i, 0 < i → i < n+1 → χ.rOut < dist ((⇑F)^[i] (D.x n)) D.q := by
    intro i hi' hi''
    apply lt_of_not_ge
    intro h
    exact D.miss n i hi' (Nat.le_of_lt_succ hi'') (hball (mem_closedBall.mpr h)).1.1
  obtain ⟨hs, hper⟩ := close_one χ hf.continuous (Nat.succ_pos n) hav hx hy hd (L n)
    (by rw [← mul_assoc]; exact hn)
  refine ⟨⟨?_, hs.2⟩, hper⟩
  have hp : IsPeriodicPt (shift χ (a n) ∘ F) (n+1) (D.x n) := by
    change minimalPeriod (shift χ (a n) ∘ F) (D.x n) = n+1 at hper
    rw [← hper]
    exact isPeriodicPt_minimalPeriod _ _
  rintro _ ⟨j, rfl⟩
  change (shift χ (a n) ∘ F)^[j] (D.x n) ∈ V ∩ (⇑F) ⁻¹' c.target
  have hj := Nat.mod_lt j (Nat.succ_pos n)
  rw [← hp.iterate_mod_apply j,
    ((local_return χ hf.continuous (Nat.succ_pos n) hav hy).self_of_nhds (a n)).1 _ hj]
  refine ⟨D.loc n _ (Nat.le_of_lt_succ hj), ?_⟩
  rw [mem_preimage, ← iterate_succ_apply' (⇑F)]
  rcases (Nat.le_of_lt_succ hj).eq_or_lt with he | hl
  · rw [he]; exact ht
  · exact hin (D.loc n _ hl)

theorem PassData.chart_shift {F : CrDiffeo r E} (D : PassData F V) (hr : 1 ≤ r)
    (hc : c ∈ IsManifold.maximalAtlas 𝓘(ℝ,E) ∞ M) (hin : V ⊆ c.target) (hq : D.q ∈ c.target) :
    ∃ (χ : ContDiffBump D.q) (a : ℕ → Param E), Lift.Zone c χ ∧
      Tendsto a atTop (𝓝 0) ∧ ∀ᶠ n in atTop,
        LocalSink (V ∩ (⇑F) ⁻¹' c.target) (shift χ (a n) ∘ F) (D.x n) ∧
        minimalPeriod (shift χ (a n) ∘ F) (D.x n) = n+1 := by
  obtain ⟨χ, a, hZ, _, ha, hs⟩ := D.chart_shift_in hr hc hin hq (K := univ) univ_mem
  exact ⟨χ, a, hZ, ha, hs⟩

variable [T2Space M] [IsManifold 𝓘(ℝ,E) ∞ M] {U : Set (Maps r E M)} {G : U → CrDiffeo r E}

/-- Every sufficiently large exact least period occurs arbitrarily near
a map admitting the separated pass. -/
theorem birth_near_pass (hr : 1 ≤ r) (ho : IsOpen U) (hg : Continuous G)
    (hp : ∀ t : U, Patch c V t.val (G t)) {t : U} (D : PassData (G t) V)
    (hq : D.q ∈ c.target) {W : Set U} (hW : W ∈ 𝓝 t) :
    ∀ᶠ n : ℕ in atTop, ∃ s ∈ W, n+1 ∈ sinkPeriods V (G s) := by
  obtain ⟨χ, a, hZ, ha, hs⟩ := D.chart_shift hr (hp t).chart (hp t).inside hq
  have hv : IsOpen (V ∩ (⇑(G t)) ⁻¹' c.target) :=
    (hp t).opened.inter (c.open_target.preimage (G t).homeo.continuous)
  filter_upwards [hs, ha.eventually (Lift.realize hZ ho hg hp t hW)] with n hn he
  obtain ⟨s, hsw, _, heq⟩ := he
  have hc : Continuous (shift χ (a n) ∘ G t) :=
    (smooth_shift χ).continuous.comp (continuous_const.prodMk (G t).homeo.continuous)
  obtain ⟨hx, hper⟩ := replace_germ hv heq hc hn.1
  exact ⟨s, hsw, D.x n, ⟨fun _ hy => (hx.1 hy).1, hx.2⟩, hper.trans hn.2⟩

/-- The lift supplies the required perturbations. The remaining inputs
are an open Baire family, its continuous chart models, and a dense supply
of separated passes with limiting landing in the chart. -/
theorem of_lifted_passes [BaireSpace U] (hr : 1 ≤ r)
    (ho : IsOpen U) (hne : U.Nonempty) (hg : Continuous G)
    (hp : ∀ t : U, Patch c V t.val (G t))
    {T : Set U} (ht : Dense T)
    (hpass : ∀ t ∈ T, ∃ D : PassData (G t) V, D.q ∈ c.target) : Conclusion r E M := by
  have hstate := (CrDiffeo.stateC1 hr).reparametrize hg
  have hv := (hp (⟨hne.choose, hne.choose_spec⟩ : U)).opened
  apply of_chart ho hne hstate.diff hp
  refine coexistence_of_birth hstate hv T ht ?_
  intro t hmem W hW htw N
  obtain ⟨D, hq⟩ := hpass t hmem
  obtain ⟨n, ⟨s, hs, hm⟩, hn⟩ :=
    ((birth_near_pass hr ho hg hp D hq (hW.mem_nhds htw)).and (eventually_ge_atTop N)).exists
  exact ⟨s, hs, n+1, hm, by omega⟩

/-- When the working region has closure inside the chart, the landing
condition follows from convergence of the entry points. -/
theorem of_interior_passes [BaireSpace U] (hr : 1 ≤ r)
    (ho : IsOpen U) (hne : U.Nonempty) (hg : Continuous G)
    (hp : ∀ t : U, Patch c V t.val (G t)) (hin : closure V ⊆ c.target)
    {T : Set U} (ht : Dense T) (hpass : ∀ t ∈ T, Nonempty (PassData (G t) V)) :
    Conclusion r E M := by
  refine of_lifted_passes hr ho hne hg hp ht ?_
  intro t hmem
  obtain ⟨D⟩ := hpass t hmem
  exact ⟨D, hin (mem_closure_of_tendsto D.entry
    (Eventually.of_forall fun n => D.loc n 0 (Nat.zero_le _)))⟩

end Newhouse.ManifoldTarget
