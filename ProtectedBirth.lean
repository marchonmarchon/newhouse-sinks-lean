import PhysicalLoop

/-!
# Closing a separated pass while fixing a prescribed part of the map

A long pass need not spend its time in a single saddle chart. Here its
Jacobian has a rank-one profile, its images avoid an open zone, and a
single fold takes its limiting exit to its limiting entrance. We close
the pass with support inside the zone and keep the entire orbit in U.
-/
noncomputable section
open Filter Topology Set Function Metric ClassicalNewhouse1996 LocalPerturbation
namespace Newhouse
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  {r : ℕ} {F : CrDiffeo r X} {q w u : X} {m : X →L[ℝ] ℝ} {x : ℕ → X}
  {O U : Set X}

theorem protected_birth (hr : 1 ≤ r) (ho : IsOpen O) (hq : q ∈ O)
    (hen : Tendsto x atTop (𝓝 q))
    (hexit : Tendsto (fun n => (⇑F)^[n] (x n)) atTop (𝓝 w))
    (loc : ∀ n j, j ≤ n → (⇑F)^[j] (x n) ∈ U)
    (miss : ∀ n j, 0 < j → j ≤ n → (⇑F)^[j] (x n) ∉ O)
    (D : RankProfile (passJac F x) m u)
    (dual : ∃ (e : X) (d : X →L[ℝ] ℝ), m e = 1 ∧ d u = 1)
    (hw : F w = q) (tan : m (fderiv ℝ (⇑F) w u) = 0) :
    ∃ G : ℕ → CrDiffeo r X, Tendsto G atTop (𝓝 F) ∧
      ∀ᶠ n in atTop, (∀ z, F z ∉ O → G n z = F z) ∧
        LocalSink U (G n) (x n) ∧ minimalPeriod (G n) (x n) = n+1 := by
  obtain ⟨R,hR,hball⟩ := nhds_basis_closedBall.mem_iff.mp (ho.mem_nhds hq)
  let χ : ContDiffBump q := ⟨R/2,R,half_pos hR,half_lt_self hR⟩
  have far : ∀ z, z ∉ O → χ.rOut < dist z q :=
    fun z hz => lt_of_not_ge fun h => hz (hball (mem_closedBall.mpr h))
  have hf : ContDiff ℝ 1 F.homeo := F.regular.of_le (by exact_mod_cast hr)
  have hi : ContDiff ℝ 1 F.homeo.symm := F.inverse_regular.of_le (by exact_mod_cast hr)
  obtain ⟨T,hT⟩ := invertible_jet F.homeo hf hi w 1
  rw [iterate_one] at hT
  let B := fun n => fderiv ℝ (⇑F) ((⇑F)^[n] (x n))
  have hB : Tendsto B atTop (𝓝 (T : X →L[ℝ] X)) := by
    rw [← hT]
    exact ((hf.continuous_fderiv one_ne_zero).tendsto _).comp hexit
  rw [hT] at tan
  obtain ⟨L,hL,hlim⟩ := D.tilt dual hB tan
  have hend : Tendsto (fun n => (⇑F)^[n+1] (x n)) atTop (𝓝 q) := by
    simp_rw [iterate_succ_apply']
    rw [← hw]
    exact (hf.continuous.tendsto w).comp hexit
  let a := fun n => affineClose (x n) ((⇑F)^[n+1] (x n)) (L n)
  have ha : Tendsto a atTop (𝓝 0) := affineClose_limit hen hend hL
  refine ⟨_,(CrDiffeo.tendsto_perturb χ F).comp ha,?_⟩
  filter_upwards [ha.eventually (CrDiffeo.eventually_perturb χ F),
    hen.eventually (ball_mem_nhds q χ.rOut_pos), hend.eventually (ball_mem_nhds q χ.rIn_pos),
    hlim.norm.eventually (gt_mem_nhds (by simp : ‖(0 : X →L[ℝ] X)‖ < 1))]
    with n he hx hy hn
  have hd : HasFDerivAt (⇑F)^[n+1] (B n * passJac F x n) (x n) := by
    rw [iterate_succ']
    exact (hf.differentiable one_ne_zero _).hasFDerivAt.comp _
      ((c1_iterate hf n).differentiable one_ne_zero _).hasFDerivAt
  have hav : ∀ i, 0 < i → i < n+1 → χ.rOut < dist ((⇑F)^[i] (x n)) q :=
    fun i hi' hi'' => far _ (miss n i hi' (Nat.le_of_lt_succ hi''))
  obtain ⟨hs,hper⟩ := close_one χ hf.continuous (Nat.succ_pos n) hav hx hy hd (L n)
    (by rw [← mul_assoc]; exact hn)
  simp only [comp_apply,he]
  refine ⟨fun z hz => shift_of_le_dist χ (a n) (far _ hz).le,⟨?_,hs.2⟩,hper⟩
  have hp : IsPeriodicPt (shift χ (a n) ∘ F) (n+1) (x n) := by
    change minimalPeriod (shift χ (a n) ∘ F) (x n) = n+1 at hper
    rw [← hper]
    exact isPeriodicPt_minimalPeriod _ _
  rintro _ ⟨j,rfl⟩
  change (shift χ (a n) ∘ F)^[j] (x n) ∈ U
  have hj := Nat.mod_lt j (Nat.succ_pos n)
  rw [← hp.iterate_mod_apply j,
    ((local_return χ hf.continuous (Nat.succ_pos n) hav hy).self_of_nhds (a n)).1 _ hj]
  exact loc n _ (Nat.le_of_lt_succ hj)

end Newhouse
