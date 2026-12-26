import ContactTilt

/-!
# Transport of asymptotic curves under a supported perturbation

A postcomposition shifts the initial point of the unstable curve.
Its negative iterates have no further change. The stable curve, including
its initial point, is kept in place. We keep the germ at the common
fixed point as well.
-/

noncomputable section
open Filter Topology Set Metric Function LocalPerturbation
namespace Newhouse
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  {r : ℕ} {p : X} (χ : ContDiffBump p) {F G : CrDiffeo r X}

theorem backward_unchanged {a : Param X} (hG : (G : X → X) = shift χ a ∘ F)
    {x : X} (ha : ∀ j, 0 < j → χ.rOut ≤ dist ((⇑F.homeo.symm)^[j] x) p)
    (j : ℕ) (hj : 0 < j) :
    (⇑G.homeo.symm)^[j] (shift χ a x) = (⇑F.homeo.symm)^[j] x := by
  induction j with
  | zero => exact (lt_irrefl _ hj).elim
  | succ j ih =>
    rw [iterate_succ_apply', iterate_succ_apply' (⇑F.homeo.symm)]
    apply G.homeo.injective
    rw [G.homeo.apply_symm_apply]
    rw [hG, comp_apply]
    rw [F.homeo.apply_symm_apply]
    rcases j with _ | k
    · rfl
    · rw [ih (Nat.succ_pos _), shift_of_le_dist χ a (ha _ (Nat.succ_pos _))]

/-- Pointwise forward or backward convergence of a germ of a curve. -/
def Asymptotic (f : X → X) (γ : ℝ → X) (s : X) : Prop :=
  ∀ᶠ t in 𝓝 (0 : ℝ), Tendsto (fun j : ℕ => f^[j] (γ t)) atTop (𝓝 s)

/-- The stable and unstable sets of a common fixed point contain
curves with the same initial point and the same nonzero derivative.
This definition is first order and does not assume hyperbolicity. -/
def AsymptoticContact (F : CrDiffeo r X) (s : X) : Prop :=
  F s = s ∧ ∃ (γ δ : ℝ → X) (v : X), γ 0 = δ 0 ∧ γ 0 ≠ s ∧ v ≠ 0 ∧
    HasDerivAt γ v 0 ∧ HasDerivAt δ v 0 ∧
    Asymptotic F.homeo.symm γ s ∧ Asymptotic F δ s

/-- Approximate contacts of asymptotic curves yield exact contacts of
asymptotic curves for arbitrarily close diffeomorphisms. Every positive
iterate of the stable germ and every negative iterate of the unstable
germ is preserved pointwise. -/
theorem asymptotic_tilt {s d : X} (hs : F s = s) (hsep : χ.rOut < dist s p)
    {γ δ : ℕ → ℝ → X} {u v : ℕ → X}
    (hy : Tendsto (fun n => γ n 0) atTop (𝓝 p))
    (hz : Tendsto (fun n => δ n 0) atTop (𝓝 p))
    (hy' : ∀ n, HasDerivAt (γ n) (u n) 0) (hz' : ∀ n, HasDerivAt (δ n) (v n) 0)
    (hu : Tendsto u atTop (𝓝 d)) (hv : Tendsto v atTop (𝓝 d)) (hd : d ≠ 0)
    (hback : ∀ n, Asymptotic F.homeo.symm (γ n) s)
    (hfwd : ∀ n, Asymptotic F (δ n) s)
    (hbefore : ∀ n, ∀ᶠ t in 𝓝 (0 : ℝ), ∀ j, 0 < j →
      χ.rOut ≤ dist ((⇑F.homeo.symm)^[j] (γ n t)) p)
    (hafter : ∀ n, ∀ᶠ t in 𝓝 (0 : ℝ), ∀ j, 0 < j →
      χ.rOut ≤ dist ((⇑F)^[j] (δ n t)) p) :
    F ∈ closure {G : CrDiffeo r X | (G : X → X) =ᶠ[𝓝 s] F ∧ AsymptoticContact G s} := by
  obtain ⟨a, ha, he⟩ := curve_contact χ hy hz hy' hz' hu hv hd
  apply mem_closure_of_tendsto ((CrDiffeo.tendsto_perturb χ F).comp ha)
  filter_upwards [he, ha.eventually (CrDiffeo.eventually_perturb χ F),
    hz.eventually (ball_mem_nhds p χ.rOut_pos)] with n hn hG hnz
  let G := CrDiffeo.perturb χ F (a n)
  have hlocal : (G : X → X) =ᶠ[𝓝 s] F := by
    have hstay : ∀ᶠ x in 𝓝 s, χ.rOut < dist (F x) p :=
      (F.homeo.continuous.dist continuous_const).continuousAt.eventually
        (lt_mem_nhds (by rw [hs]; exact hsep : χ.rOut < dist (F s) p))
    filter_upwards [hstay] with x hx
    exact (congrFun hG x).trans (shift_of_le_dist χ _ hx.le)
  refine ⟨hlocal, hlocal.self_of_nhds.trans hs, shift χ (a n) ∘ γ n, δ n, v n,
    hn.1, ?_, hn.2.2.2, hn.2.1, hn.2.2.1, ?_, ?_⟩
  · rw [hn.1]
    intro h
    rw [h] at hnz
    exact hsep.not_ge (mem_ball.mp hnz).le
  · filter_upwards [hbefore n, hback n] with t ht hconv
    exact hconv.congr' ((eventually_gt_atTop 0).mono fun j hj =>
      (backward_unchanged χ (G := G) hG ht j hj).symm)
  · filter_upwards [hafter n, hfwd n] with t ht hconv
    apply hconv.congr'
    filter_upwards with j
    change _ = (⇑G)^[j] (δ n t)
    rw [hG]
    exact (iterate_eq χ _ (fun k hk _ => ht k hk)).symm

end Newhouse
