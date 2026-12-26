import ChartLift

/-!
# Joint regularity implies convergence for compact chart tests

The topology tests all orders up to r in every pair of charts. The
comparison map defining a test need not be the limit of the family.
-/

noncomputable section
open Function Set Filter Topology
open scoped Manifold ContDiff
namespace Newhouse.ManifoldTarget
variable {E M P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] {r : ℕ}
    [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- Taking i derivatives in the state leaves r−i derivatives jointly. -/
theorem section_jet {g : P → E → E} {z : P × E}
    (hg : ContDiffAt ℝ r (uncurry g) z) (i : ℕ) (hi : i ≤ r) :
    ContDiffAt ℝ (↑(r-i : ℕ)) (fun w : P × E => iteratedFDeriv ℝ i (g w.1) w.2) z := by
  induction i with
  | zero =>
    rw [Nat.sub_zero]
    exact (continuousMultilinearCurryFin0 ℝ E E).symm.contDiff.contDiffAt.comp z hg
  | succ i ih =>
    have hh : ContDiffAt ℝ (↑(r-i : ℕ))
        (uncurry (fun a : P × E => iteratedFDeriv ℝ i (g a.1))) (z, z.2) :=
      (ih (Nat.le_of_succ_le hi)).comp (z,z.2)
        (contDiffAt_fst.fst.prodMk contDiffAt_snd)
    have hd := hh.fderiv
      (show ContDiffAt ℝ (↑(r-i.succ : ℕ)) (Prod.snd : P × E → E) z from contDiffAt_snd)
      (by rw [← Nat.cast_succ]; exact Nat.cast_le.mpr (by omega))
    exact (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (i+1) => E) E).symm.contDiff
      |>.contDiffAt.comp z hd

variable [IsManifold 𝓘(ℝ,E) ∞ M]
  {c d : OpenPartialHomeomorph M E} {f : Maps r E M}

theorem coord_regular (hc : c ∈ IsManifold.maximalAtlas 𝓘(ℝ,E) ∞ M) (hd : d ∈ IsManifold.maximalAtlas 𝓘(ℝ,E) ∞ M) {x : E}
    (hx : x ∈ c.target) (hy : f (c.symm x) ∈ d.source) :
    ContDiffAt ℝ r (coord c d f) x :=
  ((chart_regular r hd hy).comp x
    (f.diffeo.contMDiffAt.comp x (symm_regular r hc hx))).contDiffAt

/-- Only the behavior near the marked parameter is needed. The auxiliary
unbundled family H need not consist of diffeomorphisms away from it. -/
theorem tendsto_of_joint {G : P → Maps r E M} {H : P → M → M} {a : P}
    (h0 : H a = f) (he : ∀ᶠ b in 𝓝 a, (G b : M → M) = H b)
    (h : ∀ c ∈ IsManifold.maximalAtlas 𝓘(ℝ,E) ∞ M, ∀ x ∈ c.target,
      ContMDiffAt 𝓘(ℝ,P × E) 𝓘(ℝ,E) r (fun z : P × E => H z.1 (c.symm z.2)) (a,x)) :
    Tendsto G (𝓝 a) (𝓝 f) := by
  apply (TopologicalSpace.tendsto_nhds_generateFrom_iff (g := tests r E M)).mpr
  rintro S ⟨c, hc, d, hd, K, hk, hsub, F, hF, ε, _, rfl⟩ ⟨hv, hε⟩
  have htest : ∀ᶠ b in 𝓝 a, ∀ x ∈ K, H b (c.symm x) ∈ d.source ∧
      ∀ i : ℕ, i ≤ r →
        ‖iteratedFDeriv ℝ i (coord c d (H b)) x - iteratedFDeriv ℝ i (coord c d F) x‖ < ε := by
    apply hk.eventually_forall_of_forall_eventually
    intro x hx
    have hloc := h c hc x (hsub hx)
    have hv' : H a (c.symm x) ∈ d.source := by rw [h0]; exact hv x hx
    have hj : ContDiffAt ℝ r (uncurry (fun b => coord c d (H b))) (a, x) :=
      ((chart_regular r hd hv').comp (a,x) hloc).contDiffAt
    have hall : ∀ᶠ z : P × E in 𝓝 (a, x), ∀ i : Iic r,
        ‖iteratedFDeriv ℝ i.val (coord c d (H z.1)) z.2 -
          iteratedFDeriv ℝ i.val (coord c d F) z.2‖ < ε := by
      apply eventually_all.mpr
      intro i
      have h₁ := (section_jet hj i.val i.property).continuousAt
      have h₂ := (coord_regular (f := F) hc hd (hsub hx) (hF x hx)).continuousAt_iteratedFDeriv
        (Nat.cast_le.mpr i.property)
      refine (h₁.sub (h₂.comp continuousAt_snd)).norm.eventually (gt_mem_nhds ?_)
      change ‖iteratedFDeriv ℝ i.val (coord c d (H a)) x - iteratedFDeriv ℝ i.val (coord c d F) x‖ < ε
      rw [h0]
      exact hε x hx i i.property
    filter_upwards [hloc.continuousAt.eventually (d.open_source.mem_nhds hv'), hall] with z hz hj'
    exact ⟨hz, fun i hi => hj' ⟨i, hi⟩⟩
  filter_upwards [he, htest] with b hb ht
  change valid c d K (G b) ∧ ∀ x ∈ K, ∀ i : ℕ, i ≤ r →
    ‖iteratedFDeriv ℝ i (coord c d (G b)) x - iteratedFDeriv ℝ i (coord c d F) x‖ < ε
  rw [hb]
  exact ⟨fun x hx => (ht x hx).1, fun x hx => (ht x hx).2⟩

end Newhouse.ManifoldTarget
