import LinkedCoexistence
import LocalAttraction
import Multipliers

/-!
# A smooth planar family with infinitely many simultaneous sinks

Run `lake env lean examples/Surface.lean`. The dense open sets use the
relative topology of the parameter interval (−1, 1). At each parameter
in their intersection there is one sequence of pairwise disjoint cycles
in the open unit square. The least periods are strictly increasing.
Complex eigenvectors are expressed as pairs of real vectors.

The last clause concerns the same family. Each sufficiently large
prescribed least period occurs on an open parameter interval in any
given neighborhood. The interval can depend on the period.
-/

open Set Function Filter Topology
open scoped ContDiff
namespace NewhouseExample

private theorem cycle_properties {f : (ℝ × ℝ) → ℝ × ℝ} {x : ℝ × ℝ} {p : ℕ}
    (hf : ContDiff ℝ 1 f) (hx : ClassicalNewhouse1996.LocalSink LinkedHorseshoe.square f x)
    (hp : minimalPeriod f x = p) :
    0 < p ∧ minimalPeriod f x = p ∧ f^[p] x = x ∧
    (∀ j : ℕ, f^[j] x ∈ Ioo (0:ℝ) 1 ×ˢ Ioo (0:ℝ) 1) ∧
    (∀ ξ : ℂ, ∀ u v : ℝ × ℝ, (u ≠ 0 ∨ v ≠ 0) →
      fderiv ℝ (f^[p]) x u = ξ.re • u - ξ.im • v →
      fderiv ℝ (f^[p]) x v = ξ.im • u + ξ.re • v →
      ‖ξ‖ < 1) ∧
    ∀ j : ℕ, ∀ᶠ y in 𝓝 (f^[j] x),
      Tendsto (fun k : ℕ => dist (f^[k] y) (f^[k] (f^[j] x))) atTop (𝓝 0) := by
  subst p
  refine ⟨minimalPeriod_pos_iff_mem_periodicPts.mpr
    (ClassicalNewhouse1996.localSink_periodic hx), rfl,
    (isPeriodicPt_minimalPeriod f x).eq, fun j => hx.1 ⟨j, rfl⟩, ?_,
    fun j => hx.attracts_orbit hf.continuous _ ⟨j, rfl⟩⟩
  intro ξ u v hn hu hv
  exact Newhouse.all_multipliers_stable (hf.differentiable one_ne_zero) hx ⟨u,v,hn,hu,hv⟩

theorem planar_residual_attracting_cycles :
    ∃ F : ℝ → (ℝ × ℝ) ≃ (ℝ × ℝ),
      ContDiff ℝ ∞ (fun z : ℝ × (ℝ × ℝ) => F z.1 z.2) ∧
      ContDiff ℝ ∞ (fun z : ℝ × (ℝ × ℝ) => (F z.1).symm z.2) ∧
      (∃ W : ℕ → Set (Ioo (-1:ℝ) 1), (∀ n, IsOpen (W n)) ∧ (∀ n, Dense (W n)) ∧
        Dense (⋂ n, W n) ∧ ∀ t ∈ ⋂ n, W n,
          ∃ (x : ℕ → ℝ × ℝ) (p : ℕ → ℕ), StrictMono p ∧
            (∀ i j : ℕ, i ≠ j → ∀ a b : ℕ,
              (⇑(F t.val))^[a] (x i) ≠ (⇑(F t.val))^[b] (x j)) ∧
            ∀ i : ℕ, 0 < p i ∧ minimalPeriod (F t.val) (x i) = p i ∧
              (⇑(F t.val))^[p i] (x i) = x i ∧
              (∀ j : ℕ, (⇑(F t.val))^[j] (x i) ∈ Ioo (0:ℝ) 1 ×ˢ Ioo (0:ℝ) 1) ∧
              (∀ ξ : ℂ, ∀ u v : ℝ × ℝ, (u ≠ 0 ∨ v ≠ 0) →
                fderiv ℝ ((⇑(F t.val))^[p i]) (x i) u = ξ.re • u - ξ.im • v →
                fderiv ℝ ((⇑(F t.val))^[p i]) (x i) v = ξ.im • u + ξ.re • v →
                ‖ξ‖ < 1) ∧
              ∀ j : ℕ, ∀ᶠ y in 𝓝 ((⇑(F t.val))^[j] (x i)),
                Tendsto (fun k : ℕ => dist ((⇑(F t.val))^[k] y)
                  ((⇑(F t.val))^[k] ((⇑(F t.val))^[j] (x i)))) atTop (𝓝 0)) ∧
      ∀ d ∈ Icc (-1:ℝ) 1, ∀ V ∈ 𝓝 d, ∀ᶠ p : ℕ in atTop,
        ∃ a b : ℝ, a < b ∧ Ioo a b ⊆ V ∧ ∀ t ∈ Ioo a b,
          ∃ x : ℝ × ℝ, 0 < p ∧ minimalPeriod (F t) x = p ∧ (⇑(F t))^[p] x = x ∧
            (∀ j : ℕ, (⇑(F t))^[j] x ∈ Ioo (0:ℝ) 1 ×ˢ Ioo (0:ℝ) 1) ∧
            (∀ ξ : ℂ, ∀ u v : ℝ × ℝ, (u ≠ 0 ∨ v ≠ 0) →
              fderiv ℝ ((⇑(F t))^[p]) x u = ξ.re • u - ξ.im • v →
              fderiv ℝ ((⇑(F t))^[p]) x v = ξ.im • u + ξ.re • v →
              ‖ξ‖ < 1) ∧
            ∀ j : ℕ, ∀ᶠ y in 𝓝 ((⇑(F t))^[j] x),
              Tendsto (fun k : ℕ => dist ((⇑(F t))^[k] y)
                ((⇑(F t))^[k] ((⇑(F t))^[j] x))) atTop (𝓝 0) := by
  have hf (t : ℝ) : ContDiff ℝ 1 (LinkedHorseshoe.family t) :=
    (contDiff_infty.mp LinkedHorseshoe.smooth_family 1).comp
      (show ContDiff ℝ 1 (fun x : ℝ × ℝ => (t,x)) from contDiff_const.prodMk contDiff_id)
  refine ⟨LinkedHorseshoe.family, LinkedHorseshoe.smooth_family,
    LinkedHorseshoe.smooth_family_inverse, ?_, ?_⟩
  · obtain ⟨W,ho,hd,hI,hgood,_⟩ := LinkedHorseshoe.coexistence
    refine ⟨W,ho,hd,hI,?_⟩
    intro t ht
    let f := LinkedHorseshoe.family t.val
    have pick (N : ℕ) : ∃ p : ℕ, ∃ x : ℝ × ℝ, N < p ∧
        ClassicalNewhouse1996.LocalSink LinkedHorseshoe.square f x ∧ minimalPeriod f x = p := by
      obtain ⟨p,⟨x,hx,he⟩,hp⟩ := (hgood t ht).2 N
      exact ⟨p,x,hp,hx,he⟩
    choose next point hstep hs he using pick
    let index := fun i : ℕ => next^[i] 0
    let x := fun i => point (index i)
    let p := fun i => next (index i)
    have hmono : StrictMono p := by
      apply strictMono_nat_of_lt_succ
      intro i
      change next (next^[i] 0) < next (next^[i+1] 0)
      rw [iterate_succ_apply']
      exact hstep _
    refine ⟨x,p,hmono,?_,fun i => cycle_properties (hf _) (hs (index i)) (he _)⟩
    have hperiod (i a : ℕ) : minimalPeriod f ((⇑f)^[a] (x i)) = p i :=
      (minimalPeriod_apply_iterate (ClassicalNewhouse1996.localSink_periodic
        (hs (index i))) a).trans (he _)
    intro i j hij a b h
    exact hij (hmono.injective ((hperiod i a).symm.trans
      ((congrArg (minimalPeriod f) h).trans (hperiod j b))))
  · intro d hd V hV
    filter_upwards [LinkedHorseshoe.windows hd hV] with p hp
    obtain ⟨a,b,hab,hV',h⟩ := hp
    refine ⟨a,b,hab,hV',?_⟩
    intro t ht
    obtain ⟨x,hx,he⟩ := h t ht
    exact ⟨x,cycle_properties (hf t) hx he⟩

#print axioms planar_residual_attracting_cycles
end NewhouseExample
