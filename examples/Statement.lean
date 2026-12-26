import SmoothCoexistence
import Multipliers

/-!
# Reading the coexistence result without a project-specific sink predicate

Run with `lake env lean examples/Statement.lean`. Complex eigenvectors
are written as pairs of real vectors. The norm on Space is the maximum
norm, and the neighborhood in the convergence clause may depend on the
orbit point. The parameter is a real number.
-/

open Set Function Filter Topology
open scoped ContDiff

namespace NewhouseExample
abbrev Space := ℝ × ℝ × ℝ

theorem residual_attracting_cycles :
    ∃ F : ℝ → Space ≃ Space,
      ContDiff ℝ ∞ (fun z : ℝ × Space => F z.1 z.2) ∧
      ContDiff ℝ ∞ (fun z : ℝ × Space => (F z.1).symm z.2) ∧
      ∃ W : ℕ → Set ℝ, (∀ n, IsOpen (W n)) ∧ (∀ n, Dense (W n)) ∧
        Dense (⋂ n, W n) ∧ ∀ t ∈ ⋂ n, W n, ∀ N : ℕ,
          ∃ x : Space, ∃ p : ℕ,
            N < p ∧ minimalPeriod (F t) x = p ∧ (⇑(F t))^[p] x = x ∧
            (∀ j : ℕ, ‖(⇑(F t))^[j] x‖ < 2) ∧
            (∀ ξ : ℂ, ∀ u v : Space, (u ≠ 0 ∨ v ≠ 0) →
              fderiv ℝ ((⇑(F t))^[p]) x u = ξ.re • u - ξ.im • v →
              fderiv ℝ ((⇑(F t))^[p]) x v = ξ.im • u + ξ.re • v →
              ‖ξ‖ < 1) ∧
            ∀ j : ℕ, ∀ᶠ y in 𝓝 ((⇑(F t))^[j] x),
              Tendsto (fun k : ℕ => dist ((⇑(F t))^[k] y)
                ((⇑(F t))^[k] ((⇑(F t))^[j] x))) atTop (𝓝 0) := by
  obtain ⟨F,hf,hi,W,ho,hd,hI,hgood,_⟩ := QuadraticBirth.Layers.smooth_residual
  refine ⟨F,hf,hi,W,ho,hd,hI,?_⟩
  intro t ht N
  obtain ⟨p,⟨x,hx,he⟩,hp⟩ := (hgood t ht).2 N
  subst p
  have hc : ContDiff ℝ ∞ (F t) :=
    hf.comp (show ContDiff ℝ ∞ (fun x : Space => (t,x)) from contDiff_const.prodMk contDiff_id)
  refine ⟨x,minimalPeriod (F t) x,hp,rfl, (isPeriodicPt_minimalPeriod (F t) x).eq,?_,?_,?_⟩
  · intro j
    have h := hx.1 (show (⇑(F t))^[j] x ∈ ClassicalNewhouse1996.orbitSet (F t) x from ⟨j,rfl⟩)
    simpa only [Metric.mem_ball, dist_zero_right] using h
  · intro ξ u v hn hu hv
    exact Newhouse.all_multipliers_stable (hc.differentiable (by simp)) hx ⟨u,v,hn,hu,hv⟩
  · intro j
    exact hx.attracts_orbit hc.continuous _ ⟨j,rfl⟩

#print axioms residual_attracting_cycles
end NewhouseExample
