import FlexRegion
import Multipliers
import LocalAttraction

/-!
# An open set of plane diffeomorphisms with residual coexistence

For every finite r ≥ 2 a nonempty open subset of the full space of Cʳ
diffeomorphisms of the plane has a dense Gδ of maps with infinitely many
attracting cycles. The topology tests the forward derivatives of orders
zero through r on compact sets.

Each map in the intersection has cycles with strictly increasing least
periods, pairwise disjoint orbits and a common bounded region containing
the full orbits. The complex eigenvalue equation is written in real and
imaginary parts. Local attraction is in phase at every point of each cycle.
-/
noncomputable section
open Set Function Filter Topology Newhouse
namespace NewhousePlane

private theorem cycle_properties {f : (ℝ × ℝ) → ℝ × ℝ} {x : ℝ × ℝ} {p : ℕ}
    (hf : ContDiff ℝ 1 f) (hx : ClassicalNewhouse1996.LocalSink LinkedHorseshoe.Flex.region f x)
    (hp : minimalPeriod f x = p) :
    0 < p ∧ minimalPeriod f x = p ∧ f^[p] x = x ∧
    (∀ j : ℕ, f^[j] x ∈
      Ioo (-1/100:ℝ) (1+1/100) ×ˢ Ioo (-1/100:ℝ) (1+1/100)) ∧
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

theorem plane_attracting_cycles (r : ℕ) (hr : 2 ≤ r) :
    ∃ U : Set (CrDiffeo r (ℝ × ℝ)), IsOpen U ∧ U.Nonempty ∧
      ∃ W : ℕ → Set U, (∀ n, IsOpen (W n)) ∧ (∀ n, Dense (W n)) ∧
        Dense (⋂ n, W n) ∧ ∀ t ∈ ⋂ n, W n,
          ∃ (x : ℕ → ℝ × ℝ) (p : ℕ → ℕ), StrictMono p ∧
            (∀ i j : ℕ, i ≠ j → ∀ a b : ℕ,
              (⇑t.val)^[a] (x i) ≠ (⇑t.val)^[b] (x j)) ∧
            ∀ i : ℕ, 0 < p i ∧ minimalPeriod (⇑t.val) (x i) = p i ∧
              (⇑t.val)^[p i] (x i) = x i ∧
              (∀ j : ℕ, (⇑t.val)^[j] (x i) ∈
                Ioo (-1/100:ℝ) (1+1/100) ×ˢ Ioo (-1/100:ℝ) (1+1/100)) ∧
              (∀ ξ : ℂ, ∀ u v : ℝ × ℝ, (u ≠ 0 ∨ v ≠ 0) →
                fderiv ℝ ((⇑t.val)^[p i]) (x i) u = ξ.re • u - ξ.im • v →
                fderiv ℝ ((⇑t.val)^[p i]) (x i) v = ξ.im • u + ξ.re • v →
                ‖ξ‖ < 1) ∧
              ∀ j : ℕ, ∀ᶠ y in 𝓝 ((⇑t.val)^[j] (x i)),
                Tendsto (fun k : ℕ => dist ((⇑t.val)^[k] y)
                  ((⇑t.val)^[k] ((⇑t.val)^[j] (x i)))) atTop (𝓝 0) := by
  obtain ⟨U,ho,hbase,W,hW,hd,hI,hgood,_⟩ := LinkedHorseshoe.Flex.plane_newhouse hr
  refine ⟨U,ho,⟨_,hbase⟩,W,hW,hd,hI,?_⟩
  have hr₁ : 1 ≤ r := by omega
  intro t ht
  let f := (⇑t.val)
  have hf : ContDiff ℝ 1 f := t.val.regular.of_le (by exact_mod_cast hr₁)
  have pick (N : ℕ) : ∃ p : ℕ, ∃ x : ℝ × ℝ, N < p ∧
      ClassicalNewhouse1996.LocalSink LinkedHorseshoe.Flex.region f x ∧ minimalPeriod f x = p := by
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
  refine ⟨x,p,hmono,?_,fun i => cycle_properties hf (hs (index i)) (he _)⟩
  have hperiod (i a : ℕ) : minimalPeriod f (f^[a] (x i)) = p i :=
    (minimalPeriod_apply_iterate (ClassicalNewhouse1996.localSink_periodic
      (hs (index i))) a).trans (he _)
  intro i j hij a b h
  exact hij (hmono.injective ((hperiod i a).symm.trans
    ((congrArg (minimalPeriod f) h).trans (hperiod j b))))

#print axioms plane_attracting_cycles
end NewhousePlane
