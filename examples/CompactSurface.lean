import SurfaceNewhouse

/-!
# Infinitely many sinks on a smooth surface

The result applies in particular to every nonempty compact Hausdorff smooth
surface. The topology on Cʳ diffeomorphisms tests coordinate derivatives on
compact sets in smooth charts. Each map in the dense Gδ has a sequence of
pairwise disjoint periodic orbits. The derivative test uses the least return
at a representative of each orbit, in an explicitly quantified smooth chart.
-/

noncomputable section
open Set Function Filter Topology Newhouse.ManifoldTarget
open scoped Manifold ContDiff
namespace NewhouseSurface

private theorem ranges_eq {M : Type*} {f : M → M} {x y : M}
    (hx : 0 < minimalPeriod f x) (hy : 0 < minimalPeriod f y)
    {a b : ℕ} (h : f^[a] x = f^[b] y) :
    range (fun n : ℕ => f^[n] x) = range (fun n : ℕ => f^[n] y) := by
  have hp := minimalPeriod_pos_iff_mem_periodicPts.mp hx
  have hq := minimalPeriod_pos_iff_mem_periodicPts.mp hy
  have he : periodicOrbit f x = periodicOrbit f y := by
    rw [← periodicOrbit_apply_iterate_eq hp a,h,periodicOrbit_apply_iterate_eq hq b]
  ext z
  change (∃ n : ℕ, f^[n] x = z) ↔ (∃ n : ℕ, f^[n] y = z)
  rw [← mem_periodicOrbit_iff hp, ← mem_periodicOrbit_iff hq, he]

theorem surface_sink_cycles (M : Type*) [TopologicalSpace M] [T2Space M] [Nonempty M]
    [ChartedSpace (ℝ × ℝ) M] [IsManifold 𝓘(ℝ,ℝ × ℝ) ∞ M]
    (r : ℕ) (hr : 2 ≤ r) :
    ∃ U : Set (Maps r (ℝ × ℝ) M), IsOpen U ∧ U.Nonempty ∧
      ∃ W : ℕ → Set U, (∀ n, IsOpen (W n)) ∧ (∀ n, Dense (W n)) ∧
        Dense (⋂ n, W n) ∧ ∀ t ∈ ⋂ n, W n,
          ∃ x : ℕ → M,
            (∀ i j : ℕ, i ≠ j → ∀ a b : ℕ,
              (⇑t.val)^[a] (x i) ≠ (⇑t.val)^[b] (x j)) ∧
            ∀ i : ℕ, ∃ p : ℕ, 0 < p ∧ minimalPeriod (⇑t.val) (x i) = p ∧
              (⇑t.val)^[p] (x i) = x i ∧
              ∃ c ∈ IsManifold.maximalAtlas 𝓘(ℝ,ℝ × ℝ) ∞ M, x i ∈ c.source ∧
                let D := fderiv ℝ (c ∘ (⇑t.val)^[p] ∘ c.symm) (c (x i))
                ∀ ξ : ℂ, ∀ u v : ℝ × ℝ, (u ≠ 0 ∨ v ≠ 0) →
                  D u = ξ.re • u - ξ.im • v →
                  D v = ξ.im • u + ξ.re • v →
                  ‖ξ‖ < 1 := by
  obtain ⟨U,ho,hne,W,hW,hd,hI,hgood⟩ := surface_newhouse M hr
  refine ⟨U,ho,hne,W,hW,hd,hI,?_⟩
  intro t ht
  let f := (⇑t.val)
  let O := (hgood t ht).natEmbedding _
  have pick (i : ℕ) : ∃ x : M, isSink (ℝ × ℝ) f x ∧
      (O i).val = range (fun n : ℕ => f^[n] x) := (O i).property
  choose x hx he using pick
  refine ⟨x,?_,?_⟩
  · intro i j hij a b hab
    apply hij
    apply O.injective
    apply Subtype.ext
    exact (he i).trans ((ranges_eq (hx i).1 (hx j).1 hab).trans (he j).symm)
  · intro i
    obtain ⟨hp,c,hc,hx',hs⟩ := hx i
    refine ⟨minimalPeriod f (x i),hp,rfl,(isPeriodicPt_minimalPeriod f (x i)).eq,c,hc,hx',?_⟩
    intro D ξ u v hn hu hv
    exact hs ξ ⟨u,v,hn,hu,hv⟩

#print axioms surface_sink_cycles
end NewhouseSurface
