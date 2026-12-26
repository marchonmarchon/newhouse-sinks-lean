import WhitneyTopology
import ClassicalTheorem

/-!
# The classical Newhouse theorem

On every nonempty compact Hausdorff smooth manifold without boundary
of dimension at least two, the space of Cʳ diffeomorphisms contains a
nonempty open set with a dense Gδ of maps having infinitely many
pairwise disjoint sink orbits. Here r is any integer at least two.
The topology on Maps tests all derivatives through order r on compact
sets in smooth charts. The spectral test below writes a nonzero complex
eigenvector as u + iv at one point of each least-period orbit.
-/

noncomputable section
open Set Function Filter Topology Newhouse.ManifoldTarget
open scoped Manifold ContDiff
namespace NewhouseClassical
universe u v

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

theorem classical_sink_cycles (E : Type u) (M : Type v)
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [T2Space M] [Nonempty M] [CompactSpace M]
    [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    (hd : 2 ≤ Module.finrank ℝ E) (r : ℕ) (hr : 2 ≤ r) :
    ∃ U : Set (Maps r E M), IsOpen U ∧ U.Nonempty ∧
      ∃ W : ℕ → Set U, (∀ n, IsOpen (W n)) ∧ (∀ n, Dense (W n)) ∧
        Dense (⋂ n, W n) ∧ ∀ t ∈ ⋂ n, W n,
          ∃ x : ℕ → M,
            (∀ i j : ℕ, i ≠ j → ∀ a b : ℕ,
              (⇑t.val)^[a] (x i) ≠ (⇑t.val)^[b] (x j)) ∧
            ∀ i : ℕ, ∃ p : ℕ, 0 < p ∧ minimalPeriod (⇑t.val) (x i) = p ∧
              (⇑t.val)^[p] (x i) = x i ∧
              ∃ c ∈ IsManifold.maximalAtlas 𝓘(ℝ,E) ∞ M, x i ∈ c.source ∧
                let D := fderiv ℝ (c ∘ (⇑t.val)^[p] ∘ c.symm) (c (x i))
                ∀ ξ : ℂ, ∀ u v : E, (u ≠ 0 ∨ v ≠ 0) →
                  D u = ξ.re • u - ξ.im • v →
                  D v = ξ.im • u + ξ.re • v →
                  ‖ξ‖ < 1 := by
  obtain ⟨U,ho,hne,W,hW,hden,hI,hgood⟩ := newhouse E M hd r hr
  refine ⟨U,ho,hne,W,hW,hden,hI,?_⟩
  intro t ht
  let f := (⇑t.val)
  let O := (hgood t ht).natEmbedding _
  have pick (i : ℕ) : ∃ x : M, isSink E f x ∧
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

#print axioms classical_sink_cycles

/-- A statement entirely in Lean and Mathlib vocabulary. The topology
on the actual diffeomorphism type is spelled out here, including the
coordinate domains, compact sets, derivative orders and strict tolerances. -/
theorem newhouse_diffeomorphisms (E : Type u) (M : Type v)
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [T2Space M] [Nonempty M] [CompactSpace M]
    [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    (hd : 2 ≤ Module.finrank ℝ E) (r : ℕ) (hr : 2 ≤ r) :
    let basis : Set (Set (Diffeomorph 𝓘(ℝ,E) 𝓘(ℝ,E) M M r)) :=
      {S | ∃ c ∈ IsManifold.maximalAtlas 𝓘(ℝ,E) ∞ M,
        ∃ d ∈ IsManifold.maximalAtlas 𝓘(ℝ,E) ∞ M,
        ∃ K : Set E, IsCompact K ∧ K ⊆ c.target ∧
        ∃ f : Diffeomorph 𝓘(ℝ,E) 𝓘(ℝ,E) M M r,
          (∀ x ∈ K, f (c.symm x) ∈ d.source) ∧ ∃ ε : ℝ, 0 < ε ∧
          S = {g : Diffeomorph 𝓘(ℝ,E) 𝓘(ℝ,E) M M r | (∀ x ∈ K, g (c.symm x) ∈ d.source) ∧ ∀ x ∈ K, ∀ i : ℕ, i ≤ r →
            ‖iteratedFDeriv ℝ i (d ∘ g ∘ c.symm) x -
              iteratedFDeriv ℝ i (d ∘ f ∘ c.symm) x‖ < ε}}
    letI : TopologicalSpace (Diffeomorph 𝓘(ℝ,E) 𝓘(ℝ,E) M M r) :=
      TopologicalSpace.generateFrom basis
    ∃ U : Set (Diffeomorph 𝓘(ℝ,E) 𝓘(ℝ,E) M M r), IsOpen U ∧ U.Nonempty ∧
      ∃ W : ℕ → Set U, (∀ n, IsOpen (W n)) ∧ (∀ n, Dense (W n)) ∧
        Dense (⋂ n, W n) ∧ ∀ t ∈ ⋂ n, W n,
          ∃ x : ℕ → M,
            (∀ i j : ℕ, i ≠ j → ∀ a b : ℕ,
              (⇑t.val)^[a] (x i) ≠ (⇑t.val)^[b] (x j)) ∧
            ∀ i : ℕ, ∃ p : ℕ, 0 < p ∧ minimalPeriod (⇑t.val) (x i) = p ∧
              (⇑t.val)^[p] (x i) = x i ∧
              ∃ c ∈ IsManifold.maximalAtlas 𝓘(ℝ,E) ∞ M, x i ∈ c.source ∧
                let D := fderiv ℝ (c ∘ (⇑t.val)^[p] ∘ c.symm) (c (x i))
                ∀ ξ : ℂ, ∀ u v : E, (u ≠ 0 ∨ v ≠ 0) →
                  D u = ξ.re • u - ξ.im • v →
                  D v = ξ.im • u + ξ.re • v →
                  ‖ξ‖ < 1 := by
  intro basis
  letI : TopologicalSpace (Diffeomorph 𝓘(ℝ,E) 𝓘(ℝ,E) M M r) := TopologicalSpace.generateFrom basis
  let T := Diffeomorph 𝓘(ℝ,E) 𝓘(ℝ,E) M M r
  have h₁ : Continuous (Maps.mk : T → Maps r E M) := by
    apply continuous_generateFrom_iff.mpr
    rintro _ ⟨c,hc,d,hd',K,hK,hsub,f,hf,ε,hε,rfl⟩
    exact TopologicalSpace.isOpen_generateFrom_of_mem (g := basis)
      ⟨c,hc,d,hd',K,hK,hsub,f.diffeo,hf,ε,hε,rfl⟩
  have h₂ : Continuous (Maps.diffeo : Maps r E M → T) := by
    apply continuous_generateFrom_iff.mpr
    rintro _ ⟨c,hc,d,hd',K,hK,hsub,f,hf,ε,hε,rfl⟩
    exact TopologicalSpace.isOpen_generateFrom_of_mem (g := tests r E M)
      ⟨c,hc,d,hd',K,hK,hsub,⟨f⟩,hf,ε,hε,rfl⟩
  let e : T ≃ₜ Maps r E M :=
    { toFun := Maps.mk, invFun := Maps.diffeo, left_inv := fun _ => rfl,
      right_inv := fun _ => rfl, continuous_toFun := h₁, continuous_invFun := h₂ }
  obtain ⟨V,hV,⟨p,hp⟩,R,hR,hdR,hI,hgood⟩ := classical_sink_cycles E M hd r hr
  let U := e ⁻¹' V
  let j : U ≃ₜ V := e.subtype (fun _ => Iff.rfl)
  refine ⟨U,hV.preimage e.continuous,⟨p.diffeo,hp⟩,fun n => j ⁻¹' R n,
    fun n => (hR n).preimage j.continuous,fun n => (hdR n).preimage j.isOpenMap,?_,?_⟩
  · rw [← preimage_iInter]
    exact hI.preimage j.isOpenMap
  intro t ht
  rw [← preimage_iInter] at ht
  exact hgood (j t) ht

#print axioms newhouse_diffeomorphisms


/- Reject a public statement that depends on a project definition,
including an implicit instance, through its elaborated type. -/
open Lean in
run_cmd do
  let env ← getEnv
  let some ci := env.find? ``newhouse_diffeomorphisms
    | throwError "The final theorem is missing"
  for c in ci.type.getUsedConstants do
    let some i := env.getModuleIdxFor? c | throwError "Local symbol in statement {c}"
    let m := env.header.moduleNames[i.toNat]!
    unless [`Init, `Std, `Lean, `Mathlib].any (fun n => n.isPrefixOf m) do
      throwError "Unexpected symbol in statement {c} from {m}"
  logInfo m!"Statement check passed. All {ci.type.getUsedConstants.size} referenced constants come from Lean or Mathlib."
/-- The same statement for locally finite strong Whitney chart neighborhoods. -/
theorem newhouse_whitney (E : Type u) (M : Type v)
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [T2Space M] [Nonempty M] [CompactSpace M]
    [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    (hd : 2 ≤ Module.finrank ℝ E) (r : ℕ) (hr : 2 ≤ r) :
    letI : TopologicalSpace (Diffeomorph 𝓘(ℝ,E) 𝓘(ℝ,E) M M r) :=
      Newhouse.Whitney.strong.{0} r E M
    ∃ U : Set (Diffeomorph 𝓘(ℝ,E) 𝓘(ℝ,E) M M r), IsOpen U ∧ U.Nonempty ∧
      ∃ W : ℕ → Set U, (∀ n, IsOpen (W n)) ∧ (∀ n, Dense (W n)) ∧
        Dense (⋂ n, W n) ∧ ∀ t ∈ ⋂ n, W n,
          ∃ x : ℕ → M,
            (∀ i j : ℕ, i ≠ j → ∀ a b : ℕ,
              (⇑t.val)^[a] (x i) ≠ (⇑t.val)^[b] (x j)) ∧
            ∀ i : ℕ, ∃ p : ℕ, 0 < p ∧ minimalPeriod (⇑t.val) (x i) = p ∧
              (⇑t.val)^[p] (x i) = x i ∧
              ∃ c ∈ IsManifold.maximalAtlas 𝓘(ℝ,E) ∞ M, x i ∈ c.source ∧
                let D := fderiv ℝ (c ∘ (⇑t.val)^[p] ∘ c.symm) (c (x i))
                ∀ ξ : ℂ, ∀ u v : E, (u ≠ 0 ∨ v ≠ 0) →
                  D u = ξ.re • u - ξ.im • v →
                  D v = ξ.im • u + ξ.re • v →
                  ‖ξ‖ < 1 := by
  rw [Newhouse.Whitney.strong_eq_coordinate]
  exact newhouse_diffeomorphisms E M hd r hr

#print axioms Newhouse.Whitney.strong_eq_coordinate
#print axioms newhouse_whitney
end NewhouseClassical
