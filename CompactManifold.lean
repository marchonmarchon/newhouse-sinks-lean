import Mathlib.Geometry.Manifold.Diffeomorph
import OpenDomain

/-!
# The compact-manifold target and a chart transfer theorem

The topology is specified by compact tests in source and target charts.
Sink orbits are counted as sets, using complex eigenvalues of the derivative
of the least return in a chart. The manifold conclusion is stated as a
proposition. The localization theorem below is conditional.
-/
noncomputable section
open Function Set Filter Topology ClassicalNewhouse1996
open scoped Manifold ContDiff
namespace Newhouse.ManifoldTarget

variable (r : ℕ) (E M : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M]

/-- A separate wrapper keeps the choice of topology local to this project. -/
structure Maps where
  diffeo : Diffeomorph 𝓘(ℝ,E) 𝓘(ℝ,E) M M r

variable {r E M}
instance : CoeFun (Maps r E M) (fun _ => M → M) := ⟨fun f => ⇑f.diffeo⟩

def coord (c d : OpenPartialHomeomorph M E) (f : M → M) : E → E := d ∘ f ∘ c.symm

def valid (c d : OpenPartialHomeomorph M E) (K : Set E) (f : M → M) :=
  ∀ x ∈ K, f (c.symm x) ∈ d.source

/-- Compact forward jet tests. The image must remain inside the output
chart throughout the compact set. Order zero tests the values. -/
def tests (r : ℕ) (E M : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] : Set (Set (Maps r E M)) :=
  {U | ∃ c ∈ IsManifold.maximalAtlas 𝓘(ℝ,E) ∞ M, ∃ d ∈ IsManifold.maximalAtlas 𝓘(ℝ,E) ∞ M, ∃ K : Set E, IsCompact K ∧ K ⊆ c.target ∧
    ∃ f : Maps r E M, valid c d K f ∧ ∃ ε : ℝ, 0 < ε ∧
      U = {g : Maps r E M | valid c d K g ∧ ∀ x ∈ K, ∀ i : ℕ, i ≤ r →
        ‖iteratedFDeriv ℝ i (coord c d g) x - iteratedFDeriv ℝ i (coord c d f) x‖ < ε}}

instance : TopologicalSpace (Maps r E M) := TopologicalSpace.generateFrom (tests r E M)

def isSink (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [ChartedSpace E M]
    (f : M → M) (p : M) : Prop :=
  0 < minimalPeriod f p ∧ ∃ c ∈ IsManifold.maximalAtlas 𝓘(ℝ,E) ∞ M, p ∈ c.source ∧
    ∀ ξ : ℂ, Multiplier (fderiv ℝ (coord c c (f^[minimalPeriod f p])) (c p)) ξ → ‖ξ‖ < 1

def cycles (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [ChartedSpace E M]
    (f : M → M) : Set (Set M) :=
  {O | ∃ p, isSink E f p ∧ O = range (fun n : ℕ => f^[n] p)}

/-- The conclusion for a given regularity, model space, and manifold.
Requiring the intersection to be dense also prevents a vacuous witness. -/
def Conclusion (r : ℕ) (E M : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] : Prop :=
  ∃ U : Set (Maps r E M), IsOpen U ∧ U.Nonempty ∧
    ∃ W : ℕ → Set U, (∀ n, IsOpen (W n)) ∧ (∀ n, Dense (W n)) ∧
      Dense (⋂ n, W n) ∧ ∀ f ∈ ⋂ n, W n, (cycles E (⇑f.val)).Infinite

/-- Classical target for a fixed manifold. This definition records the
goal, with no axiom or opaque proof of its truth. -/
def ClassicalTarget (E M : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [T2Space M] [Nonempty M] [CompactSpace M]
    [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] : Prop :=
  2 ≤ Module.finrank ℝ E → ∀ r : ℕ, 2 ≤ r → Conclusion r E M

variable {c : OpenPartialHomeomorph M E} {V : Set E} {f : M → M} {g : E → E}

/-- Only the single-step motion on the patch is identified. -/
structure Patch (c : OpenPartialHomeomorph M E) (V : Set E) (f : M → M) (g : E → E) : Prop where
  chart : c ∈ IsManifold.maximalAtlas 𝓘(ℝ,E) ∞ M
  opened : IsOpen V
  inside : V ⊆ c.target
  step : ∀ x ∈ V, f (c.symm x) = c.symm (g x)

theorem Patch.orbit (H : Patch c V f g) {x : E} (hx : orbitSet g x ⊆ V) (n : ℕ) :
    f^[n] (c.symm x) = c.symm (g^[n] x) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [iterate_succ_apply',iterate_succ_apply',ih,H.step _ (hx ⟨n,rfl⟩)]

theorem Patch.germ (H : Patch c V f g) (hg : Continuous g)
    {x : E} (hx : orbitSet g x ⊆ V) (n : ℕ) :
    coord c c (f^[n]) =ᶠ[𝓝 x] g^[n] := by
  have hall : ∀ᶠ y in 𝓝 x, ∀ j : Fin (n+1), g^[j.val] y ∈ V :=
    eventually_all.mpr fun j => ((hg.iterate _).tendsto x).eventually
      (H.opened.mem_nhds (hx ⟨j.val,rfl⟩))
  filter_upwards [hall] with y hy
  have he (k : ℕ) (hk : k ≤ n) : f^[k] (c.symm y) = c.symm (g^[k] y) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [iterate_succ_apply',iterate_succ_apply', ih (by omega), H.step _ (hy ⟨k,by omega⟩)]
  exact (congrArg c (he n le_rfl)).trans (c.right_inv (H.inside (hy ⟨n,by omega⟩)))

theorem Patch.period (H : Patch c V f g) {x : E} (hx : orbitSet g x ⊆ V) :
    minimalPeriod f (c.symm x) = minimalPeriod g x := by
  apply minimalPeriod_eq_minimalPeriod_iff.mpr
  intro n
  change f^[n] (c.symm x) = c.symm x ↔ g^[n] x = x
  rw [H.orbit hx]
  exact ⟨fun h => c.symm.injOn (H.inside (hx ⟨n,rfl⟩)) (H.inside (hx ⟨0,rfl⟩)) h,
    congrArg c.symm⟩

theorem Patch.sink (H : Patch c V f g) (hg : Differentiable ℝ g)
    {x : E} (hs : LocalSink V g x) : isSink E f (c.symm x) := by
  have ht : x ∈ c.target := H.inside (hs.1 ⟨0,rfl⟩)
  rw [isSink,H.period hs.1]
  refine ⟨minimalPeriod_pos_of_mem_periodicPts (localSink_periodic hs),
    c,H.chart,c.map_target ht,?_⟩
  rw [c.right_inv ht,(H.germ hg.continuous hs.1 _).fderiv_eq]
  exact fun _ h => all_multipliers_stable hg hs h

/-- Distinct sink orbits cannot merge when carried into the manifold. -/
theorem Patch.infinite (H : Patch c V f g) (hg : Differentiable ℝ g)
    (hs : (sinkOrbits V g).Infinite) : (cycles E f).Infinite := by
  intro h
  apply hs
  apply (h.image (fun A => c '' A)).subset
  rintro _ ⟨x,hx,rfl⟩
  refine ⟨_,⟨_,H.sink hg hx,rfl⟩,?_⟩
  have he (n : ℕ) : c (f^[n] (c.symm x)) = g^[n] x := by
    rw [H.orbit hx.1,c.right_inv (H.inside (hx.1 ⟨n,rfl⟩))]
  ext y
  constructor
  · rintro ⟨_,⟨n,rfl⟩,rfl⟩
    exact ⟨n,(he n).symm⟩
  · rintro ⟨n,rfl⟩
    exact ⟨_,⟨n,rfl⟩,he n⟩

/-- Coexistence transfers to an arbitrary manifold from a local model.
The parameter set here is an actual open set of manifold diffeomorphisms. -/
theorem of_chart {U : Set (Maps r E M)} (ho : IsOpen U) (hne : U.Nonempty)
    {G : U → E → E} (hg : ∀ t, Differentiable ℝ (G t))
    (hp : ∀ t : U, Patch c V t.val (G t))
    (hc : Coexistence G V) : Conclusion r E M := by
  obtain ⟨W,hW,hD,hI,hg',_⟩ := hc
  exact ⟨U,ho,hne,W,hW,hD,hI,fun t ht => (hp t).infinite (hg t) (hg' t ht).1⟩

end Newhouse.ManifoldTarget
