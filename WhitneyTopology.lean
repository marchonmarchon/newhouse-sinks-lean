import ChartTests

/-!
# Strong Whitney chart neighborhoods on a compact source

We compare the coordinate tests of examples/Classical.lean with simultaneous
tests on locally finite families of compact subsets of the manifold.
Each order has a uniform bound strictly below the chart tolerance.
-/
noncomputable section
open Set TopologicalSpace Newhouse.ManifoldTarget
open scoped Manifold ContDiff
namespace Newhouse.Whitney
universe u v w
variable {E : Type u} {M : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] {r : ℕ}

abbrev Diff (r : ℕ) (E M : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] := Diffeomorph 𝓘(ℝ,E) 𝓘(ℝ,E) M M r

/-- The subbasis in the public statement, with compact sets in coordinates. -/
def coordinateTests (r : ℕ) (E M : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] : Set (Set (Diff r E M)) :=
      {S | ∃ c ∈ IsManifold.maximalAtlas 𝓘(ℝ,E) ∞ M,
        ∃ d ∈ IsManifold.maximalAtlas 𝓘(ℝ,E) ∞ M,
        ∃ K : Set E, IsCompact K ∧ K ⊆ c.target ∧
        ∃ f : Diffeomorph 𝓘(ℝ,E) 𝓘(ℝ,E) M M r,
          (∀ x ∈ K, f (c.symm x) ∈ d.source) ∧ ∃ ε : ℝ, 0 < ε ∧
          S = {g : Diffeomorph 𝓘(ℝ,E) 𝓘(ℝ,E) M M r | (∀ x ∈ K, g (c.symm x) ∈ d.source) ∧ ∀ x ∈ K, ∀ i : ℕ, i ≤ r →
            ‖iteratedFDeriv ℝ i (d ∘ g ∘ c.symm) x -
              iteratedFDeriv ℝ i (d ∘ f ∘ c.symm) x‖ < ε}}

/-- Data of one Whitney condition centered at f. -/
structure Window (f : Diff r E M) where
  c : OpenPartialHomeomorph M E
  d : OpenPartialHomeomorph M E
  hc : c ∈ IsManifold.maximalAtlas 𝓘(ℝ,E) ∞ M
  hd : d ∈ IsManifold.maximalAtlas 𝓘(ℝ,E) ∞ M
  K : Set M
  compact : IsCompact K
  src : K ⊆ c.source
  dst : MapsTo f K d.source
  ε : ℝ
  pos : 0 < ε

variable {f : Diff r E M}

def Window.ball (a : Window f) : Set (Diff r E M) :=
  {g | MapsTo g a.K a.d.source ∧ ∀ i : ℕ, i ≤ r → ∃ b : ℝ, b < a.ε ∧
    ∀ p ∈ a.K, ‖iteratedFDeriv ℝ i (a.d ∘ g ∘ a.c.symm) (a.c p) -
      iteratedFDeriv ℝ i (a.d ∘ f ∘ a.c.symm) (a.c p)‖ ≤ b}

/-- Strong Whitney topology in its locally finite chart formulation.
The index type need not be countable. Empty compact sets are allowed. -/
def strong (r : ℕ) (E M : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] : TopologicalSpace (Diff r E M) :=
  generateFrom {S | ∃ (f : Diff r E M) (ι : Type w) (a : ι → Window f),
    LocallyFinite (fun j => (a j).K) ∧ S = ⋂ j, (a j).ball}

variable [IsManifold 𝓘(ℝ,E) ∞ M]

theorem Window.ball_eq (a : Window f) :
    a.ball = {g : Diff r E M | valid a.c a.d (a.c '' a.K) g ∧
      ∀ x ∈ a.c '' a.K, ∀ i : ℕ, i ≤ r →
        ‖iteratedFDeriv ℝ i (coord a.c a.d g) x -
          iteratedFDeriv ℝ i (coord a.c a.d f) x‖ < a.ε} := by
  ext g
  constructor
  · rintro ⟨hg,hb⟩
    constructor
    · rintro _ ⟨p,hp,rfl⟩
      rw [a.c.left_inv (a.src hp)]
      exact hg hp
    · rintro _ ⟨p,hp,rfl⟩ i hi
      obtain ⟨b,hb',hle⟩ := hb i hi
      exact lt_of_le_of_lt (hle p hp) hb'
  · rintro ⟨hg,hlt⟩
    refine ⟨fun p hp => ?_, fun i hi => ?_⟩
    · simpa only [a.c.left_inv (a.src hp)] using hg (a.c p) (mem_image_of_mem _ hp)
    · let F := fun x => ‖iteratedFDeriv ℝ i (coord a.c a.d g) x -
          iteratedFDeriv ℝ i (coord a.c a.d f) x‖
      have hK := a.compact.image_of_continuousOn (a.c.continuousOn.mono a.src)
      have hF : ContinuousOn F (a.c '' a.K) := by
        rintro _ ⟨p,hp,rfl⟩
        have hx := a.c.map_source (a.src hp)
        have hf : f (a.c.symm (a.c p)) ∈ a.d.source := by
          rw [a.c.left_inv (a.src hp)]
          exact a.dst hp
        have jet (t : Diff r E M) (ht : t (a.c.symm (a.c p)) ∈ a.d.source) :
            ContinuousAt (iteratedFDeriv ℝ i (coord a.c a.d t)) (a.c p) :=
          (coord_regular (f := ⟨t⟩) a.hc a.hd hx ht).continuousAt_iteratedFDeriv
            (Nat.cast_le.mpr hi)
        exact ((jet g (hg _ (mem_image_of_mem _ hp))).sub (jet f hf)).norm.continuousWithinAt
      by_cases h : (a.c '' a.K).Nonempty
      · obtain ⟨x,hx,hm⟩ := hK.exists_isMaxOn h hF
        exact ⟨F x,hlt x hx i hi,fun p hp => hm (mem_image_of_mem _ hp)⟩
      · exact ⟨0,a.pos,fun p hp => (h ⟨_,mem_image_of_mem _ hp⟩).elim⟩

theorem Window.mem_tests (a : Window f) : a.ball ∈ coordinateTests r E M := by
  refine ⟨a.c,a.hc,a.d,a.hd,a.c '' a.K,
    a.compact.image_of_continuousOn (a.c.continuousOn.mono a.src),?_,f,?_,a.ε,a.pos,a.ball_eq⟩
  · rintro _ ⟨p,hp,rfl⟩
    exact a.c.map_source (a.src hp)
  · rintro _ ⟨p,hp,rfl⟩
    rw [a.c.left_inv (a.src hp)]
    exact a.dst hp

/-- A single coordinate test is a singleton locally finite family, even
when the source manifold is noncompact. -/
theorem strong_le_coordinate :
    strong.{w} r E M ≤ generateFrom (coordinateTests r E M) := by
  apply le_generateFrom
  rintro _ ⟨c,hc,d,hd,K,hK,hs,t,ht,ε,hε,rfl⟩
  let a : Window t := ⟨c,d,hc,hd,c.symm '' K,
    hK.image_of_continuousOn (c.continuousOn_symm.mono hs),
    by rintro _ ⟨x,hx,rfl⟩; exact c.map_target (hs hx),
    by rintro _ ⟨x,hx,rfl⟩; exact ht x hx,ε,hε⟩
  have he : a.c '' a.K = K := by
    change c '' (c.symm '' K) = K
    rw [image_image]
    exact (image_congr fun x hx => c.right_inv (hs hx)).trans (image_id' K)
  apply isOpen_generateFrom_of_mem
  refine ⟨t, PUnit.{w+1}, fun _ => a, locallyFinite_of_finite _, ?_⟩
  rw [iInter_const, a.ball_eq, he]
  rfl

/-- On a compact source only finitely many of the compact sets in a
locally finite family are nonempty. All remaining conditions are vacuous. -/
theorem coordinate_le_strong [CompactSpace M] :
    generateFrom (coordinateTests r E M) ≤ strong.{w} r E M := by
  letI : TopologicalSpace (Diff r E M) := generateFrom (coordinateTests r E M)
  apply le_generateFrom
  rintro _ ⟨t,ι,a,hfin,rfl⟩
  have he : (⋂ j, (a j).ball) = ⋂ j ∈ {j | (a j).K.Nonempty}, (a j).ball := by
    ext g
    simp only [mem_iInter,mem_setOf_eq]
    refine ⟨fun h j _ => h j,fun h j => ?_⟩
    by_cases hj : (a j).K.Nonempty
    · exact h j hj
    · exact ⟨fun p hp => (hj ⟨p,hp⟩).elim,
        fun _ _ => ⟨0,(a j).pos,fun p hp => (hj ⟨p,hp⟩).elim⟩⟩
  rw [he]
  exact hfin.finite_nonempty_of_compact.isOpen_biInter fun j _ =>
    isOpen_generateFrom_of_mem (a j).mem_tests

theorem strong_eq_coordinate [CompactSpace M] :
    strong.{w} r E M = generateFrom (coordinateTests r E M) :=
  le_antisymm strong_le_coordinate coordinate_le_strong

end Newhouse.Whitney
