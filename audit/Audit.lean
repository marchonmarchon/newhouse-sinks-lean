import PublicResult

open Set Function
open scoped Manifold ContDiff
universe u v

/- Additional check of the actual derivative and of nonvacuity. -/
theorem audited_newhouse (E : Type u) (M : Type v)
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
      ∃ R : Set U, R.Nonempty ∧ Dense R ∧ IsGδ R ∧ ∀ t ∈ R,
          ∃ x : ℕ → M,
            (∀ i j : ℕ, i ≠ j → ∀ a b : ℕ,
              (⇑t.val)^[a] (x i) ≠ (⇑t.val)^[b] (x j)) ∧
            ∀ i : ℕ, ∃ p : ℕ, 0 < p ∧ minimalPeriod (⇑t.val) (x i) = p ∧
              (⇑t.val)^[p] (x i) = x i ∧
              ∃ c ∈ IsManifold.maximalAtlas 𝓘(ℝ,E) ∞ M, x i ∈ c.source ∧
                ∃ D : E →L[ℝ] E, HasFDerivAt (c ∘ (⇑t.val)^[p] ∘ c.symm) D (c (x i)) ∧
                ∀ ξ : ℂ, ∀ u v : E, (u ≠ 0 ∨ v ≠ 0) →
                  D u = ξ.re • u - ξ.im • v →
                  D v = ξ.im • u + ξ.re • v →
                  ‖ξ‖ < 1 := by
  intro basis
  letI : TopologicalSpace (Diffeomorph 𝓘(ℝ,E) 𝓘(ℝ,E) M M r) := TopologicalSpace.generateFrom basis
  obtain ⟨U,hU,hu,W,ho,_,hdens,hh⟩ :=
    NewhouseClassical.newhouse_diffeomorphisms E M hd r hr
  letI : Nonempty U := hu.to_subtype
  refine ⟨U,hU,hu,⋂ n, W n,hdens.nonempty,hdens,?_,?_⟩
  · exact IsGδ.iInter_of_isOpen ho
  intro t ht
  obtain ⟨x,hdis,hp⟩ := hh t ht
  refine ⟨x,hdis,?_⟩
  intro i
  obtain ⟨p,hpos,hmin,hfix,c,hc,hx,hsp⟩ := hp i
  have hdom : (⇑t.val)^[p] (c.symm (c (x i))) ∈ c.source := by
    rw [c.left_inv hx,hfix]
    exact hx
  have h1 := contMDiffAt_infty.mp (contMDiffAt_of_mem_maximalAtlas hc hdom) r
  have h2 := contMDiffAt_infty.mp (contMDiffAt_symm_of_mem_maximalAtlas hc (c.map_source hx)) r
  have h3 := (t.val.contMDiff.iterate p).contMDiffAt.comp (c (x i)) h2
  have h4 : ContDiffAt ℝ r (c ∘ (⇑t.val)^[p] ∘ c.symm) (c (x i)) :=
    (h1.comp (c (x i)) h3).contDiffAt
  exact ⟨p,hpos,hmin,hfix,c,hc,hx,_,(h4.differentiableAt (by simpa using (by omega : r ≠ 0))).hasFDerivAt,hsp⟩

#print axioms audited_newhouse
