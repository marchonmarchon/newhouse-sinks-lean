import RussianNonlinearChart
import LeafTangencies

/-! Assembly of the Russian proof, real leading multipliers and one
unstable direction. The geometric outputs of 1993 Lemmas 1--6 are still
inputs to this conditional theorem. No Newhouse theorem is an axiom here.
The goal is to expose exactly the geometry that remains to be proved.
The proof of sink birth uses nonlinear return coordinates from 2008.
-/
open Set Filter Topology ClassicalNewhouse1996 RussianRescaling2008 RussianNonlinearChart
namespace RussianTheorem

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- A centered cross-form certificate replaces the affine strip assumption.
All estimates are on the actual cross-form remainder. -/
structure ReturnCertificate (f : Phase E → Phase E) (U : Set (Phase E)) (n : ℕ) where
  strip : NonlinearStrip f U n
  e : ℝ
  δ : ℝ
  M : ℝ
  a : ℝ
  b : ℝ
  v : E
  R : Phase E → Phase E
  e_pos : 0<e
  e_le : e≤1
  δ_pos : 0<δ
  δ_le : δ≤1
  a_nonneg : 0≤a
  b_nonneg : 0≤b
  remainder : RemainderBounds R e δ a b
  budget : a/δ+b/(4*δ^2)≤1/4
  stable : δ*‖v‖≤1/4
  param : |M|≤1/64
  eq_return : strip.R=normalizedReturn e δ M v R
  diff : ∀ z, ‖z‖<radius → DifferentiableAt ℝ strip.R z
  domain : ∀ z, ‖z‖≤radius → z ∈ strip.region

theorem ReturnCertificate.certifies_period {f : Phase E → Phase E} {U : Set (Phase E)} {n : ℕ}
    (C : ReturnCertificate f U n) : n ∈ sinkPeriods U f := by
  have hd : ∀ z, ‖z‖<radius → DifferentiableAt ℝ (normalizedReturn C.e C.δ C.M C.v C.R) z := by
    rw [← C.eq_return]; exact C.diff
  obtain ⟨z,hz,hfix,L,hL,hnorm⟩ := sink_of_cross_remainder C.e C.δ C.M C.a C.b C.v C.R
    C.e_pos C.e_le C.δ_pos C.δ_le C.a_nonneg C.b_nonneg C.remainder C.budget C.stable C.param hd
  have hz' : ‖z‖≤radius := by dsimp [radius]; linarith
  rw [← C.eq_return] at hfix hL
  exact C.strip.certifies_period z (C.domain z hz') hfix L hL (hnorm.trans_lt (by norm_num))

section Family
variable {P A B : Type*} [TopologicalSpace P] [BaireSpace P]
  [TopologicalSpace A] [TopologicalSpace B]

/-- Source-specific final theorem: linked thick contact frames, dense
original-saddle approximants and parameter crossing, then 2008 nonlinear
return certificates in arbitrary open subwindows. It does not assert
these certificates follow from the spectral hypotheses alone. -/
theorem russian_infinite_sinks_of_geometry
    (F : P → Phase E → Phase E) (U : Set (Phase E)) (C : LeafTangencies.LeafChart P A B)
    (G : Set (A × B)) (hG : Dense G)
    (hlabel : ∀ p, Continuous (C.difference p))
    (hparam : ∀ l, Continuous (fun p => C.difference p l))
    (hframes : ∀ p, Nonempty (C.ContactFrame p)) (hcross : C.LocalCrossing)
    (hreturns : ∀ t ∈ C.goodParameters G, ∀ V : Set P, IsOpen V → t ∈ V → ∀ N : ℕ,
      ∃ W : Set P, IsOpen W ∧ W.Nonempty ∧ W ⊆ V ∧
        ∃ n : ℕ, N<n ∧ ∀ p ∈ W, Nonempty (ReturnCertificate (F p) U n)) :
    Dense {p | (sinkOrbits U (F p)).Infinite} := by
  have hcontact : ∀ p, ∃ l, C.difference p l=0 := by
    intro p
    obtain ⟨K⟩ := hframes p
    exact K.has_contact
  have hdense := C.dense_good_parameters G hG hlabel hparam hcontact hcross
  apply theorem8_of_dense_tangencies_and_windows F U (C.goodParameters G) hdense
  intro t ht V hV htV N
  obtain ⟨W,hW,hne,hsub,n,hn,hcert⟩ := hreturns t ht V hV htV N
  refine ⟨W,hW,hne,hsub,n,hn,?_⟩
  intro p hp
  obtain ⟨D⟩ := hcert p hp
  exact D.certifies_period

/-- Explicit residual (countable intersection of open dense sets),
rather than only the density conclusion. The open sets track a *single*
large least period; their intersection forces unboundedly many periods. -/
theorem russian_residual_sinks_of_geometry
    (F : P → Phase E → Phase E) (U : Set (Phase E)) (C : LeafTangencies.LeafChart P A B)
    (G : Set (A × B)) (hG : Dense G)
    (hlabel : ∀ p, Continuous (C.difference p))
    (hparam : ∀ l, Continuous (fun p => C.difference p l))
    (hframes : ∀ p, Nonempty (C.ContactFrame p)) (hcross : C.LocalCrossing)
    (hreturns : ∀ t ∈ C.goodParameters G, ∀ V : Set P, IsOpen V → t ∈ V → ∀ N : ℕ,
      ∃ W : Set P, IsOpen W ∧ W.Nonempty ∧ W ⊆ V ∧
        ∃ n : ℕ, N<n ∧ ∀ p ∈ W, Nonempty (ReturnCertificate (F p) U n)) :
    ∃ W : ℕ → Set P, (∀ N, IsOpen (W N)) ∧ (∀ N, Dense (W N)) ∧
      Dense (⋂ N, W N) ∧ (⋂ N, W N) ⊆ {p | (sinkOrbits U (F p)).Infinite} := by
  have hcontact : ∀ p, ∃ l, C.difference p l=0 := by
    intro p
    obtain ⟨K⟩ := hframes p
    exact K.has_contact
  have hdense := C.dense_good_parameters G hG hlabel hparam hcontact hcross
  let S : P → Set ℕ := fun p => {m | p ∈ interior {q | m ∈ sinkPeriods U (F q)}}
  have hopen : ∀ m : ℕ, IsOpen {p | m ∈ S p} := by
    intro m
    change IsOpen (interior {q | m ∈ sinkPeriods U (F q)})
    exact isOpen_interior
  have hbirth : ∀ t ∈ C.goodParameters G, ∀ V : Set P, IsOpen V → t ∈ V →
      ∀ N : ℕ, ∃ p ∈ V, ∃ m ∈ S p, N<m := by
    intro t ht V hV htV N
    obtain ⟨J,hJ,⟨p,hp⟩,hsub,n,hn,hcert⟩ := hreturns t ht V hV htV N
    have hgood : J ⊆ {q | n ∈ sinkPeriods U (F q)} := by
      intro q hq
      obtain ⟨D⟩ := hcert q hq
      exact D.certifies_period
    refine ⟨p,hsub hp,n,?_,hn⟩
    change p ∈ interior {q | n ∈ sinkPeriods U (F q)}
    exact (interior_maximal hgood hJ) hp
  let W := largePeriodRegion S
  have hWopen : ∀ N, IsOpen (W N) := large_period_region_open S hopen
  have hWdense : ∀ N, Dense (W N) := large_period_region_dense S _ hdense hbirth
  refine ⟨W,hWopen,hWdense,dense_iInter_of_isOpen_nat hWopen hWdense,?_⟩
  intro p hp
  apply infinite_orbits_of_unbounded_periods U (F p)
  intro N
  have h := mem_iInter.mp hp N
  obtain ⟨m,hm,hmN⟩ := h
  exact ⟨m,show p ∈ {q | m ∈ sinkPeriods U (F q)} from interior_subset hm,hmN⟩

end Family
end RussianTheorem

