import SinkPersistence

/-!
# A separate route through nested compact parameter sets

This argument needs only one new compact parameter set at each step.
It yields a single common parameter and, for continuous C¹ families,
robust finite coexistence. The successor hypothesis is geometric input.
This theorem does not give a residual subset of an open domain.
-/

noncomputable section
open Set Filter Topology ClassicalNewhouse1996
namespace Newhouse
variable {P X : Type*} [TopologicalSpace P] [T2Space P]
    [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- A renewable state records a compact parameter region and a period
already present throughout that region. Child regions need only retain
inclusion, with one new larger period of their own. -/
structure Renewal (F : P → X → X) (U : Set X) (S : Type*) where
  initial : S
  region : S → Set P
  period : S → ℕ
  inhabited : ∀ s, (region s).Nonempty
  compact : ∀ s, IsCompact (region s)
  valid : ∀ s, ∀ p ∈ region s, period s ∈ sinkPeriods U (F p)
  child : ∀ s, ∃ t, region t ⊆ region s ∧ period s < period t

variable {F : P → X → X} {U : Set X} {S : Type*}

/-- The increasing sequence of least periods and the common parameter
are constructed by dependent choice and compact intersection. -/
theorem Renewal.common (R : Renewal F U S) :
    ∃ p ∈ R.region R.initial, ∃ m : ℕ → ℕ, StrictMono m ∧
      (∀ i, m i ∈ sinkPeriods U (F p)) ∧ (sinkOrbits U (F p)).Infinite := by
  classical
  choose next hn using R.child
  let f := fun i : ℕ => next^[i] R.initial
  have hs (i : ℕ) : f (i+1) = next (f i) := Function.iterate_succ_apply' _ _ _
  have hd (i : ℕ) : R.region (f (i+1)) ⊆ R.region (f i) := by
    rw [hs]
    exact (hn _).1
  let m := fun i => R.period (f i)
  have hm : StrictMono m := by
    apply strictMono_nat_of_lt_succ
    intro i
    exact (hn (f i)).2.trans_eq (congrArg R.period (hs i).symm)
  obtain ⟨p,hp⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    (fun i => R.region (f i)) hd (fun i => R.inhabited (f i))
    (R.compact (f 0)) (fun i => (R.compact (f i)).isClosed)
  have hv (i) : m i ∈ sinkPeriods U (F p) := R.valid (f i) p (mem_iInter.mp hp i)
  refine ⟨p,mem_iInter.mp hp 0,m,hm,hv,?_⟩
  exact infinite_orbits_of_unbounded_periods U (F p)
    (fun N => ⟨m (N+1),hv _,lt_of_lt_of_le (Nat.lt_succ_self N) (hm.id_le _)⟩)

theorem Renewal.coexistence [CompleteSpace X] (R : Renewal F U S)
    (hf : StateC1 F) (ho : IsOpen U) :
    ∃ p ∈ R.region R.initial, (sinkOrbits U (F p)).Infinite ∧ ∀ n : ℕ,
      ∃ W : Set P, IsOpen W ∧ p ∈ W ∧ ∀ q ∈ W, AtLeast n U (F q) := by
  obtain ⟨p,hp,_,_,_,hi⟩ := R.common
  exact ⟨p,hp,hi,hf.finite_coexistence ho hi⟩

end Newhouse
