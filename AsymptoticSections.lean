import MovingSections
import LeafTransport

/-!
# Dynamics behind translated contacts

A constant future tail gives convergence to the actual fixed point of the
corresponding branch. For the explicit moving family, there is a dense
set of parameters admitting a common point of two forward stable sets.
The two maps differ with the parameter. This is a model for the scalar
part of the argument, not a construction of a homoclinic tangency.
-/

open Set Filter Topology
noncomputable section
namespace CrossHorseshoe.CrossForm

variable {A B S : Type*} [MetricSpace A] [MetricSpace B]
  [CompleteSpace A] [CompleteSpace B] [Nonempty A] [Nonempty B]
  (C : CrossForm A B S)

def branchMap (j : S) (p : A × B) : A × B := (C.stable j p,C.unstable j p)

omit [CompleteSpace A] [CompleteSpace B] [Nonempty A] [Nonempty B] in
theorem branch_contracts (j : S) : ContractingWith C.k (C.branchMap j) := by
  refine ⟨C.strict,LipschitzWith.of_dist_le_mul ?_⟩
  intro p q
  rw [Prod.dist_eq]
  exact max_le ((C.stableLip j).dist_le_mul p q) ((C.unstableLip j).dist_le_mul p q)

def branchPoint (j : S) : A × B :=
  ContractingWith.fixedPoint (C.branchMap j) (C.branch_contracts j)

theorem branch_fixed (j : S) : C.branchMap j (C.branchPoint j) = C.branchPoint j :=
  (C.branch_contracts j).fixedPoint_isFixedPt

theorem constant_forward (j : S) (i : ℕ) :
    C.forwardCode (fun _ => j) (C.branchPoint j).1 i = C.branchPoint j := by
  let p := C.branchPoint j
  let z : HalfSeq (A × B) := BoundedContinuousFunction.const ℕ p
  have hz : C.forwardUpdate (fun _ => j) p.1 z = z := by
    apply BoundedContinuousFunction.ext
    intro n
    cases n with
    | zero =>
      rw [forwardUpdate_zero]
      have hs := congrArg Prod.snd (C.branch_fixed j)
      exact Prod.ext rfl hs
    | succ n =>
      rw [forwardUpdate_succ]
      exact C.branch_fixed j
  have h := (C.forward_contracting (fun _ => j) p.1).fixedPoint_unique'
    (C.forward_fixed _ _) hz
  exact congrArg (fun u : HalfSeq (A × B) => u i) h

theorem tail_distance (s : ℕ → S) (a : A) (j : S) (m : ℕ) (hs : ∀ i ≥ m, s i = j)
    (k : ℕ) :
    dist (C.forwardCode s a (m+k)) (C.branchPoint j) ≤
      (C.k:ℝ)^k * dist (C.base s a m) (C.branchPoint j).1 := by
  have he : CrossHorseshoe.dropWord s m = fun _ => j := by
    funext n
    exact hs (m+n) (by omega)
  rw [← C.forward_tail,he]
  have h := C.forward_decay (fun _ => j) (C.base s a m) (C.branchPoint j).1 k k le_rfl
  rw [C.constant_forward] at h
  exact h

theorem tends_to_branch (s : ℕ → S) (a : A) (j : S) (hs : ∀ᶠ i in atTop, s i = j) :
    Tendsto (fun i => C.forwardCode s a i) atTop (𝓝 (C.branchPoint j)) := by
  obtain ⟨m,hm⟩ := eventually_atTop.1 hs
  have hk : (C.k:ℝ) < 1 := by exact_mod_cast C.strict
  have hlim : Tendsto (fun k : ℕ => (C.k:ℝ)^k * dist (C.base s a m) (C.branchPoint j).1)
      atTop (𝓝 0) := by
    simpa only [zero_mul] using (tendsto_pow_atTop_nhds_zero_of_lt_one
      C.k.coe_nonneg hk).mul_const (dist (C.base s a m) (C.branchPoint j).1)
  apply (tendsto_add_atTop_iff_nat m).mp
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [hlim.eventually_lt_const hε] with k hk'
  rw [Nat.add_comm k m]
  exact (C.tail_distance s a j m hm k).trans_lt hk'

end CrossHorseshoe.CrossForm

namespace NearCriticalHorseshoe
open TentSurvivor

variable {N : ℕ} [Fact (1 ≤ N)]

namespace Model
variable {A : Type*} [MetricSpace A] [CompleteSpace A] [Nonempty A] (M : Model N A)

def branchStep (j : Symbol N) (p q : A × J N) : Prop :=
  q.1 = M.stable j p ∧ q.2.val = inv j.val p.2.val + M.error j p

theorem fixed_point (j : Symbol N) :
    M.branchStep j (M.cross.branchPoint j) (M.cross.branchPoint j) := by
  have h := M.forward_image (fun _ => j) (M.cross.branchPoint j).1 0
  dsimp only at h
  rw [M.cross.constant_forward,M.cross.constant_forward] at h
  exact h

/-- Forward orbits following the allowed branches, converging to the
specified fixed point. -/
def stableSet (j : Symbol N) : Set (A × J N) :=
  {p | ∃ z : ℕ → A × J N, z 0 = p ∧
    (∀ i, ∃ k, M.branchStep k (z i) (z (i+1))) ∧
    Tendsto z atTop (𝓝 (M.cross.branchPoint j))}

theorem tail_stable (s : ℕ → Symbol N) (x : A) (j : Symbol N)
    (hs : ∀ᶠ i in atTop, s i = j) :
    (x,M.cross.stableLeaf s x) ∈ M.stableSet j :=
  ⟨fun i => M.cross.forwardCode s x i,
    Prod.ext (M.cross.forward_initial s x) rfl,
    fun i => ⟨s i,M.forward_image s x i⟩,
    M.cross.tends_to_branch s x j hs⟩

end Model

/-- At a dense set of parameters, the two forward stable sets contain a
common point over the specified base. No transversality is asserted. -/
theorem dense_stable_coincidences (x : J N) (j k : Symbol N) :
    Dense {d : motionDomain N | ∃ y : J N,
      (x,y) ∈ (referenceModel N).stableSet j ∧ (x,y) ∈ (movingModel N d).stableSet k} := by
  apply (moving_tail_dense N x x j k).mono
  rintro d ⟨s,t,hs,ht,h⟩
  have he : (referenceModel N).cross.stableLeaf s x =
      (movingModel N d).cross.stableLeaf t x := Subtype.ext h
  exact ⟨_,(referenceModel N).tail_stable s x j hs,
    by rw [he]; exact (movingModel N d).tail_stable t x k ht⟩

end NearCriticalHorseshoe

