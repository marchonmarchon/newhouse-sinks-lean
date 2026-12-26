import ReturnHorseshoe
import Mathlib.Data.Int.Interval
import Mathlib.Dynamics.PeriodicPts.Defs
import Mathlib.Topology.Homeomorph.Lemmas

/-!
# Dynamics of a cross-form coding

The orbit at each time varies continuously with the full word in the product
topology. For the two-strip model we get a conjugacy on full trajectories and
a factor map at time zero. No injectivity of the ambient map is needed.
-/

open Set Function Filter Topology

namespace CrossHorseshoe

variable {S : Type*}

/-- Recenter a bi-infinite word at time k. -/
def wordShift (k : ℤ) (s : ℤ → S) : ℤ → S := fun i => s (i + k)

@[simp] theorem wordShift_apply (k : ℤ) (s : ℤ → S) (i : ℤ) :
    wordShift k s i = s (i+k) := rfl

@[simp] theorem wordShift_zero (s : ℤ → S) : wordShift 0 s = s := by
  funext i
  simp

namespace CrossForm
variable {A B : Type*} [MetricSpace A] [MetricSpace B]
  [CompleteSpace A] [CompleteSpace B] [Nonempty A] [Nonempty B]
  (C : CrossForm A B S)

theorem code_shift (s : ℤ → S) (k i : ℤ) :
    C.code (wordShift k s) i = C.code s (i + k) := by
  let z : Seq (A × B) := BoundedContinuousFunction.mkOfDiscrete
    (fun j : ℤ => C.code s (j + k)) C.D (fun _ _ => C.bounded _ _)
  have hz : C.update (wordShift k s) z = z := by
    apply BoundedContinuousFunction.ext
    intro j
    rw [update_apply]
    have hz' : ∀ t, z t = C.code s (t + k) := fun _ => rfl
    simp only [hz',wordShift_apply,show j-1+k = j+k-1 by omega,
      show j+1+k = j+k+1 by omega]
    have h := congrArg (fun w : Seq (A × B) => w (j+k)) (C.code_fixed s)
    change C.update s (C.code s) (j+k) = C.code s (j+k) at h
    rw [update_apply] at h
    exact h
  have he := (C.unique_code (wordShift k s)).unique (C.code_fixed _) hz
  exact congrArg (fun w : Seq (A × B) => w i) he

/-- Only point evaluation is continuous for the product topology of words.
The uniform metric on all times would generally be too strong. -/
theorem continuous_code_at [TopologicalSpace S] [DiscreteTopology S] (i : ℤ) :
    Continuous (fun s : ℤ → S => C.code s i) := by
  apply continuous_iff_continuousAt.mpr
  intro s
  apply Metric.continuousAt_iff'.mpr
  intro ε hε
  have hpow : Tendsto (fun n : ℕ => C.D * (C.k : ℝ)^n) atTop (𝓝 0) := by
    have hk : (C.k : ℝ) < 1 := by exact_mod_cast C.strict
    simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one C.k.coe_nonneg hk).const_mul C.D
  obtain ⟨n,hn⟩ := (hpow.eventually_lt_const hε).exists
  have hblock : ∀ᶠ t in 𝓝 s, ∀ j ∈ Icc (i-(n:ℤ)-1) (i+(n:ℤ)), t j = s j := by
    apply (eventually_all_finite (finite_Icc _ _)).mpr
    intro j _
    exact (continuousAt_apply j s).tendsto.eventually
      (show ∀ᶠ y in 𝓝 (s j), y = s j from mem_nhds_discrete.mpr rfl)
  filter_upwards [hblock] with t ht
  exact (C.cylinder_bound t s n i (fun j h g => ht j ⟨h,g⟩)).trans_lt hn

end CrossForm
end CrossHorseshoe

namespace SymbolicDensity
open CrossHorseshoe
variable {S : Type*} [TopologicalSpace S]

/-- A prescribed constant future tail makes all fixed coordinates eventually
constant after a sufficiently large forward shift. -/
theorem future_limit {s : ℤ → S} {a b : S} (h : s ∈ tailWords a b) :
    Tendsto (fun n : ℕ => wordShift n s) atTop (𝓝 (fun _ : ℤ => b)) := by
  obtain ⟨N,_,hb⟩ := h
  apply tendsto_pi_nhds.mpr
  intro i
  apply tendsto_nhds_of_eventually_eq
  filter_upwards [eventually_ge_atTop (N + (-i).toNat + 1)] with n hn
  exact hb (i+n) (by omega)

theorem past_limit {s : ℤ → S} {a b : S} (h : s ∈ tailWords a b) :
    Tendsto (fun n : ℕ => wordShift (-(n:ℤ)) s) atTop (𝓝 (fun _ : ℤ => a)) := by
  obtain ⟨N,ha,_⟩ := h
  apply tendsto_pi_nhds.mpr
  intro i
  apply tendsto_nhds_of_eventually_eq
  filter_upwards [eventually_ge_atTop (N + i.toNat + 1)] with n hn
  exact ha (i + -(n:ℤ)) (by omega)

/-- Repeat a block of length 3n+2. It starts with the central 2n+1 symbols
and ends with one true symbol followed by n false symbols. This last part
rules out every positive period at most n. -/
def periodicApprox (s : ℤ → Bool) (n : ℕ) (i : ℤ) : Bool :=
  let j := (i + n) % ((3*n+2 : ℕ) : ℤ) - n
  if j ≤ n then s j else decide (j = (n:ℤ)+1)

theorem periodicApprox_period (s : ℤ → Bool) (n : ℕ) :
    wordShift (3*n+2 : ℕ) (periodicApprox s n) = periodicApprox s n := by
  funext i
  rw [wordShift_apply]
  unfold periodicApprox
  rw [add_right_comm i _ (n:ℤ),Int.add_emod_right]

theorem periodicApprox_block (s : ℤ → Bool) (n : ℕ) {i : ℤ}
    (hlo : -(n:ℤ) ≤ i) (hhi : i ≤ 2*(n:ℤ)+1) :
    periodicApprox s n i = if i ≤ n then s i else decide (i = (n:ℤ)+1) := by
  have h : (i+(n:ℤ)) % ((3*n+2 : ℕ) : ℤ) = i+n :=
    Int.emod_eq_of_lt (by omega) (by omega)
  simp only [periodicApprox,h,add_sub_cancel_right]

theorem periodicApprox_tendsto (s : ℤ → Bool) : Tendsto (periodicApprox s) atTop (𝓝 s) := by
  apply tendsto_pi_nhds.mpr
  intro i
  apply tendsto_nhds_of_eventually_eq
  filter_upwards [eventually_ge_atTop (max i (-i)).toNat] with n hn
  rw [periodicApprox_block s n (by omega) (by omega),if_pos (by omega)]

end SymbolicDensity

namespace ReturnHorseshoe.Model
open CrossHorseshoe SymbolicDensity

variable (M : Model)
noncomputable def trajectory (s : ℤ → Bool) (i : ℤ) : Ambient := embed (M.cross.code s i)

theorem trajectory_shift (s : ℤ → Bool) (k i : ℤ) :
    M.trajectory (wordShift k s) i = M.trajectory s (i+k) :=
  congrArg embed (M.cross.code_shift s k i)

theorem trajectory_continuous (i : ℤ) : Continuous (fun s => M.trajectory s i) := by
  have he : Isometry embed := Isometry.of_dist_eq embed_dist
  exact he.continuous.comp (M.cross.continuous_code_at i)

/-- Topological coding of full trajectories, with the product topology on
both the symbolic space and the space of trajectories. -/
noncomputable def trajectoryHomeo : (ℤ → Bool) ≃ₜ range M.trajectory :=
  Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofInjective M.trajectory M.word_injective)
    ((continuous_pi M.trajectory_continuous).subtype_mk (fun s => mem_range_self s))

theorem trajectoryHomeo_shift (s : ℤ → Bool) (i : ℤ) :
    (M.trajectoryHomeo (wordShift 1 s)).val i = (M.trajectoryHomeo s).val (i+1) :=
  M.trajectory_shift s 1 i

noncomputable def point (s : ℤ → Bool) : Ambient := M.trajectory s 0

def horseshoe : Set Ambient := range M.point

theorem horseshoe_compact : IsCompact M.horseshoe :=
  isCompact_range (show Continuous M.point from M.trajectory_continuous 0)

theorem point_shift (s : ℤ → Bool) (k : ℤ) :
    M.point (wordShift k s) = M.trajectory s k := by
  unfold point
  rw [trajectory_shift,zero_add]

theorem step_point (s : ℤ → Bool) : M.step (M.point s) = M.point (wordShift 1 s) := by
  rw [point_shift]
  simpa only [point,trajectory,zero_add] using M.realized_orbit s 0

theorem horseshoe_invariant : M.step '' M.horseshoe = M.horseshoe := by
  ext x
  constructor
  · rintro ⟨_,⟨s,rfl⟩,rfl⟩
    exact ⟨wordShift 1 s,(M.step_point s).symm⟩
  · rintro ⟨s,rfl⟩
    refine ⟨M.point (wordShift (-1) s),⟨_,rfl⟩,?_⟩
    rw [step_point]
    congr 1
    funext i
    simp only [wordShift_apply, show i+1+(-1) = i by omega]

theorem iterate_point (s : ℤ → Bool) (n : ℕ) :
    M.step^[n] (M.point s) = M.trajectory s n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [iterate_succ_apply',ih,Nat.cast_succ]
    exact M.realized_orbit s n

theorem periodic_point_of_word (s : ℤ → Bool) {n : ℕ} (hs : wordShift n s = s) :
    IsPeriodicPt M.step n (M.point s) := by
  change M.step^[n] (M.point s) = _
  rw [iterate_point, ← point_shift,hs]

/-- The period in the ambient system cannot be smaller than any period
detected by the future sign sequence. -/
theorem periodic_symbol {s : ℤ → Bool} {n : ℕ} (hp : IsPeriodicPt M.step n (M.point s))
    (j : ℕ) : s ((j:ℤ)+n) = true ↔ s j = true := by
  have h : M.trajectory s ((j:ℤ)+n) = M.trajectory s j := by
    rw [← Nat.cast_add,← iterate_point,← iterate_point,iterate_add_apply,hp.isFixedPt.eq]
  change embed (M.cross.code s ((j:ℤ)+n)) = embed (M.cross.code s j) at h
  rw [← M.symbol_recovery,← M.symbol_recovery,h]

/-- Every positive least period occurs on the compact invariant set. -/
theorem every_period (n : ℕ) (hn : 0 < n) :
    ∃ x ∈ M.horseshoe, minimalPeriod M.step x = n := by
  let s : ℤ → Bool := fun i => decide (i % (n:ℤ) = 0)
  have h : wordShift n s = s := by
    funext i
    simp only [wordShift_apply,s,Int.add_emod_right]
  have hp := M.periodic_point_of_word s h
  refine ⟨M.point s,⟨s,rfl⟩,le_antisymm (hp.minimalPeriod_le hn) ?_⟩
  let m := minimalPeriod M.step (M.point s)
  have hm : 0 < m := hp.minimalPeriod_pos hn
  by_contra! hmn
  have he := (M.periodic_symbol (isPeriodicPt_minimalPeriod M.step (M.point s)) 0).mpr
  have h0 : s (0:ℕ) = true := by simp [s]
  have hv : s (m:ℤ) = true := by simpa only [Nat.cast_zero,zero_add,m] using he h0
  have hmod : (m:ℤ) % (n:ℤ) = m := Int.emod_eq_of_lt (by omega) (by omega)
  simp [s,hmod,hm.ne'] at hv

theorem long_period (s : ℤ → Bool) (n : ℕ) :
    n < minimalPeriod M.step (M.point (periodicApprox s n)) := by
  let w := periodicApprox s n
  let m := minimalPeriod M.step (M.point w)
  have hp : IsPeriodicPt M.step (3*n+2) (M.point w) :=
    M.periodic_point_of_word w (periodicApprox_period s n)
  have hm : 0 < m := hp.minimalPeriod_pos (by omega)
  change n < m
  by_contra! hmn
  have h₁ : w ((n+1 : ℕ) : ℤ) = true := by
    unfold w
    rw [periodicApprox_block s n (by omega) (by omega),if_neg (by omega)]
    simp
  have h₂ : w (((n+1 : ℕ) : ℤ)+m) = true :=
    (M.periodic_symbol (isPeriodicPt_minimalPeriod M.step (M.point w)) (n+1)).mpr h₁
  unfold w at h₂
  rw [periodicApprox_block s n (by omega) (by omega),if_neg (by omega),decide_eq_true_eq] at h₂
  omega

/-- Periodic points of arbitrarily large least period are dense in this
specific model. No assertion about the stability of these points is made. -/
theorem long_period_dense (N : ℕ) :
    M.horseshoe ⊆ closure {x ∈ M.horseshoe | N < minimalPeriod M.step x} := by
  rintro _ ⟨s,rfl⟩
  have hc : Continuous M.point := M.trajectory_continuous 0
  apply mem_closure_of_tendsto (hc.continuousAt.tendsto.comp (periodicApprox_tendsto s))
  filter_upwards [eventually_ge_atTop N] with n hn
  exact ⟨⟨periodicApprox s n,rfl⟩,hn.trans_lt (M.long_period s n)⟩

/-- Every word with constant tails yields a full ambient orbit joining
the two corresponding fixed points, possibly a fixed orbit if the labels agree. -/
theorem trajectory_limits {s : ℤ → Bool} {a b : Bool} (hs : s ∈ tailWords a b) :
    Tendsto (fun n : ℕ => M.trajectory s (-(n:ℤ))) atTop (𝓝 (M.point (fun _ => a))) ∧
    Tendsto (fun n : ℕ => M.trajectory s n) atTop (𝓝 (M.point (fun _ => b))) := by
  have hc : Continuous M.point := M.trajectory_continuous 0
  constructor
  · simpa only [Function.comp_def,point_shift] using
      (hc.continuousAt.tendsto.comp (past_limit hs))
  · simpa only [Function.comp_def,point_shift] using
      (hc.continuousAt.tendsto.comp (future_limit hs))

theorem constant_fixed (a : Bool) : IsFixedPt M.step (M.point (fun _ => a)) :=
  M.step_point (fun _ => a)

theorem connecting_dense (a b : Bool) :
    M.horseshoe ⊆ closure (M.point '' tailWords a b) := by
  rintro _ ⟨s,rfl⟩
  have hc : Continuous M.point := M.trajectory_continuous 0
  exact mem_closure_of_tendsto (hc.continuousAt.tendsto.comp (truncate_tendsto a b s))
    (Eventually.of_forall fun n => ⟨_,truncate_mem a b s n,rfl⟩)

end ReturnHorseshoe.Model

