import NearCriticalHorseshoe
import Mathlib.Topology.Perfect
import Mathlib.Topology.Homeomorph.Lemmas

/-!
# The limiting survivor set as an actual transversal

The transverse coordinate of a stable graph is determined by an infinite
sequence of perturbed inverse-branch equations. Comparing these equations
to the exact tent branches gives a two-sided proximity estimate, uniform
in the base. At zero error the transversal is exactly the survivor set.
For nonzero errors the proximity estimate alone does not imply thickness.
-/

open Set Function Filter Topology

noncomputable section

namespace CrossHorseshoe.CrossForm
variable {A B S : Type*} [MetricSpace A] [MetricSpace B]
  [CompleteSpace A] [CompleteSpace B] [Nonempty A] [Nonempty B] (C : CrossForm A B S)

/-- The boundary at time zero is the same on both sequences. Agreement
through the next n symbols bounds the error exponentially. -/
theorem forward_cylinder (s t : ℕ → S) (a : A) (n i : ℕ)
    (h : ∀ j < i+n, s j = t j) :
    dist (C.forwardCode s a i) (C.forwardCode t a i) ≤ C.D*(C.k:ℝ)^n := by
  induction n generalizing i with
  | zero => simpa using C.bounded (C.forwardCode s a i) (C.forwardCode t a i)
  | succ n ih =>
    have hi := ih i (fun j hj => h j (by omega))
    have hp := ih (i+1) (fun j hj => h j (by omega))
    rw [show C.D*(C.k:ℝ)^(n+1) = (C.k:ℝ)*(C.D*(C.k:ℝ)^n) by rw [pow_succ]; ring]
    rw [Prod.dist_eq]
    apply max_le
    · cases i with
      | zero =>
        rw [C.forward_initial,C.forward_initial,dist_self]
        exact mul_nonneg C.k.coe_nonneg (mul_nonneg C.D_nonneg (pow_nonneg C.k.coe_nonneg _))
      | succ i =>
        have hm := ih i (fun j hj => h j (by omega))
        rw [(C.forward_equations s a i).1,(C.forward_equations t a i).1,h i (by omega)]
        exact ((C.stableLip (t i)).dist_le_mul _ _).trans
          (mul_le_mul_of_nonneg_left (mixed_dist hm hi) C.k.coe_nonneg)
    · rw [(C.forward_equations s a i).2,(C.forward_equations t a i).2,h i (by omega)]
      exact ((C.unstableLip (t i)).dist_le_mul _ _).trans
        (mul_le_mul_of_nonneg_left (mixed_dist hi hp) C.k.coe_nonneg)

theorem stableLeaf_continuous [TopologicalSpace S] [DiscreteTopology S] (a : A) :
    Continuous (fun s : ℕ → S => C.stableLeaf s a) := by
  apply continuous_iff_continuousAt.mpr
  intro s
  apply Metric.continuousAt_iff'.mpr
  intro ε hε
  have hpow : Tendsto (fun n : ℕ => C.D * (C.k : ℝ)^n) atTop (𝓝 0) := by
    have hk : (C.k : ℝ) < 1 := by exact_mod_cast C.strict
    simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one C.k.coe_nonneg hk).const_mul C.D
  obtain ⟨n,hn⟩ := (hpow.eventually_lt_const hε).exists
  have hblock : ∀ᶠ t in 𝓝 s, ∀ j ∈ Iio n, t j = s j := by
    apply (eventually_all_finite (finite_Iio _)).mpr
    intro j _
    exact (continuousAt_apply j s).tendsto.eventually
      (show ∀ᶠ y in 𝓝 (s j), y = s j from mem_nhds_discrete.mpr rfl)
  filter_upwards [hblock] with t ht
  have hh := C.forward_cylinder t s a n 0 (fun j hj => ht j (by simpa using hj))
  rw [Prod.dist_eq,max_le_iff] at hh
  exact hh.2.trans_lt hn

end CrossHorseshoe.CrossForm

namespace NearCriticalHorseshoe.Model
open TentSurvivor NewhouseGap
variable {N : ℕ} [Fact (1 ≤ N)] {A : Type*} [MetricSpace A] [CompleteSpace A] [Nonempty A]
variable (M : Model N A)

def level (x : A) (s : ℕ → Symbol N) : ℝ := (M.cross.stableLeaf s x).val

def sectionSet (x : A) := range (M.level x)

theorem level_continuous (x : A) : Continuous (M.level x) :=
  continuous_subtype_val.comp (M.cross.stableLeaf_continuous x)

theorem section_compact (x : A) : IsCompact (M.sectionSet x) :=
  isCompact_range (M.level_continuous x)

theorem forward_strip (s : ℕ → Symbol N) (x : A) (i : ℕ) :
    lo N (s i).val-padding N ≤ (M.cross.forwardCode s x i).2.val ∧
    (M.cross.forwardCode s x i).2.val ≤ hi N (s i).val+padding N := by
  rw [(M.cross.forward_equations s x i).2]
  exact M.inverse_strip _ _

theorem forward_branch (s : ℕ → Symbol N) (x : A) (i : ℕ) :
    let p := M.cross.forwardCode s x i
    let q := M.cross.forwardCode s x (i+1)
    p.2.val = branch (s i).val (q.2.val - M.error (s i) p) := by
  let p := M.cross.forwardCode s x i
  let q := M.cross.forwardCode s x (i+1)
  have he : p.2 = M.inverse (s i) (p.1,q.2) := (M.cross.forward_equations s x i).2
  calc
    p.2.val = (M.inverse (s i) (p.1,q.2)).val := congrArg Subtype.val he
    _ = branch (s i).val (q.2.val - M.error (s i) p) := by rw [M.inverse_eq,← he]

theorem forward_image (s : ℕ → Symbol N) (x : A) (i : ℕ) :
    let p := M.cross.forwardCode s x i
    let q := M.cross.forwardCode s x (i+1)
    q.1 = M.stable (s i) p ∧ q.2.val = inv (s i).val p.2.val + M.error (s i) p := by
  let p := M.cross.forwardCode s x i
  let q := M.cross.forwardCode s x (i+1)
  have he : p.2 = M.inverse (s i) (p.1,q.2) := (M.cross.forward_equations s x i).2
  have hx : q.1 = M.stable (s i) (p.1,M.inverse (s i) (p.1,q.2)) :=
    (M.cross.forward_equations s x i).1
  rw [← he] at hx
  refine ⟨hx,?_⟩
  have hy := congrArg (inv (s i).val) (M.forward_branch s x i)
  rw [inv_branch] at hy
  rw [hy,sub_add_cancel]

theorem level_injective (x : A) : Injective (M.level x) := by
  intro s t he
  have hsymbol (i : ℕ) (hi : M.cross.forwardCode s x i = M.cross.forwardCode t x i) :
      s i = t i := by
    by_contra hne
    have h := padded_separation N _ _ hne _ _
      (M.forward_strip s x i) (M.forward_strip t x i)
    rw [hi,sub_self,abs_zero] at h
    linarith [padding_pos N (Fact.out : 1 ≤ N)]
  have heq (i : ℕ) : M.cross.forwardCode s x i = M.cross.forwardCode t x i := by
    induction i with
    | zero =>
      exact Prod.ext ((M.cross.forward_initial s x).trans (M.cross.forward_initial t x).symm)
        (Subtype.ext he)
    | succ i ih =>
      have hs := M.forward_image s x i
      have ht := M.forward_image t x i
      dsimp only at hs ht
      rw [ih,hsymbol i ih] at hs
      exact Prod.ext (hs.1.trans ht.1.symm) (Subtype.ext (hs.2.trans ht.2.symm))
  exact funext fun i => hsymbol i (heq i)

/-- A topological identification of each actual transversal, even under
the allowed coupling between the base and vertical coordinates. -/
def sectionHomeo (x : A) : (ℕ → Symbol N) ≃ₜ M.sectionSet x :=
  Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofInjective (M.level x) (M.level_injective x))
    ((M.level_continuous x).subtype_mk (fun s => mem_range_self s))


/-- The coding proves total disconnectedness for the actual section. -/
theorem section_disconnected (x : A) : IsTotallyDisconnected (M.sectionSet x) :=
  totallyDisconnectedSpace_subtype_iff.mp (M.sectionHomeo x).totallyDisconnectedSpace

theorem section_nowhere_dense (x : A) : IsNowhereDense (M.sectionSet x) := by
  unfold IsNowhereDense
  rw [(M.section_compact x).isClosed.closure_eq]
  apply Set.eq_empty_of_forall_notMem
  intro y hy
  obtain ⟨u,v,hy',hsub⟩ :=
    mem_nhds_iff_exists_Ioo_subset.mp (mem_interior_iff_mem_nhds.mp hy)
  obtain ⟨z,hyz,hzv⟩ := exists_between hy'.2
  have h := M.section_disconnected x _ hsub isPreconnected_Ioo
  exact hyz.ne (h hy' ⟨hy'.1.trans hyz,hzv⟩)

theorem section_perfect (x : A) : Perfect (M.sectionSet x) := by
  refine ⟨(M.section_compact x).isClosed,preperfect_iff_nhds.mpr ?_⟩
  rintro _ ⟨s,rfl⟩ U hU
  have hN : 1 ≤ N := Fact.out
  let zero : Symbol N := ⟨0,by omega⟩
  let one : Symbol N := ⟨1,by omega⟩
  have hne : one ≠ zero := by
    intro he
    have hh : (1:ℕ) = 0 := congrArg Fin.val he
    omega
  let t (n i : ℕ) := if i = n then (if s n = zero then one else zero) else s i
  have ht : Tendsto t atTop (𝓝 s) := by
    apply tendsto_pi_nhds.mpr
    intro i
    apply tendsto_nhds_of_eventually_eq
    filter_upwards [eventually_gt_atTop i] with n hn
    exact if_neg hn.ne
  have hc := ((M.level_continuous x).continuousAt.tendsto.comp ht).eventually_mem hU
  obtain ⟨n,hn⟩ := hc.exists
  refine ⟨M.level x (t n),⟨hn,⟨_,rfl⟩⟩,?_⟩
  intro h
  have he := congrFun (M.level_injective x h) n
  by_cases h₀ : s n = zero
  · simp [t,h₀,hne] at he
  · simp [t,h₀,Ne.symm h₀] at he

/-- A bounded sequence satisfying this backward recurrence is controlled
by the error budget, independently of the symbolic word. -/
private theorem backward_control (d : ℕ → ℝ) (ε : ℝ)
    (hb : BddAbove (range d)) (h : ∀ i, d i ≤ (d (i+1) + ε)/2) : d 0 ≤ ε := by
  let u := sSup (range d)
  have hu (i : ℕ) : d i ≤ u := le_csSup hb ⟨i,rfl⟩
  have hsup : u ≤ (u+ε)/2 := by
    apply csSup_le (Set.range_nonempty d)
    rintro _ ⟨i,rfl⟩
    linarith only [h i,hu (i+1)]
  linarith only [hsup,hu 0]

/-- The comparison orbit in K can be chosen either by the exact symbolic
itinerary or by taking a nearest survivor at each step. -/
private theorem compare_survivors (x : A) (s : ℕ → Symbol N) (ε : ℝ)
    (he : ∀ j p, |M.error j p| ≤ ε) (u : ℕ → ℝ) (hu : ∀ i, u i ∈ K N)
    (hnear : ∀ i, |(M.cross.forwardCode s x i).2.val - u i| ≤
      |(M.cross.forwardCode s x i).2.val - branch (s i).val (u (i+1))|) :
    |M.level x s - u 0| ≤ ε := by
  let z := M.cross.forwardCode s x
  let d : ℕ → ℝ := fun i => |(z i).2.val - u i|
  have hb : BddAbove (range d) := by
    refine ⟨b N - a N + padding N,?_⟩
    rintro _ ⟨i,rfl⟩
    have h := ((K_step N).mp (hu i)).1
    have hz := (z i).2.property
    exact abs_le.mpr ⟨by linarith [h.2,hz.1],by linarith [h.1,hz.2]⟩
  apply backward_control d ε hb
  intro i
  have h := affine_lip (s i).val ((z (i+1)).2.val-M.error (s i) (z i)) (u (i+1))
  have hbr : (z i).2.val = branch (s i).val ((z (i+1)).2.val-M.error (s i) (z i)) :=
    M.forward_branch s x i
  rw [← hbr,sub_right_comm (z (i+1)).2.val] at h
  have htri := abs_sub ((z (i+1)).2.val-u (i+1)) (M.error (s i) (z i))
  change |(z i).2.val-u i| ≤ (|(z (i+1)).2.val-u (i+1)| + ε)/2
  have hm : |(z i).2.val-u i| ≤ |(z i).2.val - branch (s i).val (u (i+1))| := hnear i
  linarith only [hm,h,htri,he (s i) (z i)]

theorem section_to_survivor (x : A) (s : ℕ → Symbol N) (ε : ℝ)
    (he : ∀ j p, |M.error j p| ≤ ε) :
    ∃ y ∈ K N, |M.level x s - y| ≤ ε := by
  have hN : 1 ≤ N := Fact.out
  let z := M.cross.forwardCode s x
  have hex (i : ℕ) : ∃ y ∈ K N, IsMinOn (fun t => |(z i).2.val-t|) (K N) y :=
    (K_compact N).exists_isMinOn ⟨a N,a_mem N hN⟩
      (continuous_const.sub continuous_id).abs.continuousOn
  let u (i : ℕ) := (hex i).choose
  have hu (i : ℕ) : u i ∈ K N := (hex i).choose_spec.1
  refine ⟨u 0,hu 0,M.compare_survivors x s ε he u hu ?_⟩
  intro i
  exact isMinOn_iff.mp (hex i).choose_spec.2 _ (branch_mem N hN (show (s i).val ≤ N from
    Nat.le_of_lt_succ (s i).isLt) (hu (i+1)))

theorem survivor_to_section (x : A) (ε : ℝ) (he : ∀ j p, |M.error j p| ≤ ε)
    {y : ℝ} (hy : y ∈ K N) :
    ∃ s : ℕ → Symbol N, |M.level x s - y| ≤ ε := by
  have hex : ∀ v : K N, ∃ e : Symbol N × K N, v.val = branch e.1.val e.2.val := by
    intro v
    obtain ⟨j,hj,w,hw,heq⟩ := branch_cover N (Fact.out : 1 ≤ N) v.property
    exact ⟨(⟨j,by omega⟩,⟨w,hw⟩),heq⟩
  let pick (v : K N) := (hex v).choose
  let nextPoint (v : K N) := (pick v).2
  let v (i : ℕ) := nextPoint^[i] ⟨y,hy⟩
  let s (i : ℕ) := (pick (v i)).1
  let u (i : ℕ) := (v i).val
  have hu (i : ℕ) : u i ∈ K N := (v i).property
  have hstep (i : ℕ) : u i = branch (s i).val (u (i+1)) := by
    have hv : v (i+1) = nextPoint (v i) := iterate_succ_apply' _ _ _
    change (v i).val = branch (s i).val (v (i+1)).val
    rw [hv]
    exact (hex (v i)).choose_spec
  refine ⟨s,M.compare_survivors x s ε he u hu ?_⟩
  intro i
  rw [hstep i]

theorem exact_section (x : A) (he : ∀ j p, M.error j p = 0) :
    M.sectionSet x = K N := by
  have hz : ∀ j p, |M.error j p| ≤ 0 := by simp [he]
  ext y
  constructor
  · rintro ⟨s,rfl⟩
    obtain ⟨v,hv,heq⟩ := M.section_to_survivor x s 0 hz
    rw [sub_eq_zero.mp (abs_nonpos_iff.mp heq)]
    exact hv
  · intro hy
    obtain ⟨s,hs⟩ := M.survivor_to_section x 0 hz hy
    exact ⟨s,sub_eq_zero.mp (abs_nonpos_iff.mp hs)⟩

/-- At zero angular error this identifies the actual stable-graph levels
with a frame and determines its largest admissible thickness. The base
can still evolve under all the allowed stable-coordinate maps. -/
theorem exact_section_thickness (x : A) (he : ∀ j p, M.error j p = 0) :
    ∃ F : Frame, F.carrier = M.sectionSet x ∧ ∀ T, Thick F T ↔ T ≤ tau N := by
  refine ⟨frame N Fact.out,?_,exact_tent_thickness N Fact.out⟩
  exact (M.exact_section x he).symm

end NearCriticalHorseshoe.Model

