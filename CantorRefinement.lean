import Mathlib.Topology.Perfect
import Mathlib.Topology.GDelta.Basic
import NewhouseGap

/-! A binary interval construction of thick compact sets. The gap widths
are assumed strictly ordered by generation. This is a sufficient condition,
not a general bounded-distortion theorem for arbitrary dynamical Cantor sets. -/
namespace CantorRefinement
open Set NewhouseGap
abbrev Segment := ℝ × ℝ

def box (p : Segment) : Set ℝ := Icc p.1 p.2

structure Presentation where
  root : Segment
  level : ℕ → Finset Segment
  left : ℕ → Segment → Segment
  right : ℕ → Segment → Segment
  zero : level 0 = {root}
  nondegenerate : ∀ n p, p ∈ level n → p.1 < p.2
  separated : ∀ n p q, p ∈ level n → q ∈ level n → p ≠ q →
    p.2 < q.1 ∨ q.2 < p.1
  left_mem : ∀ n p, p ∈ level n → left n p ∈ level (n+1)
  right_mem : ∀ n p, p ∈ level n → right n p ∈ level (n+1)
  children : ∀ n q, q ∈ level (n+1) → ∃ p ∈ level n,
    q = left n p ∨ q = right n p
  left_end : ∀ n p, p ∈ level n → (left n p).1 = p.1
  right_end : ∀ n p, p ∈ level n → (right n p).2 = p.2
  middle : ∀ n p, p ∈ level n → (left n p).2 < (right n p).1

namespace Presentation

variable (P : Presentation)

def stage (n : ℕ) : Set ℝ := ⋃ p ∈ (↑(P.level n) : Set Segment), box p

def limitSet : Set ℝ := ⋂ n, P.stage n

theorem mem_stage (n : ℕ) (x : ℝ) : x ∈ P.stage n ↔
    ∃ p ∈ P.level n, x ∈ box p := by
  simp [stage]

theorem stage_zero : P.stage 0 = box P.root := by
  ext x
  simp [P.mem_stage, P.zero]

theorem children_bounds (n : ℕ) (p : Segment) (hp : p ∈ P.level n) :
    box (P.left n p) ⊆ box p ∧ box (P.right n p) ⊆ box p := by
  have hl := P.nondegenerate (n+1) _ (P.left_mem n p hp)
  have hr := P.nondegenerate (n+1) _ (P.right_mem n p hp)
  have he₁ := P.left_end n p hp
  have he₂ := P.right_end n p hp
  have hm := P.middle n p hp
  constructor <;> intro x hx <;> exact ⟨by linarith [hx.1], by linarith [hx.2]⟩

theorem stage_step (n : ℕ) : P.stage (n+1) ⊆ P.stage n := by
  intro x hx
  obtain ⟨q,hq,hxq⟩ := (P.mem_stage _ _).mp hx
  obtain ⟨p,hp,hc⟩ := P.children n q hq
  rcases hc with rfl | rfl
  · exact (P.mem_stage _ _).mpr ⟨p,hp,(P.children_bounds n p hp).1 hxq⟩
  · exact (P.mem_stage _ _).mpr ⟨p,hp,(P.children_bounds n p hp).2 hxq⟩

theorem stage_nested {n m : ℕ} (h : n ≤ m) : P.stage m ⊆ P.stage n := by
  induction m, h using Nat.le_induction with
  | base => exact Subset.rfl
  | succ m hm ih => exact (P.stage_step m).trans ih

theorem stage_compact (n : ℕ) : IsCompact (P.stage n) := by
  apply (P.level n).finite_toSet.isCompact_biUnion
  intro p hp
  exact isCompact_Icc

theorem limit_compact : IsCompact P.limitSet := by
  have hc : IsClosed P.limitSet := isClosed_iInter (fun n => (P.stage_compact n).isClosed)
  have hs : P.limitSet ⊆ P.stage 0 := fun x hx => mem_iInter.mp hx 0
  exact (P.stage_compact 0).of_isClosed_subset hc hs

/-- Each endpoint survives every subsequent subdivision. -/
theorem endpoints_later (n m : ℕ) (h : n ≤ m) (p : Segment) (hp : p ∈ P.level n) :
    (∃ q ∈ P.level m, q.1 = p.1) ∧ (∃ q ∈ P.level m, q.2 = p.2) := by
  induction m, h using Nat.le_induction with
  | base => exact ⟨⟨p,hp,rfl⟩,⟨p,hp,rfl⟩⟩
  | succ m hm ih =>
    obtain ⟨⟨q,hq,he⟩,⟨r,hr,hf⟩⟩ := ih
    exact ⟨⟨P.left m q,P.left_mem m q hq,(P.left_end m q hq).trans he⟩,
      ⟨P.right m r,P.right_mem m r hr,(P.right_end m r hr).trans hf⟩⟩

theorem endpoints_limit (n : ℕ) (p : Segment) (hp : p ∈ P.level n) :
    p.1 ∈ P.limitSet ∧ p.2 ∈ P.limitSet := by
  have hd := P.nondegenerate n p hp
  have ha : p.1 ∈ P.stage n := (P.mem_stage _ _).mpr ⟨p,hp,le_rfl,hd.le⟩
  have hb : p.2 ∈ P.stage n := (P.mem_stage _ _).mpr ⟨p,hp,hd.le,le_rfl⟩
  constructor <;> apply mem_iInter.mpr <;> intro m
  · by_cases h : m ≤ n
    · exact P.stage_nested h ha
    · obtain ⟨q,hq,he⟩ := (P.endpoints_later n m (by omega) p hp).1
      rw [← he]
      exact (P.mem_stage _ _).mpr ⟨q,hq,le_rfl,(P.nondegenerate m q hq).le⟩
  · by_cases h : m ≤ n
    · exact P.stage_nested h hb
    · obtain ⟨q,hq,he⟩ := (P.endpoints_later n m (by omega) p hp).2
      rw [← he]
      exact (P.mem_stage _ _).mpr ⟨q,hq,(P.nondegenerate m q hq).le,le_rfl⟩

noncomputable def frame : Frame where
  carrier := P.limitSet
  compact := P.limit_compact
  lo := P.root.1
  hi := P.root.2
  lo_mem := (P.endpoints_limit 0 P.root (by simp [P.zero])).1
  hi_mem := (P.endpoints_limit 0 P.root (by simp [P.zero])).2
  bounded := by
    intro x hx
    have h := mem_iInter.mp hx 0
    rwa [P.stage_zero] at h

/-- The interval removed from a parent is absent at the next level. -/
theorem removed (n : ℕ) (p : Segment) (hp : p ∈ P.level n) (x : ℝ)
    (hx : (P.left n p).2 < x ∧ x < (P.right n p).1) :
    x ∉ P.stage (n+1) := by
  intro h
  obtain ⟨q,hq,hxq⟩ := (P.mem_stage _ _).mp h
  obtain ⟨r,hr,hc⟩ := P.children n q hq
  have hl := P.nondegenerate (n+1) _ (P.left_mem n p hp)
  have hh := P.nondegenerate (n+1) _ (P.right_mem n p hp)
  have he₁ := P.left_end n p hp
  have he₂ := P.right_end n p hp
  by_cases eq : p = r
  · subst r
    rcases hc with rfl | rfl
    · exact (not_le_of_gt hx.1) hxq.2
    · exact (not_le_of_gt hx.2) hxq.1
  · have hin : x ∈ box r := by
      rcases hc with rfl | rfl
      · exact (P.children_bounds n r hr).1 hxq
      · exact (P.children_bounds n r hr).2 hxq
    rcases P.separated n p r hp hr eq with ho | ho
    · linarith [hin.1,hx.2]
    · linarith [hin.2,hx.1]

noncomputable def splitGap (n : ℕ) (p : Segment) (hp : p ∈ P.level n) : Gap P.frame where
  left := (P.left n p).2
  right := (P.right n p).1
  lt := P.middle n p hp
  left_mem := (P.endpoints_limit (n+1) _ (P.left_mem n p hp)).2
  right_mem := (P.endpoints_limit (n+1) _ (P.right_mem n p hp)).1
  empty := by
    intro x hx h
    exact P.removed n p hp x h (mem_iInter.mp hx (n+1))

/-- Every bounded complementary gap is removed at a finite stage. -/
theorem gap_generation (g : Gap P.frame) :
    ∃ n p, ∃ hp : p ∈ P.level n, g = P.splitGap n p hp := by
  classical
  let x := (g.left+g.right)/2
  have hx₁ : g.left < x := by dsimp [x]; linarith [g.lt]
  have hx₂ : x < g.right := by dsimp [x]; linarith [g.lt]
  have hnot : x ∉ P.limitSet := fun hx => g.empty x hx ⟨hx₁,hx₂⟩
  have hfail : ∃ n, x ∉ P.stage n := by
    by_contra! h
    exact hnot (mem_iInter.mpr h)
  have hstart : x ∈ P.stage 0 := by
    rw [P.stage_zero]
    have hl := P.frame.bounded g.left_mem
    have hr := P.frame.bounded g.right_mem
    exact ⟨by change P.root.1 ≤ x; have hll : P.root.1 ≤ g.left := hl.1; linarith,
      by change x ≤ P.root.2; exact hx₂.le.trans hr.2⟩
  let m := Nat.find hfail
  have hm : x ∉ P.stage m := Nat.find_spec hfail
  have hmpos : m ≠ 0 := fun h => hm (h.symm ▸ hstart)
  obtain ⟨n,hn⟩ : ∃ n, m = n+1 := ⟨m-1, by omega⟩
  have hprev : x ∈ P.stage n := by
    by_contra hx
    have hh := Nat.find_min' hfail hx
    change m ≤ n at hh
    omega
  obtain ⟨p,hp,hxp⟩ := (P.mem_stage _ _).mp hprev
  have hL : x ∉ box (P.left n p) := fun h => hm (hn.symm ▸
    (P.mem_stage _ _).mpr ⟨P.left n p,P.left_mem n p hp,h⟩)
  have hR : x ∉ box (P.right n p) := fun h => hm (hn.symm ▸
    (P.mem_stage _ _).mpr ⟨P.right n p,P.right_mem n p hp,h⟩)
  have ha : (P.left n p).2 < x := by
    by_contra! h
    apply hL
    exact ⟨by rw [P.left_end n p hp]; exact hxp.1,h⟩
  have hb : x < (P.right n p).1 := by
    by_contra! h
    apply hR
    exact ⟨h,by rw [P.right_end n p hp]; exact hxp.2⟩
  refine ⟨n,p,hp,?_⟩
  by_contra hne
  rcases gap_order g (P.splitGap n p hp) hne with ho | ho
  · change g.right ≤ (P.left n p).2 at ho
    linarith
  · change (P.right n p).1 ≤ g.left at ho
    linarith

/-- Thickness from a binary subdivision with sufficiently large children
and strictly decreasing gap sizes by generation. No thickness or bridge
witness is required as an input. -/
theorem thick_of_subdivision (τ : ℝ)
    (hsize : ∀ n p (hp : p ∈ P.level n),
      τ*(P.splitGap n p hp).width ≤ (P.left n p).2-(P.left n p).1 ∧
      τ*(P.splitGap n p hp).width ≤ (P.right n p).2-(P.right n p).1)
    (hdec : ∀ n m p q (hp : p ∈ P.level n) (hq : q ∈ P.level m), n < m →
      (P.splitGap m q hq).width < (P.splitGap n p hp).width) :
    Thick P.frame τ := by
  apply thick_of_bridges
  intro g
  obtain ⟨n,p,hp,rfl⟩ := P.gap_generation g
  let l := P.left n p
  let r := P.right n p
  have hl := P.frame.bounded (P.endpoints_limit (n+1) l (P.left_mem n p hp)).1
  have hr := P.frame.bounded (P.endpoints_limit (n+1) r (P.right_mem n p hp)).2
  refine ⟨l.1,r.2,hl.1,hr.2, (hsize n p hp).1,(hsize n p hp).2,?_,?_⟩
  · intro h hlarge ho
    obtain ⟨m,q,hq,rfl⟩ := P.gap_generation h
    have hmn : m ≤ n := by
      by_contra! hc
      exact (not_lt_of_ge hlarge) (hdec n m p q hp hq hc)
    by_contra! hx
    let x := ((max (P.splitGap m q hq).left l.1)+(P.splitGap m q hq).right)/2
    have hmax : max (P.splitGap m q hq).left l.1 < (P.splitGap m q hq).right :=
      max_lt_iff.mpr ⟨(P.splitGap m q hq).lt,hx⟩
    have hxa : max (P.splitGap m q hq).left l.1 < x := by dsimp [x]; linarith
    have hxb : x < (P.splitGap m q hq).right := by dsimp [x]; linarith
    have hin : x ∈ box l := ⟨(le_max_right _ _).trans hxa.le, hxb.le.trans ho⟩
    have hst : x ∈ P.stage (n+1) := (P.mem_stage _ _).mpr ⟨l,P.left_mem n p hp,hin⟩
    exact P.removed m q hq x ⟨(le_max_left _ _).trans_lt hxa,hxb⟩
      (P.stage_nested (by omega) hst)
  · intro h hlarge ho
    obtain ⟨m,q,hq,rfl⟩ := P.gap_generation h
    have hmn : m ≤ n := by
      by_contra! hc
      exact (not_lt_of_ge hlarge) (hdec n m p q hp hq hc)
    by_contra! hx
    let x := ((P.splitGap m q hq).left+min (P.splitGap m q hq).right r.2)/2
    have hmin : (P.splitGap m q hq).left < min (P.splitGap m q hq).right r.2 :=
      lt_min_iff.mpr ⟨(P.splitGap m q hq).lt,hx⟩
    have hxa : (P.splitGap m q hq).left < x := by dsimp [x]; linarith
    have hxb : x < min (P.splitGap m q hq).right r.2 := by dsimp [x]; linarith
    have hin : x ∈ box r := ⟨ho.trans hxa.le,hxb.le.trans (min_le_right _ _)⟩
    have hst : x ∈ P.stage (n+1) := (P.mem_stage _ _).mpr ⟨r,P.right_mem n p hp,hin⟩
    exact P.removed m q hq x ⟨hxa,hxb.trans_le (min_le_left _ _)⟩
      (P.stage_nested (by omega) hst)

open Topology

/-- The diameters of all retained intervals become uniformly small. -/
def VanishingMesh : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ n : ℕ, ∀ p ∈ P.level n, p.2 - p.1 < ε

theorem small_box (h : P.VanishingMesh) {x : ℝ} (hx : x ∈ P.limitSet)
    {U : Set ℝ} (hU : U ∈ 𝓝 x) : ∃ n, ∃ p ∈ P.level n, box p ⊆ U := by
  obtain ⟨a,b,hx',hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp hU
  obtain ⟨n,hn⟩ := h (min (x-a) (b-x))
    (lt_min (sub_pos.mpr hx'.1) (sub_pos.mpr hx'.2))
  obtain ⟨p,hp,hxp⟩ := (P.mem_stage n x).mp (mem_iInter.mp hx n)
  obtain ⟨ha,hb⟩ := lt_min_iff.mp (hn p hp)
  refine ⟨n,p,hp,?_⟩
  intro y hy
  exact hsub ⟨by linarith only [ha,hxp.2,hy.1],by linarith only [hb,hxp.1,hy.2]⟩

theorem perfect_of_mesh (h : P.VanishingMesh) : Perfect P.limitSet := by
  refine ⟨P.limit_compact.isClosed,preperfect_iff_nhds.mpr ?_⟩
  intro x hx U hU
  obtain ⟨n,p,hp,hsub⟩ := P.small_box h hx hU
  have hd := P.nondegenerate n p hp
  obtain ⟨ha,hb⟩ := P.endpoints_limit n p hp
  by_cases he : p.1 = x
  · exact ⟨p.2,⟨hsub ⟨hd.le,le_rfl⟩,hb⟩,by rw [← he]; exact hd.ne'⟩
  · exact ⟨p.1,⟨hsub ⟨le_rfl,hd.le⟩,ha⟩,he⟩

theorem nowhere_dense_of_mesh (h : P.VanishingMesh) : IsNowhereDense P.limitSet := by
  unfold IsNowhereDense
  rw [P.limit_compact.isClosed.closure_eq]
  apply Set.eq_empty_of_forall_notMem
  intro x hx
  obtain ⟨n,p,hp,hsub⟩ := P.small_box h (interior_subset hx) (mem_interior_iff_mem_nhds.mp hx)
  obtain ⟨y,ha,hb⟩ := exists_between (P.middle n p hp)
  have hl := P.nondegenerate (n+1) _ (P.left_mem n p hp)
  have hr := P.nondegenerate (n+1) _ (P.right_mem n p hp)
  have hy : y ∈ box p :=
    ⟨by linarith only [P.left_end n p hp,hl,ha], by linarith only [P.right_end n p hp,hr,hb]⟩
  exact P.removed n p hp y ⟨ha,hb⟩ (mem_iInter.mp (hsub hy) (n+1))

end Presentation

export Presentation (VanishingMesh small_box perfect_of_mesh nowhere_dense_of_mesh
  stage limitSet mem_stage stage_zero children_bounds
  stage_step stage_nested stage_compact limit_compact endpoints_later
  endpoints_limit frame removed splitGap gap_generation
  thick_of_subdivision)

end CantorRefinement

