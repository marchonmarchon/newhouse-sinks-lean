import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.Compact
import Mathlib.Data.Real.Archimedean
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp

/-! A finite-descent proof of the Newhouse gap lemma, including the borderline product one.
The quantitative thickness lower bound is expressed using distances between
bounded complementary gaps and the endpoints of the convex hull. No
Cantor-set intersection or persistent tangency is assumed. -/

noncomputable section
namespace NewhouseGap
open Set

structure Frame where
  carrier : Set ℝ
  compact : IsCompact carrier
  lo : ℝ
  hi : ℝ
  lo_mem : lo ∈ carrier
  hi_mem : hi ∈ carrier
  bounded : carrier ⊆ Icc lo hi

structure Gap (K : Frame) where
  left : ℝ
  right : ℝ
  lt : left < right
  left_mem : left ∈ K.carrier
  right_mem : right ∈ K.carrier
  empty : ∀ x ∈ K.carrier, ¬ (left < x ∧ x < right)

def Gap.width {K : Frame} (g : Gap K) : ℝ := g.right - g.left

theorem Gap.width_pos {K : Frame} (g : Gap K) : 0 < g.width := by
  unfold Gap.width
  linarith [g.lt]

theorem gap_ext {K : Frame} {g h : Gap K}
    (hl : g.left = h.left) (hr : g.right = h.right) : g = h := by
  cases g
  cases h
  simp_all

/-- Distinct gaps cannot have overlapping interiors. -/
theorem gap_order {K : Frame} (g h : Gap K) (hne : g ≠ h) :
    g.right ≤ h.left ∨ h.right ≤ g.left := by
  by_cases h₁ : g.left < h.left
  · left
    by_contra! hc
    exact g.empty h.left h.left_mem ⟨h₁, hc⟩
  by_cases h₂ : h.left < g.left
  · right
    by_contra! hc
    exact h.empty g.left g.left_mem ⟨h₂, hc⟩
  have he : g.left = h.left := by linarith
  exfalso
  apply hne
  apply gap_ext he
  by_contra hn
  rcases lt_or_gt_of_ne hn with hh | hh
  · exact h.empty g.right g.right_mem ⟨by linarith [g.lt], hh⟩
  · exact g.empty h.right h.right_mem ⟨by linarith [h.lt], hh⟩

/-- The complementary gap containing a point strictly inside the hull. -/
theorem gap_at (K : Frame) (x : ℝ) (hl : K.lo < x) (hr : x < K.hi)
    (hx : x ∉ K.carrier) : ∃ g : Gap K, g.left < x ∧ x < g.right := by
  have hL : (K.carrier ∩ Iic x).Nonempty := ⟨K.lo, K.lo_mem, hl.le⟩
  have hR : (K.carrier ∩ Ici x).Nonempty := ⟨K.hi, K.hi_mem, hr.le⟩
  obtain ⟨a, ha, hmax⟩ := (K.compact.inter_right isClosed_Iic).exists_isMaxOn hL
    (continuous_id.continuousOn : ContinuousOn (fun t : ℝ => t) _)
  obtain ⟨b, hb, hmin⟩ := (K.compact.inter_right isClosed_Ici).exists_isMinOn hR
    (continuous_id.continuousOn : ContinuousOn (fun t : ℝ => t) _)
  have hax : a < x := lt_of_le_of_ne ha.2 (fun e => hx (e ▸ ha.1))
  have hxb : x < b := lt_of_le_of_ne hb.2 (fun e => hx (e.symm ▸ hb.1))
  refine ⟨⟨a, b, hax.trans hxb, ha.1, hb.1, ?_⟩, hax, hxb⟩
  intro t ht ht'
  by_cases htx : t ≤ x
  · have h : t ≤ a := isMaxOn_iff.mp hmax t ⟨ht, htx⟩
    linarith [ht'.1]
  · have h : b ≤ t := isMinOn_iff.mp hmin t ⟨ht, le_of_not_ge htx⟩
    linarith [ht'.2]

/-- Equivalent gap-distance formulation of a lower bound for classical
bridge thickness: the hull boundary and each gap at least as large as g
must be at distance ≥ τ * width(g) on either side. -/
def Thick (K : Frame) (τ : ℝ) : Prop :=
  (∀ g : Gap K, τ * g.width ≤ g.left - K.lo ∧
                τ * g.width ≤ K.hi - g.right) ∧
  (∀ g h : Gap K, g.width ≤ h.width →
    (g.right ≤ h.left → τ * g.width ≤ h.left - g.right) ∧
    (h.right ≤ g.left → τ * g.width ≤ g.left - h.right))

theorem Thick.mono {K : Frame} {s t : ℝ} (h : Thick K t) (hst : s ≤ t) : Thick K s := by
  have le (g : Gap K) := mul_le_mul_of_nonneg_right hst g.width_pos.le
  constructor
  · intro g
    exact ⟨(le g).trans (h.1 g).1,(le g).trans (h.1 g).2⟩
  · intro g j hw
    exact ⟨fun ho => (le g).trans ((h.2 g j hw).1 ho),
      fun ho => (le g).trans ((h.2 g j hw).2 ho)⟩

def Cross {A B : Frame} (g : Gap A) (h : Gap B) : Prop :=
  g.left < h.left ∧ h.left < g.right ∧ g.right < h.right

def LinkedGaps {A B : Frame} (g : Gap A) (h : Gap B) : Prop :=
  Cross g h ∨ Cross h g

def Apart (A B : Frame) : Prop := ∀ x ∈ A.carrier, x ∉ B.carrier

def NoGapContainment (A B : Frame) : Prop :=
  ∀ g : Gap B, ¬ A.carrier ⊆ Ioo g.left g.right

theorem apart_symm {A B : Frame} (h : Apart A B) : Apart B A := by
  intro x hx hx'
  exact h x hx' hx

/-- If the right hull endpoint of A is interior to B's hull, linkage
produces the first crossed pair. -/
theorem initial_cross (A B : Frame) (hd : Apart A B)
    (hn : NoGapContainment A B) (hlo : B.lo < A.hi) (hhi : A.hi < B.hi) :
    ∃ g : Gap A, ∃ h : Gap B, Cross g h := by
  obtain ⟨h, hh₁, hh₂⟩ := gap_at B A.hi hlo hhi (hd _ A.hi_mem)
  have hal : A.lo < h.left := by
    by_contra! hc
    have hne : A.lo ≠ h.left := fun e => hd _ A.lo_mem (e.symm ▸ h.left_mem)
    have hlt : h.left < A.lo := lt_of_le_of_ne hc (Ne.symm hne)
    apply hn h
    intro x hx
    have hb := A.bounded hx
    exact ⟨by linarith [hb.1], by linarith [hb.2]⟩
  obtain ⟨g, hg₁, hg₂⟩ := gap_at A h.left hal hh₁
    (apart_symm hd _ h.left_mem)
  exact ⟨g, h, hg₁, hg₂, by linarith [(A.bounded g.right_mem).2]⟩

/-- The key bridge step, for the orientation g.left < h.left < g.right < h.right. -/
theorem crossed_descent_ge {A B : Frame} {s t : ℝ}
    (hs : 0 < s) (ht : 0 < t) (hst : 1 ≤ s * t)
    (hA : Thick A s) (hB : Thick B t) (hd : Apart A B)
    (g : Gap A) (h : Gap B) (hc : Cross g h) :
    (∃ g' : Gap A, Cross h g' ∧ g'.width < g.width) ∨
    (∃ h' : Gap B, Cross h' g ∧ h'.width < h.width) := by
  rcases hc with ⟨hc₁, hc₂, hc₃⟩
  -- Strict crossing (hc₂) forces descent even in the equality case.
  have hbig : h.width ≤ s * g.width ∨ g.width ≤ t * h.width := by
    by_cases hle : h.width ≤ s * g.width
    · exact Or.inl hle
    right
    calc
      g.width = 1 * g.width := (one_mul _).symm
      _ ≤ s * t * g.width := mul_le_mul_of_nonneg_right hst g.width_pos.le
      _ = t * (s * g.width) := by ring
      _ ≤ t * h.width := mul_le_mul_of_nonneg_left (le_of_not_ge hle) ht.le
  rcases hbig with hbig | hbig
  · left
    have hinside : h.right < A.hi := by
      have hm := (hA.1 g).2
      have hspan : h.right - h.left ≤ A.hi - g.right :=
        le_trans hbig hm
      linarith only [hspan, hc₂]
    have hleft : A.lo < h.right := by linarith [(A.bounded g.right_mem).1]
    obtain ⟨g', hp, hq⟩ := gap_at A h.right hleft hinside
      (apart_symm hd _ h.right_mem)
    have hne : g ≠ g' := by
      intro e
      subst g'
      linarith
    have hgorder : g.right ≤ g'.left := by
      rcases gap_order g g' hne with h₁ | h₂
      · exact h₁
      · exfalso; linarith
    refine ⟨g', ⟨by linarith, hp, hq⟩, ?_⟩
    by_contra! hlarge
    have hb := ((hA.2 g g' hlarge).1 hgorder)
    have hspan : h.right - h.left ≤ g'.left - g.right :=
      le_trans hbig hb
    linarith only [hspan, hc₂, hp]
  · right
    have hinside : B.lo < g.left := by
      have hm := (hB.1 h).1
      have hspan : g.right - g.left ≤ h.left - B.lo :=
        le_trans hbig hm
      linarith only [hspan, hc₂]
    have hright : g.left < B.hi := by linarith [(B.bounded h.left_mem).2]
    obtain ⟨h', hp, hq⟩ := gap_at B g.left hinside hright (hd _ g.left_mem)
    have hne : h ≠ h' := by
      intro e
      subst h'
      linarith
    have hhorder : h'.right ≤ h.left := by
      rcases gap_order h h' hne with h₁ | h₂
      · exfalso; linarith
      · exact h₂
    refine ⟨h', ⟨hp, hq, by linarith⟩, ?_⟩
    by_contra! hlarge
    have hb := ((hB.2 h h' hlarge).2 hhorder)
    have hspan : g.right - g.left ≤ h.left - h'.right :=
      le_trans hbig hb
    linarith only [hspan, hc₂, hq]

theorem crossed_descent {A B : Frame} {s t : ℝ}
    (hs : 0 < s) (ht : 0 < t) (hst : 1 < s * t)
    (hA : Thick A s) (hB : Thick B t) (hd : Apart A B)
    (g : Gap A) (h : Gap B) (hc : Cross g h) :
    (∃ g' : Gap A, Cross h g' ∧ g'.width < g.width) ∨
    (∃ h' : Gap B, Cross h' g ∧ h'.width < h.width) :=
  crossed_descent_ge hs ht hst.le hA hB hd g h hc

/-- Symmetric version of the descent, decreasing the sum of widths. -/
theorem linked_descent_ge {A B : Frame} {s t : ℝ}
    (hs : 0 < s) (ht : 0 < t) (hst : 1 ≤ s*t)
    (hA : Thick A s) (hB : Thick B t) (hd : Apart A B)
    (g : Gap A) (h : Gap B) (hc : LinkedGaps g h) :
    ∃ g' : Gap A, ∃ h' : Gap B,
      LinkedGaps g' h' ∧ g'.width + h'.width < g.width + h.width := by
  rcases hc with hc | hc
  · rcases crossed_descent_ge hs ht hst hA hB hd g h hc with ⟨g', hx, hw⟩ | ⟨h', hx, hw⟩
    · exact ⟨g', h, Or.inr hx, by linarith⟩
    · exact ⟨g, h', Or.inr hx, by linarith⟩
  · rcases crossed_descent_ge ht hs (by simpa [mul_comm] using hst) hB hA
      (apart_symm hd) h g hc with ⟨h', hx, hw⟩ | ⟨g', hx, hw⟩
    · exact ⟨g, h', Or.inl hx, by linarith⟩
    · exact ⟨g', h, Or.inl hx, by linarith⟩

theorem linked_descent {A B : Frame} {s t : ℝ}
    (hs : 0 < s) (ht : 0 < t) (hst : 1 < s*t)
    (hA : Thick A s) (hB : Thick B t) (hd : Apart A B)
    (g : Gap A) (h : Gap B) (hc : LinkedGaps g h) :
    ∃ g' : Gap A, ∃ h' : Gap B,
      LinkedGaps g' h' ∧ g'.width + h'.width < g.width + h.width :=
  linked_descent_ge hs ht hst.le hA hB hd g h hc

/-- Compact disjoint sets have a strictly positive separation. -/
theorem positive_separation (A B : Frame) (hd : Apart A B) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ A.carrier, ∀ y ∈ B.carrier, δ ≤ |x-y| := by
  have hn : (A.carrier ×ˢ B.carrier).Nonempty := ⟨(A.lo,B.lo), A.lo_mem,B.lo_mem⟩
  have hc : Continuous (fun p : ℝ × ℝ => |p.1-p.2|) := by fun_prop
  obtain ⟨p, hp, hmin⟩ := (A.compact.prod B.compact).exists_isMinOn hn hc.continuousOn
  have hne : p.1 ≠ p.2 := fun e => hd _ hp.1 (e.symm ▸ hp.2)
  refine ⟨|p.1-p.2|, abs_pos.mpr (sub_ne_zero.mpr hne), ?_⟩
  intro x hx y hy
  exact isMinOn_iff.mp hmin (x,y) ⟨hx,hy⟩

/-- Packing: gaps of length at least δ inject into finitely many floor bins. -/
theorem finite_large_gaps (K : Frame) (δ : ℝ) (hδ : 0 < δ) :
    Finite {g : Gap K // δ ≤ g.width} := by
  obtain ⟨N, hN⟩ := exists_nat_gt ((K.hi-K.lo)/δ)
  let a : {g : Gap K // δ ≤ g.width} → ℝ := fun g => (g.val.left-K.lo)/δ
  have ha (g : {g : Gap K // δ ≤ g.width}) : 0 ≤ a g :=
    div_nonneg (sub_nonneg.mpr (K.bounded g.val.left_mem).1) hδ.le
  have haN (g : {g : Gap K // δ ≤ g.width}) : a g < (N : ℝ) := by
    apply lt_of_le_of_lt _ hN
    exact div_le_div_of_nonneg_right (sub_le_sub_right (K.bounded g.val.left_mem).2 _) hδ.le
  let f : {g : Gap K // δ ≤ g.width} → Fin N := fun g =>
    ⟨⌊a g⌋₊, (Nat.floor_lt (ha g)).2 (haN g)⟩
  apply Finite.of_injective f
  intro g h he
  apply Subtype.ext
  by_contra hne
  have hf : ⌊a g⌋₊ = ⌊a h⌋₊ := congrArg Fin.val he
  have h₁ := Nat.floor_le (ha g)
  have h₂ := Nat.floor_le (ha h)
  have h₃ := Nat.lt_floor_add_one (a g)
  have h₄ := Nat.lt_floor_add_one (a h)
  rw [hf] at h₁ h₃
  have hab : a g < a h + 1 := by linarith
  have hba : a h < a g + 1 := by linarith
  have hsep₁ : g.val.left < h.val.left + δ := by
    dsimp [a] at hab
    have hg : g.val.left-K.lo < h.val.left+δ-K.lo := by
      apply (div_lt_div_iff_of_pos_right hδ).mp
      calc
        (g.val.left - K.lo) / δ < (h.val.left - K.lo) / δ + 1 := hab
        _ = (h.val.left + δ - K.lo) / δ := by field_simp; ring
    linarith
  have hsep₂ : h.val.left < g.val.left + δ := by
    dsimp [a] at hba
    have hh : h.val.left-K.lo < g.val.left+δ-K.lo := by
      apply (div_lt_div_iff_of_pos_right hδ).mp
      calc
        (h.val.left-K.lo)/δ < (g.val.left-K.lo)/δ+1 := hba
        _ = (g.val.left+δ-K.lo)/δ := by field_simp; ring
    linarith
  have hg := g.property
  have hh := h.property
  unfold Gap.width at hg hh
  rcases gap_order g.val h.val hne with ho | ho <;> linarith

/-- Every linked gap is large when the two compact sets are separated. -/
theorem linked_large {A B : Frame} {δ : ℝ}
    (hd : ∀ x ∈ A.carrier, ∀ y ∈ B.carrier, δ ≤ |x-y|)
    (g : Gap A) (h : Gap B) (hc : LinkedGaps g h) :
    δ ≤ g.width ∧ δ ≤ h.width := by
  rcases hc with ⟨h₁,h₂,h₃⟩ | ⟨h₁,h₂,h₃⟩
  · have hb := hd g.right g.right_mem h.left h.left_mem
    rw [abs_of_pos (sub_pos.mpr h₂)] at hb
    unfold Gap.width
    constructor <;> linarith
  · have hb := hd g.left g.left_mem h.right h.right_mem
    rw [abs_of_neg (sub_neg.mpr h₂)] at hb
    unfold Gap.width
    constructor <;> linarith

/-- Newhouse gap lemma for thickness product at least one, expressed using explicit hulls and thickness
lower bounds. Works for compact subsets of the line, not only Cantor sets. -/
theorem newhouse_gap_ge (A B : Frame) (s t : ℝ)
    (hs : 0 < s) (ht : 0 < t) (hst : 1 ≤ s*t)
    (hA : Thick A s) (hB : Thick B t)
    (hlo : A.lo < B.hi) (hhi : B.lo < A.hi)
    (hnA : NoGapContainment A B) (hnB : NoGapContainment B A) :
    (A.carrier ∩ B.carrier).Nonempty := by
  classical
  by_contra hdis
  have hd : Apart A B := by
    intro x hx hy
    exact hdis ⟨x,hx,hy⟩
  have hne : A.hi ≠ B.hi := fun e => hd _ A.hi_mem (e.symm ▸ B.hi_mem)
  have hinit : ∃ g : Gap A, ∃ h : Gap B, LinkedGaps g h := by
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · obtain ⟨g,h,hc⟩ := initial_cross A B hd hnA hhi hlt
      exact ⟨g,h,Or.inl hc⟩
    · obtain ⟨h,g,hc⟩ := initial_cross B A (apart_symm hd) hnB hlo hlt
      exact ⟨g,h,Or.inr hc⟩
  obtain ⟨δ,hδ,hsep⟩ := positive_separation A B hd
  let GA := {g : Gap A // δ ≤ g.width}
  let GB := {h : Gap B // δ ≤ h.width}
  letI : Finite GA := finite_large_gaps A δ hδ
  letI : Finite GB := finite_large_gaps B δ hδ
  let P := {p : GA × GB // LinkedGaps p.1.val p.2.val}
  letI : Fintype P := Fintype.ofFinite P
  obtain ⟨g,h,hc⟩ := hinit
  have hb := linked_large hsep g h hc
  let p₀ : P := ⟨(⟨g,hb.1⟩,⟨h,hb.2⟩),hc⟩
  let size : P → ℝ := fun p => p.val.1.val.width + p.val.2.val.width
  obtain ⟨p,_,hp⟩ := Finset.exists_min_image (Finset.univ : Finset P) size
    ⟨p₀,Finset.mem_univ _⟩
  obtain ⟨g',h',hc',hsm⟩ := linked_descent_ge hs ht hst hA hB hd _ _ p.property
  have hb' := linked_large hsep g' h' hc'
  let p' : P := ⟨(⟨g',hb'.1⟩,⟨h',hb'.2⟩),hc'⟩
  have hm := hp p' (Finset.mem_univ p')
  exact (not_lt_of_ge hm) (show size p' < size p from hsm)

theorem newhouse_gap (A B : Frame) (s t : ℝ)
    (hs : 0 < s) (ht : 0 < t) (hst : 1 < s*t)
    (hA : Thick A s) (hB : Thick B t)
    (hlo : A.lo < B.hi) (hhi : B.lo < A.hi)
    (hnA : NoGapContainment A B) (hnB : NoGapContainment B A) :
    (A.carrier ∩ B.carrier).Nonempty :=
  newhouse_gap_ge A B s t hs ht hst.le hA hB hlo hhi hnA hnB

/-- Useful special case: strictly interleaved hulls imply noncontainment. -/
theorem gap_lemma_interleaved_ge (A B : Frame) (s t : ℝ)
    (hs : 0 < s) (ht : 0 < t) (hst : 1 ≤ s*t)
    (hA : Thick A s) (hB : Thick B t)
    (h₁ : A.lo < B.lo) (h₂ : B.lo < A.hi) (h₃ : A.hi < B.hi) :
    (A.carrier ∩ B.carrier).Nonempty := by
  apply newhouse_gap_ge A B s t hs ht hst hA hB (by linarith) h₂
  · intro g hg
    have hl := hg A.lo_mem
    have hb := (B.bounded g.left_mem).1
    linarith [hl.1]
  · intro g hg
    have hr := hg B.hi_mem
    have hb := (A.bounded g.right_mem).2
    linarith [hr.2]

theorem gap_lemma_interleaved (A B : Frame) (s t : ℝ)
    (hs : 0 < s) (ht : 0 < t) (hst : 1 < s*t)
    (hA : Thick A s) (hB : Thick B t)
    (h₁ : A.lo < B.lo) (h₂ : B.lo < A.hi) (h₃ : A.hi < B.hi) :
    (A.carrier ∩ B.carrier).Nonempty :=
  gap_lemma_interleaved_ge A B s t hs ht hst.le hA hB h₁ h₂ h₃

/-- Bridge witnesses of length at least τ times the gap width. The open
part of a bridge may contain small gaps, but no gap as large as g. -/
def BridgeLower (K : Frame) (τ : ℝ) : Prop :=
  ∀ g : Gap K, ∃ l r : ℝ,
    K.lo ≤ l ∧ r ≤ K.hi ∧
    τ*g.width ≤ g.left-l ∧ τ*g.width ≤ r-g.right ∧
    (∀ h : Gap K, g.width ≤ h.width → h.right ≤ g.left → h.right ≤ l) ∧
    (∀ h : Gap K, g.width ≤ h.width → g.right ≤ h.left → r ≤ h.left)

theorem thick_of_bridges (K : Frame) (τ : ℝ) (hb : BridgeLower K τ) :
    Thick K τ := by
  constructor
  · intro g
    obtain ⟨l,r,hl,hr,h₁,h₂,_,_⟩ := hb g
    exact ⟨by linarith, by linarith⟩
  · intro g h hlarge
    obtain ⟨l,r,hl,hr,h₁,h₂,hL,hR⟩ := hb g
    constructor
    · intro horder
      linarith [hR h hlarge horder]
    · intro horder
      linarith [hL h hlarge horder]

theorem bridges_of_thick (K : Frame) (τ : ℝ) (hb : Thick K τ) :
    BridgeLower K τ := by
  intro g
  refine ⟨g.left-τ*g.width,g.right+τ*g.width,?_,?_,?_,?_,?_,?_⟩
  · linarith [(hb.1 g).1]
  · linarith [(hb.1 g).2]
  · linarith
  · linarith
  · intro h hlarge horder
    linarith [(hb.2 g h hlarge).2 horder]
  · intro h hlarge horder
    linarith [(hb.2 g h hlarge).1 horder]

theorem thick_iff_bridges (K : Frame) (τ : ℝ) :
    Thick K τ ↔ BridgeLower K τ :=
  ⟨bridges_of_thick K τ, thick_of_bridges K τ⟩

/-- A single gap and its two boundary distances fit in the hull. -/
theorem gap_width_bound {K : Frame} {τ : ℝ} (h : Thick K τ) (g : Gap K) :
    (1 + 2*τ) * g.width ≤ K.hi - K.lo := by
  obtain ⟨hl,hr⟩ := h.1 g
  have he : g.width = g.right - g.left := rfl
  linarith only [hl,hr,he]

/-- An explicit sufficient condition excluding containment, independent
of the relative placement of the frames on the line. -/
theorem no_containment_of_spans (A B : Frame) (t : ℝ) (ht : 0 < t) (hB : Thick B t)
    (hspan : B.hi - B.lo ≤ (1 + 2*t) * (A.hi - A.lo)) : NoGapContainment A B := by
  intro g hg
  have hsmall : A.hi - A.lo < g.width := by
    unfold Gap.width
    linarith only [(hg A.lo_mem).1,(hg A.hi_mem).2]
  have hpos : 0 < 1 + 2*t := by linarith
  exact (not_le_of_gt (mul_lt_mul_of_pos_left hsmall hpos)) ((gap_width_bound hB g).trans hspan)

/-- Allow hulls touching at an endpoint as well as strictly overlapping. -/
theorem newhouse_gap_closed_hulls_ge (A B : Frame) (s t : ℝ)
    (hs : 0 < s) (ht : 0 < t) (hst : 1 ≤ s*t)
    (hA : BridgeLower A s) (hB : BridgeLower B t)
    (hlo : A.lo ≤ B.hi) (hhi : B.lo ≤ A.hi)
    (hnA : NoGapContainment A B) (hnB : NoGapContainment B A) :
    (A.carrier ∩ B.carrier).Nonempty := by
  rcases lt_or_eq_of_le hlo with hlt | he
  · rcases lt_or_eq_of_le hhi with hlt' | he'
    · exact newhouse_gap_ge A B s t hs ht hst (thick_of_bridges A s hA)
        (thick_of_bridges B t hB) hlt hlt' hnA hnB
    · exact ⟨A.hi,A.hi_mem,he' ▸ B.lo_mem⟩
  · exact ⟨A.lo,A.lo_mem,he.symm ▸ B.hi_mem⟩

theorem newhouse_gap_closed_hulls (A B : Frame) (s t : ℝ)
    (hs : 0 < s) (ht : 0 < t) (hst : 1 < s*t)
    (hA : BridgeLower A s) (hB : BridgeLower B t)
    (hlo : A.lo ≤ B.hi) (hhi : B.lo ≤ A.hi)
    (hnA : NoGapContainment A B) (hnB : NoGapContainment B A) :
    (A.carrier ∩ B.carrier).Nonempty :=
  newhouse_gap_closed_hulls_ge A B s t hs ht hst.le hA hB hlo hhi hnA hnB

end NewhouseGap
end
