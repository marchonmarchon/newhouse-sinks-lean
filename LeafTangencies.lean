import Mathlib.Analysis.Calculus.LocalExtr.Basic
import HolonomyThickness
import ClassicalNewhouse1996

/-! The scalar contact mechanism after the geometric reduction. Stable
leaves are horizontal in the chosen local chart; the critical height of
an unstable leaf is its value at a nondegenerate critical point. The
intersection theorem then yields contact. Approximate by periodic labels
and use a transverse parameter crossing to get density. The construction
of the actual smooth chart, leaves, and bi-horseshoe remains an input. -/
noncomputable section
namespace LeafTangencies
open Set NewhouseGap

variable {P A B : Type*}

structure LeafChart (P A B : Type*) where
  unstableGraph : P → A → ℝ → ℝ
  critical : P → A → ℝ
  stableHeight : P → B → ℝ
  first : ∀ p a, HasDerivAt (unstableGraph p a) 0 (critical p a)
  second : ∀ p a, ∃ d : ℝ, d ≠ 0 ∧
    HasDerivAt (deriv (unstableGraph p a)) d (critical p a)

namespace LeafChart

variable (L : LeafChart P A B)

def height (p : P) (a : A) : ℝ := L.unstableGraph p a (L.critical p a)

def difference (p : P) (l : A × B) : ℝ := L.height p l.1-L.stableHeight p l.2

/-- Quadratic contact with a horizontal stable graph. This is a local
scalar definition, not yet an assertion of a homoclinic orbit. -/
def QuadraticContact (p : P) (a : A) (b : B) : Prop :=
  ∃ x d : ℝ, L.unstableGraph p a x = L.stableHeight p b ∧
    HasDerivAt (L.unstableGraph p a) 0 x ∧ d ≠ 0 ∧
    HasDerivAt (deriv (L.unstableGraph p a)) d x

theorem contact_of_height (p : P) (a : A) (b : B)
    (h : L.height p a = L.stableHeight p b) : L.QuadraticContact p a b := by
  obtain ⟨d,hd,hder⟩ := L.second p a
  exact ⟨L.critical p a,d,h,L.first p a,hd,hder⟩

theorem contact_of_difference (p : P) (l : A × B)
    (h : L.difference p l = 0) : L.QuadraticContact p l.1 l.2 := by
  apply L.contact_of_height
  exact sub_eq_zero.mp h

/-- The persistent-contact mechanism: the two frames consist exactly of
critical heights and stable heights. Linked thick frames intersect. -/
theorem gap_contact (p : P) (K J : Frame) (s t : ℝ)
    (hK : K.carrier = range (L.height p))
    (hJ : J.carrier = range (L.stableHeight p))
    (hs : 0 < s) (ht : 0 < t) (hst : 1 < s*t)
    (hthK : Thick K s) (hthJ : Thick J t)
    (hlo : K.lo < J.hi) (hhi : J.lo < K.hi)
    (hnK : NoGapContainment K J) (hnJ : NoGapContainment J K) :
    ∃ l : A × B, L.difference p l = 0 := by
  obtain ⟨y,hyK,hyJ⟩ := newhouse_gap K J s t hs ht hst hthK hthJ hlo hhi hnK hnJ
  rw [hK] at hyK
  rw [hJ] at hyJ
  obtain ⟨a,ha⟩ := hyK
  obtain ⟨b,hb⟩ := hyJ
  exact ⟨(a,b),by change L.height p a-L.stableHeight p b = 0; linarith⟩

/-- A useful special case: interleaved hull endpoints guarantee linkage. -/
theorem interleaved_contact (p : P) (K J : Frame) (s t : ℝ)
    (hK : K.carrier = range (L.height p))
    (hJ : J.carrier = range (L.stableHeight p))
    (hs : 0 < s) (ht : 0 < t) (hst : 1 < s*t)
    (hthK : Thick K s) (hthJ : Thick J t)
    (h₁ : K.lo < J.lo) (h₂ : J.lo < K.hi) (h₃ : K.hi < J.hi) :
    ∃ l : A × B, L.difference p l = 0 := by
  obtain ⟨y,hyK,hyJ⟩ := gap_lemma_interleaved K J s t hs ht hst hthK hthJ h₁ h₂ h₃
  rw [hK] at hyK
  rw [hJ] at hyJ
  obtain ⟨a,ha⟩ := hyK
  obtain ⟨b,hb⟩ := hyJ
  exact ⟨(a,b),by change L.height p a-L.stableHeight p b = 0; linarith⟩

/-- A pointwise certificate of interleaved, thick projected leaf sets. -/
structure ContactFrame (p : P) where
  unstable : Frame
  stable : Frame
  s : ℝ
  t : ℝ
  unstableRange : unstable.carrier = range (L.height p)
  stableRange : stable.carrier = range (L.stableHeight p)
  s_pos : 0 < s
  t_pos : 0 < t
  product : 1 < s*t
  unstableThick : Thick unstable s
  stableThick : Thick stable t
  lo : unstable.lo < stable.lo
  mid : stable.lo < unstable.hi
  hi : unstable.hi < stable.hi

theorem ContactFrame.has_contact {L : LeafChart P A B} {p : P} (C : L.ContactFrame p) :
    ∃ l, L.difference p l = 0 :=
  L.interleaved_contact p C.unstable C.stable C.s C.t C.unstableRange C.stableRange
    C.s_pos C.t_pos C.product C.unstableThick C.stableThick C.lo C.mid C.hi


section Density
variable [TopologicalSpace P] [TopologicalSpace A] [TopologicalSpace B]

/-- `G` consists of pairs of labels whose leaves belong to suitable
periodic orbits (or are otherwise known to generate good tangencies).
Its density is a separate symbolic-dynamics/leaf-identification step. -/
def goodParameters (G : Set (A × B)) : Set P :=
  {p | ∃ l ∈ G, L.difference p l = 0}

/-- Every neighborhood of every contact contains a path on which that
particular pair of leaves crosses from negative to positive height.
This is a parameter transversality condition, not mere continuity. -/
def LocalCrossing : Prop :=
  ∀ p l, L.difference p l = 0 → ∀ V : Set P, IsOpen V → p ∈ V →
    ∃ γ : ℝ → P, ContinuousOn γ (Icc 0 1) ∧ MapsTo γ (Icc 0 1) V ∧
      L.difference (γ 0) l < 0 ∧ 0 < L.difference (γ 1) l

open Filter Topology

/-- Transversality can be checked on a one-dimensional curve through each
contact. A nonzero derivative rules out both local extrema at zero. -/
theorem crossing_of_derivative
    (htrans : ∀ p l, L.difference p l = 0 →
      ∃ (α : ℝ → P) (d : ℝ), Continuous α ∧ α 0 = p ∧ d ≠ 0 ∧
        HasDerivAt (fun t => L.difference (α t) l) d 0) :
    L.LocalCrossing := by
  intro p l hl V hV hp
  obtain ⟨α,d,hα,h₀,hd,hD⟩ := htrans p l hl
  let f : ℝ → ℝ := fun t => L.difference (α t) l
  have hf : f 0 = 0 := by simpa only [f, h₀] using hl
  have hpre : α ⁻¹' V ∈ 𝓝 (0 : ℝ) :=
    (hV.preimage hα).mem_nhds (by change α 0 ∈ V; rwa [h₀])
  obtain ⟨a,b,h0,hab⟩ := mem_nhds_iff_exists_Ioo_subset.mp hpre
  have hI := isOpen_Ioo.mem_nhds h0
  have hn : ∃ u ∈ Ioo a b, f u < 0 := by
    by_contra! h
    have hmin : IsLocalMin f 0 := by
      change ∀ᶠ u in 𝓝 (0 : ℝ), f 0 ≤ f u
      filter_upwards [hI] with u hu
      rw [hf]
      exact h u hu
    exact hd (hmin.hasDerivAt_eq_zero hD)
  have hp' : ∃ v ∈ Ioo a b, 0 < f v := by
    by_contra! h
    have hmax : IsLocalMax f 0 := by
      change ∀ᶠ v in 𝓝 (0 : ℝ), f v ≤ f 0
      filter_upwards [hI] with v hv
      rw [hf]
      exact h v hv
    exact hd (hmax.hasDerivAt_eq_zero hD)
  obtain ⟨u,hu,hu'⟩ := hn
  obtain ⟨v,hv,hv'⟩ := hp'
  let β : ℝ → ℝ := fun t => (1-t)*u+t*v
  have hβ : Continuous β := by unfold β; fun_prop
  refine ⟨α ∘ β, (hα.comp hβ).continuousOn, ?_, ?_, ?_⟩
  · intro t ht
    apply hab
    change β t ∈ Ioo a b
    dsimp [β]
    rcases lt_or_eq_of_le ht.2 with ht' | ht'
    · have hu1 := mul_lt_mul_of_pos_left hu.1 (sub_pos.mpr ht')
      have hu2 := mul_lt_mul_of_pos_left hu.2 (sub_pos.mpr ht')
      have hv1 := mul_le_mul_of_nonneg_left hv.1.le ht.1
      have hv2 := mul_le_mul_of_nonneg_left hv.2.le ht.1
      exact ⟨by nlinarith only [hu1, hv1], by nlinarith only [hu2, hv2]⟩
    · subst t
      simpa using hv
  · simpa only [Function.comp_apply, β, sub_zero, one_mul, zero_mul, add_zero, f] using hu'
  · simpa only [Function.comp_apply, β, sub_self, zero_mul, one_mul, zero_add, f] using hv'

/-- Local form of the transverse approximation argument. -/
theorem mem_closure_good_parameters (G : Set (A × B)) (hG : Dense G)
    (hlabel : ∀ p, Continuous (L.difference p))
    (hparam : ∀ l, Continuous (fun p => L.difference p l))
    (hcross : L.LocalCrossing) (p : P) (hcontact : ∃ l, L.difference p l = 0) :
    p ∈ closure (L.goodParameters G) := by
  apply mem_closure_iff.mpr
  intro V hV hp
  obtain ⟨l,hl⟩ := hcontact
  obtain ⟨γ,hγ,hmap,hneg,hpos⟩ := hcross p l hl V hV hp
  let W : Set (A × B) := {l' | L.difference (γ 0) l' < 0} ∩
    {l' | 0 < L.difference (γ 1) l'}
  have hW : IsOpen W := (isOpen_lt (hlabel (γ 0)) continuous_const).inter
    (isOpen_lt continuous_const (hlabel (γ 1)))
  obtain ⟨l',hl'W,hl'G⟩ := hG.inter_open_nonempty W hW ⟨l,hneg,hpos⟩
  have hf : ContinuousOn (fun q => L.difference (γ q) l') (Icc 0 1) :=
    (hparam l').comp_continuousOn hγ
  have hzero : (0:ℝ) ∈ Icc (L.difference (γ 0) l') (L.difference (γ 1) l') :=
    ⟨hl'W.1.le,hl'W.2.le⟩
  obtain ⟨q,hq,hval⟩ := intermediate_value_Icc (by norm_num : (0:ℝ) ≤ 1) hf hzero
  exact ⟨γ q,hmap hq,⟨l',hl'G,hval⟩⟩

/-- Density of periodic-leaf contacts from persistence, label density,
and local transverse parameter motion. The original label pair need not
itself be periodic. -/
theorem dense_good_parameters (G : Set (A × B)) (hG : Dense G)
    (hlabel : ∀ p, Continuous (L.difference p))
    (hparam : ∀ l, Continuous (fun p => L.difference p l))
    (hcontact : ∀ p, ∃ l, L.difference p l = 0)
    (hcross : L.LocalCrossing) : Dense (L.goodParameters G) := by
  intro p
  exact L.mem_closure_good_parameters G hG hlabel hparam hcross p (hcontact p)

/-- A density criterion in terms of chart bounds and scalar derivatives.
Both image inclusions only require realization of the selected compact
subsets of heights. Other leaves may be present. -/
theorem dense_parameters_of_charts {K J : Frame}
    (G : Set (A × B)) (hG : Dense G)
    (hlabel : ∀ p, Continuous (L.difference p))
    (hparam : ∀ l, Continuous (fun p => L.difference p l))
    (C : P → HolonomyThickness.OrderedChart K)
    (D : P → HolonomyThickness.OrderedChart J)
    (s t : ℝ) (hs : 0 < s) (ht : 0 < t) (hK : Thick K s) (hJ : Thick J t)
    (hC : ∀ p, (C p).f '' K.carrier ⊆ range (L.height p))
    (hD : ∀ p, (D p).f '' J.carrier ⊆ range (L.stableHeight p))
    (hprod : ∀ p, 1 ≤ ((C p).m / (C p).M * s) * ((D p).m / (D p).M * t))
    (h₁ : ∀ p, (C p).f K.lo < (D p).f J.lo) (h₂ : ∀ p, (D p).f J.lo < (C p).f K.hi)
    (h₃ : ∀ p, (C p).f K.hi < (D p).f J.hi)
    (htrans : ∀ p l, L.difference p l = 0 →
      ∃ (α : ℝ → P) (d : ℝ), Continuous α ∧ α 0 = p ∧ d ≠ 0 ∧
        HasDerivAt (fun t => L.difference (α t) l) d 0) :
    Dense (L.goodParameters G) := by
  refine L.dense_good_parameters G hG hlabel hparam ?_ (L.crossing_of_derivative htrans)
  intro p
  obtain ⟨x,hx,y,hy,he⟩ := (C p).image_intersection_ge (D p) s t hs ht
    hK hJ (hprod p) (h₁ p) (h₂ p) (h₃ p)
  obtain ⟨a,ha⟩ := hC p (show (C p).f x ∈ (C p).f '' K.carrier from ⟨x,hx,rfl⟩)
  obtain ⟨b,hb⟩ := hD p (show (D p).f y ∈ (D p).f '' J.carrier from ⟨y,hy,rfl⟩)
  exact ⟨(a,b),sub_eq_zero.mpr (ha.trans (he.trans hb.symm))⟩

/-- All the scalar bridge steps assembled into the Baire-category sink
result. The caller must still verify the actual strip-birth hypothesis,
and connect good labels to the actual return map. -/
theorem infinite_sinks_from_leaf_geometry [BaireSpace P]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (F : P → (E × ℝ) → (E × ℝ)) (U : Set (E × ℝ))
    (G : Set (A × B)) (hG : Dense G)
    (hlabel : ∀ p, Continuous (L.difference p))
    (hparam : ∀ l, Continuous (fun p => L.difference p l))
    (hcontact : ∀ p, ∃ l, L.difference p l = 0)
    (hcross : L.LocalCrossing)
    (hstrips : ∀ t ∈ L.goodParameters G, ∀ V : Set P, IsOpen V → t ∈ V → ∀ N : ℕ,
      ∃ W : Set P, IsOpen W ∧ W.Nonempty ∧ W ⊆ V ∧
        ∃ n : ℕ, N < n ∧ ∀ p ∈ W,
          Nonempty (ClassicalNewhouse1996.StripCertificate (F p) U n)) :
    Dense {p | (ClassicalNewhouse1996.sinkOrbits U (F p)).Infinite} := by
  exact ClassicalNewhouse1996.theorem8_of_certified_strip_windows F U
    (L.goodParameters G) (L.dense_good_parameters G hG hlabel hparam hcontact hcross) hstrips

/-- End-to-end reduction from thick leaf frames to residual infinite
coexistence. These frame certificates must be constructed for every
parameter in a genuine Newhouse interval, not only at one parameter. -/
theorem infinite_sinks_from_frames [BaireSpace P]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (F : P → (E × ℝ) → (E × ℝ)) (U : Set (E × ℝ))
    (G : Set (A × B)) (hG : Dense G)
    (hlabel : ∀ p, Continuous (L.difference p))
    (hparam : ∀ l, Continuous (fun p => L.difference p l))
    (hframes : ∀ p, Nonempty (L.ContactFrame p))
    (hcross : L.LocalCrossing)
    (hstrips : ∀ t ∈ L.goodParameters G, ∀ V : Set P, IsOpen V → t ∈ V → ∀ N : ℕ,
      ∃ W : Set P, IsOpen W ∧ W.Nonempty ∧ W ⊆ V ∧
        ∃ n : ℕ, N < n ∧ ∀ p ∈ W,
          Nonempty (ClassicalNewhouse1996.StripCertificate (F p) U n)) :
    Dense {p | (ClassicalNewhouse1996.sinkOrbits U (F p)).Infinite} := by
  refine L.infinite_sinks_from_leaf_geometry F U G hG hlabel hparam ?_ hcross hstrips
  intro p
  obtain ⟨C⟩ := hframes p
  exact C.has_contact


end Density
end LeafChart

export LeafChart (mem_closure_good_parameters crossing_of_derivative dense_parameters_of_charts
  height difference QuadraticContact contact_of_height contact_of_difference
  gap_contact interleaved_contact ContactFrame goodParameters LocalCrossing
  dense_good_parameters infinite_sinks_from_leaf_geometry infinite_sinks_from_frames)

end LeafTangencies


end
