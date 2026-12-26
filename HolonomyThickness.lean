import NewhouseGap

/-! Transfer thickness under an increasing bi-Lipschitz map of compact
sets, without preservation of the order of gap widths. -/
namespace HolonomyThickness
open Set NewhouseGap

theorem min_gap_distance (K : Frame) (τ : ℝ) (h : Thick K τ)
    (g j : Gap K) (ho : g.right ≤ j.left) :
    τ * min g.width j.width ≤ j.left - g.right := by
  rcases le_total g.width j.width with hw | hw
  · rw [min_eq_left hw]
    exact (h.2 g j hw).1 ho
  · rw [min_eq_right hw]
    exact (h.2 j g hw).2 ho

structure OrderedChart (K : Frame) where
  f : ℝ → ℝ
  continuous : ContinuousOn f K.carrier
  m : ℝ
  M : ℝ
  m_pos : 0 < m
  M_pos : 0 < M
  secant : ∀ x ∈ K.carrier, ∀ y ∈ K.carrier, x ≤ y →
    m * (y-x) ≤ f y-f x ∧ f y-f x ≤ M * (y-x)

namespace OrderedChart

variable {K : Frame} (C : OrderedChart K)

theorem strict {x y : ℝ} (hx : x ∈ K.carrier) (hy : y ∈ K.carrier)
    (hxy : x < y) : C.f x < C.f y := by
  have hp := mul_pos C.m_pos (sub_pos.mpr hxy)
  have hs := (C.secant x hx y hy hxy.le).1
  linarith

theorem order_reflect {x y : ℝ} (hx : x ∈ K.carrier) (hy : y ∈ K.carrier)
    (hxy : C.f x ≤ C.f y) : x ≤ y := by
  by_contra! hn
  exact (not_lt_of_ge hxy) (C.strict hy hx hn)

noncomputable def imageFrame : Frame where
  carrier := C.f '' K.carrier
  compact := K.compact.image_of_continuousOn C.continuous
  lo := C.f K.lo
  hi := C.f K.hi
  lo_mem := ⟨K.lo,K.lo_mem,rfl⟩
  hi_mem := ⟨K.hi,K.hi_mem,rfl⟩
  bounded := by
    rintro _ ⟨x,hx,rfl⟩
    have h := K.bounded hx
    have hL := (C.secant K.lo K.lo_mem x hx h.1).1
    have hR := (C.secant x hx K.hi K.hi_mem h.2).1
    exact ⟨by linarith [mul_nonneg C.m_pos.le (sub_nonneg.mpr h.1)],
      by linarith [mul_nonneg C.m_pos.le (sub_nonneg.mpr h.2)]⟩

theorem pull_gap (g : Gap C.imageFrame) :
    ∃ h : Gap K, C.f h.left = g.left ∧ C.f h.right = g.right := by
  obtain ⟨a,ha,ea⟩ := g.left_mem
  obtain ⟨b,hb,eb⟩ := g.right_mem
  have hab : a < b := by
    by_contra! hn
    have hs := (C.secant b hb a ha hn).1
    have hp := mul_nonneg C.m_pos.le (sub_nonneg.mpr hn)
    linarith [g.lt]
  refine ⟨⟨a,b,hab,ha,hb,?_⟩,ea,eb⟩
  intro x hx hmid
  have h₁ := C.strict ha hx hmid.1
  have h₂ := C.strict hx hb hmid.2
  exact g.empty (C.f x) ⟨x,hx,rfl⟩ ⟨by linarith,by linarith⟩

private theorem scaled_bound (m M τ w v d e : ℝ)
    (hm : 0 < m) (hM : 0 < M) (hτ : 0 ≤ τ)
    (hv : v ≤ M*w) (hd : τ*w ≤ d) (he : m*d ≤ e) :
    (m/M)*τ*v ≤ e := by
  have h₁ := mul_le_mul_of_nonneg_left hv (mul_nonneg hm.le hτ)
  have h₂ := mul_le_mul_of_nonneg_left hd hm.le
  have h₃ := mul_le_mul_of_nonneg_left he hM.le
  have ht : m*τ*v ≤ e*M := by
    nlinarith only [h₁,mul_le_mul_of_nonneg_left h₂ hM.le,h₃]
  calc
    _ = (m*τ*v)/M := by ring
    _ ≤ _ := (div_le_iff₀ hM).mpr ht

theorem image_thick (τ : ℝ) (hτ : 0 ≤ τ) (ht : Thick K τ) :
    Thick C.imageFrame ((C.m/C.M)*τ) := by
  have width_le (g : Gap C.imageFrame) (h : Gap K)
      (el : C.f h.left = g.left) (er : C.f h.right = g.right) :
      g.width ≤ C.M*h.width := by
    have hs := (C.secant h.left h.left_mem h.right h.right_mem h.lt.le).2
    simpa only [el,er,Gap.width] using hs
  constructor
  · intro g
    obtain ⟨h,el,er⟩ := C.pull_gap g
    have hw := width_le g h el er
    have hl := (C.secant K.lo K.lo_mem h.left h.left_mem (K.bounded h.left_mem).1).1
    have hr := (C.secant h.right h.right_mem K.hi K.hi_mem (K.bounded h.right_mem).2).1
    rw [el] at hl
    rw [er] at hr
    change (C.m/C.M)*τ*g.width ≤ g.left-C.f K.lo ∧
      (C.m/C.M)*τ*g.width ≤ C.f K.hi-g.right
    exact ⟨scaled_bound _ _ _ _ _ _ _ C.m_pos C.M_pos hτ hw (ht.1 h).1 hl,
      scaled_bound _ _ _ _ _ _ _ C.m_pos C.M_pos hτ hw (ht.1 h).2 hr⟩
  · intro g j hgj
    obtain ⟨a,al,ar⟩ := C.pull_gap g
    obtain ⟨b,bl,br⟩ := C.pull_gap j
    have hw₁ := width_le g a al ar
    have hw₂ := hgj.trans (width_le j b bl br)
    have hw : g.width ≤ C.M*min a.width b.width := by
      rcases le_total a.width b.width with h | h
      · simpa only [min_eq_left h] using hw₁
      · simpa only [min_eq_right h] using hw₂
    constructor
    · intro ho
      have ho' : a.right ≤ b.left := C.order_reflect a.right_mem b.left_mem (by rwa [ar,bl])
      have hd := min_gap_distance K τ ht a b ho'
      have he := (C.secant a.right a.right_mem b.left b.left_mem ho').1
      rw [ar,bl] at he
      exact scaled_bound _ _ _ _ _ _ _ C.m_pos C.M_pos hτ hw hd he
    · intro ho
      have ho' : b.right ≤ a.left := C.order_reflect b.right_mem a.left_mem (by rwa [br,al])
      have hd := min_gap_distance K τ ht b a ho'
      rw [min_comm b.width a.width] at hd
      have he := (C.secant b.right b.right_mem a.left a.left_mem ho').1
      rw [br,al] at he
      exact scaled_bound _ _ _ _ _ _ _ C.m_pos C.M_pos hτ hw hd he

theorem image_intersection_ge {J : Frame} (B : OrderedChart J) (s t : ℝ)
    (hs : 0 < s) (ht : 0 < t) (hK : Thick K s) (hJ : Thick J t)
    (hp : 1 ≤ ((C.m/C.M)*s)*((B.m/B.M)*t))
    (h₁ : C.f K.lo < B.f J.lo) (h₂ : B.f J.lo < C.f K.hi)
    (h₃ : C.f K.hi < B.f J.hi) :
    ∃ x ∈ K.carrier, ∃ y ∈ J.carrier, C.f x = B.f y := by
  obtain ⟨v,hv,hv'⟩ := gap_lemma_interleaved_ge C.imageFrame B.imageFrame
    ((C.m/C.M)*s) ((B.m/B.M)*t)
    (mul_pos (div_pos C.m_pos C.M_pos) hs) (mul_pos (div_pos B.m_pos B.M_pos) ht)
    hp (C.image_thick s hs.le hK) (B.image_thick t ht.le hJ) h₁ h₂ h₃
  obtain ⟨x,hx,ex⟩ := hv
  obtain ⟨y,hy,ey⟩ := hv'
  exact ⟨x,hx,y,hy,ex.trans ey.symm⟩

theorem image_intersection {J : Frame} (B : OrderedChart J) (s t : ℝ)
    (hs : 0 < s) (ht : 0 < t) (hK : Thick K s) (hJ : Thick J t)
    (hp : 1 < ((C.m/C.M)*s)*((B.m/B.M)*t))
    (h₁ : C.f K.lo < B.f J.lo) (h₂ : B.f J.lo < C.f K.hi)
    (h₃ : C.f K.hi < B.f J.hi) :
    ∃ x ∈ K.carrier, ∃ y ∈ J.carrier, C.f x = B.f y :=
  C.image_intersection_ge B s t hs ht hK hJ hp.le h₁ h₂ h₃

end OrderedChart

export OrderedChart (strict order_reflect imageFrame pull_gap image_thick
  image_intersection_ge image_intersection)

open Filter Topology

/-- Intersection persists under continuous endpoint motion, as long as the
distorted thickness product remains at least one nearby. -/
theorem persistent_intersection {P : Type*} [TopologicalSpace P]
    {K J : Frame} (C : P → OrderedChart K) (D : P → OrderedChart J)
    (s t : ℝ) (hs : 0 < s) (ht : 0 < t) (hK : Thick K s) (hJ : Thick J t)
    (p : P) (c₀ : ContinuousAt (fun q => (C q).f K.lo) p)
    (c₁ : ContinuousAt (fun q => (C q).f K.hi) p)
    (d₀ : ContinuousAt (fun q => (D q).f J.lo) p)
    (d₁ : ContinuousAt (fun q => (D q).f J.hi) p)
    (hp : ∀ᶠ q in 𝓝 p, 1 ≤ ((C q).m / (C q).M * s) * ((D q).m / (D q).M * t))
    (h₁ : (C p).f K.lo < (D p).f J.lo) (h₂ : (D p).f J.lo < (C p).f K.hi)
    (h₃ : (C p).f K.hi < (D p).f J.hi) :
    ∀ᶠ q in 𝓝 p, ∃ x ∈ K.carrier, ∃ y ∈ J.carrier, (C q).f x = (D q).f y := by
  filter_upwards [hp, c₀.eventually_lt d₀ h₁, d₀.eventually_lt c₁ h₂,
    c₁.eventually_lt d₁ h₃] with q hq h₁q h₂q h₃q
  exact (C q).image_intersection_ge (D q) s t hs ht hK hJ hq h₁q h₂q h₃q

noncomputable def translation (K : Frame) (d : ℝ) : OrderedChart K where
  f x := x + d
  continuous := (continuous_id.add continuous_const).continuousOn
  m := 1
  M := 1
  m_pos := one_pos
  M_pos := one_pos
  secant := by
    intro x hx y hy hxy
    constructor <;> linarith

/-- A quantitative interval contained in K − J, even at unit product. -/
theorem difference_interval (K J : Frame) (s t : ℝ) (hs : 0 < s) (ht : 0 < t)
    (hK : Thick K s) (hJ : Thick J t) (hp : 1 ≤ s * t) :
    Ioo (max (K.lo - J.lo) (K.hi - J.hi)) (K.hi - J.lo) ⊆
      {d | ∃ x ∈ K.carrier, ∃ y ∈ J.carrier, x - y = d} := by
  intro d hd
  obtain ⟨h₁,h₃⟩ := max_lt_iff.mp hd.1
  have hB : Thick (translation J d).imageFrame t := by
    have h := (translation J d).image_thick t ht.le hJ
    simpa only [translation, div_one, one_mul] using h
  obtain ⟨x,hx,hy⟩ := gap_lemma_interleaved_ge K (translation J d).imageFrame
    s t hs ht hp hK hB (by change K.lo < J.lo + d; linarith)
      (by change J.lo + d < K.hi; linarith [hd.2])
      (by change K.hi < J.hi + d; linarith)
  obtain ⟨y,hy',he⟩ := hy
  change y + d = x at he
  exact ⟨x,hx,y,hy',by linarith⟩

theorem difference_interior (K J : Frame) (s t : ℝ) (hs : 0 < s) (ht : 0 < t)
    (hK : Thick K s) (hJ : Thick J t) (hp : 1 ≤ s * t)
    (hK' : K.lo < K.hi) (hJ' : J.lo < J.hi) :
    (interior {d | ∃ x ∈ K.carrier, ∃ y ∈ J.carrier, x - y = d}).Nonempty := by
  have h : max (K.lo - J.lo) (K.hi - J.hi) < K.hi - J.lo :=
    max_lt_iff.mpr ⟨by linarith, by linarith⟩
  exact (Set.nonempty_Ioo.mpr h).mono
    (interior_maximal (difference_interval K J s t hs ht hK hJ hp) isOpen_Ioo)

/-- When each set spans all possible gaps of the other, all differences
in the hull interval occur. The bounds allow unequal diameters. -/
theorem difference_eq_interval (K J : Frame) (s t : ℝ) (hs : 0 < s) (ht : 0 < t)
    (hK : Thick K s) (hJ : Thick J t) (hp : 1 ≤ s * t)
    (hKJ : K.hi - K.lo ≤ (1 + 2*s) * (J.hi - J.lo))
    (hJK : J.hi - J.lo ≤ (1 + 2*t) * (K.hi - K.lo)) :
    {d | ∃ x ∈ K.carrier, ∃ y ∈ J.carrier, x - y = d} = Icc (K.lo-J.hi) (K.hi-J.lo) := by
  ext d
  constructor
  · rintro ⟨x,hx,y,hy,rfl⟩
    exact ⟨sub_le_sub (K.bounded hx).1 (J.bounded hy).2,
      sub_le_sub (K.bounded hx).2 (J.bounded hy).1⟩
  · intro hd
    let B := (translation J d).imageFrame
    have hB : Thick B t := by
      have h := (translation J d).image_thick t ht.le hJ
      simpa only [B, translation, div_one, one_mul] using h
    have hspan : B.hi - B.lo = J.hi - J.lo := by
      change (J.hi+d) - (J.lo+d) = J.hi - J.lo
      ring
    obtain ⟨x,hx,hy⟩ := newhouse_gap_closed_hulls_ge K B s t hs ht hp
      (bridges_of_thick K s hK) (bridges_of_thick B t hB)
      (by change K.lo ≤ J.hi + d; linarith [hd.1])
      (by change J.lo + d ≤ K.hi; linarith [hd.2])
      (no_containment_of_spans K B t ht hB (by rwa [hspan]))
      (no_containment_of_spans B K s hs hK (by rwa [hspan]))
    obtain ⟨y,hy',he⟩ := hy
    change y + d = x at he
    exact ⟨x,hx,y,hy',by linarith⟩

/-- In particular, the difference of any frame of thickness at least
one with itself fills the symmetric hull interval, including endpoints. -/
theorem self_difference (K : Frame) (hK : Thick K 1) :
    {d | ∃ x ∈ K.carrier, ∃ y ∈ K.carrier, x - y = d} = Icc (K.lo-K.hi) (K.hi-K.lo) := by
  have hw : K.hi - K.lo ≤ (1 + 2*(1 : ℝ)) * (K.hi - K.lo) := by
    linarith [(K.bounded K.hi_mem).1]
  exact difference_eq_interval K K 1 1 one_pos one_pos hK hK (by simp) hw hw

end HolonomyThickness
